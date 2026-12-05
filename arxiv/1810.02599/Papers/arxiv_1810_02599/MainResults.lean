module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minglong Qi, Shenwu Xiong, "On a Theorem of
   Kyureghyan and Pott", arXiv:1810.02599, https://arxiv.org/abs/1810.02599. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1810_02599.Defs
public import Papers.arxiv_1810_02599.QuadCharSums
public import Mathlib.Algebra.Group.Submonoid.Basic

import Papers.arxiv_1810_02599.QuarticJacobi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Theorems of arXiv:1810.02599 (Lemmas 1–2, Corollary 2, and Theorem 1)

This module formalizes the core structural theorems of Qi and Xiong (*On a Theorem of Kyureghyan
and Pott*, `arXiv:1810.02599`):

- `irreducible_geomPoly_of_isPrimitiveRoot_two`: irreducibility of
  $g(x) = x^{r-1} + \cdots + 1 \in \mathbb{F}_2[x]$ when $2$ is a primitive root modulo an odd
  prime $r$.
- `lemma1_part_a`, `lemma1_part_b`, `lemma1_part_b_not_dvd_pow_three`: Lemma 1 (Lemma 4 of [4],
  `main.tex:293-299`).
- `geomPoly_dvd_slceGcd_iff_foldedPoly_eq_zero`, `lemma2`: Lemma 2 (Lemma 5 of [4],
  `main.tex:302-325`) and the $S_2(x) = 0$ equivalence.
- `negLemma2Condition`, `kpCor4Condition`, `kpCor4Condition_always_holds`: Equations (3)–(4)
  (`main.tex:328-348`).
- `corollary2`, `corollary2_sharp`: Corollary 2 (Correction of Corollary 4 of [4],
  `main.tex:380-404`).
- `theorem1`, `theorem1_sharp`, `theorem1_mul`: Theorem 1 (Correction of Theorem 2 of [4],
  `main.tex:408-427`), together with unconditional joint non-vacuity witnesses for both $k = 2$ and
  $k \ge 3$ with $\frac{2^{k-2}r + y}{2}$ odd.
-/

public section

namespace Papers.arxiv_1810_02599

open Finset Polynomial

/-! ### 1. Irreducibility of $g(x) = 1 + x + \cdots + x^{r-1}$ and binary factor classification -/

section BinaryFactorization

private lemma zmod2_eq_one_of_ne_zero : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide

private lemma poly_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private lemma not_X_add_one_sq_dvd_X_add_one :
    ¬ (X + 1 : (ZMod 2)[X]) ^ 2 ∣ (X + 1 : (ZMod 2)[X]) := by
  intro hdvd
  have hirr := irreducible_X_add_one_zmod2
  have hmul : (X + 1 : (ZMod 2)[X]) * (X + 1) ∣ (X + 1) * 1 := by
    simpa [sq] using hdvd
  have h1 : (X + 1 : (ZMod 2)[X]) ∣ 1 :=
    (mul_dvd_mul_iff_left hirr.ne_zero).mp hmul
  exact hirr.not_isUnit (isUnit_of_dvd_one h1)

private lemma slceGcd_dvd_X_pow_add_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) : slceGcd α ∣ (X ^ (Fintype.card F - 1) + 1 : (ZMod 2)[X]) := by
  rw [slceGcd_eq_gcd]; exact EuclideanDomain.gcd_dvd_left _ _

private lemma slceGcd_dvd_slcePoly {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) : slceGcd α ∣ slcePoly α := by
  rw [slceGcd_eq_gcd]; exact EuclideanDomain.gcd_dvd_right _ _

/-- If $r$ is an odd prime and $2$ is a primitive root modulo $r$, then
$g(x) = 1 + x + \cdots + x^{r-1}$ is irreducible in $\mathbb{F}_2[x]$ (`main.tex:399`). -/
theorem irreducible_geomPoly_of_isPrimitiveRoot_two {r : ℕ} (hr : r.Prime) (hrodd : Odd r)
    (hprim : IsPrimitiveRoot (2 : ZMod r) (r - 1)) :
    Irreducible (geomPoly r) := by
  have hr3 : 3 ≤ r := by
    have h2 := hr.two_le
    obtain ⟨m, rfl⟩ := hrodd
    omega
  have hg_ne : geomPoly r ≠ 0 := by
    intro h0
    have he := congrArg (eval 1) h0
    rw [eval_one_geomPoly_of_odd hrodd, eval_zero] at he
    exact one_ne_zero he
  have hg_deg : (geomPoly r).natDegree = r - 1 := natDegree_geomPoly (by omega)
  have hg_not_unit : ¬ IsUnit (geomPoly r) := by
    rw [zmod2_poly_isUnit_iff]
    intro h1
    have hd := congrArg Polynomial.natDegree h1
    rw [hg_deg, natDegree_one] at hd
    omega
  obtain ⟨f, hf_irr, hfg⟩ := WfDvdMonoid.exists_irreducible_factor hg_not_unit hg_ne
  have hf_ne : f ≠ 0 := hf_irr.ne_zero
  have hf_monic : f.Monic := zmod2_poly_monic_of_ne_zero hf_ne
  have hf_not_unit : ¬ IsUnit f := hf_irr.not_isUnit
  have hf_deg_pos : 0 < f.natDegree := by
    by_contra h0
    have hd0 : f.natDegree = 0 := by omega
    have hf1 : f = 1 := by
      rw [eq_C_of_natDegree_eq_zero hd0]
      have hne0 : f.coeff 0 ≠ 0 := by
        intro hc0
        apply hf_ne
        rw [eq_C_of_natDegree_eq_zero hd0, hc0, map_zero]
      have h1 : f.coeff 0 = 1 := zmod2_eq_one_of_ne_zero _ hne0
      rw [h1, map_one]
    exact hf_not_unit (hf1 ▸ isUnit_one)
  have hf_deg_le : f.natDegree ≤ r - 1 := by
    rw [← hg_deg]
    exact natDegree_le_of_dvd hfg hg_ne
  let I : Ideal (ZMod 2)[X] := Ideal.span {f}
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hf_irr
  let _ : Field ((ZMod 2)[X] ⧸ I) := Ideal.Quotient.field I
  let d : ℕ := f.natDegree
  let toQ : (Fin d → ZMod 2) → ((ZMod 2)[X] ⧸ I) :=
    fun v ↦ Ideal.Quotient.mk I (∑ i : Fin d, C (v i) * X ^ (i : ℕ))
  have htoQ_bij : Function.Bijective toQ := by
    constructor
    · intro v₁ v₂ heq
      have hsub_mem : (∑ i : Fin d, C (v₁ i) * X ^ (i : ℕ)) -
          (∑ i : Fin d, C (v₂ i) * X ^ (i : ℕ)) ∈ I := by
        have h0 : Ideal.Quotient.mk I ((∑ i : Fin d, C (v₁ i) * X ^ (i : ℕ)) -
            (∑ i : Fin d, C (v₂ i) * X ^ (i : ℕ))) = 0 := by
          rw [map_sub, sub_eq_zero]; exact heq
        exact Ideal.Quotient.eq_zero_iff_mem.mp h0
      have hdvd : f ∣ (∑ i : Fin d, C (v₁ i) * X ^ (i : ℕ)) -
          (∑ i : Fin d, C (v₂ i) * X ^ (i : ℕ)) := Ideal.mem_span_singleton.mp hsub_mem
      have hdiff_eq : (∑ i : Fin d, C (v₁ i) * X ^ (i : ℕ)) -
          (∑ i : Fin d, C (v₂ i) * X ^ (i : ℕ)) = 0 := by
        by_contra hne
        have hle : d ≤ ((∑ i : Fin d, C (v₁ i) * X ^ (i : ℕ)) -
            (∑ i : Fin d, C (v₂ i) * X ^ (i : ℕ))).natDegree :=
          natDegree_le_of_dvd hdvd hne
        have hcoeff_hi : ∀ n, d - 1 < n → ((∑ i : Fin d, C (v₁ i) * X ^ (i : ℕ)) -
            (∑ i : Fin d, C (v₂ i) * X ^ (i : ℕ))).coeff n = 0 := by
          intro n hn
          rw [coeff_sub, poly_finset_sum_coeff, poly_finset_sum_coeff]
          have hz : ∀ v : Fin d → ZMod 2,
              ∑ i : Fin d, (C (v i) * X ^ (i : ℕ)).coeff n = 0 := by
            intro v
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hne' : n ≠ (i : ℕ) := by omega
            rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne', mul_zero]
          rw [hz v₁, hz v₂, sub_self]
        have hle' : ((∑ i : Fin d, C (v₁ i) * X ^ (i : ℕ)) -
            (∑ i : Fin d, C (v₂ i) * X ^ (i : ℕ))).natDegree ≤ d - 1 :=
          natDegree_le_iff_coeff_eq_zero.mpr hcoeff_hi
        omega
      funext i
      have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff (i : ℕ)) (sub_eq_zero.mp hdiff_eq)
      have hcoeff_sum : ∀ v : Fin d → ZMod 2,
          (∑ j : Fin d, C (v j) * X ^ (j : ℕ)).coeff (i : ℕ) = v i := by
        intro v
        rw [poly_finset_sum_coeff, Finset.sum_eq_single i]
        · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
        · intro j _ hne
          have hne' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hne (Fin.ext h.symm)
          rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne', mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      rwa [hcoeff_sum v₁, hcoeff_sum v₂] at hc
    · intro q
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      set rem := p %ₘ f
      refine ⟨fun i ↦ rem.coeff (i : ℕ), ?_⟩
      have hrem_eq : ∑ i : Fin d, C (rem.coeff (i : ℕ)) * X ^ (i : ℕ) = rem := by
        ext n
        rw [poly_finset_sum_coeff]
        by_cases hn : n < d
        · rw [Finset.sum_eq_single ⟨n, hn⟩]
          · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
          · intro j _ hne
            have hne' : n ≠ (j : ℕ) := fun h ↦ hne (Fin.ext h.symm)
            rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne', mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [Finset.sum_eq_zero]
          · symm
            by_cases hrem0 : rem = 0
            · rw [hrem0, coeff_zero]
            · apply coeff_eq_zero_of_natDegree_lt
              have hdeg := degree_modByMonic_lt p hf_monic
              have hlt : rem.natDegree < d := by
                rw [natDegree_lt_iff_degree_lt hrem0]
                exact (degree_eq_natDegree hf_ne) ▸ hdeg
              omega
          · intro j _
            have hne : n ≠ (j : ℕ) := by omega
            rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne, mul_zero]
      dsimp only [toQ]
      rw [hrem_eq]
      symm
      rw [Ideal.Quotient.eq]
      have hdiv := modByMonic_add_div p f
      have hsub : p - rem = f * (p /ₘ f) := (eq_sub_of_add_eq' hdiv).symm
      rw [hsub]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right f _)
  let _ : Fintype ((ZMod 2)[X] ⧸ I) :=
    Fintype.ofEquiv (Fin d → ZMod 2) (Equiv.ofBijective toQ htoQ_bij)
  have hcardK : Fintype.card ((ZMod 2)[X] ⧸ I) = 2 ^ d := by
    rw [Fintype.card_congr (Equiv.ofBijective toQ htoQ_bij).symm, Fintype.card_fun,
      ZMod.card 2, Fintype.card_fin]
  let β : (ZMod 2)[X] ⧸ I := Ideal.Quotient.mk I X
  have hβ_pow : β ^ r = 1 := by
    have hXr : X ^ r + 1 ∈ I := by
      rw [Ideal.mem_span_singleton]
      exact hfg.trans ⟨X + 1, by rw [mul_comm, X_add_one_mul_geomPoly]⟩
    have h0 : Ideal.Quotient.mk I (X ^ r + 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hXr
    rw [map_add, map_pow, map_one] at h0
    have hchar2 : ∀ a : (ZMod 2)[X] ⧸ I, a + a = 0 := by
      intro a
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← map_add, zmod2_poly_add_self, map_zero]
    have hneg1 : (-1 : (ZMod 2)[X] ⧸ I) = 1 := (eq_neg_of_add_eq_zero_left (hchar2 1)).symm
    calc β ^ r = -1 := eq_neg_of_add_eq_zero_left h0
      _ = 1 := hneg1
  have hβ_ne1 : β ≠ 1 := by
    intro h1
    have hX1 : X - 1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_sub, map_one, sub_eq_zero]; exact h1)
    rw [zmod2_poly_sub_eq_add] at hX1
    have hfdvd : f ∣ X + 1 := Ideal.mem_span_singleton.mp hX1
    have hf_eq : f = X + 1 := by
      have hirr1 := irreducible_X_add_one_zmod2
      rcases hirr1.dvd_iff.mp hfdvd with hu | hassoc
      · exact absurd hu hf_not_unit
      · exact (zmod2_poly_associated_iff _ _).mp hassoc.symm
    rw [hf_eq] at hfg
    obtain ⟨q, hq⟩ := hfg
    have he := congrArg (eval 1) hq
    rw [eval_one_geomPoly_of_odd hrodd, eval_mul, eval_add, eval_X, eval_one] at he
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, zero_mul] at he
    exact one_ne_zero he
  have hβ_ne0 : β ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : r ≠ 0)] at hβ_pow
    exact zero_ne_one hβ_pow
  let uβ : ((ZMod 2)[X] ⧸ I)ˣ := Units.mk0 β hβ_ne0
  have huβ_pow : uβ ^ r = 1 := Units.ext (by simpa [uβ] using hβ_pow)
  have huβ_ne1 : uβ ≠ 1 := fun h ↦ hβ_ne1 (congrArg Units.val h)
  have : Fact r.Prime := ⟨hr⟩
  have hord : orderOf uβ = r := orderOf_eq_prime huβ_pow huβ_ne1
  classical
  have hdvd_card : r ∣ Fintype.card ((ZMod 2)[X] ⧸ I)ˣ := by
    rw [← hord]
    exact orderOf_dvd_card
  rw [Fintype.card_units, hcardK] at hdvd_card
  have h2pow : (2 : ZMod r) ^ d = 1 := by
    have h0 : ((2 ^ d - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_card
    have h1le : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hr1_dvd_d : r - 1 ∣ d := hprim.dvd_of_pow_eq_one d h2pow
  have hr1_le_d : r - 1 ≤ d := Nat.le_of_dvd hf_deg_pos hr1_dvd_d
  have hd_eq : f.natDegree = r - 1 := by omega
  obtain ⟨q, hq⟩ := hfg
  have hq_ne : q ≠ 0 := fun h0 ↦ hg_ne (by rw [hq, h0, mul_zero])
  have hq_deg : q.natDegree = 0 := by
    have hmul := natDegree_mul hf_ne hq_ne
    rw [← hq, hg_deg, hd_eq] at hmul
    omega
  have hq_eq1 : q = 1 := by
    rw [eq_C_of_natDegree_eq_zero hq_deg]
    have hne0 : q.coeff 0 ≠ 0 := fun hc0 ↦
      hq_ne (by rw [eq_C_of_natDegree_eq_zero hq_deg, hc0, map_zero])
    have h1 : q.coeff 0 = 1 := zmod2_eq_one_of_ne_zero _ hne0
    rw [h1, map_one]
  rw [hq, hq_eq1, mul_one]
  exact hf_irr

/-- Every divisor of a prime power `p ^ n` in `(ZMod 2)[X]` (for irreducible `p`) is `p ^ i` for
some `i ≤ n`. -/
theorem zmod2_dvd_pow_irreducible {p D : (ZMod 2)[X]} (hp : Irreducible p) :
    ∀ {n : ℕ}, D ∣ p ^ n → ∃ i ≤ n, D = p ^ i := by
  intro n
  induction n generalizing D with
  | zero =>
    intro hdvd
    rw [pow_zero] at hdvd
    exact ⟨0, le_rfl, (zmod2_poly_isUnit_iff D).mp (isUnit_of_dvd_one hdvd)⟩
  | succ n ih =>
    intro hdvd
    by_cases hpdvd : p ∣ D
    · obtain ⟨D', rfl⟩ := hpdvd
      have hD' : D' ∣ p ^ n := by
        rw [pow_succ'] at hdvd
        exact (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
      obtain ⟨i, hi, rfl⟩ := ih hD'
      exact ⟨i + 1, Nat.succ_le_succ hi, by rw [pow_succ']⟩
    · have hcop : IsCoprime p D := hp.coprime_iff_not_dvd.mpr hpdvd
      have hD' : D ∣ p ^ n := by
        rw [pow_succ'] at hdvd
        exact hcop.symm.dvd_of_dvd_mul_left hdvd
      obtain ⟨i, hi, rfl⟩ := ih hD'
      exact ⟨i, Nat.le_succ_of_le hi, rfl⟩

/-- Every divisor of `p ^ a * q ^ b` in `(ZMod 2)[X]` (for distinct irreducibles `p, q`) has the
form `p ^ i * q ^ j` with `i ≤ a` and `j ≤ b`. -/
theorem zmod2_dvd_mul_pow_irreducible {p q D : (ZMod 2)[X]} (hp : Irreducible p)
    (hq : Irreducible q) (hpq : p ≠ q) {a b : ℕ} (hD : D ∣ p ^ a * q ^ b) :
    ∃ i j, i ≤ a ∧ j ≤ b ∧ D = p ^ i * q ^ j := by
  have hcop_pq : IsCoprime p q := by
    refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hpq ?_
    rcases hq.dvd_iff.mp hdvd with hu | hassoc
    · exact absurd hu hp.not_isUnit
    · exact (zmod2_poly_associated_iff _ _).mp hassoc.symm
  have hcop : IsCoprime (p ^ a) (q ^ b) := hcop_pq.pow
  set D1 := EuclideanDomain.gcd D (p ^ a)
  set D2 := EuclideanDomain.gcd D (q ^ b)
  have hD1_dvd : D1 ∣ p ^ a := EuclideanDomain.gcd_dvd_right D (p ^ a)
  have hD2_dvd : D2 ∣ q ^ b := EuclideanDomain.gcd_dvd_right D (q ^ b)
  obtain ⟨i, hi, hD1_eq⟩ := zmod2_dvd_pow_irreducible hp hD1_dvd
  obtain ⟨j, hj, hD2_eq⟩ := zmod2_dvd_pow_irreducible hq hD2_dvd
  have hD_eq : D = D1 * D2 := by
    apply zmod2_poly_eq_of_dvd_dvd
    · have h1 := EuclideanDomain.gcd_eq_gcd_ab D (p ^ a)
      have h2 := EuclideanDomain.gcd_eq_gcd_ab D (q ^ b)
      set u1 := EuclideanDomain.gcdA D (p ^ a)
      set v1 := EuclideanDomain.gcdB D (p ^ a)
      set u2 := EuclideanDomain.gcdA D (q ^ b)
      set v2 := EuclideanDomain.gcdB D (q ^ b)
      have hprod : D1 * D2 =
          D * (D * u1 * u2 + u1 * q ^ b * v2 + p ^ a * v1 * u2) +
            (p ^ a * q ^ b) * (v1 * v2) := by
        dsimp only [D1, D2]
        rw [h1, h2]
        ring
      rw [hprod]
      exact dvd_add (dvd_mul_right D _) (dvd_mul_of_dvd_left hD _)
    · have hcop12 : IsCoprime D1 D2 := by
        obtain ⟨u, v, huv⟩ := hcop
        obtain ⟨c1, hc1⟩ := hD1_dvd
        obtain ⟨c2, hc2⟩ := hD2_dvd
        exact ⟨u * c1, v * c2, by rw [hc1, hc2] at huv; linear_combination huv⟩
      exact hcop12.mul_dvd (EuclideanDomain.gcd_dvd_left D _) (EuclideanDomain.gcd_dvd_left D _)
  exact ⟨i, j, hi, hj, by rw [hD_eq, hD1_eq, hD2_eq]⟩

end BinaryFactorization

/-! ### 2. Lemma 1 (Lemma 4 of Kyureghyan–Pott, `main.tex:293-299`) -/

section Lemma1

/-- Helper: parity of a natural number cast to `ZMod 2`. -/
private lemma natCast_zmod2_eq_zero_iff (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  constructor
  · intro h
    have hdvd : 2 ∣ n := (ZMod.natCast_eq_zero_iff n 2).mp h
    obtain ⟨k, rfl⟩ := hdvd
    exact ⟨k, by ring⟩
  · rintro ⟨k, rfl⟩
    push_cast
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    exact h2 _

/-- Helper: `(n : ZMod 2) = 1 ↔ Odd n`. -/
private lemma natCast_zmod2_eq_one_iff (n : ℕ) : (n : ZMod 2) = 1 ↔ Odd n := by
  constructor
  · intro h
    rcases Nat.even_or_odd n with he | ho
    · rw [(natCast_zmod2_eq_zero_iff n).mpr he] at h
      exact absurd h zero_ne_one
    · exact ho
  · rintro ⟨k, rfl⟩
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]

/-- Helper: `foldedPoly α 1 (q - 1)` is `0` when `q ≡ 1 (mod 4)`. -/
private lemma foldedPoly_one_eq_zero_of_mod_four {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (hq4 : Fintype.card F % 4 = 1) :
    foldedPoly α 1 (Fintype.card F - 1) = 0 := by
  have hodd : Odd (Fintype.card F) := ⟨Fintype.card F / 2, by omega⟩
  ext t
  rw [coeff_foldedPoly, coeff_zero]
  by_cases ht : t < 1
  · have ht0 : t = 0 := by omega
    subst ht0
    rw [ite_eq_left ht, sum_slceSeq_eq_cosetNegCount]
    have hcnt : cosetNegCount α 1 (Fintype.card F - 1) 0 = (Fintype.card F - 1) / 2 := by
      rw [cosetNegCount_eq_card]
      simpa using card_slceSeq_eq_one hα hodd
    rw [hcnt, natCast_zmod2_eq_zero_iff]
    exact ⟨(Fintype.card F - 1) / 4, by omega⟩
  · rw [ite_eq_right ht]

/-- For any finite field $\mathbb{F}_q$ with $q \equiv 1 \pmod 4$, $(x + 1)$ divides
$\gcd(x^{q-1} + 1, S_q(x))$ in $\mathbb{F}_2[x]$ (`main.tex:296, 400`). -/
theorem X_add_one_dvd_slceGcd_of_mod_four {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (hq4 : Fintype.card F % 4 = 1) :
    (X + 1 : (ZMod 2)[X]) ∣ slceGcd α := by
  rw [slceGcd_eq_gcd]
  refine EuclideanDomain.dvd_gcd ?_ ?_
  · have h := X_pow_add_one_dvd_X_pow_mul_add_one 1 (Fintype.card F - 1)
    simpa using h
  · have hq1 : Fintype.card F = 1 * (Fintype.card F - 1) + 1 := by
      have := Fintype.one_lt_card (α := F); omega
    rw [dvd_slcePoly_iff_dvd_foldedPoly α hq1 (by simp : (X + 1 : (ZMod 2)[X]) ∣ X ^ 1 + 1),
      foldedPoly_one_eq_zero_of_mod_four hα hq4]
    exact dvd_zero _

/-- Helper: exact evaluation of `foldedPoly α 2 ((q - 1) / 2)` for $q \equiv 1 \pmod 4$. -/
private lemma foldedPoly_two_of_mod_four {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (hq4 : Fintype.card F % 4 = 1) :
    foldedPoly α 2 ((Fintype.card F - 1) / 2) =
      C (((Fintype.card F - 1) / 4 : ℕ) : ZMod 2) * (X + 1) := by
  have hodd : Odd (Fintype.card F) := ⟨Fintype.card F / 2, by omega⟩
  set m := (Fintype.card F - 1) / 2
  have h2m : 2 * m = Fintype.card F - 1 := by omega
  have hcnt1 : cosetNegCount α 2 m 1 = (Fintype.card F - 1) / 4 := by
    rw [cosetNegCount_eq_card, ← card_odd_slceSeq_eq_one hα hq4]
    refine Finset.card_bij (fun k _ ↦ 1 + k * 2) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      exact ⟨by omega, ⟨k, by omega⟩, hk.2⟩
    · intro k₁ _ k₂ _ heq; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨k, rfl⟩ := hi.2.1
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      simpa [show 1 + k * 2 = 2 * k + 1 by ring] using hi.2.2
  have hcnt0 : cosetNegCount α 2 m 0 = (Fintype.card F - 1) / 4 := by
    have hsplit := cosetNegCount_split_two α 1 m 0
    have htot : cosetNegCount α 1 (2 * m) 0 = (Fintype.card F - 1) / 2 := by
      rw [h2m, cosetNegCount_eq_card]
      simpa using card_slceSeq_eq_one hα hodd
    rw [htot, zero_add, mul_one, hcnt1] at hsplit
    omega
  ext t
  rw [coeff_foldedPoly]
  by_cases ht : t < 2
  · rw [ite_eq_left ht, sum_slceSeq_eq_cosetNegCount]
    interval_cases t
    · rw [hcnt0, mul_add, mul_one, coeff_add, coeff_C_mul_X, coeff_C]
      simp
    · rw [hcnt1, mul_add, mul_one, coeff_add, coeff_C_mul_X, coeff_C]
      simp
  · rw [ite_eq_right ht, mul_add, mul_one, coeff_add, coeff_C_mul_X, coeff_C]
    have h0 : t ≠ 0 := by omega
    have h1 : t ≠ 1 := by omega
    simp [h0, h1]

/-- **Lemma 1(a)** (Lemma 4(a) of Kyureghyan–Pott, `main.tex:293-296`):
If $q \equiv 5 \pmod 8$, then $x + 1$ divides $\gcd(x^{q-1} + 1, S_q(x))$, and $(x + 1)^2$ does not
divide $\gcd(x^{q-1} + 1, S_q(x))$ over $\mathbb{F}_2$. -/
theorem lemma1_part_a {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (hq8 : Fintype.card F % 8 = 5) :
    (X + 1 : (ZMod 2)[X]) ∣ slceGcd α ∧ ¬ (X + 1 : (ZMod 2)[X]) ^ 2 ∣ slceGcd α := by
  have hq4 : Fintype.card F % 4 = 1 := by omega
  refine ⟨X_add_one_dvd_slceGcd_of_mod_four hα hq4, ?_⟩
  intro hdvd
  have hdvd_S : (X + 1 : (ZMod 2)[X]) ^ 2 ∣ slcePoly α := hdvd.trans (slceGcd_dvd_slcePoly α)
  have hsq : (X + 1 : (ZMod 2)[X]) ^ 2 = X ^ 2 + 1 := by
    simpa using zmod2_poly_add_pow_two_pow (X : (ZMod 2)[X]) 1 1
  have hq2 : Fintype.card F = 2 * ((Fintype.card F - 1) / 2) + 1 := by omega
  rw [dvd_slcePoly_iff_dvd_foldedPoly α hq2 (hsq ▸ dvd_refl _),
    foldedPoly_two_of_mod_four hα hq4] at hdvd_S
  have hodd4 : Odd ((Fintype.card F - 1) / 4) := ⟨(Fintype.card F - 1) / 8, by omega⟩
  rw [(natCast_zmod2_eq_one_iff _).mpr hodd4, map_one, one_mul] at hdvd_S
  exact not_X_add_one_sq_dvd_X_add_one hdvd_S

/-- **Lemma 1(b), first part** (`main.tex:297`):
If $q - 1 = 8f \equiv 0 \pmod 8$, then $(x + 1)^2$ divides $\gcd(x^{q-1} + 1, S_q(x))$ over
$\mathbb{F}_2$. -/
theorem lemma1_part_b_dvd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {f : ℕ}
    (hq : Fintype.card F = 8 * f + 1) :
    (X + 1 : (ZMod 2)[X]) ^ 2 ∣ slceGcd α := by
  have hq4 : Fintype.card F % 4 = 1 := by omega
  have hsq : (X + 1 : (ZMod 2)[X]) ^ 2 = X ^ 2 + 1 := by
    simpa using zmod2_poly_add_pow_two_pow (X : (ZMod 2)[X]) 1 1
  rw [slceGcd_eq_gcd]
  refine EuclideanDomain.dvd_gcd ?_ ?_
  · rw [hsq]
    have hqsub : Fintype.card F - 1 = 2 * (4 * f) := by omega
    rw [hqsub]
    exact X_pow_add_one_dvd_X_pow_mul_add_one 2 (4 * f)
  · have hq2 : Fintype.card F = 2 * ((Fintype.card F - 1) / 2) + 1 := by omega
    rw [dvd_slcePoly_iff_dvd_foldedPoly α hq2 (hsq ▸ dvd_refl _),
      foldedPoly_two_of_mod_four hα hq4]
    have heven4 : Even ((Fintype.card F - 1) / 4) := ⟨f, by omega⟩
    rw [(natCast_zmod2_eq_zero_iff _).mpr heven4, map_zero, zero_mul]
    exact dvd_zero _

/-- Sharp form of **Lemma 1(b), second part** (`main.tex:297`):
If $q = 8f + 1$, $q = x^2 + 4y^2$ is a proper representation, and $f + y/2$ is odd, then already
$(x + 1)^3$ does not divide $\gcd(x^{q-1} + 1, S_q(x))$ over $\mathbb{F}_2$ (so the exact power of
$x + 1$ dividing $\gcd(x^{q-1} + 1, S_q(x))$ is $2$). -/
theorem lemma1_part_b_not_dvd_pow_three {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {f : ℕ}
    (hq : Fintype.card F = 8 * f + 1) {x y : ℤ} (hprop : IsProperRep (Fintype.card F) x y)
    (hodd_fy : Odd ((f : ℤ) + y / 2)) :
    ¬ (X + 1 : (ZMod 2)[X]) ^ 3 ∣ slceGcd α := by
  obtain ⟨x₀, y₀, _, _, hy₀_even, _, _, ha1, ha3, ha0_even, ha2_even, huniq⟩ :=
    quartic_coset_counts_of_mod_eight hα hq
  have ⟨_, hy_eq⟩ := huniq x y hprop
  have hodd_a1 : Odd (cosetNegCount α 4 (2 * f) 1) := by
    obtain ⟨r, hr⟩ := hy₀_even
    obtain ⟨k, hk⟩ := hodd_fy
    have hmod : ((cosetNegCount α 4 (2 * f) 1 : ℤ)) % 2 = 1 := by
      rcases hy_eq with rfl | rfl <;> omega
    exact ⟨cosetNegCount α 4 (2 * f) 1 / 2, by omega⟩
  have hodd_a3 : Odd (cosetNegCount α 4 (2 * f) 3) := by
    obtain ⟨r, hr⟩ := hy₀_even
    obtain ⟨k, hk⟩ := hodd_fy
    have hmod : ((cosetNegCount α 4 (2 * f) 3 : ℤ)) % 2 = 1 := by
      rcases hy_eq with rfl | rfl <;> omega
    exact ⟨cosetNegCount α 4 (2 * f) 3 / 2, by omega⟩
  have hfold4 : foldedPoly α 4 (2 * f) = X + X ^ 3 := by
    ext t
    rw [coeff_foldedPoly]
    by_cases ht : t < 4
    · rw [ite_eq_left ht, sum_slceSeq_eq_cosetNegCount]
      interval_cases t
      · rw [(natCast_zmod2_eq_zero_iff _).mpr ha0_even, coeff_add, coeff_X, coeff_X_pow]; simp
      · rw [(natCast_zmod2_eq_one_iff _).mpr hodd_a1, coeff_add, coeff_X, coeff_X_pow]; simp
      · rw [(natCast_zmod2_eq_zero_iff _).mpr ha2_even, coeff_add, coeff_X, coeff_X_pow]; simp
      · rw [(natCast_zmod2_eq_one_iff _).mpr hodd_a3, coeff_add, coeff_X, coeff_X_pow]; simp
    · rw [ite_eq_right ht, coeff_add, coeff_X, coeff_X_pow]
      have h1 : 1 ≠ t := by omega
      have h3 : t ≠ 3 := by omega
      rw [ite_eq_right h1, ite_eq_right h3, add_zero]
  intro hdvd
  have hdvd_S : (X + 1 : (ZMod 2)[X]) ^ 3 ∣ slcePoly α := hdvd.trans (slceGcd_dvd_slcePoly α)
  have hpow4 : (X + 1 : (ZMod 2)[X]) ^ 4 = X ^ 4 + 1 := by
    simpa using zmod2_poly_add_pow_two_pow (X : (ZMod 2)[X]) 1 2
  have hdvd4 : (X + 1 : (ZMod 2)[X]) ^ 3 ∣ X ^ 4 + 1 :=
    ⟨X + 1, by rw [← hpow4]; ring⟩
  have hq4 : Fintype.card F = 4 * (2 * f) + 1 := by omega
  rw [dvd_slcePoly_iff_dvd_foldedPoly α hq4 hdvd4, hfold4] at hdvd_S
  have hfac : (X + X ^ 3 : (ZMod 2)[X]) = X * (X + 1) ^ 2 := by
    have hsq : (X + 1 : (ZMod 2)[X]) ^ 2 = X ^ 2 + 1 := by
      simpa using zmod2_poly_add_pow_two_pow (X : (ZMod 2)[X]) 1 1
    rw [hsq]; ring
  rw [hfac] at hdvd_S
  have hX1_ne : (X + 1 : (ZMod 2)[X]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by intro h0; have := congrArg (eval 0) h0; simp at this)
  have hdvd_X : (X + 1 : (ZMod 2)[X]) ∣ X := by
    have h3 : (X + 1 : (ZMod 2)[X]) ^ 3 = (X + 1) ^ 2 * (X + 1) := by ring
    rw [h3, mul_comm X] at hdvd_S
    exact (mul_dvd_mul_iff_left hX1_ne).mp hdvd_S
  obtain ⟨q, hq_eq⟩ := hdvd_X
  have he := congrArg (eval 1) hq_eq
  rw [eval_X, eval_mul, eval_add, eval_X, eval_one] at he
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11, zero_mul] at he
  exact one_ne_zero he

/-- **Lemma 1(b)** (Lemma 4(b) of Kyureghyan–Pott, `main.tex:297`):
If $q - 1 = 8f \equiv 0 \pmod 8$, then $(x + 1)^2$ divides $\gcd(x^{q-1} + 1, S_q(x))$ over
$\mathbb{F}_2$. Moreover, $(x + 1)^4$ does not divide $\gcd(x^{q-1} + 1, S_q(x))$ over
$\mathbb{F}_2$ if $f + y/2$ is odd, where $y$ is determined from the proper representation
$q = x^2 + 4y^2$. -/
theorem lemma1_part_b {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {f : ℕ}
    (hq : Fintype.card F = 8 * f + 1) :
    (X + 1 : (ZMod 2)[X]) ^ 2 ∣ slceGcd α ∧
    (∀ x y : ℤ, IsProperRep (Fintype.card F) x y → Odd ((f : ℤ) + y / 2) →
      ¬ (X + 1 : (ZMod 2)[X]) ^ 4 ∣ slceGcd α) := by
  refine ⟨lemma1_part_b_dvd hα hq, fun x y hprop hodd_fy h4 ↦ ?_⟩
  exact lemma1_part_b_not_dvd_pow_three hα hq hprop hodd_fy
    ((dvd_trans ⟨X + 1, by ring⟩ h4))

end Lemma1

/-! ### 3. Lemma 2 (Lemma 5 of Kyureghyan–Pott, `main.tex:302-325`) and Eq. (3)–(4) -/

section Lemma2AndConditions

/-- General formula relating the Jacobsthal sum $I_d(\alpha^{-t})$ to the order-$d$ SLCE coset
count `cosetNegCount α d f t` when $q = df + 1$ with $d$ odd and $f$ even. -/
theorem jacobsthalI_inv_pow_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {d f : ℕ}
    (hq : Fintype.card F = d * f + 1) (hdodd : Odd d) (hfeven : Even f) {t : ℕ} (ht : t < d) :
    jacobsthalI d ((α ^ t)⁻¹) =
      (d : ℤ) * (-1) ^ t *
        ((f : ℤ) - (if t = 0 then 1 else 0) - 2 * (cosetNegCount α d f t : ℤ)) := by
  have hα0 : α ≠ 0 := primitiveRoot_ne_zero hα
  have hpow_ne : α ^ t ≠ 0 := pow_ne_zero t hα0
  have hdpos : 0 < d := by obtain ⟨k, rfl⟩ := hdodd; omega
  have hfpos : 0 < f := by
    have h1 := Fintype.one_lt_card (α := F)
    by_contra h0
    have hf0 : f = 0 := by omega
    rw [hf0, mul_zero, zero_add] at hq
    omega
  have hodd : Odd (Fintype.card F) := by
    obtain ⟨k, rfl⟩ := hfeven
    exact ⟨d * k, by rw [hq]; ring⟩
  have hbij : jacobsthalI d (α ^ t)⁻¹ =
      ∑ n ∈ Finset.range (d * f), quadraticChar F ((α ^ n) ^ d + (α ^ t)⁻¹) := by
    rw [jacobsthalI_eq_sum]
    symm
    refine Finset.sum_bij (fun n _ ↦ α ^ n) ?_ ?_ ?_ ?_
    · intro n _; exact Finset.mem_erase.mpr ⟨pow_ne_zero n hα0, Finset.mem_univ _⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      exact primitiveRoot_pow_inj hα (by rw [Finset.mem_range] at hn₁; omega)
        (by rw [Finset.mem_range] at hn₂; omega) heq
    · intro u hu
      obtain ⟨n, hn, rfl⟩ := primitiveRoot_exists_pow_eq hα (Finset.mem_erase.mp hu).1
      exact ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
    · intro _ _; rfl
  rw [hbij]
  have hcard_split : Finset.range (d * f) =
      (Finset.range d ×ˢ Finset.range f).image (fun p ↦ p.1 * f + p.2) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hn
      refine ⟨n / f, n % f, ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hn),
        Nat.mod_lt n hfpos⟩, ?_⟩
      have := Nat.div_add_mod n f; rw [mul_comm (n / f) f]; omega
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      have ha1 : a + 1 ≤ d := ha
      calc a * f + b < a * f + f := Nat.add_lt_add_left hb _
        _ = (a + 1) * f := by ring
        _ ≤ d * f := Nat.mul_le_mul_right f ha1
  rw [hcard_split, Finset.sum_image, Finset.sum_product]
  · have hinner : ∀ a ∈ Finset.range d,
        ∑ b ∈ Finset.range f, quadraticChar F ((α ^ (a * f + b)) ^ d + (α ^ t)⁻¹) =
          (-1) ^ t * ∑ b ∈ Finset.range f, quadraticChar F (α ^ (t + b * d) + 1) := by
      intro a _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hpow : (α ^ (a * f + b)) ^ d = α ^ (b * d) := by
        rw [← pow_mul]
        have hqsub : Fintype.card F - 1 = d * f := by omega
        have hexp : (a * f + b) * d = (Fintype.card F - 1) * a + b * d := by
          rw [hqsub]; ring
        rw [hexp, pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]
      rw [hpow]
      have hfac : α ^ (b * d) + (α ^ t)⁻¹ = (α ^ t)⁻¹ * (α ^ (t + b * d) + 1) := by
        rw [mul_add, pow_add, inv_mul_cancel_left₀ hpow_ne, mul_one]
      have hη_inv : quadraticChar F (α ^ t)⁻¹ = quadraticChar F (α ^ t) := by
        have h1 : quadraticChar F (α ^ t) * quadraticChar F (α ^ t)⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hpow_ne, map_one]
        rcases quadraticChar_dichotomy hpow_ne with h | h <;> rw [h] at h1 ⊢ <;> omega
      rw [hfac, map_mul, hη_inv, quadraticChar_pow_primitiveRoot hα hodd]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      coset_sum_quadraticChar_eq hα hq hfeven ht]
    ring
  · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
    have hb : b₁ = b₂ := by
      have h1 : (a₁ * f + b₁) % f = b₁ := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h₁.2]
      have h2 : (a₂ * f + b₂) % f = b₂ := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h₂.2]
      rw [← h1, ← h2, heq]
    subst hb
    have ha : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right hfpos (by omega)
    rw [ha]

/-- Equivalence with the folded polynomial $S_2(x) = 0$ (`main.tex:317-325`):
For $q = df + 1$ with $d$ odd and $4 \mid f$, $g(x) = 1 + x + \cdots + x^{d-1}$ divides
$\gcd(x^{q-1} + 1, S_q(x))$ if and only if $S_2(x) = 0$. -/
theorem geomPoly_dvd_slceGcd_iff_foldedPoly_eq_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {d f : ℕ}
    (hq : Fintype.card F = d * f + 1) (hdodd : Odd d) (hf4 : 4 ∣ f) :
    geomPoly d ∣ slceGcd α ↔ foldedPoly α d f = 0 := by
  have hdpos : 0 < d := by obtain ⟨k, rfl⟩ := hdodd; omega
  have hg_dvd_Xd : geomPoly d ∣ X ^ d + 1 := ⟨X + 1, by rw [mul_comm, X_add_one_mul_geomPoly]⟩
  have hg_dvd_Xq : geomPoly d ∣ X ^ (Fintype.card F - 1) + 1 := by
    have hqsub : Fintype.card F - 1 = d * f := by omega
    rw [hqsub]
    exact hg_dvd_Xd.trans (X_pow_add_one_dvd_X_pow_mul_add_one d f)
  have hiff1 : geomPoly d ∣ slceGcd α ↔ geomPoly d ∣ foldedPoly α d f := by
    rw [slceGcd_eq_gcd]
    constructor
    · intro h
      exact (dvd_slcePoly_iff_dvd_foldedPoly α hq hg_dvd_Xd).mp
        (h.trans (EuclideanDomain.gcd_dvd_right _ _))
    · intro h
      exact EuclideanDomain.dvd_gcd hg_dvd_Xq
        ((dvd_slcePoly_iff_dvd_foldedPoly α hq hg_dvd_Xd).mpr h)
  rw [hiff1]
  constructor
  · intro hdvd
    by_contra hne
    have hfold_deg : (foldedPoly α d f).natDegree ≤ d - 1 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      rw [coeff_foldedPoly, ite_eq_right (by omega)]
    obtain ⟨q, hq_eq⟩ := hdvd
    have hq_ne : q ≠ 0 := fun h0 ↦ hne (by rw [hq_eq, h0, mul_zero])
    have hg_ne : geomPoly d ≠ 0 := by
      intro h0
      have := congrArg (eval 1) h0
      rw [eval_one_geomPoly_of_odd hdodd, eval_zero] at this
      exact one_ne_zero this
    have hq_deg : q.natDegree = 0 := by
      have hmul := natDegree_mul hg_ne hq_ne
      rw [← hq_eq, natDegree_geomPoly hdpos] at hmul
      omega
    have hq_eq1 : q = 1 := by
      rw [eq_C_of_natDegree_eq_zero hq_deg]
      have hne0 : q.coeff 0 ≠ 0 := fun hc0 ↦
        hq_ne (by rw [eq_C_of_natDegree_eq_zero hq_deg, hc0, map_zero])
      have h1 : q.coeff 0 = 1 := zmod2_eq_one_of_ne_zero _ hne0
      rw [h1, map_one]
    rw [hq_eq1, mul_one] at hq_eq
    -- Evaluate at 1: (geomPoly d).eval 1 = 1, while (foldedPoly α d f).eval 1 = 0 since 4 ∣ f.
    have he1 : (foldedPoly α d f).eval 1 = 1 := by
      rw [hq_eq, eval_one_geomPoly_of_odd hdodd]
    have hq4 : Fintype.card F % 4 = 1 := by
      obtain ⟨m, rfl⟩ := hf4
      have h4 : Fintype.card F = 4 * (d * m) + 1 := by rw [hq]; ring
      omega
    have hX1_dvd_S : (X + 1 : (ZMod 2)[X]) ∣ slcePoly α :=
      (X_add_one_dvd_slceGcd_of_mod_four hα hq4).trans (slceGcd_dvd_slcePoly α)
    have hX1_dvd_Xd : (X + 1 : (ZMod 2)[X]) ∣ X ^ d + 1 :=
      ⟨geomPoly d, (X_add_one_mul_geomPoly d).symm⟩
    have hX1_dvd_fold : (X + 1 : (ZMod 2)[X]) ∣ foldedPoly α d f :=
      (dvd_slcePoly_iff_dvd_foldedPoly α hq hX1_dvd_Xd).mp hX1_dvd_S
    obtain ⟨r, hr⟩ := hX1_dvd_fold
    have he0 : (foldedPoly α d f).eval 1 = 0 := by
      rw [hr, eval_mul, eval_add, eval_X, eval_one]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, zero_mul]
    exact one_ne_zero (he1.symm.trans he0)
  · intro h0; rw [h0]; exact dvd_zero _

/-- **Lemma 2** (Lemma 5 of Kyureghyan–Pott, `main.tex:302-315`):
If $q = df + 1$, $d$ is odd, $4$ divides $f$, and $\alpha$ is a primitive element of $\mathbb{F}_q$,
then $\gcd(x^{q-1} + 1, S_q(x)) \in \mathbb{F}_2[x]$ is divisible by
$g(x) = x^{d-1} + x^{d-2} + \cdots + 1$ if and only if $I_d(1) \equiv -d \pmod 4$ and
$I_d(\alpha^{-t}) \equiv 0 \pmod 4$ for all $1 \le t \le d - 1$. -/
theorem lemma2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {d f : ℕ}
    (hq : Fintype.card F = d * f + 1) (hdodd : Odd d) (hf4 : 4 ∣ f) :
    geomPoly d ∣ slceGcd α ↔
      (jacobsthalI d (1 : F) ≡ -(d : ℤ) [ZMOD 4] ∧
       ∀ t, 1 ≤ t → t ≤ d - 1 → jacobsthalI d ((α ^ t)⁻¹) ≡ 0 [ZMOD 4]) := by
  have hdpos : 0 < d := by obtain ⟨k, rfl⟩ := hdodd; omega
  have hfeven : Even f := by obtain ⟨k, rfl⟩ := hf4; exact ⟨2 * k, by ring⟩
  obtain ⟨m4, rfl⟩ := hf4
  obtain ⟨md, rfl⟩ := hdodd
  rw [geomPoly_dvd_slceGcd_iff_foldedPoly_eq_zero hα hq ⟨md, rfl⟩ ⟨m4, rfl⟩]
  have hfold_iff : foldedPoly α (2 * md + 1) (4 * m4) = 0 ↔
      ∀ t < 2 * md + 1, Even (cosetNegCount α (2 * md + 1) (4 * m4) t) := by
    constructor
    · intro h0 t ht
      have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff t) h0
      rw [coeff_foldedPoly, ite_eq_left ht, sum_slceSeq_eq_cosetNegCount, coeff_zero] at hc
      exact (natCast_zmod2_eq_zero_iff _).mp hc
    · intro hev
      ext t
      rw [coeff_foldedPoly, coeff_zero]
      by_cases ht : t < 2 * md + 1
      · rw [ite_eq_left ht, sum_slceSeq_eq_cosetNegCount]
        exact (natCast_zmod2_eq_zero_iff _).mpr (hev t ht)
      · rw [ite_eq_right ht]
  rw [hfold_iff]
  have h0_iff : Even (cosetNegCount α (2 * md + 1) (4 * m4) 0) ↔
      jacobsthalI (2 * md + 1) (1 : F) ≡ -((2 * md + 1 : ℕ) : ℤ) [ZMOD 4] := by
    have hI0 := jacobsthalI_inv_pow_eq hα hq ⟨md, rfl⟩ hfeven (t := 0) (by omega)
    simp only [pow_zero, inv_one, mul_one, ↓reduceIte] at hI0
    rw [Int.ModEq, hI0]
    set c0 : ℕ := cosetNegCount α (2 * md + 1) (4 * m4) 0
    have hdiff : ((2 * md + 1 : ℕ) : ℤ) * (((4 * m4 : ℕ) : ℤ) - 1 - 2 * (c0 : ℤ)) -
        (-((2 * md + 1 : ℕ) : ℤ)) =
        4 * (((2 * md + 1 : ℕ) : ℤ) * (m4 : ℤ) - (md : ℤ) * (c0 : ℤ)) - 2 * (c0 : ℤ) := by
      push_cast; ring
    constructor
    · rintro ⟨r, hr⟩
      have hrc : (c0 : ℤ) = 2 * (r : ℤ) := by omega
      have hdvd : (4 : ℤ) ∣ (((2 * md + 1 : ℕ) : ℤ) * (((4 * m4 : ℕ) : ℤ) - 1 - 2 * (c0 : ℤ)) -
          (-((2 * md + 1 : ℕ) : ℤ))) := by
        rw [hdiff, hrc]
        exact ⟨((2 * md + 1 : ℕ) : ℤ) * (m4 : ℤ) - (md : ℤ) * (2 * (r : ℤ)) - (r : ℤ), by ring⟩
      exact (Int.modEq_iff_dvd.mpr hdvd).symm
    · intro hmod
      have hdvd : (4 : ℤ) ∣ (((2 * md + 1 : ℕ) : ℤ) * (((4 * m4 : ℕ) : ℤ) - 1 - 2 * (c0 : ℤ)) -
          (-((2 * md + 1 : ℕ) : ℤ))) := Int.modEq_iff_dvd.mp hmod.symm
      rw [hdiff] at hdvd
      obtain ⟨w, hw⟩ := hdvd
      set M : ℤ := ((2 * md + 1 : ℕ) : ℤ) * (m4 : ℤ) - (md : ℤ) * (c0 : ℤ)
      have hlin : 4 * M - 2 * (c0 : ℤ) = 4 * w := hw
      exact ⟨c0 / 2, by omega⟩
  have ht_iff : ∀ t, 1 ≤ t → t ≤ 2 * md + 1 - 1 →
      (Even (cosetNegCount α (2 * md + 1) (4 * m4) t) ↔
        jacobsthalI (2 * md + 1) ((α ^ t)⁻¹) ≡ 0 [ZMOD 4]) := by
    intro t ht1 htle
    have hIt := jacobsthalI_inv_pow_eq hα hq ⟨md, rfl⟩ hfeven (t := t) (by omega)
    simp only [show t ≠ 0 by omega, ↓reduceIte, sub_zero] at hIt
    rw [Int.modEq_zero_iff_dvd, hIt]
    set ct : ℕ := cosetNegCount α (2 * md + 1) (4 * m4) t
    have hsign : (-1 : ℤ) ^ t = 1 ∨ (-1 : ℤ) ^ t = -1 := by
      rcases Nat.even_or_odd t with he | ho
      · left; exact he.neg_one_pow
      · right; exact ho.neg_one_pow
    constructor
    · rintro ⟨r, hr⟩
      have hrc : (ct : ℤ) = 2 * (r : ℤ) := by omega
      rw [hrc]
      exact ⟨((2 * md + 1 : ℕ) : ℤ) * (-1) ^ t * ((m4 : ℤ) - (r : ℤ)), by push_cast; ring⟩
    · rintro ⟨w, hw⟩
      rcases hsign with hs | hs
      · rw [hs, mul_one] at hw
        have hexp : ((2 * md + 1 : ℕ) : ℤ) * (((4 * m4 : ℕ) : ℤ) - 2 * (ct : ℤ)) =
            4 * (((2 * md + 1 : ℕ) : ℤ) * (m4 : ℤ) - (md : ℤ) * (ct : ℤ)) - 2 * (ct : ℤ) := by
          push_cast; ring
        rw [hexp] at hw
        set M : ℤ := ((2 * md + 1 : ℕ) : ℤ) * (m4 : ℤ) - (md : ℤ) * (ct : ℤ)
        have hlin : 4 * M - 2 * (ct : ℤ) = 4 * w := hw
        exact ⟨ct / 2, by omega⟩
      · rw [hs] at hw
        have hexp : ((2 * md + 1 : ℕ) : ℤ) * (-1) * (((4 * m4 : ℕ) : ℤ) - 2 * (ct : ℤ)) =
            4 * (-((2 * md + 1 : ℕ) : ℤ) * (m4 : ℤ) + (md : ℤ) * (ct : ℤ)) + 2 * (ct : ℤ) := by
          push_cast; ring
        rw [hexp] at hw
        set M : ℤ := -((2 * md + 1 : ℕ) : ℤ) * (m4 : ℤ) + (md : ℤ) * (ct : ℤ)
        have hlin : 4 * M + 2 * (ct : ℤ) = 4 * w := hw
        exact ⟨ct / 2, by omega⟩
  constructor
  · intro hall
    refine ⟨h0_iff.mp (hall 0 (by omega)),
      fun t ht1 htle ↦ (ht_iff t ht1 htle).mp (hall t (by omega))⟩
  · rintro ⟨h0, ht⟩ t htlt
    by_cases ht0 : t = 0
    · subst ht0; exact h0_iff.mpr h0
    · exact (ht_iff t (by omega) (by omega)).mpr (ht t (by omega) (by omega))

/-- The negation of the necessary and sufficient condition of Lemma 2 (`main.tex:328-333`). -/
def negLemma2Condition {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) (d : ℕ) : Prop :=
  ¬ (jacobsthalI d (1 : F) ≡ -(d : ℤ) [ZMOD 4]) ∨
  ∃ t, 1 ≤ t ∧ t ≤ d - 1 ∧ ¬ (jacobsthalI d ((α ^ t)⁻¹) ≡ 0 [ZMOD 4])

/-- Unfolding characterization of `negLemma2Condition`. -/
theorem negLemma2Condition_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) (d : ℕ) :
    negLemma2Condition α d ↔
      ¬ (jacobsthalI d (1 : F) ≡ -(d : ℤ) [ZMOD 4]) ∨
      ∃ t, 1 ≤ t ∧ t ≤ d - 1 ∧ ¬ (jacobsthalI d ((α ^ t)⁻¹) ≡ 0 [ZMOD 4]) := by
  rfl

/-- The erroneous condition of Kyureghyan–Pott's Corollary 4 (`main.tex:342-348`). -/
def kpCor4Condition {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) (r : ℕ) : Prop :=
  (∃ a ∈ Submonoid.powers (α ^ r), ¬ (jacobsthalI r a ≡ -(r : ℤ) [ZMOD 4])) ∨
  (∃ a : F, a ≠ 0 ∧ a ∉ Submonoid.powers (α ^ r) ∧ ¬ (jacobsthalI r a ≡ 0 [ZMOD 4]))

/-- Unfolding characterization of `kpCor4Condition`. -/
theorem kpCor4Condition_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) (r : ℕ) :
    kpCor4Condition α r ↔
      (∃ a ∈ Submonoid.powers (α ^ r), ¬ (jacobsthalI r a ≡ -(r : ℤ) [ZMOD 4])) ∨
      (∃ a : F, a ≠ 0 ∧ a ∉ Submonoid.powers (α ^ r) ∧ ¬ (jacobsthalI r a ≡ 0 [ZMOD 4])) := by
  rfl

/-- Immediate negation of Lemma 2 (`main.tex:334`): $g(x) \nmid \gcd(x^{q-1}+1, S_q(x))$ iff
`negLemma2Condition α d` holds. -/
theorem not_geomPoly_dvd_slceGcd_iff_negLemma2Condition {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {d f : ℕ}
    (hq : Fintype.card F = d * f + 1) (hdodd : Odd d) (hf4 : 4 ∣ f) :
    ¬ geomPoly d ∣ slceGcd α ↔ negLemma2Condition α d := by
  rw [lemma2 hα hq hdodd hf4, negLemma2Condition]
  push Not
  rw [imp_iff_not_or]

/-- Why Kyureghyan–Pott's Eq. (4) (`kpCor4Condition`) fails: for any finite field with
$q = 2^k r + 1$ ($k \ge 2$, $r$ odd) and any primitive element $\alpha$, Eq. (4) holds
*unconditionally*, since $I_r(\alpha^r) = -I_r(1)$ and $I_r(1)$ is odd, so $1, \alpha^r \in
\langle \alpha^r \rangle$ cannot both satisfy $I_r(a) \equiv -r \pmod 4$. -/
theorem kpCor4Condition_always_holds {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {k r : ℕ} (hk : 2 ≤ k)
    (hrodd : Odd r) (hq : Fintype.card F = 2 ^ k * r + 1) :
    kpCor4Condition α r := by
  left
  have hf4 : 4 ∣ 2 ^ k := by
    refine ⟨2 ^ (k - 2), ?_⟩
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (k - 2) = k by omega]
  have hfeven : Even (2 ^ k) := by obtain ⟨m, hm⟩ := hf4; exact ⟨2 * m, by omega⟩
  have hq' : Fintype.card F = r * 2 ^ k + 1 := by rw [hq, mul_comm]
  have hodd : Odd (Fintype.card F) := by
    obtain ⟨m, hm⟩ := hfeven; exact ⟨r * m, by rw [hq', hm]; ring⟩
  have hrpos : 0 < r := by obtain ⟨m, rfl⟩ := hrodd; omega
  have hI1_odd : jacobsthalI r (1 : F) % 2 = 1 := by
    have hI0 := jacobsthalI_inv_pow_eq hα hq' hrodd hfeven (t := 0) hrpos
    simp only [pow_zero, inv_one, mul_one, ↓reduceIte] at hI0
    obtain ⟨m4, hm4⟩ := hf4
    obtain ⟨mr, rfl⟩ := hrodd
    rw [hI0, hm4]
    set c0 : ℕ := cosetNegCount α (2 * mr + 1) (4 * m4) 0
    have hexp : ((2 * mr + 1 : ℕ) : ℤ) * (((4 * m4 : ℕ) : ℤ) - 1 - 2 * (c0 : ℤ)) =
        2 * (((2 * mr + 1 : ℕ) : ℤ) * (2 * (m4 : ℤ) - (c0 : ℤ)) - (mr : ℤ)) - 1 := by
      push_cast; ring
    rw [hexp]
    omega
  by_cases h1 : jacobsthalI r (1 : F) ≡ -(r : ℤ) [ZMOD 4]
  · refine ⟨α ^ r, ⟨1, pow_one _⟩, ?_⟩
    have hscale := jacobsthalI_mul_pow_of_odd hrodd (primitiveRoot_ne_zero hα) (1 : F)
    rw [mul_one, quadraticChar_primitiveRoot hα hodd] at hscale
    intro h2
    have hsum := h1.add h2
    rw [hscale] at hsum
    have h0 : (0 : ℤ) ≡ -(2 * (r : ℤ)) [ZMOD 4] := by
      simpa [show jacobsthalI r (1 : F) + -1 * jacobsthalI r (1 : F) = 0 by ring,
        show -(r : ℤ) + -(r : ℤ) = -(2 * (r : ℤ)) by ring] using hsum
    have hdvd : (4 : ℤ) ∣ 2 * (r : ℤ) := by
      have := Int.modEq_iff_dvd.mp h0
      simpa using this
    obtain ⟨w, hw⟩ := hdvd
    obtain ⟨mr, rfl⟩ := hrodd
    omega
  · exact ⟨1, ⟨0, pow_zero _⟩, h1⟩

end Lemma2AndConditions

/-! ### 4. Corollary 2 and Theorem 1 (`main.tex:380-427`) -/

section Corollary2AndTheorem1

/-- Sharp form of **Corollary 2** (Correction of Corollary 4 of [4], `main.tex:380-404`):
If $q = 2^k r + 1$, $k \ge 2$, $r$ is an odd prime, and $2$ is a primitive root modulo $r$, then
$\gcd(x^{q-1} + 1, S_q(x)) = (x + 1)^i$ for some $1 \le i \le 2^k$ if and only if
`negLemma2Condition α r` holds. -/
theorem corollary2_sharp {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {k r : ℕ} (hk : 2 ≤ k)
    (hr : r.Prime) (hrodd : Odd r) (hprim : IsPrimitiveRoot (2 : ZMod r) (r - 1))
    (hq : Fintype.card F = 2 ^ k * r + 1) :
    (∃ i, 1 ≤ i ∧ i ≤ 2 ^ k ∧ slceGcd α = (X + 1 : (ZMod 2)[X]) ^ i) ↔
      negLemma2Condition α r := by
  have hf4 : 4 ∣ 2 ^ k := by
    refine ⟨2 ^ (k - 2), ?_⟩
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (k - 2) = k by omega]
  have hq' : Fintype.card F = r * 2 ^ k + 1 := by rw [hq, mul_comm]
  have hq4 : Fintype.card F % 4 = 1 := by
    obtain ⟨m, hm⟩ := hf4
    have h4 : Fintype.card F = 4 * (m * r) + 1 := by rw [hq, hm]; ring
    omega
  have hX1_irr : Irreducible (X + 1 : (ZMod 2)[X]) := irreducible_X_add_one_zmod2
  have hg_irr : Irreducible (geomPoly r) :=
    irreducible_geomPoly_of_isPrimitiveRoot_two hr hrodd hprim
  have hne_X1_g : (X + 1 : (ZMod 2)[X]) ≠ geomPoly r := by
    intro heq
    have he := congrArg (eval 1) heq
    rw [eval_add, eval_X, eval_one, eval_one_geomPoly_of_odd hrodd] at he
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11] at he
    exact zero_ne_one he
  have hfac : (X ^ (Fintype.card F - 1) + 1 : (ZMod 2)[X]) =
      (X + 1) ^ (2 ^ k) * (geomPoly r) ^ (2 ^ k) := by
    have hsub : Fintype.card F - 1 = 2 ^ k * r := by omega
    rw [hsub, zmod2_X_pow_two_pow_mul_add_one, ← X_add_one_mul_geomPoly, mul_pow]
  rw [← not_geomPoly_dvd_slceGcd_iff_negLemma2Condition hα hq' hrodd hf4]
  constructor
  · rintro ⟨i, _, _, hgcd⟩ hgdvd
    rw [hgcd] at hgdvd
    have hcop : IsCoprime (geomPoly r) ((X + 1 : (ZMod 2)[X]) ^ i) :=
      (isCoprime_X_add_one_geomPoly_of_odd hrodd).symm.pow_right
    have hu : IsUnit (geomPoly r) :=
      isUnit_of_dvd_one (hcop.isUnit_of_dvd' (dvd_refl _) hgdvd |>.dvd)
    exact hg_irr.not_isUnit hu
  · intro hnotdvd
    have hdvd : slceGcd α ∣ (X + 1 : (ZMod 2)[X]) ^ (2 ^ k) * (geomPoly r) ^ (2 ^ k) := by
      rw [← hfac]; exact slceGcd_dvd_X_pow_add_one α
    obtain ⟨i, j, hi, _, hgcd⟩ :=
      zmod2_dvd_mul_pow_irreducible hX1_irr hg_irr hne_X1_g hdvd
    have hj0 : j = 0 := by
      by_contra hjne
      apply hnotdvd
      rw [hgcd]
      have hgd : geomPoly r ∣ (geomPoly r) ^ j := dvd_pow_self _ hjne
      exact dvd_mul_of_dvd_right hgd _
    rw [hj0, pow_zero, mul_one] at hgcd
    have hi1 : 1 ≤ i := by
      by_contra hi0
      have hi_eq : i = 0 := by omega
      rw [hi_eq, pow_zero] at hgcd
      have hX1 := X_add_one_dvd_slceGcd_of_mod_four hα hq4
      rw [hgcd] at hX1
      exact hX1_irr.not_isUnit (isUnit_of_dvd_one hX1)
    exact ⟨i, hi1, hi, hgcd⟩

/-- **Corollary 2** (Correction of Corollary 4 of [4], `main.tex:380-404`):
If $q = 2^k r + 1$, $k \ge 2$, $r$ is an odd prime, and $2$ is a primitive root modulo $r$, then
$\gcd(x^{q-1} + 1, S_q(x)) = (x + 1)^i$ for some $i \ge 1$ if and only if
`negLemma2Condition α r` holds. -/
theorem corollary2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {k r : ℕ} (hk : 2 ≤ k)
    (hr : r.Prime) (hrodd : Odd r) (hprim : IsPrimitiveRoot (2 : ZMod r) (r - 1))
    (hq : Fintype.card F = 2 ^ k * r + 1) :
    (∃ i, 1 ≤ i ∧ slceGcd α = (X + 1 : (ZMod 2)[X]) ^ i) ↔ negLemma2Condition α r := by
  rw [← corollary2_sharp hα hk hr hrodd hprim hq]
  constructor
  · rintro ⟨i, hi1, hgcd⟩
    have hfac : (X ^ (Fintype.card F - 1) + 1 : (ZMod 2)[X]) =
        (X + 1) ^ (2 ^ k) * (geomPoly r) ^ (2 ^ k) := by
      have hsub : Fintype.card F - 1 = 2 ^ k * r := by omega
      rw [hsub, zmod2_X_pow_two_pow_mul_add_one, ← X_add_one_mul_geomPoly, mul_pow]
    have hdvd : (X + 1 : (ZMod 2)[X]) ^ i ∣ (X + 1) ^ (2 ^ k) * (geomPoly r) ^ (2 ^ k) := by
      rw [← hfac, ← hgcd]; exact slceGcd_dvd_X_pow_add_one α
    have hcop : IsCoprime ((X + 1 : (ZMod 2)[X]) ^ i) ((geomPoly r) ^ (2 ^ k)) :=
      (isCoprime_X_add_one_geomPoly_of_odd hrodd).pow
    have hdvd1 : (X + 1 : (ZMod 2)[X]) ^ i ∣ (X + 1) ^ (2 ^ k) :=
      hcop.dvd_of_dvd_mul_right hdvd
    have hX1_ne : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
      simpa using X_pow_add_one_ne_zero_zmod2 (n := 1) (by omega)
    have hne : (X + 1 : (ZMod 2)[X]) ^ (2 ^ k) ≠ 0 := pow_ne_zero _ hX1_ne
    have hdeg := natDegree_le_of_dvd hdvd1 hne
    have hdeg_pow : ∀ n : ℕ, ((X + 1 : (ZMod 2)[X]) ^ n).natDegree = n := by
      intro n
      have hm : (X + 1 : (ZMod 2)[X]).Monic := zmod2_poly_monic_of_ne_zero hX1_ne
      rw [hm.natDegree_pow]
      have h1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by simp
      rw [h1, mul_one]
    rw [hdeg_pow i, hdeg_pow (2 ^ k)] at hdeg
    exact ⟨i, hi1, hdeg, hgcd⟩
  · rintro ⟨i, hi1, _, hgcd⟩; exact ⟨i, hi1, hgcd⟩

/-- Helper: when $p \mid X^{q-1} + 1$, `slceFeedbackPoly α = (X^(q-1) + 1) / p ↔ slceGcd α = p`. -/
private lemma slceFeedbackPoly_eq_div_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) {p : (ZMod 2)[X]} (hp : p ∣ X ^ (Fintype.card F - 1) + 1) :
    slceFeedbackPoly α = (X ^ (Fintype.card F - 1) + 1) / p ↔ slceGcd α = p := by
  have hq : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hXNne : (X ^ (Fintype.card F - 1) + 1 : (ZMod 2)[X]) ≠ 0 := X_pow_add_one_ne_zero_zmod2 hq
  have hpne : p ≠ 0 := fun h0 ↦ hXNne (zero_dvd_iff.mp (h0 ▸ hp))
  have hmul_p : ((X ^ (Fintype.card F - 1) + 1) / p) * p = X ^ (Fintype.card F - 1) + 1 := by
    rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' hpne hp
  have hmul_g := slceFeedbackPoly_mul_slceGcd α
  have hfne : slceFeedbackPoly α ≠ 0 := fun h0 ↦ hXNne (by rw [← hmul_g, h0, zero_mul])
  constructor
  · intro heq
    rw [← heq] at hmul_p
    exact mul_left_cancel₀ hfne (hmul_g.trans hmul_p.symm)
  · intro hgcd
    rw [slceFeedbackPoly_eq_div, hgcd]

/-- Sharp form of **Theorem 1** (Correction of Theorem 2 of [4], `main.tex:408-427`):
Under $q = 2^k r + 1$, $k \ge 1$, $r$ odd prime, $q = x^2 + 4y^2$ a proper representation, and $2$
a primitive root modulo $r$, we have `k ≥ 2`, and the feedback polynomial of $S_q$ is
$(x^{q-1} + 1)/(x + 1)$ (if $k = 2$) or $(x^{q-1} + 1)/(x + 1)^i$ for some $2 \le i \le 2^k$ with
$i = 2$ whenever $\frac{2^{k-2}r + y}{2}$ is odd (if $k \ge 3$), if and only if
`negLemma2Condition α r` holds. -/
theorem theorem1_sharp {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {k r : ℕ}
    (hr : r.Prime) (hrodd : Odd r) {x y : ℤ} (hprop : IsProperRep (Fintype.card F) x y)
    (hprim : IsPrimitiveRoot (2 : ZMod r) (r - 1)) (hq : Fintype.card F = 2 ^ k * r + 1) :
    (if k = 2 then slceFeedbackPoly α = (X ^ (Fintype.card F - 1) + 1) / (X + 1)
     else ∃ i, 2 ≤ i ∧ i ≤ 2 ^ k ∧
       (Odd ((2 ^ (k - 2) * (r : ℤ) + y) / 2) → i = 2) ∧
       slceFeedbackPoly α = (X ^ (Fintype.card F - 1) + 1) / (X + 1) ^ i) ↔
      negLemma2Condition α r := by
  have hq4 : Fintype.card F % 4 = 1 := IsProperRep.mod_four_eq_one hprop
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk01 : k = 0 ∨ k = 1 := by omega
    obtain ⟨mr, rfl⟩ := hrodd
    rcases hk01 with rfl | rfl <;> omega
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hfac : (X ^ (Fintype.card F - 1) + 1 : (ZMod 2)[X]) =
      (X + 1) ^ (2 ^ k) * (geomPoly r) ^ (2 ^ k) := by
    have hsub : Fintype.card F - 1 = 2 ^ k * r := by omega
    rw [hsub, zmod2_X_pow_two_pow_mul_add_one, ← X_add_one_mul_geomPoly, mul_pow]
  have hdvd_pow : ∀ i ≤ 2 ^ k, (X + 1 : (ZMod 2)[X]) ^ i ∣ X ^ (Fintype.card F - 1) + 1 := by
    intro i hi
    rw [hfac]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _
  by_cases hk_eq2 : k = 2
  · rw [ite_eq_left hk_eq2]
    have hX1_dvd : (X + 1 : (ZMod 2)[X]) ∣ X ^ (Fintype.card F - 1) + 1 := by
      simpa using hdvd_pow 1 h2k_pos
    rw [slceFeedbackPoly_eq_div_iff α hX1_dvd, ← corollary2_sharp hα hk2 hr hrodd hprim hq]
    constructor
    · intro hgcd; exact ⟨1, le_rfl, h2k_pos, by simpa using hgcd⟩
    · rintro ⟨i, hi1, _, hgcd⟩
      have hq8 : Fintype.card F % 8 = 5 := by
        subst hk_eq2; obtain ⟨mr, rfl⟩ := hrodd; omega
      have hnot2 := (lemma1_part_a hα hq8).2
      have hi_eq1 : i = 1 := by
        by_contra hne1
        apply hnot2
        rw [hgcd]
        exact pow_dvd_pow (X + 1) (by omega)
      rw [hgcd, hi_eq1, pow_one]
  · rw [ite_eq_right hk_eq2]
    have hk3 : 3 ≤ k := by omega
    set f : ℕ := 2 ^ (k - 3) * r
    have hq8 : Fintype.card F = 8 * f + 1 := by
      dsimp only [f]
      have hpow : 2 ^ k = 8 * 2 ^ (k - 3) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, show 3 + (k - 3) = k by omega]
      rw [hq, hpow]; ring
    have h2km2 : (2 : ℤ) ^ (k - 2) * (r : ℤ) = 2 * (f : ℤ) := by
      dsimp only [f]
      have hpow : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
        rw [← pow_succ', show k - 3 + 1 = k - 2 by omega]
      have hcast : (2 : ℤ) ^ (k - 2) = 2 * (2 ^ (k - 3) : ℕ) := by exact_mod_cast hpow
      rw [hcast]; push_cast; ring
    have hhalf_eq : (2 ^ (k - 2) * (r : ℤ) + y) / 2 = (f : ℤ) + y / 2 := by
      rw [h2km2]
      obtain ⟨ry, hry⟩ := IsProperRep.even_y_of_mod_eight hprop (by omega)
      omega
    rw [← corollary2_sharp hα hk2 hr hrodd hprim hq]
    constructor
    · rintro ⟨i, hi2, hile, _, hfb⟩
      rw [slceFeedbackPoly_eq_div_iff α (hdvd_pow i hile)] at hfb
      exact ⟨i, by omega, hile, hfb⟩
    · rintro ⟨i, hi1, hile, hgcd⟩
      have h2dvd := lemma1_part_b_dvd hα hq8
      have hi2 : 2 ≤ i := by
        by_contra hlt2
        have hi_eq1 : i = 1 := by omega
        rw [hgcd, hi_eq1, pow_one] at h2dvd
        exact not_X_add_one_sq_dvd_X_add_one h2dvd
      refine ⟨i, hi2, hile, ?_, (slceFeedbackPoly_eq_div_iff α (hdvd_pow i hile)).mpr hgcd⟩
      intro hodd_expr
      rw [hhalf_eq] at hodd_expr
      have hnot3 := lemma1_part_b_not_dvd_pow_three hα hq8 hprop hodd_expr
      by_contra hne2
      apply hnot3
      rw [hgcd]
      exact pow_dvd_pow (X + 1) (by omega)

/-- **Theorem 1** (Correction of Theorem 2 of Kyureghyan–Pott, `main.tex:408-427`):
Let $q = 2^k r + 1$ ($k \ge 1$), $r$ be an odd prime, and $q = x^2 + 4y^2$ be the proper
representation of $q$. If $2$ is a primitive root modulo $r$, then the linear feedback polynomial
of $S_q$ over $\mathbb{F}_2$ is $(x^{q-1} + 1)/(x + 1)$ if $k = 2$, and
$(x^{q-1} + 1)/(x + 1)^i$ for some $2 \le i \le 2^k$ if $k \ge 3$ (where $i \le 4$ if
$\frac{2^{k-2}r + y}{2}$ is odd), if and only if $I_r(1) \not\equiv -r \pmod 4$ or
$I_r(\alpha^{-t}) \not\equiv 0 \pmod 4$ for some $1 \le t \le r - 1$. -/
theorem theorem1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {k r : ℕ}
    (hr : r.Prime) (hrodd : Odd r) {x y : ℤ} (hprop : IsProperRep (Fintype.card F) x y)
    (hprim : IsPrimitiveRoot (2 : ZMod r) (r - 1)) (hq : Fintype.card F = 2 ^ k * r + 1) :
    (if k = 2 then slceFeedbackPoly α = (X ^ (Fintype.card F - 1) + 1) / (X + 1)
     else ∃ i, 2 ≤ i ∧ i ≤ 2 ^ k ∧
       (Odd ((2 ^ (k - 2) * (r : ℤ) + y) / 2) → i ≤ 4) ∧
       slceFeedbackPoly α = (X ^ (Fintype.card F - 1) + 1) / (X + 1) ^ i) ↔
      negLemma2Condition α r := by
  have hsharp := theorem1_sharp hα hr hrodd hprop hprim hq
  rw [← hsharp]
  by_cases hk2 : k = 2
  · simp [hk2]
  · simp only [hk2, ↓reduceIte]
    constructor
    · rintro ⟨i, hi2, hile, _, hfb⟩
      have hk_ge2 : 2 ≤ k := by
        have hq4 := IsProperRep.mod_four_eq_one hprop
        by_contra hlt
        have hk01 : k = 0 ∨ k = 1 := by omega
        obtain ⟨mr, rfl⟩ := hrodd
        rcases hk01 with rfl | rfl <;> omega
      have hfac : (X ^ (Fintype.card F - 1) + 1 : (ZMod 2)[X]) =
          (X + 1) ^ (2 ^ k) * (geomPoly r) ^ (2 ^ k) := by
        have hsub : Fintype.card F - 1 = 2 ^ k * r := by omega
        rw [hsub, zmod2_X_pow_two_pow_mul_add_one, ← X_add_one_mul_geomPoly, mul_pow]
      have hdvd : (X + 1 : (ZMod 2)[X]) ^ i ∣ X ^ (Fintype.card F - 1) + 1 := by
        rw [hfac]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ hile) _
      have hgcd := (slceFeedbackPoly_eq_div_iff α hdvd).mp hfb
      have hneg := (corollary2_sharp hα hk_ge2 hr hrodd hprim hq).mp ⟨i, by omega, hile, hgcd⟩
      exact (by simpa [hk2] using hsharp.mpr hneg)
    · rintro ⟨i, hi2, hile, hodd_eq2, hfb⟩
      exact ⟨i, hi2, hile, fun h ↦ by have := hodd_eq2 h; omega, hfb⟩

/-- Division-free multiplicative form of **Theorem 1** (`main.tex:408-427`), replacing exact
polynomial division by `slceFeedbackPoly α * (X + 1) ^ i = X ^ (Fintype.card F - 1) + 1`. -/
theorem theorem1_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {k r : ℕ}
    (hr : r.Prime) (hrodd : Odd r) {x y : ℤ} (hprop : IsProperRep (Fintype.card F) x y)
    (hprim : IsPrimitiveRoot (2 : ZMod r) (r - 1)) (hq : Fintype.card F = 2 ^ k * r + 1) :
    (if k = 2 then slceFeedbackPoly α * (X + 1) = X ^ (Fintype.card F - 1) + 1
     else ∃ i, 2 ≤ i ∧
       (Odd ((2 ^ (k - 2) * (r : ℤ) + y) / 2) → i ≤ 4) ∧
       slceFeedbackPoly α * (X + 1) ^ i = X ^ (Fintype.card F - 1) + 1) ↔
      negLemma2Condition α r := by
  have hqpos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hXNne : (X ^ (Fintype.card F - 1) + 1 : (ZMod 2)[X]) ≠ 0 := X_pow_add_one_ne_zero_zmod2 hqpos
  have hmul_g := slceFeedbackPoly_mul_slceGcd α
  have hfne : slceFeedbackPoly α ≠ 0 := fun h0 ↦ hXNne (by rw [← hmul_g, h0, zero_mul])
  have hmul_iff : ∀ i : ℕ, slceFeedbackPoly α * (X + 1) ^ i = X ^ (Fintype.card F - 1) + 1 ↔
      slceGcd α = (X + 1 : (ZMod 2)[X]) ^ i := by
    intro i
    constructor
    · intro h; exact mul_left_cancel₀ hfne (hmul_g.trans h.symm)
    · intro h; rw [← h, hmul_g]
  have hthm := theorem1 hα hr hrodd hprop hprim hq
  have hk2 : 2 ≤ k := by
    have hq4 := IsProperRep.mod_four_eq_one hprop
    by_contra hlt
    have hk01 : k = 0 ∨ k = 1 := by omega
    obtain ⟨mr, rfl⟩ := hrodd
    rcases hk01 with rfl | rfl <;> omega
  have hfac : (X ^ (Fintype.card F - 1) + 1 : (ZMod 2)[X]) =
      (X + 1) ^ (2 ^ k) * (geomPoly r) ^ (2 ^ k) := by
    have hsub : Fintype.card F - 1 = 2 ^ k * r := by omega
    rw [hsub, zmod2_X_pow_two_pow_mul_add_one, ← X_add_one_mul_geomPoly, mul_pow]
  have hdvd_pow : ∀ i ≤ 2 ^ k, (X + 1 : (ZMod 2)[X]) ^ i ∣ X ^ (Fintype.card F - 1) + 1 := by
    intro i hi; rw [hfac]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  rw [← hthm]
  by_cases hkeq2 : k = 2
  · simp only [hkeq2, ↓reduceIte]
    have h1 := slceFeedbackPoly_eq_div_iff α (by simpa using hdvd_pow 1 h2k_pos)
    have h2 := hmul_iff 1
    simp only [pow_one] at h2
    rw [h1, h2]
  · simp only [hkeq2, ↓reduceIte]
    constructor
    · rintro ⟨i, hi2, hodd_le, hmul⟩
      have hgcd := (hmul_iff i).mp hmul
      have hle : i ≤ 2 ^ k := by
        have hdvd : (X + 1 : (ZMod 2)[X]) ^ i ∣ (X + 1) ^ (2 ^ k) * (geomPoly r) ^ (2 ^ k) := by
          rw [← hfac, ← hgcd]; exact slceGcd_dvd_X_pow_add_one α
        have hcop : IsCoprime ((X + 1 : (ZMod 2)[X]) ^ i) ((geomPoly r) ^ (2 ^ k)) :=
          (isCoprime_X_add_one_geomPoly_of_odd hrodd).pow
        have hdvd1 := hcop.dvd_of_dvd_mul_right hdvd
        have hX1_ne : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
          simpa using X_pow_add_one_ne_zero_zmod2 (n := 1) (by omega)
        have hne : (X + 1 : (ZMod 2)[X]) ^ (2 ^ k) ≠ 0 := pow_ne_zero _ hX1_ne
        have hdeg := natDegree_le_of_dvd hdvd1 hne
        have hdeg_pow : ∀ n : ℕ, ((X + 1 : (ZMod 2)[X]) ^ n).natDegree = n := by
          intro n
          have hm : (X + 1 : (ZMod 2)[X]).Monic := zmod2_poly_monic_of_ne_zero hX1_ne
          rw [hm.natDegree_pow]
          have h1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by simp
          rw [h1, mul_one]
        rw [hdeg_pow i, hdeg_pow (2 ^ k)] at hdeg
        exact hdeg
      exact ⟨i, hi2, hle, hodd_le, (slceFeedbackPoly_eq_div_iff α (hdvd_pow i hle)).mpr hgcd⟩
    · rintro ⟨i, hi2, hle, hodd_le, hfb⟩
      exact ⟨i, hi2, hodd_le,
        (hmul_iff i).mpr ((slceFeedbackPoly_eq_div_iff α (hdvd_pow i hle)).mp hfb)⟩

end Corollary2AndTheorem1

/-! ### 5. Unconditional joint non-vacuity witnesses for Theorem 1 -/

section NonVacuityWitnesses

/-- Helper: in `ZMod p` for an odd prime `p`, `quadraticChar (ZMod p) x = -1` iff
`x ^ (p / 2) = -1`. -/
private lemma quadraticChar_zmod_eq_neg_one_iff {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (x : ZMod p) :
    quadraticChar (ZMod p) x = -1 ↔ x ^ (p / 2) = -1 := by
  have hp : p.Prime := Fact.out
  have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hpow := quadraticChar_eq_pow_of_char_ne_two' hrc x
  rw [ZMod.card p] at hpow
  have h1ne : (1 : ZMod p) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination h
      simpa [one_add_one_eq_two] using this
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  constructor
  · intro h; rw [← hpow, h]; simp
  · intro h
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : p / 2 ≠ 0)] at h
      exact (neg_ne_zero.mpr one_ne_zero) h.symm
    rcases quadraticChar_dichotomy hx0 with h1 | hm1
    · exfalso; rw [h1, Int.cast_one] at hpow; exact h1ne (hpow.trans h)
    · exact hm1

private lemma isPrimitiveRoot_two_zmod3 : IsPrimitiveRoot (2 : ZMod 3) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  have hmod : (2 : ZMod 3) ^ (l % 2) = 1 := by
    have h2 : (2 : ZMod 3) ^ 2 = 1 := by decide
    have hdiv := Nat.div_add_mod l 2
    calc (2 : ZMod 3) ^ (l % 2) = ((2 : ZMod 3) ^ 2) ^ (l / 2) * (2 : ZMod 3) ^ (l % 2) := by
          rw [h2, one_pow, one_mul]
      _ = (2 : ZMod 3) ^ (2 * (l / 2) + l % 2) := by rw [← pow_mul, ← pow_add]
      _ = (2 : ZMod 3) ^ l := by rw [hdiv]
      _ = 1 := hl
  have hlt : l % 2 < 2 := Nat.mod_lt l (by omega)
  have hz : l % 2 = 0 := by
    interval_cases (l % 2)
    · rfl
    · exact absurd hmod (by decide)
  exact Nat.dvd_of_mod_eq_zero hz

private lemma isPrimitiveRoot_two_zmod13 : IsPrimitiveRoot (2 : ZMod 13) 12 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  have hmod : (2 : ZMod 13) ^ (l % 12) = 1 := by
    have h12 : (2 : ZMod 13) ^ 12 = 1 := by decide
    have hdiv := Nat.div_add_mod l 12
    calc (2 : ZMod 13) ^ (l % 12)
        = ((2 : ZMod 13) ^ 12) ^ (l / 12) * (2 : ZMod 13) ^ (l % 12) := by
          rw [h12, one_pow, one_mul]
      _ = (2 : ZMod 13) ^ (12 * (l / 12) + l % 12) := by rw [← pow_mul, ← pow_add]
      _ = (2 : ZMod 13) ^ l := by rw [hdiv]
      _ = 1 := hl
  have hlt : l % 12 < 12 := Nat.mod_lt l (by omega)
  have hz : l % 12 = 0 := by
    interval_cases (l % 12)
    · rfl
    all_goals exact absurd hmod (by decide)
  exact Nat.dvd_of_mod_eq_zero hz

private lemma zmod13_coset1_card :
    ((Finset.range 4).filter (fun k ↦ ((2 : ZMod 13) ^ (1 + k * 3) + 1) ^ 6 = -1)).card = 1 := by
  decide

private lemma isPrimitiveRoot_five_zmod97 : IsPrimitiveRoot (5 : ZMod 97) 96 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  by_contra hndvd
  have hd : Nat.gcd l 96 ∣ 96 := Nat.gcd_dvd_right l 96
  have hd_lt : Nat.gcd l 96 < 96 := by
    have hle : Nat.gcd l 96 ≤ 96 := Nat.le_of_dvd (by omega) hd
    have hne : Nat.gcd l 96 ≠ 96 := fun heq ↦ hndvd (heq ▸ Nat.gcd_dvd_left l 96)
    omega
  have hpow_gcd : (5 : ZMod 97) ^ Nat.gcd l 96 = 1 := by
    have h5inv : (5 : ZMod 97) * 39 = 1 := by decide
    let u : (ZMod 97)ˣ := ⟨5, 39, h5inv, by rw [mul_comm]; exact h5inv⟩
    have h1 : u ^ l = 1 := Units.ext (by simpa [u] using hl)
    have h2 : u ^ 96 = 1 := Units.ext (by
      simp only [Units.val_pow_eq_pow_val, Units.val_one, u]; decide)
    have hord : orderOf u ∣ Nat.gcd l 96 :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
    exact congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp hord)
  have h48_or_32 : Nat.gcd l 96 ∣ 48 ∨ Nat.gcd l 96 ∣ 32 := by
    obtain ⟨q, hq⟩ := hd
    have hgpos : 0 < Nat.gcd l 96 := Nat.gcd_pos_of_pos_right l (by omega)
    have hq2 : 2 ≤ q := by
      by_contra hlt
      have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with rfl | rfl <;> omega
    have h23 : 2 ∣ q ∨ 3 ∣ q := by
      have hqle : q ≤ 96 := Nat.le_of_dvd (by omega) ⟨Nat.gcd l 96, by rw [mul_comm, ← hq]⟩
      interval_cases q <;> omega
    rcases h23 with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · left; exact ⟨r, by linarith⟩
    · right; exact ⟨r, by linarith⟩
  rcases h48_or_32 with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h48 : (5 : ZMod 97) ^ 48 = 1 := by rw [hr, pow_mul, hpow_gcd, one_pow]
    exact absurd h48 (by decide)
  · have h32 : (5 : ZMod 97) ^ 32 = 1 := by rw [hr, pow_mul, hpow_gcd, one_pow]
    exact absurd h32 (by decide)

private lemma zmod97_coset1_card :
    ((Finset.range 32).filter (fun k ↦ ((5 : ZMod 97) ^ (1 + k * 3) + 1) ^ 48 = -1)).card = 17 := by
  decide

/-- Unconditional joint non-vacuity witness for **Theorem 1** in the $k = 2$ branch:
$F = \mathbb{F}_{13}$, $\alpha = 2$, $q = 2^2 \cdot 3 + 1 = (-3)^2 + 4 \cdot 1^2$, where
`negLemma2Condition (2 : ZMod 13) 3` holds and
`slceFeedbackPoly (2 : ZMod 13) = (X ^ 12 + 1) / (X + 1)`. -/
theorem theorem1_witness_k2 :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    IsPrimitiveRoot (2 : ZMod 13) (Fintype.card (ZMod 13) - 1) ∧
    IsProperRep (Fintype.card (ZMod 13)) (-3) 1 ∧
    IsPrimitiveRoot (2 : ZMod 3) (3 - 1) ∧
    negLemma2Condition (2 : ZMod 13) 3 ∧
    slceFeedbackPoly (2 : ZMod 13) = (X ^ 12 + 1) / (X + 1) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hcard13 : Fintype.card (ZMod 13) = 13 := ZMod.card 13
  have hα : IsPrimitiveRoot (2 : ZMod 13) (Fintype.card (ZMod 13) - 1) := by
    rw [hcard13]; exact isPrimitiveRoot_two_zmod13
  have hprop : IsProperRep (Fintype.card (ZMod 13)) (-3) 1 := by
    rw [hcard13, isProperRep_iff]
    exact ⟨by norm_num, ⟨4, 1, by norm_num⟩, by decide⟩
  have hprim : IsPrimitiveRoot (2 : ZMod 3) (3 - 1) := isPrimitiveRoot_two_zmod3
  have hneg : negLemma2Condition (2 : ZMod 13) 3 := by
    right
    refine ⟨1, le_rfl, by omega, ?_⟩
    have hq3 : Fintype.card (ZMod 13) = 3 * 4 + 1 := by rw [hcard13]
    have hform := jacobsthalI_inv_pow_eq hα hq3 ⟨1, rfl⟩ ⟨2, rfl⟩ (t := 1) (by omega)
    simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, sub_zero, pow_one] at hform
    have hcnt : cosetNegCount (2 : ZMod 13) 3 4 1 = 1 := by
      rw [cosetNegCount_eq_card]
      have hfil : ((Finset.range 4).filter (fun k ↦ slceSeq (2 : ZMod 13) (1 + k * 3) = 1)) =
          ((Finset.range 4).filter (fun k ↦ ((2 : ZMod 13) ^ (1 + k * 3) + 1) ^ 6 = -1)) := by
        ext k
        simp only [Finset.mem_filter, slceSeq_eq_one_iff]
        exact and_congr_right fun _ ↦ quadraticChar_zmod_eq_neg_one_iff (p := 13) (by omega) _
      rw [hfil]
      exact zmod13_coset1_card
    rw [pow_one, hform, hcnt]
    decide
  have hfb := (theorem1 hα (k := 2) (r := 3) (by decide) ⟨1, rfl⟩ hprop hprim
    (by rw [hcard13]; norm_num)).mpr hneg
  simp only [↓reduceIte, hcard13] at hfb
  exact ⟨hα, hprop, hprim, hneg, hfb⟩

/-- Unconditional joint non-vacuity witness for **Theorem 1** in the $k \ge 3$ branch with
$\frac{2^{k-2}r + y}{2}$ odd: $F = \mathbb{F}_{97}$, $\alpha = 5$,
$q = 2^5 \cdot 3 + 1 = 9^2 + 4 \cdot 2^2$, $(2^3 \cdot 3 + 2) / 2 = 13$ (odd),
`negLemma2Condition (5 : ZMod 97) 3` holds, and
`slceFeedbackPoly (5 : ZMod 97) = (X ^ 96 + 1) / (X + 1) ^ 2`. -/
theorem theorem1_witness_k5_odd :
    let _ : Fact (Nat.Prime 97) := ⟨by decide⟩
    IsPrimitiveRoot (5 : ZMod 97) (Fintype.card (ZMod 97) - 1) ∧
    IsProperRep (Fintype.card (ZMod 97)) 9 2 ∧
    Odd ((2 ^ (5 - 2) * (3 : ℤ) + 2) / 2) ∧
    IsPrimitiveRoot (2 : ZMod 3) (3 - 1) ∧
    negLemma2Condition (5 : ZMod 97) 3 ∧
    slceFeedbackPoly (5 : ZMod 97) = (X ^ 96 + 1) / (X + 1) ^ 2 := by
  have : Fact (Nat.Prime 97) := ⟨by decide⟩
  have hcard97 : Fintype.card (ZMod 97) = 97 := ZMod.card 97
  have hα : IsPrimitiveRoot (5 : ZMod 97) (Fintype.card (ZMod 97) - 1) := by
    rw [hcard97]; exact isPrimitiveRoot_five_zmod97
  have hprop : IsProperRep (Fintype.card (ZMod 97)) 9 2 := by
    rw [hcard97, isProperRep_iff]
    exact ⟨by norm_num, ⟨54, -5, by norm_num⟩, by decide⟩
  have hodd_expr : Odd ((2 ^ (5 - 2) * (3 : ℤ) + 2) / 2) := ⟨6, by norm_num⟩
  have hprim : IsPrimitiveRoot (2 : ZMod 3) (3 - 1) := isPrimitiveRoot_two_zmod3
  have hneg : negLemma2Condition (5 : ZMod 97) 3 := by
    right
    refine ⟨1, le_rfl, by omega, ?_⟩
    have hq3 : Fintype.card (ZMod 97) = 3 * 32 + 1 := by rw [hcard97]
    have hform := jacobsthalI_inv_pow_eq hα hq3 ⟨1, rfl⟩ ⟨16, rfl⟩ (t := 1) (by omega)
    simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, sub_zero, pow_one] at hform
    have hcnt : cosetNegCount (5 : ZMod 97) 3 32 1 = 17 := by
      rw [cosetNegCount_eq_card]
      have hfil : ((Finset.range 32).filter (fun k ↦ slceSeq (5 : ZMod 97) (1 + k * 3) = 1)) =
          ((Finset.range 32).filter (fun k ↦ ((5 : ZMod 97) ^ (1 + k * 3) + 1) ^ 48 = -1)) := by
        ext k
        simp only [Finset.mem_filter, slceSeq_eq_one_iff]
        exact and_congr_right fun _ ↦ quadraticChar_zmod_eq_neg_one_iff (p := 97) (by omega) _
      rw [hfil]
      exact zmod97_coset1_card
    rw [pow_one, hform, hcnt]
    decide
  have hsharp := (theorem1_sharp hα (k := 5) (r := 3) (by decide) ⟨1, rfl⟩ hprop hprim
    (by rw [hcard97]; norm_num)).mpr hneg
  simp only [show (5 : ℕ) ≠ 2 by omega, ↓reduceIte, hcard97] at hsharp
  obtain ⟨i, _, _, hi2, hfb⟩ := hsharp
  have hi_eq2 : i = 2 := hi2 hodd_expr
  rw [hi_eq2] at hfb
  exact ⟨hα, hprop, hodd_expr, hprim, hneg, hfb⟩

end NonVacuityWitnesses

end Papers.arxiv_1810_02599
