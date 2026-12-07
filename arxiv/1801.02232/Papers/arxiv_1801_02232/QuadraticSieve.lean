module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Seddik, "Index, Prime Ideal
   Factorization in simplest Quartic Fields and counting their discriminants", arXiv:1801.02232v2
   (2018-01-07), https://arxiv.org/abs/1801.02232. Original paper copyright (c) 2018 Mohammed
   Seddik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Squarefree

import PaperLib.NumberTheory.EulerProduct.MoebiusFactor
import PaperLib.NumberTheory.Sieve.PellSquarefree
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Elementary Quadratic Sieve for `ordCompl[2] (m ^ 2 + 16)` in Dyadic Progressions

This module establishes the asymptotic density of integers $m \in [1, M]$ in a dyadic residue
class $m \equiv r \pmod{2^a}$ for which the odd part $\mathrm{ordCompl}_2(m^2 + 16)$ is
squarefree, providing the analytic counting engine for the simplest quartic field family
$\mathbb{K}_m$ defined by $x^4 - m x^3 - 6 x^2 + m x + 1$ (`arXiv:1801.02232v2`).

## Main declarations

- `progSqfSet`, `progSqfCount`, `sievePrimeSet`: sifted progression set, count, and small prime
  cutoff set $\{p \in [5, z] : p \text{ prime},\, p \equiv 1 \pmod 4\}$
- `squarefree_ordCompl_two_sq_add_sixteen_iff`,
  `mod_four_eq_one_of_prime_dvd_sq_add_sixteen`,
  `card_sq_add_sixteen_eq_zero_zmod_prime_sq`, `coprime_two_pow_sq_of_mod_four`,
  `card_zmod_prog_sq_add_sixteen`, `card_filter_prog_sq_add_sixteen_bounds`,
  `abs_card_filter_prog_sq_add_sixteen_sub_le`: odd-prime and modulo-$p^2$ Hensel/CRT root counts
  and interval remainder bounds
- `abs_card_smallPrimeSift_sub_le`, `card_middlePrimeBad_le`, `card_largeSqBad_le`,
  `multipliable_one_sub_two_div_sq`, `tprod_one_sub_two_div_sq_pos`,
  `tendsto_prod_sievePrimeSet`: two-cutoff sieve decomposition and Euler product convergence and
  positivity
- `tendsto_progSqfCount_div`, `tendsto_progSqfCount_discCutoff_div`: asymptotic density in dyadic
  progressions and discriminant-cutoff corollary

## Source correspondence

`arXiv:1801.02232v2` (`main.tex`):
- Analytic sieve engine for Theorem 2.2 (asymptotic count of simplest quartic fields with
  discriminant $\le x$ and given index) and its Corollary, established via a two-cutoff
  Brahmagupta–Pell determinant squarefree sieve on $\mathrm{ordCompl}_2(m^2 + 16)$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1801_02232

open Filter Finset
open scoped Topology ArithmeticFunction.Moebius

/-! ### Dyadic Progression Squarefree Sets and Prime Cutoffs -/

section Definitions

/-- Set of integers $m \in [1, M]$ with $m \equiv r \pmod q$ such that the odd part
$\mathrm{ordCompl}_2(m^2 + 16)$ is squarefree. -/
def progSqfSet (M q r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun m ↦ m % q = r ∧ Squarefree (ordCompl[2] (m ^ 2 + 16)))

/-- Explicit definition of `progSqfSet`. -/
theorem progSqfSet_def (M q r : ℕ) :
    progSqfSet M q r =
      (Finset.Icc 1 M).filter (fun m ↦ m % q = r ∧ Squarefree (ordCompl[2] (m ^ 2 + 16))) := rfl

/-- Membership characterization for `progSqfSet`. -/
@[simp, grind =]
theorem mem_progSqfSet_iff {M q r m : ℕ} :
    m ∈ progSqfSet M q r ↔
      1 ≤ m ∧ m ≤ M ∧ m % q = r ∧ Squarefree (ordCompl[2] (m ^ 2 + 16)) := by
  simp only [progSqfSet_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- At $M = 0$, `progSqfSet` is empty. -/
@[simp, grind =]
theorem progSqfSet_zero (q r : ℕ) : progSqfSet 0 q r = ∅ := by
  ext m; simp only [mem_progSqfSet_iff, Finset.notMem_empty, iff_false, not_and]; omega

/-- Cardinality of `progSqfSet M q r`. -/
def progSqfCount (M q r : ℕ) : ℕ := (progSqfSet M q r).card

/-- Explicit definition of `progSqfCount`. -/
theorem progSqfCount_def (M q r : ℕ) : progSqfCount M q r = (progSqfSet M q r).card := rfl

/-- At $M = 0$, `progSqfCount` vanishes. -/
@[simp, grind =]
theorem progSqfCount_zero (q r : ℕ) : progSqfCount 0 q r = 0 := by simp [progSqfCount_def]

/-- Small prime cutoff set $\{p \in [5, z] : p \text{ prime},\, p \equiv 1 \pmod 4\}$. -/
def sievePrimeSet (z : ℕ) : Finset ℕ := (Finset.Icc 5 z).filter (fun p ↦ p.Prime ∧ p % 4 = 1)

/-- Explicit definition of `sievePrimeSet`. -/
theorem sievePrimeSet_def (z : ℕ) :
    sievePrimeSet z = (Finset.Icc 5 z).filter (fun p ↦ p.Prime ∧ p % 4 = 1) := rfl

/-- Membership characterization for `sievePrimeSet`. -/
@[simp, grind =]
theorem mem_sievePrimeSet_iff {z p : ℕ} :
    p ∈ sievePrimeSet z ↔ 5 ≤ p ∧ p ≤ z ∧ p.Prime ∧ p % 4 = 1 := by
  simp only [sievePrimeSet_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private lemma five_le_of_prime_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    5 ≤ p := by have hp2 := hp.two_le; omega

/-- The cardinality of `sievePrimeSet z` is at most $z$. -/
theorem sievePrimeSet_card_le (z : ℕ) : (sievePrimeSet z).card ≤ z := by
  rw [sievePrimeSet_def]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)

end Definitions

/-! ### Odd-Prime Divisors, Hensel Lifting, and CRT Solution Counts -/

section CongruenceCharacterization

private lemma prime_not_dvd_two_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 2 ^ k :=
  fun hd ↦ hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)

/-- $\mathrm{ordCompl}_2(m^2 + 16)$ is squarefree if and only if no odd prime $p$ satisfies
$p^2 \mid m^2 + 16$. -/
theorem squarefree_ordCompl_two_sq_add_sixteen_iff (m : ℕ) :
    Squarefree (ordCompl[2] (m ^ 2 + 16)) ↔
      ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ (m ^ 2 + 16) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  have h2 : ¬ 2 ∣ ordCompl[2] (m ^ 2 + 16) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  refine ⟨fun h p hp hp2 hdvd ↦ ?_, fun h p hp hord ↦ ?_⟩
  · have hp2_not : ¬ 2 ∣ p ^ 2 := fun h2p ↦ hp2 (((Nat.dvd_prime hp).mp
      (Nat.prime_two.dvd_of_dvd_pow h2p)).resolve_left (by decide : 2 ≠ 1)).symm
    exact h p hp (sq p ▸ Nat.dvd_ordCompl_of_dvd_not_dvd hdvd hp2_not)
  · by_cases hp2 : p = 2
    · subst hp2; exact h2 (dvd_trans (by decide : 2 ∣ 2 * 2) hord)
    · exact h p hp hp2 (sq p ▸ dvd_trans hord (Nat.ordCompl_dvd (m ^ 2 + 16) 2))

/-- Every odd prime $p$ dividing $m^2 + 16$ satisfies $p \equiv 1 \pmod 4$. -/
theorem mod_four_eq_one_of_prime_dvd_sq_add_sixteen {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p ∣ m ^ 2 + 16) : p % 4 = 1 := by
  have hpf : Fact p.Prime := ⟨hp⟩
  have h4ne : (4 : ZMod p) ≠ 0 := fun h4 ↦ prime_not_dvd_two_pow (k := 2) hp hp2
    (by simpa using (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h4))
  have hzero : (m : ZMod p) ^ 2 + (4 : ZMod p) ^ 2 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (m ^ 2 + 16) p).mpr hdvd
    push_cast at h; linear_combination h
  have hsq : ((m : ZMod p) * (4 : ZMod p)⁻¹) ^ 2 = -1 := by
    rw [mul_pow, eq_neg_iff_add_eq_zero.mpr hzero, neg_mul, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 2 h4ne)]
  have hne3 : p % 4 ≠ 3 :=
    ZMod.exists_sq_eq_neg_one_iff.mp ⟨(m : ZMod p) * (4 : ZMod p)⁻¹, by rw [← sq, hsq]⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  omega

private lemma prime_not_dvd_two_mul_of_sq_add_sixteen {p : ℕ} {x : ℤ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hdiv : (p : ℤ) ∣ x ^ 2 + 16) : ¬ (p : ℤ) ∣ 2 * x := by
  intro h2x
  have hcop : IsCoprime (p : ℤ) 2 := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hp.coprime_iff_not_dvd]
    exact fun hd ↦ prime_not_dvd_two_pow (k := 1) hp hp2 (by simpa using hd)
  have h16 : (p : ℤ) ∣ 16 :=
    (dvd_add_right (sq x ▸ dvd_mul_of_dvd_left (hcop.dvd_of_dvd_mul_left h2x) x)).mp hdiv
  exact prime_not_dvd_two_pow (k := 4) hp hp2 (by simpa using Int.ofNat_dvd.mp h16)

private lemma exists_root_zmod_prime_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ x₀ : ZMod (p ^ 2), x₀ ^ 2 + 16 = 0 ∧ x₀ ≠ -x₀ := by
  have hp2 : p ≠ 2 := by omega
  have hpf : Fact p.Prime := ⟨hp⟩
  have hnz2 : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨u, hu⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
  let r₀ : ℤ := ((4 * u : ZMod p).val : ℤ)
  have hr₀ : (r₀ : ZMod p) = 4 * u := by simp only [r₀, Int.cast_natCast, ZMod.natCast_zmod_val]
  have ha₀ : (4 * u) ^ 2 + 16 = 0 := by
    have hu2 : u ^ 2 = -1 := by rw [← sq] at hu; exact hu.symm
    calc (4 * u) ^ 2 + 16 = 16 * u ^ 2 + 16 := by ring
      _ = 0 := by rw [hu2]; ring
  obtain ⟨k, hk⟩ : (p : ℤ) ∣ r₀ ^ 2 + 16 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast [hr₀]; exact ha₀
  have h2r_ne : (2 * r₀ : ZMod p) ≠ 0 := fun hz ↦ prime_not_dvd_two_mul_of_sq_add_sixteen hp hp2
    ⟨k, hk⟩ ((ZMod.intCast_zmod_eq_zero_iff_dvd (2 * r₀) p).mp (by push_cast; exact hz))
  let t : ℤ := ((-(k : ZMod p) * (2 * r₀ : ZMod p)⁻¹).val : ℤ)
  have ht : (t : ZMod p) = -(k : ZMod p) * (2 * r₀ : ZMod p)⁻¹ := by
    simp only [t, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨s, hs⟩ : (p : ℤ) ∣ k + 2 * r₀ * t := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast [ht]
    rw [mul_left_comm, mul_inv_cancel₀ h2r_ne, mul_one]; ring
  let x : ℤ := r₀ + (p : ℤ) * t
  have hx2 : ((p ^ 2 : ℕ) : ℤ) ∣ x ^ 2 + 16 := ⟨s + t ^ 2, by
    have hexp : x ^ 2 + 16 = (r₀ ^ 2 + 16) + (p : ℤ) * (2 * r₀ * t) + (p : ℤ) ^ 2 * t ^ 2 := by
      dsimp only [x]; ring
    rw [hexp, hk, show (p : ℤ) * k + (p : ℤ) * (2 * r₀ * t) = (p : ℤ) * (k + 2 * r₀ * t) by ring,
      hs]
    push_cast; ring⟩
  refine ⟨(x : ZMod (p ^ 2)), ?_, fun heq ↦ ?_⟩
  · have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 + 16) (p ^ 2)).mpr hx2
    push_cast at hcast; exact hcast
  · have h2x0 : ((2 * x : ℤ) : ZMod (p ^ 2)) = 0 := by
      have hsum : (x : ZMod (p ^ 2)) + (x : ZMod (p ^ 2)) = 0 := (eq_neg_iff_add_eq_zero).mp heq
      push_cast; linear_combination hsum
    exact prime_not_dvd_two_mul_of_sq_add_sixteen hp hp2
      (dvd_trans ⟨(p : ℤ), by push_cast; ring⟩ hx2)
      (dvd_trans ⟨(p : ℤ), by push_cast; ring⟩ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2x0))

/-- For every prime $p \equiv 1 \pmod 4$, there are exactly $2$ residue classes
$x \in \mathbb{Z}/p^2\mathbb{Z}$ satisfying $x^2 + 16 = 0$. -/
theorem card_sq_add_sixteen_eq_zero_zmod_prime_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    Nat.card {x : ZMod (p ^ 2) // x ^ 2 + 16 = 0} = 2 := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hnz : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨x₀, hx₀_root, hx₀_ne⟩ := exists_root_zmod_prime_sq hp hp4
  have hfilt : (Finset.univ.filter (fun x : ZMod (p ^ 2) ↦ x ^ 2 + 16 = 0)) = {x₀, -x₀} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hy ↦ ?_, fun h ↦ by
      rcases h with rfl | rfl <;> [exact hx₀_root; simpa using hx₀_root]⟩
    let x' : ℤ := (x₀.val : ℤ); let y' : ℤ := (y.val : ℤ)
    have hcx : (x' : ZMod (p ^ 2)) = x₀ := by
      simp only [x', Int.cast_natCast, ZMod.natCast_zmod_val]
    have hcy : (y' : ZMod (p ^ 2)) = y := by
      simp only [y', Int.cast_natCast, ZMod.natCast_zmod_val]
    have hx'd : ((p ^ 2 : ℕ) : ℤ) ∣ x' ^ 2 + 16 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast [hcx]; exact hx₀_root
    have hy'd : ((p ^ 2 : ℕ) : ℤ) ∣ y' ^ 2 + 16 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast [hcy]; exact hy
    have hprod : ((p ^ 2 : ℕ) : ℤ) ∣ (y' - x') * (y' + x') :=
      (show (y' - x') * (y' + x') = (y' ^ 2 + 16) - (x' ^ 2 + 16) by ring) ▸ dvd_sub hy'd hx'd
    have cop_ndvd : ∀ z : ℤ, ¬ (p : ℤ) ∣ z → IsCoprime ((p ^ 2 : ℕ) : ℤ) z := fun z hz ↦ by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact (hp.coprime_iff_not_dvd.mpr fun hd ↦ hz (Int.ofNat_dvd_left.mpr hd)).pow_left 2
    by_cases hsub : (p : ℤ) ∣ y' - x'
    · have hnotadd : ¬ (p : ℤ) ∣ y' + x' := fun hadd ↦ prime_not_dvd_two_mul_of_sq_add_sixteen hp
        hp2 (dvd_trans ⟨(p : ℤ), by push_cast; ring⟩ hx'd)
        ((show 2 * x' = (y' + x') - (y' - x') by ring) ▸ dvd_sub hadd hsub)
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (y' - x') (p ^ 2)).mpr
        ((cop_ndvd _ hnotadd).dvd_of_dvd_mul_right hprod)
      push_cast [hcx, hcy] at hz; exact Or.inl (sub_eq_zero.mp hz)
    · have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (y' + x') (p ^ 2)).mpr
        ((cop_ndvd _ hsub).dvd_of_dvd_mul_left hprod)
      push_cast [hcx, hcy] at hz; exact Or.inr (eq_neg_iff_add_eq_zero.mpr hz)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfilt, Finset.card_pair hx₀_ne]

private lemma card_sq_add_sixteen_zmod_prod_primes :
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 1) →
      Nat.card {v : ZMod ((∏ p ∈ P, p) ^ 2) // v ^ 2 + 16 = 0} = 2 ^ P.card := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _; rw [Finset.prod_empty, one_pow, Finset.card_empty, pow_zero]
    let _ : Unique {v : ZMod 1 // v ^ 2 + 16 = 0} :=
      ⟨⟨0, Subsingleton.elim _ _⟩, fun ⟨x, _⟩ ↦ Subtype.ext (Subsingleton.elim x 0)⟩
    exact Nat.card_unique
  | insert p P' hpP' ih =>
    intro hP
    have hp := (hP p (Finset.mem_insert_self p P')).1
    have hp4 := (hP p (Finset.mem_insert_self p P')).2
    have hP' : ∀ q ∈ P', q.Prime ∧ q % 4 = 1 := fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)
    set D' : ℕ := ∏ q ∈ P', q
    have hcop_pD : p.Coprime D' := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hP' q hq).1).mpr fun h ↦ hpP' (h ▸ hq)
    let e := ZMod.chineseRemainder ((hcop_pD.pow_left 2).pow_right 2)
    let eSub : {v : ZMod (p ^ 2 * D' ^ 2) // v ^ 2 + 16 = 0} ≃
        {u : ZMod (p ^ 2) // u ^ 2 + 16 = 0} × {w : ZMod (D' ^ 2) // w ^ 2 + 16 = 0} :=
      { toFun := fun v ↦
          (⟨(e v.1).1, by
              have hv : e (v.1 ^ 2 + 16) = 0 := by rw [v.2, map_zero]
              simpa [map_add, map_pow, map_ofNat] using congrArg Prod.fst hv⟩,
           ⟨(e v.1).2, by
              have hv : e (v.1 ^ 2 + 16) = 0 := by rw [v.2, map_zero]
              simpa [map_add, map_pow, map_ofNat] using congrArg Prod.snd hv⟩)
        invFun := fun uw ↦ ⟨e.symm (uw.1.1, uw.2.1), e.injective (by
          rw [map_add, map_pow, map_ofNat, map_zero, e.apply_symm_apply]
          exact Prod.ext uw.1.2 uw.2.2)⟩
        left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
        right_inv := fun uw ↦ Prod.ext
          (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (uw.1.1, uw.2.1))))
          (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (uw.1.1, uw.2.1)))) }
    rw [Finset.prod_insert hpP', mul_pow, Nat.card_congr eSub, Nat.card_prod,
      card_sq_add_sixteen_eq_zero_zmod_prime_sq hp hp4, ih hP', Finset.card_insert_of_notMem hpP',
      pow_succ']

/-- For any $a \in \mathbb{N}$ and nonzero $d \in \mathbb{N}$ supported on primes
$p \equiv 1 \pmod 4$, $2^a$ is coprime to $d^2$. -/
theorem coprime_two_pow_sq_of_mod_four {a d : ℕ} (hd0 : d ≠ 0)
    (hd4 : ∀ p ∈ d.primeFactors, p % 4 = 1) : Nat.Coprime (2 ^ a) (d ^ 2) := by
  have hd2 : ¬ 2 ∣ d := fun h2d ↦ by
    have := hd4 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hd0⟩); omega
  exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hd2).pow_left a).pow_right 2

/-- For $q = 2^a$ and any squarefree $d$ supported on primes $p \equiv 1 \pmod 4$, there are
exactly $2^{d.\mathrm{primeFactors}.\mathrm{card}}$ residue classes
$m \in \mathbb{Z}/(2^a d^2)\mathbb{Z}$ satisfying $m.\mathrm{val} \equiv r \pmod{2^a}$ and
$d^2 \mid m.\mathrm{val}^2 + 16$. -/
theorem card_zmod_prog_sq_add_sixteen {a r d : ℕ} (hd : Squarefree d)
    (hd4 : ∀ p ∈ d.primeFactors, p % 4 = 1) :
    Nat.card {m : ZMod (2 ^ a * d ^ 2) //
      m.val ≡ r [MOD 2 ^ a] ∧ d ^ 2 ∣ m.val ^ 2 + 16} = 2 ^ d.primeFactors.card := by
  have hnzN : NeZero (2 ^ a * d ^ 2) :=
    ⟨mul_ne_zero (pow_ne_zero a two_ne_zero) (pow_ne_zero 2 hd.ne_zero)⟩
  let e := ZMod.chineseRemainder (coprime_two_pow_sq_of_mod_four (a := a) hd.ne_zero hd4)
  have he1 : ∀ m : ZMod (2 ^ a * d ^ 2), (e m).1 = (m.val : ZMod (2 ^ a)) := fun m ↦ by
    nth_rw 1 [← ZMod.natCast_zmod_val m]
    change (RingHom.fst (ZMod (2 ^ a)) (ZMod (d ^ 2))) (e (m.val : ZMod (2 ^ a * d ^ 2))) = _
    rw [map_natCast, map_natCast]
  have he2 : ∀ m : ZMod (2 ^ a * d ^ 2), (e m).2 = (m.val : ZMod (d ^ 2)) := fun m ↦ by
    nth_rw 1 [← ZMod.natCast_zmod_val m]
    change (RingHom.snd (ZMod (2 ^ a)) (ZMod (d ^ 2))) (e (m.val : ZMod (2 ^ a * d ^ 2))) = _
    rw [map_natCast, map_natCast]
  have hcond : ∀ m : ZMod (2 ^ a * d ^ 2),
      (m.val ≡ r [MOD 2 ^ a] ∧ d ^ 2 ∣ m.val ^ 2 + 16) ↔
        ((e m).1 = (r : ZMod (2 ^ a)) ∧ (e m).2 ^ 2 + 16 = 0) := fun m ↦ by
    rw [he1 m, he2 m, ← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_zero_iff]; push_cast; rfl
  let eSub :
      {m : ZMod (2 ^ a * d ^ 2) // m.val ≡ r [MOD 2 ^ a] ∧ d ^ 2 ∣ m.val ^ 2 + 16} ≃
        {u : ZMod (2 ^ a) // u = (r : ZMod (2 ^ a))} × {v : ZMod (d ^ 2) // v ^ 2 + 16 = 0} :=
    { toFun := fun m ↦
        (⟨(e m.1).1, ((hcond m.1).mp m.2).1⟩, ⟨(e m.1).2, ((hcond m.1).mp m.2).2⟩)
      invFun := fun uv ↦ ⟨e.symm (uv.1.1, uv.2.1), (hcond _).mpr
        ⟨by rw [e.apply_symm_apply]; exact uv.1.2, by rw [e.apply_symm_apply]; exact uv.2.2⟩⟩
      left_inv := fun m ↦ Subtype.ext (e.symm_apply_apply m.1)
      right_inv := fun uv ↦ Prod.ext
        (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (uv.1.1, uv.2.1))))
        (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (uv.1.1, uv.2.1)))) }
  have hfac_d : Nat.card {v : ZMod (d ^ 2) // v ^ 2 + 16 = 0} = 2 ^ d.primeFactors.card := by
    have h := card_sq_add_sixteen_zmod_prod_primes d.primeFactors fun p hp ↦
      ⟨Nat.prime_of_mem_primeFactors hp, hd4 p hp⟩
    rwa [Nat.prod_primeFactors_of_squarefree hd] at h
  have hu : Nat.card {u : ZMod (2 ^ a) // u = (r : ZMod (2 ^ a))} = 1 := by
    let _ : Unique {u : ZMod (2 ^ a) // u = (r : ZMod (2 ^ a))} :=
      ⟨⟨(r : ZMod (2 ^ a)), rfl⟩, fun ⟨_, hu⟩ ↦ Subtype.ext hu⟩
    exact Nat.card_unique
  rw [Nat.card_congr eSub, Nat.card_prod, hfac_d, hu, one_mul]

private lemma card_block_prog_sq_add_sixteen {M a r d : ℕ}
    (hN_pos : 0 < 2 ^ a * d ^ 2) (R : Finset (ZMod (2 ^ a * d ^ 2)))
    (hR : ∀ m : ℕ, (m % 2 ^ a = r ∧ d ^ 2 ∣ m ^ 2 + 16) ↔ ((m : ZMod (2 ^ a * d ^ 2)) ∈ R)) :
    ((Finset.Icc 1 ((M / (2 ^ a * d ^ 2)) * (2 ^ a * d ^ 2))).filter
      (fun m ↦ m % 2 ^ a = r ∧ d ^ 2 ∣ m ^ 2 + 16)).card =
      (M / (2 ^ a * d ^ 2)) * R.card := by
  let N : ℕ := 2 ^ a * d ^ 2; let Q : ℕ := M / N
  have hnzN : NeZero N := ⟨hN_pos.ne'⟩
  let liftZ (x : ZMod N) : ℕ := if x.val = 0 then N else x.val
  have hliftZ_bounds : ∀ x : ZMod N, 1 ≤ liftZ x ∧ liftZ x ≤ N := fun x ↦ by
    dsimp only [liftZ]; split_ifs with hx0
    · exact ⟨hN_pos, le_rfl⟩
    · exact ⟨Nat.pos_of_ne_zero hx0, (ZMod.val_lt x).le⟩
  have hliftZ_cast : ∀ x : ZMod N, (liftZ x : ZMod N) = x := fun x ↦ by
    dsimp only [liftZ]; split_ifs with hx0
    · rw [ZMod.natCast_self]; have hval := ZMod.natCast_zmod_val x; rwa [hx0, Nat.cast_zero] at hval
    · exact ZMod.natCast_zmod_val x
  suffices h : (Finset.range Q ×ˢ R).card =
      ((Finset.Icc 1 (Q * N)).filter (fun m ↦ m % 2 ^ a = r ∧ d ^ 2 ∣ m ^ 2 + 16)).card by
    simpa [Finset.card_product, Finset.card_range] using h.symm
  refine Finset.card_nbij' (fun kx : ℕ × ZMod N ↦ kx.1 * N + liftZ kx.2)
    (fun m : ℕ ↦ ((m - 1) / N, (m : ZMod N))) ?_ ?_ ?_ ?_
  · rintro ⟨k, x⟩ hkx; rcases Finset.mem_product.mp hkx with ⟨hk, hx⟩; rw [Finset.mem_range] at hk
    obtain ⟨hl1, hlN⟩ := hliftZ_bounds x
    have hmQN : k * N + liftZ x ≤ Q * N :=
      (Nat.add_le_add_left hlN _).trans (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right N hk)
    have hcast : ((k * N + liftZ x : ℕ) : ZMod N) = x := by
      push_cast; rw [ZMod.natCast_self, mul_zero, zero_add, hliftZ_cast]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl1.trans (Nat.le_add_left _ _), hmQN⟩,
      (hR (k * N + liftZ x)).mpr (by rw [hcast]; exact hx)⟩
  · intro m hm; rcases Finset.mem_filter.mp hm with ⟨hmIcc, hm_cond⟩
    obtain ⟨hm1, hmQN⟩ := Finset.mem_Icc.mp hmIcc
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [mul_comm N Q]; omega)), (hR m).mp hm_cond⟩
  · rintro ⟨k, x⟩ _; obtain ⟨hl1, hlN⟩ := hliftZ_bounds x
    have hdiv : (k * N + liftZ x - 1) / N = k := by
      rw [show k * N + liftZ x - 1 = (liftZ x - 1) + k * N by omega,
        Nat.add_mul_div_right _ _ hN_pos, Nat.div_eq_of_lt (by omega), zero_add]
    have hcast : ((k * N + liftZ x : ℕ) : ZMod N) = x := by
      push_cast; rw [ZMod.natCast_self, mul_zero, zero_add, hliftZ_cast]
    exact Prod.ext hdiv hcast
  · intro m hm; obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hdiv_mod : ((m - 1) / N) * N + ((m - 1) % N + 1) = m := by
      have h := Nat.div_add_mod (m - 1) N; rw [mul_comm N _] at h; omega
    have hcast_eq : (m : ZMod N) = (((m - 1) % N + 1 : ℕ) : ZMod N) := by
      conv_lhs => rw [← hdiv_mod]
      push_cast; rw [ZMod.natCast_self, mul_zero, zero_add]
    have hlift_eq : liftZ (m : ZMod N) = (m - 1) % N + 1 := by
      rw [hcast_eq]; dsimp only [liftZ]; rw [ZMod.val_natCast]
      have hrem : (m - 1) % N < N := Nat.mod_lt (m - 1) hN_pos
      by_cases hjN : (m - 1) % N + 1 = N
      · simp [hjN]
      · rw [Nat.mod_eq_of_lt (by omega)]; exact ite_eq_right (by omega : (m - 1) % N + 1 ≠ 0)
    dsimp only; rw [hlift_eq, hdiv_mod]

/-- Exact block-plus-remainder bounds for the number of integers $m \in [1, M]$ with
$m \equiv r \pmod{2^a}$ and $d^2 \mid m^2 + 16$. -/
theorem card_filter_prog_sq_add_sixteen_bounds (M a r d : ℕ) (hr : r < 2 ^ a) (hd : Squarefree d)
    (hd4 : ∀ p ∈ d.primeFactors, p % 4 = 1) :
    2 ^ d.primeFactors.card * (M / (2 ^ a * d ^ 2)) ≤
        ((Finset.Icc 1 M).filter (fun m ↦ m % 2 ^ a = r ∧ d ^ 2 ∣ m ^ 2 + 16)).card ∧
      ((Finset.Icc 1 M).filter (fun m ↦ m % 2 ^ a = r ∧ d ^ 2 ∣ m ^ 2 + 16)).card ≤
        2 ^ d.primeFactors.card * (M / (2 ^ a * d ^ 2)) + 2 ^ d.primeFactors.card := by
  classical
  set q : ℕ := 2 ^ a; set N : ℕ := q * d ^ 2
  have hN_pos : 0 < N := mul_pos (pow_pos two_pos a) (pow_pos (Nat.pos_of_ne_zero hd.ne_zero) 2)
  have hnzN : NeZero N := ⟨hN_pos.ne'⟩
  let R : Finset (ZMod N) :=
    (Finset.univ : Finset (ZMod N)).filter (fun x ↦ x.val ≡ r [MOD q] ∧ d ^ 2 ∣ x.val ^ 2 + 16)
  have hR_card : R.card = 2 ^ d.primeFactors.card := by
    have hcard := card_zmod_prog_sq_add_sixteen (a := a) (r := r) hd hd4
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  have hcong_mod : ∀ m : ℕ, (m % q = r ∧ d ^ 2 ∣ m ^ 2 + 16) ↔ ((m : ZMod N) ∈ R) := fun m ↦ by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast]
    have hmq : (m % N) % q = m % q := Nat.mod_mod_of_dvd m (dvd_mul_right q (d ^ 2))
    have hmd : m % N ≡ m [MOD d ^ 2] := by
      rw [Nat.ModEq, Nat.mod_mod_of_dvd m (dvd_mul_left (d ^ 2) q)]
    have hsq_mod : (m % N) ^ 2 + 16 ≡ m ^ 2 + 16 [MOD d ^ 2] := (hmd.pow 2).add_right 16
    refine ⟨fun ⟨hmq_eq, hmd_dvd⟩ ↦ ⟨?_, Nat.dvd_iff_mod_eq_zero.mpr ?_⟩,
      fun ⟨hmq_eq, hmd_dvd⟩ ↦ ⟨?_, ?_⟩⟩
    · change (m % N) % q = r % q; rw [hmq, hmq_eq, Nat.mod_eq_of_lt hr]
    · rw [Nat.ModEq] at hsq_mod; rw [hsq_mod, Nat.dvd_iff_mod_eq_zero.mp hmd_dvd]
    · change (m % N) % q = r % q at hmq_eq; rwa [hmq, Nat.mod_eq_of_lt hr] at hmq_eq
    · rw [Nat.ModEq] at hsq_mod
      exact Nat.dvd_iff_mod_eq_zero.mpr (hsq_mod.symm.trans (Nat.dvd_iff_mod_eq_zero.mp hmd_dvd))
  let S : Finset ℕ := (Finset.Icc 1 M).filter (fun m ↦ m % q = r ∧ d ^ 2 ∣ m ^ 2 + 16)
  set Q : ℕ := M / N
  have hQN_le : Q * N ≤ M := Nat.div_mul_le_self M N
  have hM_lt : M < Q * N + N := by
    have := Nat.div_add_mod M N; have hmod := Nat.mod_lt M hN_pos; rw [mul_comm N Q] at this; omega
  have hS_split : S.card = (S.filter (· ≤ Q * N)).card + (S.filter (fun m ↦ ¬ m ≤ Q * N)).card :=
    (Finset.card_filter_add_card_filter_not (s := S) (· ≤ Q * N)).symm
  have hS₁_eq : S.filter (· ≤ Q * N) =
      (Finset.Icc 1 (Q * N)).filter (fun m ↦ m % q = r ∧ d ^ 2 ∣ m ^ 2 + 16) := by
    ext m; simp only [S, Finset.mem_filter, Finset.mem_Icc]; constructor <;> intro h <;> omega
  have hS₁_card : (S.filter (· ≤ Q * N)).card = Q * R.card := by
    rw [hS₁_eq]; exact card_block_prog_sq_add_sixteen hN_pos R hcong_mod
  have hS₂_card : (S.filter (fun m ↦ ¬ m ≤ Q * N)).card ≤ R.card := by
    refine Finset.card_le_card_of_injOn (fun m : ℕ ↦ (m : ZMod N))
      (fun m hm ↦ Finset.mem_coe.mpr
        ((hcong_mod m).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2))
      fun m₁ hm₁ m₂ hm₂ heq ↦ ?_
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hm₁) with ⟨hm₁S, hm₁_gt⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hm₂) with ⟨hm₂S, hm₂_gt⟩
    have hm₁_le : m₁ ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁S).1).2
    have hm₂_le : m₂ ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂S).1).2
    have hmod_eq : m₁ % N = m₂ % N := (ZMod.natCast_eq_natCast_iff' m₁ m₂ N).mp heq
    have hm₁_mod : m₁ % N = m₁ - Q * N := by
      conv_lhs => rw [show m₁ = (m₁ - Q * N) + Q * N by omega]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hm₂_mod : m₂ % N = m₂ - Q * N := by
      conv_lhs => rw [show m₂ = (m₂ - Q * N) + Q * N by omega]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hS_split, hS₁_card, hR_card, mul_comm Q (2 ^ d.primeFactors.card)]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (hS₂_card.trans hR_card.le) _⟩

/-- Real-valued absolute-error approximation for the number of integers $m \in [1, M]$ with
$m \equiv r \pmod{2^a}$ and $d^2 \mid m^2 + 16$. -/
theorem abs_card_filter_prog_sq_add_sixteen_sub_le (M a r d : ℕ) (hr : r < 2 ^ a)
    (hd : Squarefree d) (hd4 : ∀ p ∈ d.primeFactors, p % 4 = 1) :
    |(((Finset.Icc 1 M).filter (fun m ↦ m % 2 ^ a = r ∧ d ^ 2 ∣ m ^ 2 + 16)).card : ℝ) -
        (2 ^ d.primeFactors.card : ℝ) * ((M : ℝ) / ((2 ^ a * d ^ 2 : ℕ) : ℝ))| ≤
      (2 ^ d.primeFactors.card : ℝ) := by
  obtain ⟨hlo, hhi⟩ := card_filter_prog_sq_add_sixteen_bounds M a r d hr hd hd4
  set N : ℕ := 2 ^ a * d ^ 2
  have hN_pos_nat : 0 < N := mul_pos (pow_pos two_pos a) (pow_pos (Nat.pos_of_ne_zero hd.ne_zero) 2)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hQ_le : ((M / N : ℕ) : ℝ) ≤ (M : ℝ) / (N : ℝ) :=
    (le_div_iff₀ hN_pos).mpr (by exact_mod_cast Nat.div_mul_le_self M N)
  have hQ_lt : (M : ℝ) / (N : ℝ) < ((M / N : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hN_pos]
    have hdiv := Nat.div_add_mod M N; have hmod := Nat.mod_lt M hN_pos_nat
    rw [mul_comm N (M / N)] at hdiv; exact_mod_cast (by nlinarith : M < (M / N + 1) * N)
  set K : ℝ := (2 ^ d.primeFactors.card : ℝ)
  have hloR : K * ((M / N : ℕ) : ℝ) ≤
      (((Finset.Icc 1 M).filter (fun m ↦ m % 2 ^ a = r ∧ d ^ 2 ∣ m ^ 2 + 16)).card : ℝ) := by
    dsimp only [K]; exact_mod_cast hlo
  have hhiR :
      (((Finset.Icc 1 M).filter (fun m ↦ m % 2 ^ a = r ∧ d ^ 2 ∣ m ^ 2 + 16)).card : ℝ) ≤
        K * ((M / N : ℕ) : ℝ) + K := by dsimp only [K]; exact_mod_cast hhi
  rw [abs_le]; constructor <;> nlinarith [show 0 ≤ K by positivity]

end CongruenceCharacterization

/-! ### Two-Cutoff Sieve Bounds and Euler Product Convergence -/

section TwoCutoffSieve

private lemma sum_moebius_divisors_eq_ite_one {D : ℕ} :
    (∑ d ∈ D.divisors, (μ d : ℝ)) = if D = 1 then 1 else 0 := by
  have hz : (∑ d ∈ D.divisors, μ d) = if D = 1 then 1 else 0 := by
    by_cases hD1 : D = 1
    · subst hD1; simp
    · rw [ite_eq_right hD1, ← ArithmeticFunction.coe_mul_zeta_apply,
        ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply, ite_eq_right hD1]
  simpa only [Int.cast_sum, apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero] using
    congrArg (Int.cast : ℤ → ℝ) hz

private lemma small_prime_prod_properties (z : ℕ) :
    let Pz := ∏ p ∈ sievePrimeSet z, p
    Pz ≠ 0 ∧ Squarefree Pz ∧ Pz.primeFactors = sievePrimeSet z := by
  have hprime : ∀ p ∈ sievePrimeSet z, p.Prime := fun p hp ↦ (mem_sievePrimeSet_iff.mp hp).2.2.1
  exact ⟨Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hprime p hp).ne_zero,
    Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq ↦
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq))
      (fun p hp ↦ (hprime p hp).squarefree),
    Nat.primeFactors_prod hprime⟩

private lemma indicator_sievePrimeSet_eq_sum_moebius (z m : ℕ) :
    (if (∀ p ∈ sievePrimeSet z, ¬ p ^ 2 ∣ m ^ 2 + 16) then (1 : ℝ) else 0) =
      ∑ d ∈ (∏ p ∈ sievePrimeSet z, p).divisors,
        if d ^ 2 ∣ m ^ 2 + 16 then (μ d : ℝ) else 0 := by
  classical
  set Pz := ∏ p ∈ sievePrimeSet z, p
  obtain ⟨hPz_ne, hPz_sq, hPz_fac⟩ := small_prime_prod_properties z
  let Pm : Finset ℕ := (sievePrimeSet z).filter (fun p ↦ p ^ 2 ∣ m ^ 2 + 16)
  let Dm : ℕ := ∏ p ∈ Pm, p
  have hPm_prime : ∀ p ∈ Pm, p.Prime := fun p hp ↦
    (mem_sievePrimeSet_iff.mp (Finset.mem_filter.mp hp).1).2.2.1
  have hDm_ne : Dm ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hPm_prime p hp).ne_zero
  have hDm_dvd : Dm ∣ Pz := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hd_equiv : ∀ d ∈ Pz.divisors, d ^ 2 ∣ m ^ 2 + 16 ↔ d ∈ Dm.divisors := fun d hd ↦ by
    have hd_dvd_Pz : d ∣ Pz := Nat.dvd_of_mem_divisors hd
    have hd_eq : ∏ p ∈ d.primeFactors, p = d :=
      Nat.prod_primeFactors_of_squarefree (hPz_sq.squarefree_of_dvd hd_dvd_Pz)
    have hd_sub : d.primeFactors ⊆ sievePrimeSet z :=
      hPz_fac ▸ Nat.primeFactors_mono hd_dvd_Pz hPz_ne
    have hd_primes : ∀ p ∈ d.primeFactors, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
    have hpow_cop : (d.primeFactors : Set ℕ).Pairwise (IsRelPrime.onFun (fun p ↦ p ^ 2)) :=
      fun p₁ hp₁ p₂ hp₂ hne ↦ Nat.coprime_iff_isRelPrime.mp
        (((Nat.coprime_primes (hd_primes p₁ hp₁) (hd_primes p₂ hp₂)).mpr hne).pow_left 2
          |>.pow_right 2)
    have h_all : d ^ 2 ∣ m ^ 2 + 16 ↔ ∀ p ∈ d.primeFactors, p ^ 2 ∣ m ^ 2 + 16 := by
      rw [show d ^ 2 = ∏ p ∈ d.primeFactors, p ^ 2 by rw [Finset.prod_pow, hd_eq]]
      exact ⟨fun h p hp ↦ (Finset.dvd_prod_of_mem (fun q ↦ q ^ 2) hp).trans h,
        fun h ↦ Finset.prod_dvd_of_isRelPrime hpow_cop h⟩
    rw [h_all, Nat.mem_divisors]
    refine ⟨fun h ↦ ⟨?_, hDm_ne⟩, fun ⟨hdDm, _⟩ p hp ↦ ?_⟩
    · nth_rw 1 [← hd_eq]
      exact Finset.prod_dvd_prod_of_subset _ _ _
        fun p hp ↦ Finset.mem_filter.mpr ⟨hd_sub hp, h p hp⟩
    · have hmem_fac : p ∈ Dm.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hd_primes p hp, (Nat.dvd_of_mem_primeFactors hp).trans hdDm, hDm_ne⟩
      rw [Nat.primeFactors_prod hPm_prime] at hmem_fac; exact (Finset.mem_filter.mp hmem_fac).2
  have hsum_eq : (∑ d ∈ Pz.divisors, if d ^ 2 ∣ m ^ 2 + 16 then (μ d : ℝ) else 0) =
      ∑ d ∈ Dm.divisors, (μ d : ℝ) := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hdPz, hmd⟩ ↦ (hd_equiv d hdPz).mp hmd, fun hdDm ↦
      ⟨Nat.divisors_subset_of_dvd hPz_ne hDm_dvd hdDm,
       (hd_equiv d (Nat.divisors_subset_of_dvd hPz_ne hDm_dvd hdDm)).mpr hdDm⟩⟩
  have hDm1 : Dm = 1 ↔ ∀ p ∈ sievePrimeSet z, ¬ p ^ 2 ∣ m ^ 2 + 16 := by
    dsimp only [Dm]
    rw [Finset.prod_eq_one_iff_of_one_le (fun p hp ↦ (hPm_prime p hp).one_lt.le)]
    refine ⟨fun h p hp hdvd ↦ ?_, fun h p hp ↦
      absurd (Finset.mem_filter.mp hp).2 (h p (Finset.mem_filter.mp hp).1)⟩
    have h1 := h p (Finset.mem_filter.mpr ⟨hp, hdvd⟩)
    have h2 := (hPm_prime p (Finset.mem_filter.mpr ⟨hp, hdvd⟩)).two_le; omega
  rw [hsum_eq, sum_moebius_divisors_eq_ite_one]; simp only [hDm1]

private lemma two_pow_card_primeFactors_isMultiplicative :
    ArithmeticFunction.IsMultiplicative
      (⟨fun n ↦ if n = 0 then (0 : ℝ) else (2 ^ n.primeFactors.card : ℝ), rfl⟩ :
        ArithmeticFunction ℝ) := by
  refine ⟨by simp, fun {m n} hcop ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  simp only [ArithmeticFunction.coe_mk, mul_eq_zero, hm0, hn0, or_self, ↓reduceIte,
    Nat.primeFactors_mul hm0 hn0, Finset.card_union_of_disjoint hcop.disjoint_primeFactors, pow_add]

private lemma two_pow_div_sq_isMultiplicative :
    ArithmeticFunction.IsMultiplicative
      (⟨fun n ↦ if n = 0 then (0 : ℝ) else (2 ^ n.primeFactors.card : ℝ) / (n : ℝ) ^ 2, rfl⟩ :
        ArithmeticFunction ℝ) := by
  refine ⟨by simp, fun {m n} hcop ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  simp only [ArithmeticFunction.coe_mk, mul_eq_zero, hm0, hn0, or_self, ↓reduceIte,
    Nat.primeFactors_mul hm0 hn0, Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
    pow_add, Nat.cast_mul, mul_pow]
  ring

/-- Small-prime inclusion-exclusion approximation over `sievePrimeSet z` with rounding error at
most $3^z$. -/
theorem abs_card_smallPrimeSift_sub_le (M a r z : ℕ) (hr : r < 2 ^ a) :
    let A := (Finset.Icc 1 M).filter (fun m ↦ m % 2 ^ a = r)
    let Asift := A.filter (fun m ↦ ∀ p ∈ sievePrimeSet z, ¬ p ^ 2 ∣ m ^ 2 + 16)
    |(Asift.card : ℝ) -
        ((M : ℝ) / ((2 ^ a : ℕ) : ℝ)) * ∏ p ∈ sievePrimeSet z, (1 - 2 / (p : ℝ) ^ 2)| ≤
      (3 ^ z : ℝ) := by
  intro A Asift; set Pz : ℕ := ∏ p ∈ sievePrimeSet z, p
  obtain ⟨hPz_ne, hPz_sq, hPz_fac⟩ := small_prime_prod_properties z
  have hAsift_sum : (Asift.card : ℝ) =
      ∑ d ∈ Pz.divisors, (μ d : ℝ) *
        (((Finset.Icc 1 M).filter (fun m ↦ m % 2 ^ a = r ∧ d ^ 2 ∣ m ^ 2 + 16)).card : ℝ) := by
    have h1 : (Asift.card : ℝ) =
        ∑ m ∈ A, if (∀ p ∈ sievePrimeSet z, ¬ p ^ 2 ∣ m ^ 2 + 16) then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [h1]; simp_rw [indicator_sievePrimeSet_eq_sum_moebius z]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hfilt : (A.filter (fun m ↦ d ^ 2 ∣ m ^ 2 + 16)) =
        (Finset.Icc 1 M).filter (fun m ↦ m % 2 ^ a = r ∧ d ^ 2 ∣ m ^ 2 + 16) := by
      ext m; simp only [A, Finset.mem_filter, Finset.mem_Icc, and_assoc]
    rw [← hfilt, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  let f : ArithmeticFunction ℝ :=
    ⟨fun n ↦ if n = 0 then 0 else (2 ^ n.primeFactors.card : ℝ) / (n : ℝ) ^ 2, rfl⟩
  have hprod_main :
      ∏ p ∈ sievePrimeSet z, (1 - 2 / (p : ℝ) ^ 2) = ∑ d ∈ Pz.divisors, (μ d : ℝ) * f d := by
    rw [← hPz_fac, ← two_pow_div_sq_isMultiplicative.prodPrimeFactors_one_sub f hPz_ne, hPz_fac]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pr := (mem_sievePrimeSet_iff.mp hp).2.2.1; simp [f, hp_pr.ne_zero, hp_pr.primeFactors]
  let mainTerm : ℕ → ℝ := fun d ↦
    (2 ^ d.primeFactors.card : ℝ) * ((M : ℝ) / ((2 ^ a * d ^ 2 : ℕ) : ℝ))
  have hmain_sum : ∑ d ∈ Pz.divisors, (μ d : ℝ) * mainTerm d =
      ((M : ℝ) / ((2 ^ a : ℕ) : ℝ)) * ∏ p ∈ sievePrimeSet z, (1 - 2 / (p : ℝ) ^ 2) := by
    rw [hprod_main, Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [mainTerm, f, ArithmeticFunction.coe_mk, (Nat.pos_of_mem_divisors hd).ne',
      ↓reduceIte, Nat.cast_mul, Nat.cast_pow]; ring
  rw [hAsift_sum, ← hmain_sum, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ d ∈ Pz.divisors,
      |(μ d : ℝ) *
          (((Finset.Icc 1 M).filter (fun m ↦ m % 2 ^ a = r ∧ d ^ 2 ∣ m ^ 2 + 16)).card : ℝ) -
        (μ d : ℝ) * mainTerm d| ≤ (2 ^ d.primeFactors.card : ℝ) := fun d hd ↦ by
    have hd_dvd : d ∣ Pz := Nat.dvd_of_mem_divisors hd
    have hd_sub : d.primeFactors ⊆ sievePrimeSet z := hPz_fac ▸ Nat.primeFactors_mono hd_dvd hPz_ne
    have hmu_le : |(μ d : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    rw [← mul_sub, abs_mul]
    calc |(μ d : ℝ)| *
          |(((Finset.Icc 1 M).filter (fun m ↦ m % 2 ^ a = r ∧ d ^ 2 ∣ m ^ 2 + 16)).card : ℝ) -
            mainTerm d|
        ≤ 1 * (2 ^ d.primeFactors.card : ℝ) := mul_le_mul hmu_le
          (abs_card_filter_prog_sq_add_sixteen_sub_le M a r d hr (hPz_sq.squarefree_of_dvd hd_dvd)
            fun p hp ↦ (mem_sievePrimeSet_iff.mp (hd_sub hp)).2.2.2)
          (abs_nonneg _) zero_le_one
      _ = (2 ^ d.primeFactors.card : ℝ) := one_mul _
  let g : ArithmeticFunction ℝ :=
    ⟨fun n ↦ if n = 0 then 0 else (2 ^ n.primeFactors.card : ℝ), rfl⟩
  have hsum_err : ∑ d ∈ Pz.divisors, (2 ^ d.primeFactors.card : ℝ) =
      (3 : ℝ) ^ (sievePrimeSet z).card := by
    have h1 : (∑ d ∈ Pz.divisors, (2 ^ d.primeFactors.card : ℝ)) = ∑ d ∈ Pz.divisors, g d :=
      Finset.sum_congr rfl fun d hd ↦ by simp [g, (Nat.pos_of_mem_divisors hd).ne']
    rw [h1, ← two_pow_card_primeFactors_isMultiplicative.prodPrimeFactors_one_add_of_squarefree
      hPz_sq, hPz_fac]
    have hprod3 : ∏ p ∈ sievePrimeSet z, (1 + g p) = ∏ _p ∈ sievePrimeSet z, (3 : ℝ) :=
      Finset.prod_congr rfl fun p hp ↦ by
        have hp_pr := (mem_sievePrimeSet_iff.mp hp).2.2.1
        simp only [g, ArithmeticFunction.coe_mk, hp_pr.ne_zero, ↓reduceIte, hp_pr.primeFactors,
          Finset.card_singleton, pow_one]; norm_num
    rw [hprod3, Finset.prod_const]
  have htri := Finset.abs_sum_le_sum_abs (s := Pz.divisors) fun d ↦
    (μ d : ℝ) * (((Finset.Icc 1 M).filter
      (fun m ↦ m % 2 ^ a = r ∧ d ^ 2 ∣ m ^ 2 + 16)).card : ℝ) - (μ d : ℝ) * mainTerm d
  calc |∑ d ∈ Pz.divisors, ((μ d : ℝ) * (((Finset.Icc 1 M).filter
          (fun m ↦ m % 2 ^ a = r ∧ d ^ 2 ∣ m ^ 2 + 16)).card : ℝ) - (μ d : ℝ) * mainTerm d)|
      ≤ ∑ d ∈ Pz.divisors, |(μ d : ℝ) * (((Finset.Icc 1 M).filter
          (fun m ↦ m % 2 ^ a = r ∧ d ^ 2 ∣ m ^ 2 + 16)).card : ℝ) - (μ d : ℝ) * mainTerm d| := htri
    _ ≤ ∑ d ∈ Pz.divisors, (2 ^ d.primeFactors.card : ℝ) := Finset.sum_le_sum hterm_le
    _ = (3 : ℝ) ^ (sievePrimeSet z).card := hsum_err
    _ ≤ (3 : ℝ) ^ z := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) (sievePrimeSet_card_le z)

private lemma sum_Ico_div_sq_from_succ_le (K : ℕ) {z P₀ : ℕ} (hz : 1 ≤ z) :
    ∑ n ∈ Finset.Ico (z + 1) P₀, (K / n ^ 2) ≤ K / z := by
  by_cases hP : z + 1 ≤ P₀
  · have h_add : (∑ n ∈ Finset.Ico (z + 1) P₀, (K / n ^ 2)) + K / (P₀ - 1) ≤ K / z := by
      induction P₀, hP using Nat.le_induction with
      | base => simp only [Finset.Ico_self, Finset.sum_empty, zero_add, Nat.add_sub_cancel, le_refl]
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk, Nat.add_sub_cancel]
        have hstep := Nat.div_sq_add_div_le_div_sub_one K (n := k) (by omega); omega
    exact le_trans (Nat.le_add_right _ _) h_add
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]; exact Nat.zero_le _

/-- Middle-prime bound via `Int.card_filter_dvd_sq_add_le` and telescoping floor sums: for
$1 \le z$, at most $2 (M / 2^a) / z + 2 P_0$ integers $m \in [1, M]$ with $m \equiv r \pmod{2^a}$
have a prime factor $p \in (z, P_0)$ with $p \equiv 1 \pmod 4$ and $p^2 \mid m^2 + 16$. -/
theorem card_middlePrimeBad_le (M a r z P₀ : ℕ) (hz : 1 ≤ z) :
    ((Finset.Icc 1 M).filter (fun m ↦ m % 2 ^ a = r ∧
      ∃ p ∈ Finset.Ico (z + 1) P₀, p.Prime ∧ p % 4 = 1 ∧ p ^ 2 ∣ m ^ 2 + 16)).card ≤
      2 * (M / 2 ^ a) / z + 2 * P₀ := by
  classical
  set q : ℕ := 2 ^ a; set K : ℕ := M / q
  let F : Finset ℕ := (Finset.Ico (z + 1) P₀).filter (fun p ↦ p.Prime ∧ p % 4 = 1)
  let S : Finset ℕ := (Finset.Icc 1 M).filter (fun m ↦
    m % q = r ∧ ∃ p ∈ Finset.Ico (z + 1) P₀, p.Prime ∧ p % 4 = 1 ∧ p ^ 2 ∣ m ^ 2 + 16)
  by_cases hP : z + 1 < P₀
  · have hS_split : S.card = (S.filter (· < q)).card + (S.filter (fun m ↦ ¬ m < q)).card :=
      (Finset.card_filter_add_card_filter_not (s := S) (· < q)).symm
    have hlt_card : (S.filter (· < q)).card ≤ 1 := by
      have hsub : S.filter (· < q) ⊆ {r} := fun m hm ↦ Finset.mem_singleton.mpr <| by
        rcases Finset.mem_filter.mp hm with ⟨hmS, hmq⟩
        rw [← Nat.mod_eq_of_lt hmq]; exact (Finset.mem_filter.mp hmS).2.1
      exact (Finset.card_le_card hsub).trans (by simp)
    have hge_card : (S.filter (fun m ↦ ¬ m < q)).card ≤
        (F.biUnion (fun p ↦ (Finset.Icc 1 K).filter (fun k : ℕ ↦
          ((p ^ 2 : ℕ) : ℤ) ∣ (((q : ℤ) * (k : ℤ) + (r : ℤ)) ^ 2 + 16)))).card := by
      refine Finset.card_le_card_of_injOn (fun m : ℕ ↦ m / q) ?_ ?_
      · intro m hm
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hm) with ⟨hmS, hmq_ge⟩
        rcases Finset.mem_filter.mp hmS with ⟨hmIcc, hmr, p, hpIco, hp_pr, hp4, hpdvd⟩
        have hm_eq : q * (m / q) + r = m := by rw [← hmr]; exact Nat.div_add_mod m q
        have hpdvd_int :
            ((p ^ 2 : ℕ) : ℤ) ∣ (((q : ℤ) * ((m / q : ℕ) : ℤ) + (r : ℤ)) ^ 2 + 16) := by
          have : (q * (m / q) + r) ^ 2 + 16 = m ^ 2 + 16 := by rw [hm_eq]
          exact_mod_cast (this ▸ hpdvd)
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p,
          Finset.mem_filter.mpr ⟨hpIco, hp_pr, hp4⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨Nat.div_pos (not_lt.mp hmq_ge) (pow_pos two_pos a),
             Nat.div_le_div_right (Finset.mem_Icc.mp hmIcc).2⟩, hpdvd_int⟩⟩)
      · intro m₁ hm₁ m₂ hm₂ heq; dsimp only at heq
        have hmr₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).1).2.1
        have hmr₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).1).2.1
        rw [← Nat.div_add_mod m₁ q, ← Nat.div_add_mod m₂ q, heq, hmr₁, hmr₂]
    have hbi_card :
        (F.biUnion (fun p ↦ (Finset.Icc 1 K).filter (fun k : ℕ ↦
          ((p ^ 2 : ℕ) : ℤ) ∣ (((q : ℤ) * (k : ℤ) + (r : ℤ)) ^ 2 + 16)))).card ≤
          2 * (K / z) + 2 * (P₀ - 2) := by
      have h_step := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p (hp : p ∈ F) ↦ by
        rcases (Finset.mem_filter.mp hp).2 with ⟨hp_pr, hp4⟩
        have hp2 : p ≠ 2 := by omega
        exact Int.card_filter_dvd_sq_add_le (q : ℤ) (r : ℤ) 16 K hp_pr hp2
          (fun hd ↦ prime_not_dvd_two_pow hp_pr hp2 (Int.ofNat_dvd.mp hd))
          (fun hd ↦ prime_not_dvd_two_pow (k := 4) hp_pr hp2
            (by simpa using Int.ofNat_dvd.mp hd)))
      have hF_sub : F ⊆ Finset.Ico (z + 1) P₀ := Finset.filter_subset _ _
      have hF_card : F.card ≤ P₀ - 2 := by
        have h1 := Finset.card_le_card hF_sub; rw [Nat.card_Ico] at h1; omega
      calc _ ≤ ∑ p ∈ F, 2 * (K / p ^ 2 + 1) := h_step
        _ = 2 * (∑ p ∈ F, K / p ^ 2) + 2 * F.card := by
            simp_rw [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
              ← Finset.mul_sum]; ring
        _ ≤ 2 * (∑ n ∈ Finset.Ico (z + 1) P₀, K / n ^ 2) + 2 * (P₀ - 2) :=
            Nat.add_le_add (Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset hF_sub))
              (Nat.mul_le_mul_left 2 hF_card)
        _ ≤ 2 * (K / z) + 2 * (P₀ - 2) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 2 (sum_Ico_div_sq_from_succ_le K hz)) _
    have hmul_div : 2 * (K / z) ≤ 2 * K / z := (Nat.le_div_iff_mul_le hz).mpr <|
      (show 2 * (K / z) * z = 2 * ((K / z) * z) by ring) ▸
        Nat.mul_le_mul_left 2 (Nat.div_mul_le_self K z)
    rw [hS_split]; omega
  · have hS_empty : S = ∅ := by
      ext m; simp [S, Finset.Ico_eq_empty_of_le (by omega : P₀ ≤ z + 1)]
    change S.card ≤ 2 * K / z + 2 * P₀; rw [hS_empty, Finset.card_empty]; exact Nat.zero_le _

private lemma card_largeSqBad_sharp_le {M q r P₀ : ℕ} (S : Finset ℕ) (hP : 1 ≤ P₀)
    (hS : ∀ m ∈ S, m ∈ Finset.Icc 1 M ∧ m % q = r ∧ ∃ y : ℕ, P₀ ≤ y ∧ y ^ 2 ∣ m ^ 2 + 16) :
    S.card ≤ ((M ^ 2 + 16) / P₀ ^ 2) * (16 * M / P₀ + 1) := by
  simpa only [one_mul, add_zero] using
    Nat.card_filter_exists_large_sq_dvd_le (u := 1) (v := 0) (c := 16) (M := M) (P₀ := P₀)
      S le_rfl (by decide) hP fun k hk ↦ by
    obtain ⟨hkIcc, _, hy⟩ := hS k hk; simpa only [one_mul, add_zero] using And.intro hkIcc hy

/-- Large-square bound via `Nat.card_filter_exists_large_sq_dvd_le`: for $1 \le P_0$, any finite
set $S \subseteq [1, M]$ of integers $m \equiv r \pmod q$ admitting $y \ge P_0$ with
$y^2 \mid m^2 + 16$ has cardinality at most
$\lfloor ((M + q)^2 + 16) / P_0^2 \rfloor \cdot (\lfloor 16(M + q) / P_0 \rfloor + 1)$. -/
theorem card_largeSqBad_le {M q r P₀ : ℕ} (S : Finset ℕ) (hP : 1 ≤ P₀)
    (hS : ∀ m ∈ S, m ∈ Finset.Icc 1 M ∧ m % q = r ∧ ∃ y : ℕ, P₀ ≤ y ∧ y ^ 2 ∣ m ^ 2 + 16) :
    S.card ≤ (((M + q) ^ 2 + 16) / P₀ ^ 2) * (16 * (M + q) / P₀ + 1) := by
  have hMq : M ≤ M + q := Nat.le_add_right M q
  exact (card_largeSqBad_sharp_le S hP hS).trans (Nat.mul_le_mul
    (Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_left hMq 2) 16))
    (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left 16 hMq)) 1))

/-- Unconditional convergence of the Euler product
$\prod_{p \equiv 1 \pmod 4} (1 - 2 / p^2)$ over `ℝ`. -/
theorem multipliable_one_sub_two_div_sq :
    Multipliable (fun p : {p : Nat.Primes // (p : ℕ) % 4 = 1} ↦ (1 : ℝ) - 2 / (p : ℝ) ^ 2) := by
  let G : ℕ → ℂ := fun n ↦ (2 : ℂ) / (n : ℂ) ^ 2
  let P : Set ℕ := {p : ℕ | p % 4 ≠ 1}
  have hsum_real : Summable (fun n : ℕ ↦ 2 * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 2
  have hsum_G : Summable (fun n : ℕ ↦ ‖G n * (μ n : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_real
    rw [norm_mul, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_natCast,
      Complex.norm_intCast]
    have hmu : (|(μ n : ℤ)| : ℝ) ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    calc (2 : ℝ) / (n : ℝ) ^ 2 * (|(μ n : ℤ)| : ℝ)
        ≤ (2 : ℝ) / (n : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hmu (by positivity)
      _ = 2 * (1 / (n : ℝ) ^ 2) := by ring
  obtain ⟨a, ha⟩ := EulerProduct.multipliable_one_sub_primes_compl hsum_G P
  have ha_real :
      HasProd (fun p : {p : Nat.Primes // (p : ℕ) ∉ P} ↦ (1 : ℝ) - 2 / (p.1 : ℝ) ^ 2) a.re := by
    refine ((Complex.continuous_re.tendsto a).comp ha).congr fun s ↦ ?_
    dsimp only [Function.comp_def, G]
    have hterm : ∀ p : {p : Nat.Primes // (p : ℕ) ∉ P},
        (1 : ℂ) - 2 / (p.1 : ℂ) ^ 2 = (((1 : ℝ) - 2 / (p.1 : ℝ) ^ 2 : ℝ) : ℂ) := fun p ↦ by
      push_cast; rfl
    simp_rw [hterm, ← Complex.ofReal_prod, Complex.ofReal_re]
  let e : {p : Nat.Primes // (p : ℕ) % 4 = 1} ≃ {p : Nat.Primes // (p : ℕ) ∉ P} :=
    Equiv.subtypeEquivRight fun p ↦ by simp [P]
  exact ⟨a.re, (e.hasProd_iff (f := fun p : {p : Nat.Primes // (p : ℕ) ∉ P} ↦
    (1 : ℝ) - 2 / (p.1 : ℝ) ^ 2)).mpr ha_real⟩

/-- Strict positivity of the infinite Euler product
$\prod_{p \equiv 1 \pmod 4} (1 - 2 / p^2)$. -/
theorem tprod_one_sub_two_div_sq_pos :
    0 < ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - 2 / (p : ℝ) ^ 2) := by
  have hprod := multipliable_one_sub_two_div_sq.hasProd
  have hterm_pos : ∀ p : {p : Nat.Primes // (p : ℕ) % 4 = 1},
      0 < (1 : ℝ) - 2 / (p : ℝ) ^ 2 := fun p ↦ by
    have hp5 : (5 : ℝ) ≤ (p.1 : ℝ) := by
      exact_mod_cast five_le_of_prime_mod_four_eq_one p.1.2 p.2
    have hle : 2 / (p.1 : ℝ) ^ 2 ≤ 2 / 25 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    linarith
  have hnn : 0 ≤ ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - 2 / (p : ℝ) ^ 2) :=
    ge_of_tendsto hprod (Eventually.of_forall fun s ↦ Finset.prod_nonneg fun p _ ↦ (hterm_pos p).le)
  have hne : (∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - 2 / (p : ℝ) ^ 2)) ≠ 0 := by
    let f : {p : Nat.Primes // (p : ℕ) % 4 = 1} → ℂ := fun p ↦ (2 : ℂ) / (p.1 : ℂ) ^ 2
    have hsum_f : Summable (fun p ↦ ‖f p‖) := by
      have h2 := ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 2).comp_injective
        (fun p q (hpq : (p.1 : ℕ) = (q.1 : ℕ)) ↦ Subtype.ext (Subtype.ext hpq) :
          Function.Injective (fun p : {p : Nat.Primes // (p : ℕ) % 4 = 1} ↦ (p.1 : ℕ)))
      refine h2.congr fun p ↦ ?_
      dsimp only [Function.comp_def, f]
      rw [norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]; ring
    have hne_c := (EulerProduct.tprod_one_sub_ne_zero_iff_of_summable_norm hsum_f).mpr
      fun p hfp ↦ by
        have hre := congrArg Complex.re hfp
        dsimp only [f] at hre
        rw [show ((2 : ℂ) / (p.1 : ℂ) ^ 2) = (((2 : ℝ) / (p.1 : ℝ) ^ 2 : ℝ) : ℂ) by
          push_cast; rfl, Complex.ofReal_re, Complex.one_re] at hre
        linarith [hterm_pos p]
    have hc_prod :
        HasProd (fun p : {p : Nat.Primes // (p : ℕ) % 4 = 1} ↦ (1 : ℂ) - f p)
          (((∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - 2 / (p : ℝ) ^ 2) : ℝ) : ℂ)) :=
      (hprod.map Complex.ofRealHom Complex.continuous_ofReal).congr_fun fun p ↦ by simp [f]
    intro h0; rw [hc_prod.tprod_eq, h0, Complex.ofReal_zero] at hne_c; exact hne_c rfl
  exact lt_of_le_of_ne hnn hne.symm

/-- Tail convergence of the finite Euler products over `sievePrimeSet z` to
$\prod_{p \equiv 1 \pmod 4} (1 - 2 / p^2)$ as $z \to \infty$. -/
theorem tendsto_prod_sievePrimeSet :
    Tendsto (fun z : ℕ ↦ ∏ p ∈ sievePrimeSet z, (1 - 2 / (p : ℝ) ^ 2))
      atTop (𝓝 (∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - 2 / (p : ℝ) ^ 2))) := by
  let toFinset (z : ℕ) : Finset {p : Nat.Primes // (p : ℕ) % 4 = 1} :=
    (sievePrimeSet z).attach.map
      ⟨fun p ↦ ⟨⟨p.1, (mem_sievePrimeSet_iff.mp p.2).2.2.1⟩,
          (mem_sievePrimeSet_iff.mp p.2).2.2.2⟩,
        fun _ _ h ↦ Subtype.ext
          (congrArg (fun x : {p : Nat.Primes // (p : ℕ) % 4 = 1} ↦ (x.1 : ℕ)) h)⟩
  have htend_fin : Tendsto toFinset atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun s₀ ↦ ⟨s₀.sup (fun q ↦ (q.1 : ℕ)), fun z hz q hq ↦ Finset.mem_map.mpr
      ⟨⟨(q.1 : ℕ), mem_sievePrimeSet_iff.mpr ⟨five_le_of_prime_mod_four_eq_one q.1.2 q.2,
          (Finset.le_sup (f := fun q : {p : Nat.Primes // (p : ℕ) % 4 = 1} ↦ (q.1 : ℕ)) hq).trans
            hz, q.1.2, q.2⟩⟩,
        Finset.mem_attach _ _, Subtype.ext (Subtype.ext rfl)⟩⟩
  refine (multipliable_one_sub_two_div_sq.hasProd.comp htend_fin).congr fun z ↦ ?_
  dsimp only [Function.comp_def, toFinset]; rw [Finset.prod_map]
  exact Finset.prod_attach (sievePrimeSet z) (fun p ↦ (1 : ℝ) - 2 / (p : ℝ) ^ 2)

end TwoCutoffSieve

/-! ### Main Asymptotic Counting Theorems -/

section MainAsymptotics

private lemma sqrt_sqrt_bounds (M : ℕ) :
    let s := Nat.sqrt (Nat.sqrt M)
    s ^ 4 ≤ M ∧ M < (s + 1) ^ 4 := by
  intro s
  have hlo : s ^ 4 ≤ M := calc s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ ≤ (Nat.sqrt M) ^ 2 := Nat.pow_le_pow_left (sq s ▸ Nat.sqrt_le (Nat.sqrt M)) 2
    _ ≤ M := sq (Nat.sqrt M) ▸ Nat.sqrt_le M
  have h3 : Nat.sqrt M + 1 ≤ (s + 1) ^ 2 := sq (s + 1) ▸ Nat.lt_succ_sqrt (Nat.sqrt M)
  have hhi : M < (s + 1) ^ 4 :=
    calc M < (Nat.sqrt M + 1) ^ 2 := sq (Nat.sqrt M + 1) ▸ Nat.lt_succ_sqrt M
      _ ≤ ((s + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (s + 1) ^ 4 := by ring
  exact ⟨hlo, hhi⟩

private lemma tendsto_sqrt_sqrt_atTop :
    Tendsto (fun M : ℕ ↦ Nat.sqrt (Nat.sqrt M)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  exact fun b ↦ ⟨b ^ 4, fun M hM ↦ Nat.le_sqrt.mpr <| by
    rw [← pow_two]; exact Nat.le_sqrt.mpr (by rw [← pow_two, ← pow_mul]; exact hM)⟩

private lemma tendsto_log_three_sqrt_sqrt_atTop :
    Tendsto (fun M : ℕ ↦ Nat.log 3 (Nat.sqrt (Nat.sqrt M))) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  refine fun b ↦ ⟨(3 ^ b) ^ 4, fun M hM ↦ Nat.le_log_of_pow_le (by decide : 1 < 3) ?_⟩
  exact Nat.le_sqrt.mpr <| by
    rw [← pow_two]; exact Nat.le_sqrt.mpr (by rw [← pow_two, ← pow_mul]; exact hM)

private lemma card_largeSqBad_poly_bound {M q r : ℕ} (S : Finset ℕ) (hM : 81 ≤ M)
    (hS : ∀ m ∈ S, m ∈ Finset.Icc 1 M ∧ m % q = r ∧
      ∃ y : ℕ, (Nat.sqrt (Nat.sqrt M)) ^ 3 ≤ y ∧ y ^ 2 ∣ m ^ 2 + 16) :
    (S.card : ℝ) ≤ (257 : ℝ) ^ 2 * (Nat.sqrt (Nat.sqrt M) : ℝ) ^ 3 := by
  set s := Nat.sqrt (Nat.sqrt M); set P₀ := s ^ 3
  have hs_ge3 : 3 ≤ s := Nat.le_sqrt.mpr (by have := Nat.le_sqrt.mpr (by omega : 9 * 9 ≤ M); omega)
  have hP₀_ge1 : 1 ≤ P₀ := Nat.one_le_pow 3 s (by omega)
  have hM_le : (M : ℝ) ≤ 16 * (s : ℝ) ^ 4 := by
    have hs1 : (s : ℝ) + 1 ≤ 2 * (s : ℝ) := by
      have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge3
      linarith
    have hM_real : (M : ℝ) ≤ ((s : ℝ) + 1) ^ 4 := by exact_mod_cast (sqrt_sqrt_bounds M).2.le
    calc (M : ℝ) ≤ ((s : ℝ) + 1) ^ 4 := hM_real
      _ ≤ (2 * (s : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hs1 4
      _ = 16 * (s : ℝ) ^ 4 := by ring
  have hP₀_pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast hP₀_ge1
  have hP₀_eq : (P₀ : ℝ) = (s : ℝ) ^ 3 := by push_cast [P₀]; ring
  have hf1 : (((M ^ 2 + 16) / P₀ ^ 2 : ℕ) : ℝ) ≤ 257 * (s : ℝ) ^ 2 := by
    have hdiv : (((M ^ 2 + 16) / P₀ ^ 2 : ℕ) : ℝ) ≤ ((M : ℝ) ^ 2 + 16) / (P₀ : ℝ) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hP₀_pos)).mpr (by exact_mod_cast Nat.div_mul_le_self _ _)
    have hnum : (M : ℝ) ^ 2 + 16 ≤ 257 * (s : ℝ) ^ 8 := by
      have hM2 := pow_le_pow_left₀ (by positivity : 0 ≤ (M : ℝ)) hM_le 2
      have h3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge3
      have h16 : (16 : ℝ) ≤ (s : ℝ) ^ 8 :=
        (by norm_num : (16 : ℝ) ≤ (3 : ℝ) ^ 8).trans (pow_le_pow_left₀ (by norm_num) h3 8)
      nlinarith
    have hs_ne : (s : ℝ) ≠ 0 := by linarith [show (3 : ℝ) ≤ (s : ℝ) by exact_mod_cast hs_ge3]
    calc (((M ^ 2 + 16) / P₀ ^ 2 : ℕ) : ℝ) ≤ ((M : ℝ) ^ 2 + 16) / (P₀ : ℝ) ^ 2 := hdiv
      _ ≤ (257 * (s : ℝ) ^ 8) / ((s : ℝ) ^ 3) ^ 2 :=
        hP₀_eq ▸ div_le_div_of_nonneg_right hnum (by positivity)
      _ = 257 * (s : ℝ) ^ 2 := by field_simp
  have hf2 : ((16 * M / P₀ + 1 : ℕ) : ℝ) ≤ 257 * (s : ℝ) := by
    have hdiv : ((16 * M / P₀ : ℕ) : ℝ) ≤ (16 * (M : ℝ)) / (P₀ : ℝ) :=
      (le_div_iff₀ hP₀_pos).mpr (by exact_mod_cast Nat.div_mul_le_self _ _)
    have hf2' : (16 * (M : ℝ)) / (P₀ : ℝ) ≤ 256 * (s : ℝ) := by
      rw [hP₀_eq, div_le_iff₀ (by positivity)]
      calc 16 * (M : ℝ) ≤ 256 * (s : ℝ) ^ 4 := by linarith
        _ = 256 * (s : ℝ) * (s : ℝ) ^ 3 := by ring
    have hcast : ((16 * M / P₀ + 1 : ℕ) : ℝ) = ((16 * M / P₀ : ℕ) : ℝ) + 1 := by push_cast; ring
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
    linarith
  have hB₂_real : (S.card : ℝ) ≤ (((M ^ 2 + 16) / P₀ ^ 2 : ℕ) : ℝ) * ((16 * M / P₀ + 1 : ℕ) : ℝ) :=
    by exact_mod_cast card_largeSqBad_sharp_le S hP₀_ge1 hS
  calc (S.card : ℝ) ≤ (257 * (s : ℝ) ^ 2) * (257 * (s : ℝ)) :=
        hB₂_real.trans (mul_le_mul hf1 hf2 (by positivity) (by positivity))
    _ = (257 : ℝ) ^ 2 * (s : ℝ) ^ 3 := by ring

private lemma two_cutoff_error_bound {M a r : ℕ} (hr : r < 2 ^ a) (hM : 81 ≤ M) :
    let s := Nat.sqrt (Nat.sqrt M)
    let z := Nat.log 3 s
    |(progSqfCount M (2 ^ a) r : ℝ) -
        ((M : ℝ) / ((2 ^ a : ℕ) : ℝ)) * ∏ p ∈ sievePrimeSet z, (1 - 2 / (p : ℝ) ^ 2)| ≤
      (s : ℝ) + (2 * ((M : ℝ) / ((2 ^ a : ℕ) : ℝ)) / (z : ℝ) + 2 * (s : ℝ) ^ 3) +
        (257 : ℝ) ^ 2 * (s : ℝ) ^ 3 := by
  classical
  intro s z
  have hs_ge3 : 3 ≤ s := Nat.le_sqrt.mpr (by have := Nat.le_sqrt.mpr (by omega : 9 * 9 ≤ M); omega)
  have hz_ge1 : 1 ≤ z := Nat.le_log_of_pow_le (by decide : 1 < 3) (by omega)
  set P₀ : ℕ := s ^ 3
  let A : Finset ℕ := (Finset.Icc 1 M).filter (fun m ↦ m % 2 ^ a = r)
  let Asift : Finset ℕ := A.filter (fun m ↦ ∀ p ∈ sievePrimeSet z, ¬ p ^ 2 ∣ m ^ 2 + 16)
  let B₁ : Finset ℕ := (Finset.Icc 1 M).filter (fun m ↦
    m % 2 ^ a = r ∧ ∃ p ∈ Finset.Ico (z + 1) P₀, p.Prime ∧ p % 4 = 1 ∧ p ^ 2 ∣ m ^ 2 + 16)
  let B₂ : Finset ℕ := (Finset.Icc 1 M).filter (fun m ↦
    m % 2 ^ a = r ∧ ∃ y : ℕ, P₀ ≤ y ∧ y ^ 2 ∣ m ^ 2 + 16)
  have hsub1 : progSqfSet M (2 ^ a) r ⊆ Asift := fun m hm ↦ by
    rcases mem_progSqfSet_iff.mp hm with ⟨hm1, hmM, hmr, hsqf⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmM⟩, hmr⟩,
      fun p hp ↦ (squarefree_ordCompl_two_sq_add_sixteen_iff m).mp hsqf p
        (mem_sievePrimeSet_iff.mp hp).2.2.1 (by have := (mem_sievePrimeSet_iff.mp hp).1; omega)⟩
  have hsub2 : Asift ⊆ progSqfSet M (2 ^ a) r ∪ (B₁ ∪ B₂) := fun m hm ↦ by
    rcases Finset.mem_filter.mp hm with ⟨hmA, hm_small⟩
    rcases Finset.mem_filter.mp hmA with ⟨hmIcc, hmr⟩
    rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hmM⟩
    by_cases hsqf : Squarefree (ordCompl[2] (m ^ 2 + 16))
    · exact Finset.mem_union_left _ (mem_progSqfSet_iff.mpr ⟨hm1, hmM, hmr, hsqf⟩)
    · rw [squarefree_ordCompl_two_sq_add_sixteen_iff] at hsqf; push Not at hsqf
      rcases hsqf with ⟨p, hp_pr, hp2, hp_dvd⟩
      have hp4 := mod_four_eq_one_of_prime_dvd_sq_add_sixteen hp_pr hp2
        (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp_dvd)
      have hz_lt_p : z + 1 ≤ p := by
        by_contra hle
        exact hm_small p (mem_sievePrimeSet_iff.mpr
          ⟨five_le_of_prime_mod_four_eq_one hp_pr hp4, by omega, hp_pr, hp4⟩) hp_dvd
      refine Finset.mem_union_right _ ?_
      by_cases hpP : p < P₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hmIcc, hmr, p, Finset.mem_Ico.mpr ⟨hz_lt_p, hpP⟩, hp_pr, hp4, hp_dvd⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hmIcc, hmr, ⟨p, not_lt.mp hpP, hp_dvd⟩⟩)
  have hdiff_sift : |(progSqfCount M (2 ^ a) r : ℝ) - (Asift.card : ℝ)| ≤
      (B₁.card : ℝ) + (B₂.card : ℝ) := by
    have hlo : Asift.card ≤ progSqfCount M (2 ^ a) r + B₁.card + B₂.card := by
      have := (Finset.card_le_card hsub2).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le B₁ B₂) _))
      rw [progSqfCount_def]; omega
    have hhi : progSqfCount M (2 ^ a) r ≤ Asift.card :=
      progSqfCount_def M (2 ^ a) r ▸ Finset.card_le_card hsub1
    rw [abs_le]
    have hloR : (Asift.card : ℝ) ≤ (progSqfCount M (2 ^ a) r : ℝ) + B₁.card + B₂.card := by
      exact_mod_cast hlo
    have hhiR : (progSqfCount M (2 ^ a) r : ℝ) ≤ (Asift.card : ℝ) := by exact_mod_cast hhi
    constructor <;> linarith
  have h3z_le_s : (3 ^ z : ℝ) ≤ (s : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 3 (by omega : s ≠ 0)
  have hB₁_le : (B₁.card : ℝ) ≤ 2 * ((M : ℝ) / ((2 ^ a : ℕ) : ℝ)) / (z : ℝ) + 2 * (s : ℝ) ^ 3 := by
    have hcast : (B₁.card : ℝ) ≤ ((2 * (M / 2 ^ a) / z : ℕ) : ℝ) + 2 * (P₀ : ℝ) := by
      exact_mod_cast card_middlePrimeBad_le M a r z P₀ hz_ge1
    have h_nat1 : ((2 * (M / 2 ^ a) / z : ℕ) : ℝ) ≤ (2 * ((M / 2 ^ a : ℕ) : ℝ)) / (z : ℝ) :=
      (le_div_iff₀ (by exact_mod_cast hz_ge1)).mpr (by exact_mod_cast Nat.div_mul_le_self _ _)
    have h_nat2 : ((M / 2 ^ a : ℕ) : ℝ) ≤ (M : ℝ) / ((2 ^ a : ℕ) : ℝ) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ a : ℕ))).mpr
        (by exact_mod_cast Nat.div_mul_le_self _ _)
    have hdiv : ((2 * (M / 2 ^ a) / z : ℕ) : ℝ) ≤
        2 * ((M : ℝ) / ((2 ^ a : ℕ) : ℝ)) / (z : ℝ) :=
      h_nat1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_nat2 zero_le_two)
        (by positivity))
    have hP₀_cast : (P₀ : ℝ) = (s : ℝ) ^ 3 := by push_cast [P₀]; ring
    linarith
  have hB₂_le : (B₂.card : ℝ) ≤ (257 : ℝ) ^ 2 * (s : ℝ) ^ 3 :=
    card_largeSqBad_poly_bound (q := 2 ^ a) (r := r) B₂ hM fun m hm ↦ (Finset.mem_filter.mp hm)
  have hsift := abs_card_smallPrimeSift_sub_le M a r z hr
  change |(Asift.card : ℝ) -
      ((M : ℝ) / ((2 ^ a : ℕ) : ℝ)) * ∏ p ∈ sievePrimeSet z, (1 - 2 / (p : ℝ) ^ 2)| ≤
      (3 ^ z : ℝ) at hsift
  have htri : |(progSqfCount M (2 ^ a) r : ℝ) -
        ((M : ℝ) / ((2 ^ a : ℕ) : ℝ)) * ∏ p ∈ sievePrimeSet z, (1 - 2 / (p : ℝ) ^ 2)| ≤
      |(progSqfCount M (2 ^ a) r : ℝ) - (Asift.card : ℝ)| +
        |(Asift.card : ℝ) -
          ((M : ℝ) / ((2 ^ a : ℕ) : ℝ)) * ∏ p ∈ sievePrimeSet z, (1 - 2 / (p : ℝ) ^ 2)| := by
    simpa only [sub_add_sub_cancel] using abs_add_le
      ((progSqfCount M (2 ^ a) r : ℝ) - (Asift.card : ℝ))
      ((Asift.card : ℝ) -
        ((M : ℝ) / ((2 ^ a : ℕ) : ℝ)) * ∏ p ∈ sievePrimeSet z, (1 - 2 / (p : ℝ) ^ 2))
  calc |(progSqfCount M (2 ^ a) r : ℝ) -
          ((M : ℝ) / ((2 ^ a : ℕ) : ℝ)) * ∏ p ∈ sievePrimeSet z, (1 - 2 / (p : ℝ) ^ 2)|
      ≤ |(progSqfCount M (2 ^ a) r : ℝ) - (Asift.card : ℝ)| +
          |(Asift.card : ℝ) -
            ((M : ℝ) / ((2 ^ a : ℕ) : ℝ)) * ∏ p ∈ sievePrimeSet z, (1 - 2 / (p : ℝ) ^ 2)| := htri
    _ ≤ ((B₁.card : ℝ) + (B₂.card : ℝ)) + (3 ^ z : ℝ) := add_le_add hdiff_sift hsift
    _ ≤ (s : ℝ) + (2 * ((M : ℝ) / ((2 ^ a : ℕ) : ℝ)) / (z : ℝ) + 2 * (s : ℝ) ^ 3) +
          (257 : ℝ) ^ 2 * (s : ℝ) ^ 3 := by linarith

/-- Main asymptotic density theorem in dyadic arithmetic progressions: for $r < 2^a$,
$\frac{1}{M} \#\{1 \le m \le M : m \equiv r \pmod{2^a},\, \mathrm{ordCompl}_2(m^2 + 16)\text{ sqf}\}
\to \frac{1}{2^a} \prod_{p \equiv 1 \pmod 4} (1 - 2 / p^2)$ as $M \to \infty$. -/
theorem tendsto_progSqfCount_div (a r : ℕ) (hr : r < 2 ^ a) :
    Tendsto (fun M : ℕ ↦ (progSqfCount M (2 ^ a) r : ℝ) / (M : ℝ))
      atTop
      (𝓝 ((1 / ((2 ^ a : ℕ) : ℝ)) *
        ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - 2 / (p : ℝ) ^ 2))) := by
  let L : ℝ := ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - 2 / (p : ℝ) ^ 2)
  let mainSeq : ℕ → ℝ := fun M ↦
    (1 / ((2 ^ a : ℕ) : ℝ)) * ∏ p ∈ sievePrimeSet (Nat.log 3 (Nat.sqrt (Nat.sqrt M))),
      (1 - 2 / (p : ℝ) ^ 2)
  let errSeq : ℕ → ℝ := fun M ↦
    let s := Nat.sqrt (Nat.sqrt M)
    1 / (s : ℝ) ^ 3 + 2 / (((2 ^ a : ℕ) : ℝ) * ((Nat.log 3 s : ℕ) : ℝ)) +
      (2 + (257 : ℝ) ^ 2) / (s : ℝ)
  have hmain : Tendsto mainSeq atTop (𝓝 ((1 / ((2 ^ a : ℕ) : ℝ)) * L)) :=
    (tendsto_prod_sievePrimeSet.comp tendsto_log_three_sqrt_sqrt_atTop).const_mul _
  have hs_real : Tendsto (fun M : ℕ ↦ ((Nat.sqrt (Nat.sqrt M) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_sqrt_sqrt_atTop
  have hz_real :
      Tendsto (fun M : ℕ ↦ ((Nat.log 3 (Nat.sqrt (Nat.sqrt M)) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_log_three_sqrt_sqrt_atTop
  have herr : Tendsto errSeq atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((Nat.sqrt (Nat.sqrt M) : ℕ) : ℝ) ^ 3)
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hs_real)
    have h2 : Tendsto (fun M : ℕ ↦
        (2 : ℝ) / (((2 ^ a : ℕ) : ℝ) * ((Nat.log 3 (Nat.sqrt (Nat.sqrt M)) : ℕ) : ℝ)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (hz_real.const_mul_atTop (by positivity : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ)))
    have h3 : Tendsto (fun M : ℕ ↦ (2 + (257 : ℝ) ^ 2) / ((Nat.sqrt (Nat.sqrt M) : ℕ) : ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs_real
    simpa only [errSeq, add_zero] using (h1.add h2).add h3
  have hbound : ∀ᶠ M : ℕ in atTop,
      mainSeq M - errSeq M ≤ (progSqfCount M (2 ^ a) r : ℝ) / (M : ℝ) ∧
        (progSqfCount M (2 ^ a) r : ℝ) / (M : ℝ) ≤ mainSeq M + errSeq M := by
    filter_upwards [eventually_ge_atTop 81] with M hM
    set s := Nat.sqrt (Nat.sqrt M); set z := Nat.log 3 s
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hs_ge3 : 3 ≤ s :=
      Nat.le_sqrt.mpr (by have := Nat.le_sqrt.mpr (by omega : 9 * 9 ≤ M); omega)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hs4_le : (s : ℝ) ^ 4 ≤ (M : ℝ) := by exact_mod_cast (sqrt_sqrt_bounds M).1
    have h_eq : (progSqfCount M (2 ^ a) r : ℝ) / (M : ℝ) - mainSeq M =
        ((progSqfCount M (2 ^ a) r : ℝ) -
          ((M : ℝ) / ((2 ^ a : ℕ) : ℝ)) * ∏ p ∈ sievePrimeSet z, (1 - 2 / (p : ℝ) ^ 2)) /
          (M : ℝ) := by
      dsimp only [mainSeq]; rw [show Nat.log 3 (Nat.sqrt (Nat.sqrt M)) = z from rfl]
      field_simp [hM_pos.ne']
    have hs_div : (s : ℝ) ≤ (M : ℝ) / (s : ℝ) ^ 3 := (le_div_iff₀ (by positivity)).mpr
      (by linarith [show (s : ℝ) * (s : ℝ) ^ 3 = (s : ℝ) ^ 4 by ring])
    have hs3_le : (s : ℝ) ^ 3 ≤ (M : ℝ) / (s : ℝ) :=
      (le_div_iff₀ hs_pos).mpr (by linarith [show (s : ℝ) ^ 3 * (s : ℝ) = (s : ℝ) ^ 4 by ring])
    have herr_mul :
        (s : ℝ) + (2 * ((M : ℝ) / ((2 ^ a : ℕ) : ℝ)) / (z : ℝ) + 2 * (s : ℝ) ^ 3) +
          (257 : ℝ) ^ 2 * (s : ℝ) ^ 3 ≤ errSeq M * (M : ℝ) := by
      have h_eq_rhs : errSeq M * (M : ℝ) = (M : ℝ) / (s : ℝ) ^ 3 +
          2 * ((M : ℝ) / ((2 ^ a : ℕ) : ℝ)) / (z : ℝ) +
          (2 + (257 : ℝ) ^ 2) * ((M : ℝ) / (s : ℝ)) := by dsimp only [errSeq]; ring
      rw [h_eq_rhs]
      have hcomb : 2 * (s : ℝ) ^ 3 + (257 : ℝ) ^ 2 * (s : ℝ) ^ 3 =
          (2 + (257 : ℝ) ^ 2) * (s : ℝ) ^ 3 := by ring
      linarith [mul_le_mul_of_nonneg_left hs3_le (by norm_num : (0 : ℝ) ≤ 2 + (257 : ℝ) ^ 2)]
    have h_div : |(progSqfCount M (2 ^ a) r : ℝ) / (M : ℝ) - mainSeq M| ≤ errSeq M := by
      rw [h_eq, abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
      exact (two_cutoff_error_bound hr hM).trans herr_mul
    rw [abs_le] at h_div; exact ⟨by linarith, by linarith⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hmain.sub herr) (by simpa using hmain.add herr)
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  exact fun b ↦ ⟨b ^ 2, fun x hx ↦ Real.le_sqrt_of_sq_le hx⟩

/-- Discriminant-cutoff asymptotic corollary: for $r < 2^a$ and $C > 0$,
$\frac{1}{x^{1/6}} \mathrm{progSqfCount}\bigl(\lfloor \sqrt{(C x)^{1/3} - 16} \rfloor, 2^a, r\bigr)
\to \frac{C^{1/6}}{2^a} \prod_{p \equiv 1 \pmod 4} (1 - 2 / p^2)$ as $x \to \infty$. -/
theorem tendsto_progSqfCount_discCutoff_div (a r : ℕ) (hr : r < 2 ^ a) {C : ℝ} (hC : 0 < C) :
    Tendsto
      (fun x : ℝ ↦
        (progSqfCount (Nat.floor (Real.sqrt ((C * x) ^ (1 / 3 : ℝ) - 16))) (2 ^ a) r : ℝ) /
          x ^ (1 / 6 : ℝ))
      atTop
      (𝓝 ((C ^ (1 / 6 : ℝ) / ((2 ^ a : ℕ) : ℝ)) *
        ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - 2 / (p : ℝ) ^ 2))) := by
  let L : ℝ := ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - 2 / (p : ℝ) ^ 2)
  let Y : ℝ → ℝ := fun x ↦ (C * x) ^ (1 / 3 : ℝ)
  let M : ℝ → ℕ := fun x ↦ Nat.floor (Real.sqrt (Y x - 16))
  have hY_atTop : Tendsto Y atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp (tendsto_id.const_mul_atTop hC)
  have hM_atTop : Tendsto M atTop atTop := tendsto_nat_floor_atTop.comp
    (tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop (-16 : ℝ) hY_atTop))
  have h_prog := (tendsto_progSqfCount_div a r hr).comp hM_atTop
  have hx16_atTop : Tendsto (fun x : ℝ ↦ x ^ (1 / 6 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)
  have hM_ratio :
      Tendsto (fun x : ℝ ↦ (M x : ℝ) / x ^ (1 / 6 : ℝ)) atTop (𝓝 (C ^ (1 / 6 : ℝ))) := by
    let err : ℝ → ℝ := fun x ↦ (16 / Real.sqrt (Y x) + 1) / x ^ (1 / 6 : ℝ)
    have herr_zero : Tendsto err atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ (16 : ℝ) / Real.sqrt (Y x)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hY_atTop)
      simpa [err] using (by simpa using h0.add tendsto_const_nhds :
        Tendsto (fun x : ℝ ↦ 16 / Real.sqrt (Y x) + 1) atTop (𝓝 1)).div_atTop hx16_atTop
    have h_bounds : ∀ᶠ x : ℝ in atTop,
        C ^ (1 / 6 : ℝ) - err x ≤ (M x : ℝ) / x ^ (1 / 6 : ℝ) ∧
          (M x : ℝ) / x ^ (1 / 6 : ℝ) ≤ C ^ (1 / 6 : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hY_atTop (eventually_ge_atTop 16)]
        with x hx_pos hY16
      change 16 ≤ Y x at hY16
      have hx16_pos : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hx_pos _
      have hsqrt_Y : Real.sqrt (Y x) = C ^ (1 / 6 : ℝ) * x ^ (1 / 6 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos hC hx_pos).le]
        norm_num; exact Real.mul_rpow hC.le hx_pos.le
      have hsqrt_diff : Real.sqrt (Y x) - Real.sqrt (Y x - 16) ≤ 16 / Real.sqrt (Y x) := by
        have hY_pos : 0 < Y x := by linarith
        have hsum_pos : 0 < Real.sqrt (Y x) + Real.sqrt (Y x - 16) :=
          add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hY_pos) (Real.sqrt_nonneg _)
        have hsq : (Real.sqrt (Y x) - Real.sqrt (Y x - 16)) *
            (Real.sqrt (Y x) + Real.sqrt (Y x - 16)) = 16 := by
          have h1 := Real.sq_sqrt hY_pos.le; have h2 := Real.sq_sqrt (by linarith : 0 ≤ Y x - 16)
          nlinarith
        calc Real.sqrt (Y x) - Real.sqrt (Y x - 16)
            = 16 / (Real.sqrt (Y x) + Real.sqrt (Y x - 16)) := (eq_div_iff hsum_pos.ne').mpr hsq
          _ ≤ 16 / Real.sqrt (Y x) := div_le_div_of_nonneg_left (by norm_num)
            (Real.sqrt_pos.mpr hY_pos) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      have hfloor_lo : Real.sqrt (Y x - 16) - 1 < (M x : ℝ) :=
        sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one (Real.sqrt (Y x - 16)))
      have hfloor_hi : (M x : ℝ) ≤ Real.sqrt (Y x - 16) := Nat.floor_le (Real.sqrt_nonneg _)
      constructor
      · rw [le_div_iff₀ hx16_pos, sub_mul, hsqrt_Y.symm,
          show err x * x ^ (1 / 6 : ℝ) = 16 / Real.sqrt (Y x) + 1 by
            dsimp only [err]; field_simp [hx16_pos.ne']]
        linarith
      · rw [div_le_iff₀ hx16_pos, ← hsqrt_Y]
        exact hfloor_hi.trans (Real.sqrt_le_sqrt (by linarith))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub herr_zero) tendsto_const_nhds
      (h_bounds.mono fun _ h ↦ h.1) (h_bounds.mono fun _ h ↦ h.2)
  have hprod_lim :
      Tendsto (fun x : ℝ ↦
        ((progSqfCount (M x) (2 ^ a) r : ℝ) / (M x : ℝ)) * ((M x : ℝ) / x ^ (1 / 6 : ℝ)))
        atTop (𝓝 ((C ^ (1 / 6 : ℝ) / ((2 ^ a : ℕ) : ℝ)) * L)) := by
    have hmul := h_prog.mul hM_ratio
    have hlim_eq : ((1 / ((2 ^ a : ℕ) : ℝ)) * L) * C ^ (1 / 6 : ℝ) =
        (C ^ (1 / 6 : ℝ) / ((2 ^ a : ℕ) : ℝ)) * L := by ring
    rwa [hlim_eq] at hmul
  refine hprod_lim.congr' ?_
  filter_upwards [hM_atTop (eventually_ge_atTop 1)] with x hMx
  change 1 ≤ M x at hMx
  have hM_ne : (M x : ℝ) ≠ 0 := by exact_mod_cast (by omega : M x ≠ 0)
  field_simp [hM_ne]; rfl

end MainAsymptotics

end Papers.arxiv_1801_02232
