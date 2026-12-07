module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Seddik, "Common Divisors of Values
   Polynomials and common factors of indices in a Number Field", arXiv:1801.02231v2,
   https://arxiv.org/abs/1801.02231. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_1801_02231.Defs

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerBasis
import Papers.arxiv_1801_02231.HenselCriterion
import Papers.arxiv_1801_02231.LocalCriteria
import Papers.arxiv_1801_02231.LocalTheory
import Papers.arxiv_1801_02231.PadicBridge
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Simplest Quartic Fields and Lehmer's Quintics

Formalization of Theorems 1.4 and 1.5 of `arXiv:1801.02231v2` (Section 1), determining
`fieldIndex K` ($I(K)$) and `fieldPolyValGcd K` ($i(K)$) for simplest quartic fields
(`simplestQuarticPoly`, omitting the redundant odd-squarefree hypothesis on $m^2 + 16$) and
Lehmer's quintics (`lehmerQuinticPoly`, omitting redundant squarefreeness at $p \neq 5$).

## Main declarations

- `Papers.arxiv_1801_02231.simplestQuarticPoly`
- `Papers.arxiv_1801_02231.irreducible_simplestQuarticPoly_rat`
- `Papers.arxiv_1801_02231.simplest_quartic_fieldIndex_and_fieldPolyValGcd`
- `Papers.arxiv_1801_02231.lehmerQuinticPoly`
- `Papers.arxiv_1801_02231.irreducible_lehmerQuinticPoly_rat`
- `Papers.arxiv_1801_02231.lehmer_quintic_fieldIndex_and_fieldPolyValGcd`

## Source correspondence

- `main.tex` (`arXiv:1801.02231v2`, Section 1):
  - Theorem 1.4 (L260–279): `simplest_quartic_fieldIndex_and_fieldPolyValGcd`
  - Theorem 1.5 (L286–298): `lehmer_quintic_fieldIndex_and_fieldPolyValGcd`

## Formalization notes

None.
-/

public section
noncomputable section

open Ideal Polynomial Module NumberField TauCeti.NumberField
open scoped NumberField

namespace Papers.arxiv_1801_02231

/-! ### Shared arithmetic and local helpers -/

private abbrev primesOverNat (K : Type*) [Field K] (p : ℕ) :=
  (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)
private abbrev lehmerCheckPred (p : ℕ) (r : ZMod p) : Prop :=
  let c4 := r ^ 2; let c3 := -(2 * r ^ 3 + 6 * r ^ 2 + 10 * r + 10)
  let c2 := r ^ 4 + 5 * r ^ 3 + 11 * r ^ 2 + 15 * r + 5
  let c1 := r ^ 3 + 4 * r ^ 2 + 10 * r + 10
  (∀ x : ZMod p, x ^ 5 + c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + 1 ≠ 0) ∧
  (∀ a b : ZMod p, let u := c4 - a; let v := c3 - a * u - b; let w := c2 - a * v - b * u
    ¬ (a * w + b * v = c1 ∧ b * w = 1))
private lemma lehmer_check_two : ∀ r : ZMod 2, lehmerCheckPred 2 r := by decide
private lemma lehmer_check_three : ∀ r : ZMod 3, lehmerCheckPred 3 r := by decide
private lemma lehmer_check_five :
    ∀ r : ZMod 5, r = 1 ∨ r = 3 ∨ r = 4 → lehmerCheckPred 5 r := by decide
private lemma rat_den_eq_one_of_dvd_pow {q : ℚ} {n : ℕ} (h : (q.den : ℤ) ∣ q.num ^ n) :
    q.den = 1 := Nat.eq_one_of_dvd_coprimes (q.reduced.symm.pow_right n) dvd_rfl
  (by have := Int.natCast_dvd.mp h; rwa [Int.natAbs_pow] at this)
private lemma eq_one_of_forall_not_prime_dvd {n : ℕ} (h : ∀ p : ℕ, p.Prime → ¬ p ∣ n) : n = 1 := by
  by_contra hne; exact h n.minFac (Nat.minFac_prime hne) (Nat.minFac_dvd n)
private lemma eq_prime_pow_of_only_prime_dvd {n p : ℕ} (hn : 0 < n)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q = p) : n = p ^ n.factorization p := by
  rw [← Finset.prod_singleton (f := fun q ↦ q ^ n.factorization q) p,
    ← Finset.prod_subset (fun q hq ↦ Finset.mem_singleton.mpr
      (h q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq))) fun q _ hq ↦ by
      rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hq), pow_zero]]
  exact Nat.prod_primeFactors_pow_factorization hn.ne'
private lemma exists_prime_of_dvd_fieldIndex {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) (hd : p ∣ fieldIndex K) :
    ∃ P ∈ primesOverNat K p, p + P.inertiaDeg ℤ ≤ P.inertiaDeg ℤ * (primesOverNat K p).ncard := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d, hlt⟩ := (prime_dvd_fieldIndex_iff (K := K) (p := p)).mp hd
  obtain ⟨P, hP⟩ := Set.nonempty_of_ncard_ne_zero ((Nat.zero_le _).trans_lt hlt).ne'
  have hd_eq : P.1.inertiaDeg ℤ = d := (mem_primesOverOfInertiaDeg_iff p).mp hP
  have hmul := le_mul_ncard_monicIrreduciblesOfDegree hp
    (hd_eq ▸ inertiaDeg_pos_of_mem_primesOver hp P.2)
  have : Finite (primesOverNat K p) := (finite_primesOver_nat hp).to_subtype
  have hle := (Set.ncard_le_ncard (Set.subset_univ (primesOverOfInertiaDeg K p d))
    (Set.toFinite _)).trans_eq (by rw [Set.ncard_univ, Nat.card_coe_set_eq])
  exact ⟨P.1, P.2, by rw [hd_eq]; nlinarith⟩
private lemma not_prime_dvd_fieldIndex_of_ncard_eq_one {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (h1 : (primesOverNat K p).ncard = 1) : ¬ p ∣ fieldIndex K := fun hd ↦ by
  obtain ⟨_, _, h⟩ := exists_prime_of_dvd_fieldIndex hp hd; rw [h1, mul_one] at h; have := hp.pos
  omega
private lemma algEquiv_of_root {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hprim : Algebra.adjoin ℚ {(θ : K)} = ⊤) {y : K}
    (hy : aeval y (minpoly ℚ (θ : K)) = 0) : ∃ σ : K ≃ₐ[ℚ] K, σ (θ : K) = y := by
  let pb := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ (θ : K)) hprim
  have hgen : pb.gen = (θ : K) := PowerBasis.ofAdjoinEqTop'_gen _ hprim
  let f : K →ₐ[ℚ] K := pb.lift y (hgen.symm ▸ hy)
  exact ⟨AlgEquiv.ofBijective f ⟨f.toRingHom.injective,
    (LinearMap.injective_iff_surjective (f := f.toLinearMap)).mp f.toRingHom.injective⟩,
    hgen ▸ pb.lift_gen y (hgen.symm ▸ hy)⟩
private lemma isGalois_of_aut_pow_ne_one {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (hdeg : Module.finrank ℚ K = n) (σ : K ≃ₐ[ℚ] K)
    (h : ∀ d : ℕ, d ∣ n → d < n → σ ^ d ≠ 1) : IsGalois ℚ K := by
  have h1 := Module.finrank_mul_finrank ℚ
    (IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[ℚ] K))) K
  rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_congr
    (Equiv.subtypeUnivEquiv fun _ ↦ Subgroup.mem_top _), hdeg] at h1
  have hdvd : Nat.card (K ≃ₐ[ℚ] K) ∣ n := ⟨_, by rw [mul_comm, h1]⟩
  refine IsGalois.of_card_aut_eq_finrank ℚ K (hdeg.symm ▸ le_antisymm
    (Nat.le_of_dvd (hdeg ▸ Module.finrank_pos) hdvd) ?_)
  by_contra hlt; exact h _ hdvd (by omega) pow_card_eq_one'
private lemma aeval_ne_zero_of_natDegree_lt {K : Type*} [Field K] [NumberField K]
    {α : K} {g : ℚ[X]} (hg0 : g ≠ 0) (hlt : g.natDegree < (minpoly ℚ α).natDegree) :
    aeval α g ≠ 0 := fun h0 ↦
  (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ α h0) hg0).not_gt hlt
private lemma exists_mem_primesOver {K : Type*} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    ∃ P : Ideal (𝓞 K), P ∈ primesOverNat K p := by
  classical
  let : Fintype (primesOverNat K p) := (finite_primesOver_nat (K := K) hp).fintype
  by_contra hno; push Not at hno; have : IsEmpty (primesOverNat K p) := ⟨fun P ↦ hno P.1 P.2⟩
  exact Module.finrank_pos.ne' (by simpa using (sum_ramification_inertia_nat (K := K) hp).symm)
private lemma galois_efr {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)} (hP : P ∈ primesOverNat K p) :
    P.ramificationIdx ℤ * P.inertiaDeg ℤ * (primesOverNat K p).ncard = Module.finrank ℚ K :=
  ramificationIdx_mul_inertiaDeg_mul_ncard_primesOver_of_isGalois hp hP
private lemma exists_quot_pow_card {K : Type*} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    {P : Ideal (𝓞 K)} (hP : P ∈ primesOverNat K p) (hf1 : P.inertiaDeg ℤ = 1) :
    (1 : 𝓞 K ⧸ P) ≠ 0 ∧ (p : 𝓞 K ⧸ P) = 0 ∧ ∀ z : 𝓞 K ⧸ P, z ^ p = z := by
  have : P.IsMaximal := isMaximal_of_mem_primesOver hp hP
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have hcard : Nat.card (𝓞 K ⧸ P) = p := by
    rw [← Ideal.absNorm_eq_natCard, absNorm_prime_eq_pow_inertiaDeg hp hP, hf1, pow_one]
  let : Fintype (𝓞 K ⧸ P) := @Fintype.ofFinite _ (Nat.card_pos_iff.mp (hcard.symm ▸ hp.pos)).2
  refine ⟨one_ne_zero, by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact natCast_mem_of_mem_primesOver hP, fun z ↦ by
    simpa [Nat.card_eq_fintype_card.symm.trans hcard] using FiniteField.pow_card z⟩
private lemma padic2_not_isSquare_int {k : ℕ} {c d w : ℤ} (hc : c ≠ 0) (h : d = c ^ 2 * w)
    (hmod : ∀ y : ZMod (2 ^ k), y ^ 2 ≠ (w : ZMod (2 ^ k))) : ¬ IsSquare (d : ℚ_[2]) := by
  rintro ⟨z, hz⟩
  have hsq : (z / (c : ℚ_[2])) ^ 2 = ((w : ℤ_[2]) : ℚ_[2]) := by
    rw [PadicInt.coe_intCast]; field_simp [Int.cast_ne_zero.mpr hc]
    linear_combination (by rw [h]; push_cast; ring : (d : ℚ_[2]) = (c : ℚ_[2]) ^ 2 * w) - hz
  let u : ℤ_[2] := ⟨z / (c : ℚ_[2]), le_of_not_gt fun hlt ↦
    ((norm_pow (z / (c : ℚ_[2])) 2 ▸ one_lt_pow₀ hlt two_ne_zero).trans_eq
      (congrArg norm hsq)).not_ge (PadicInt.norm_le_one _)⟩
  refine hmod (PadicInt.toZModPow k u) ?_; rw [← map_pow, ← map_intCast (PadicInt.toZModPow k)]
  exact congrArg (PadicInt.toZModPow k) (Subtype.ext (by change (u : ℚ_[2]) ^ 2 = _; exact hsq))
private lemma exists_half_of_quad {K : Type*} [Field K] [NumberField K] {x : 𝓞 K} {b c : ℤ}
    (hx : x ^ 2 + 2 * (b : 𝓞 K) * x + 4 * (c : 𝓞 K) = 0) :
    ∃ y : 𝓞 K, 2 * y = x ∧ y ^ 2 + (b : 𝓞 K) * y + (c : 𝓞 K) = 0 := by
  let y : 𝓞 K := ⟨(x : K) / 2, ⟨X ^ 2 + C b * X + C c, by monicity!, by
    have hxK : (x : K) ^ 2 + 2 * (b : K) * (x : K) + 4 * (c : K) = 0 := by
      simpa only [map_add, map_mul, map_pow, map_intCast, map_ofNat, map_zero] using
        congrArg (algebraMap (𝓞 K) K) hx
    simp only [eval₂_add, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C]
    change ((x : K) / 2) ^ 2 + (b : K) * ((x : K) / 2) + (c : K) = 0; linear_combination hxK / 4⟩⟩
  have h2y : 2 * y = x := Subtype.ext (by change (2 : K) * ((x : K) / 2) = (x : K); ring)
  exact ⟨y, h2y, (mul_eq_zero.mp (by linear_combination hx + (2 * y + x + 2 * (b : 𝓞 K)) * h2y
    : (4 : 𝓞 K) * (y ^ 2 + (b : 𝓞 K) * y + (c : 𝓞 K)) = 0)).resolve_left (by norm_num)⟩
private lemma ncard_primesOver_two_ne_one {K : Type*} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K)
    {x : 𝓞 K} {s p : ℤ}
    (hsum : NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv x + x = (s : 𝓞 K))
    (hprod : NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv x * x = 2 * (p : 𝓞 K))
    (hs : Odd s) : (primesOverNat K 2).ncard ≠ 1 := by
  intro h1; obtain ⟨P, hP⟩ := exists_mem_primesOver (K := K) Nat.prime_two
  let σO := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hP' : P.comap σO.toRingHom ∈ primesOverNat K 2 := ⟨hP.1.comap _, ⟨by
    rw [Ideal.under_def, Ideal.comap_comap,
      RingHom.ext_int (σO.toRingHom.comp (algebraMap ℤ (𝓞 K))) (algebraMap ℤ (𝓞 K)),
      ← Ideal.under_def]; exact hP.2.over⟩⟩
  obtain ⟨Q, hQ⟩ := Set.ncard_eq_one.mp h1
  have heq : P.comap σO.toRingHom = P :=
    (Set.mem_singleton_iff.mp (hQ ▸ hP')).trans (Set.mem_singleton_iff.mp (hQ ▸ hP)).symm
  have h2P : (2 : 𝓞 K) ∈ P := natCast_mem_of_mem_primesOver hP
  have hboth : σO x ∈ P ∧ x ∈ P := by
    rcases hP.1.mem_or_mem (hprod ▸ P.mul_mem_right _ h2P) with h | h
    · exact ⟨h, heq ▸ Ideal.mem_comap.mpr h⟩
    · exact ⟨Ideal.mem_comap.mp (heq.symm ▸ h), h⟩
  obtain ⟨k, rfl⟩ := hs
  exact hP.1.ne_top (Ideal.eq_top_of_isUnit_mem P (by
    rw [show (1 : 𝓞 K) = ((2 * k + 1 : ℤ) : 𝓞 K) - (k : 𝓞 K) * 2 by push_cast; ring]
    exact P.sub_mem (hsum ▸ P.add_mem hboth.1 hboth.2) (P.mul_mem_left _ h2P)) isUnit_one)
private lemma quartic_two_split_of_ne_one {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (hdeg : Module.finrank ℚ K = 4) (hr1 : (primesOverNat K 2).ncard ≠ 1)
    (h2 : ∀ P ∈ primesOverNat K 2, 2 ≤ P.ramificationIdx ℤ * P.inertiaDeg ℤ) :
    (primesOverNat K 2).ncard = 2 ∧ (fieldPolyValGcd K).factorization 2 = 2 ∧
      ∀ P ∈ primesOverNat K 2, P.ramificationIdx ℤ * P.inertiaDeg ℤ = 2 := by
  obtain ⟨P₀, hP₀⟩ := exists_mem_primesOver (K := K) Nat.prime_two
  have hgal := hdeg ▸ galois_efr Nat.prime_two hP₀; have := h2 P₀ hP₀
  have : 2 ≤ (primesOverNat K 2).ncard := by
    have : 0 < (primesOverNat K 2).ncard := by nlinarith
    omega
  have hr2 : (primesOverNat K 2).ncard = 2 := by nlinarith
  have hef2 : ∀ P ∈ primesOverNat K 2, P.ramificationIdx ℤ * P.inertiaDeg ℤ = 2 := fun P hP ↦ by
    have := galois_efr Nat.prime_two hP; rw [hr2, hdeg] at this; omega
  exact ⟨hr2, factorization_fieldPolyValGcd_eq_of_card_eq_uniform Nat.prime_two hr2 hef2, hef2⟩

/-! ### Simplest quartic fields -/

/-- The defining polynomial $P_m(X) = X^4 - m X^3 - 6 X^2 + m X + 1$ of the simplest quartic
field $\mathbb{K}_m$. -/
def simplestQuarticPoly (m : ℤ) : ℤ[X] := X ^ 4 - C m * X ^ 3 - C 6 * X ^ 2 + C m * X + 1

/-- `simplestQuarticPoly m` is monic. -/
theorem simplestQuarticPoly_monic (m : ℤ) : (simplestQuarticPoly m).Monic := by
  dsimp only [simplestQuarticPoly]; monicity!

/-- `simplestQuarticPoly m` has degree `4`. -/
theorem simplestQuarticPoly_natDegree (m : ℤ) : (simplestQuarticPoly m).natDegree = 4 := by
  dsimp only [simplestQuarticPoly]; compute_degree!

private lemma simplestQuarticPoly_map {R : Type*} [CommRing R] (f : ℤ →+* R) (m : ℤ) :
    (simplestQuarticPoly m).map f = X ^ 4 - C (f m) * X ^ 3 - 6 * X ^ 2 + C (f m) * X + 1 := by
  simp only [simplestQuarticPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
  simp only [map_ofNat]
private lemma simplestQuarticPoly_eval₂ {R : Type*} [CommRing R] (f : ℤ →+* R) (m : ℤ) (x : R) :
    (simplestQuarticPoly m).eval₂ f x = x ^ 4 - f m * x ^ 3 - 6 * x ^ 2 + f m * x + 1 := by
  simp only [simplestQuarticPoly, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    eval₂_one]; simp only [map_ofNat]

/-- The discriminant of $P_m(X)$ equals $4 (m^2 + 16)^3$. -/
theorem simplestQuarticPoly_discr (m : ℤ) :
    (simplestQuarticPoly m).discr = 4 * (m ^ 2 + 16) ^ 3 := by
  have hc : (simplestQuarticPoly m).coeff 0 = 1 ∧ (simplestQuarticPoly m).coeff 1 = m ∧
      (simplestQuarticPoly m).coeff 2 = -6 ∧ (simplestQuarticPoly m).coeff 3 = -m := by
    simp only [simplestQuarticPoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X,
      coeff_one]; norm_num
  rw [(simplestQuarticPoly_monic m).discr_of_natDegree_eq_four (simplestQuarticPoly_natDegree m),
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; ring

private lemma isSquare_of_quartic_quad_factor {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (m : ℤ) (a b c d : F) (heq : (simplestQuarticPoly m).map (Int.castRingHom F) =
      (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d)) : IsSquare ((m ^ 2 + 16 : ℤ) : F) := by
  have hdiff : C (-(m : F) - (a + c)) * X ^ 3 + C (-6 - (b + d + a * c)) * X ^ 2 +
      C ((m : F) - (a * d + b * c)) * X + C (1 - b * d) = 0 := by
    rw [simplestQuarticPoly_map, Int.coe_castRingHom] at heq; have hsub := sub_eq_zero.mpr heq
    simp only [map_sub, map_add, map_mul, map_neg, map_one, map_ofNat] at hsub ⊢
    linear_combination hsub
  have ⟨h3, h2c, h1, h0⟩ : -(m : F) = a + c ∧ (-6 : F) = b + d + a * c ∧
      (m : F) = a * d + b * c ∧ (1 : F) = b * d := by
    refine ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩ <;>
    [have h := congrArg (·.coeff 3) hdiff; have h := congrArg (·.coeff 2) hdiff;
     have h := congrArg (·.coeff 1) hdiff; have h := congrArg (·.coeff 0) hdiff] <;>
    simpa only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero,
      Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] using h
  push_cast; by_cases hbd : b = d
  · subst hbd; rcases mul_eq_zero.mp (by linear_combination -h0 : (b - 1) * (b + 1) = 0) with h | h
    · exact ⟨4, by rw [(mul_eq_zero.mp (show (2 : F) * (m : F) = 0 by
        rw [sub_eq_zero.mp h] at h1; linear_combination h1 - h3)).resolve_left h2]; ring⟩
    · rw [eq_neg_of_add_eq_zero_left h] at h2c
      exact ⟨a - c, by linear_combination (a + c - (m : F)) * h3 - 4 * h2c⟩
  · have hne : b + d + 2 ≠ 0 := fun hz ↦
      hbd (sub_eq_zero.mp (mul_self_eq_zero.mp (by linear_combination (b + d - 2) * hz + 4 * h0)))
    have hmul : a * c * (d - b) ^ 2 = -(m : F) ^ 2 * (b * d + b + d + 1) := by
      rw [show a * c * (d - b) ^ 2 = (a * (d - b)) * (c * (d - b)) by ring,
        show a * (d - b) = (m : F) * (b + 1) by linear_combination -h1 + b * h3,
        show c * (d - b) = -(m : F) * (d + 1) by linear_combination -d * h3 + h1]; ring
    have hprod : (b + d + 2) * (((m : F) ^ 2 + 16) - (b + d + 2) ^ 2) = 0 := by
      linear_combination hmul + (m : F) ^ 2 * h0 + (d - b) ^ 2 * h2c + 4 * (b + d + 6) * h0
    exact ⟨b + d + 2, by rw [sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hne), sq]⟩
private lemma irreducible_simplestQuarticPoly_map {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (m : ℤ) (hroot : ∀ x : F, ((simplestQuarticPoly m).map (Int.castRingHom F)).eval x ≠ 0)
    (hns : ¬ IsSquare ((m ^ 2 + 16 : ℤ) : F)) :
    Irreducible ((simplestQuarticPoly m).map (Int.castRingHom F)) := by
  set f : F[X] := (simplestQuarticPoly m).map (Int.castRingHom F)
  have hfm : f.Monic := (simplestQuarticPoly_monic m).map _
  have hfd : f.natDegree = 4 :=
    ((simplestQuarticPoly_monic m).natDegree_map _).trans (simplestQuarticPoly_natDegree m)
  refine hfm.irreducible_of_degree_le_five_of_not_isRoot_of_not_quadratic_dvd
    (by rw [hfd]; decide) hroot fun a b ⟨q, hq⟩ ↦ hns ?_
  have hq2m : (X ^ 2 + C a * X + C b : F[X]).Monic := by monicity!
  have hqm : q.Monic := hq2m.of_mul_monic_left (hq ▸ hfm)
  have hqd : q.natDegree = 2 := by
    have h1 := congrArg Polynomial.natDegree hq
    rw [hfd, hq2m.natDegree_mul' hqm.ne_zero,
      (by compute_degree! : (X ^ 2 + C a * X + C b : F[X]).natDegree = 2)] at h1; omega
  have hqeq := eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le hqd.le)
  rw [show q.coeff 2 = 1 by simpa [hqd] using hqm.coeff_natDegree, C_1, one_mul] at hqeq
  exact isSquare_of_quartic_quad_factor h2 m a b (q.coeff 1) (q.coeff 0) (hqeq ▸ hq)

/-- For `m > 0` and `m ≠ 3`, the simplest quartic polynomial `P_m(X)` is irreducible over `ℚ`. -/
theorem irreducible_simplestQuarticPoly_rat {m : ℤ} (hm_pos : 0 < m) (hm3 : m ≠ 3) :
    Irreducible ((simplestQuarticPoly m).map (Int.castRingHom ℚ)) := by
  refine irreducible_simplestQuarticPoly_map (by norm_num) m (fun q hq ↦ ?_) fun ⟨q, hq⟩ ↦ ?_
  · rw [Polynomial.eval_map, simplestQuarticPoly_eval₂, Int.coe_castRingHom, ← Rat.num_div_den q]
      at hq; field_simp [Nat.cast_ne_zero.mpr q.den_nz] at hq
    have hint : q.num ^ 4 - m * q.num ^ 3 * q.den - 6 * q.num ^ 2 * (q.den : ℤ) ^ 2 +
        m * q.num * (q.den : ℤ) ^ 3 + (q.den : ℤ) ^ 4 = 0 := by
      rw [← Int.cast_eq_zero (α := ℚ)]; push_cast; linear_combination hq
    have h1 : q.den = 1 := rat_den_eq_one_of_dvd_pow (n := 4) ⟨m * q.num ^ 3 + 6 * q.num ^ 2 *
      q.den - m * q.num * (q.den : ℤ) ^ 2 - (q.den : ℤ) ^ 3, by linarith⟩
    simp only [h1, Nat.cast_one, one_pow, mul_one] at hint
    have hd : q.num ∣ 1 := ⟨-(q.num ^ 3 - m * q.num ^ 2 - 6 * q.num + m), by linarith⟩
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with h | h <;> (rw [h] at hint; omega)
  · have hint : q.num ^ 2 = (m ^ 2 + 16) * (q.den : ℤ) ^ 2 := by
      rw [← Rat.num_div_den q] at hq; field_simp [Nat.cast_ne_zero.mpr q.den_nz] at hq
      rw [← Int.cast_inj (α := ℚ)]; push_cast at hq ⊢; linear_combination -hq
    have h1 : q.den = 1 := rat_den_eq_one_of_dvd_pow (n := 2) ⟨(m ^ 2 + 16) * q.den, by linarith⟩
    simp only [h1, Nat.cast_one, one_pow, mul_one] at hint; set k : ℤ := |q.num|
    have : (k - m) * (k + m) = 16 := by nlinarith [sq_abs q.num]
    have : 1 ≤ k - m := by nlinarith [abs_nonneg q.num]
    have : k - m ≤ 16 := by nlinarith [abs_nonneg q.num]
    interval_cases h : k - m <;> omega

private lemma isGalois_of_simplestQuarticPoly {K : Type*} [Field K] [NumberField K]
    {m : ℤ} (hm_pos : 0 < m) (hm3 : m ≠ 3) (hdeg : Module.finrank ℚ K = 4)
    {θ : 𝓞 K} (hroot : aeval θ (simplestQuarticPoly m) = 0) :
    IsGalois ℚ K ∧ Algebra.adjoin ℚ {(θ : K)} = ⊤ ∧ minpoly ℤ θ = simplestQuarticPoly m ∧
      ∃ (σ : K ≃ₐ[ℚ] K) (u : 𝓞 K), θ * u = 1 ∧ (θ - u) ^ 2 - (m : 𝓞 K) * (θ - u) - 4 = 0 ∧
        NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv (θ - u) = (m : 𝓞 K) - (θ - u) := by
  obtain ⟨hmin, hprim⟩ := minpoly_rat_and_adjoin_of_root (simplestQuarticPoly_monic m)
    (irreducible_simplestQuarticPoly_rat hm_pos hm3)
    (by rw [simplestQuarticPoly_natDegree, hdeg]) hroot
  have hminZ : minpoly ℤ θ = simplestQuarticPoly m :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by
      have h2 := RingOfIntegers.minpoly_rat_coe θ; rw [hmin] at h2; simpa using h2.symm)
  have hθ : θ ^ 4 - (m : 𝓞 K) * θ ^ 3 - 6 * θ ^ 2 + (m : 𝓞 K) * θ + 1 = 0 := by
    rwa [Polynomial.aeval_def, simplestQuarticPoly_eval₂, eq_intCast] at hroot
  let u : 𝓞 K := -(θ ^ 3) + (m : 𝓞 K) * θ ^ 2 + 6 * θ - (m : 𝓞 K)
  have hθu : θ * u = 1 := by dsimp [u]; linear_combination -hθ
  have hα : (θ - u) ^ 2 - (m : 𝓞 K) * (θ - u) - 4 = 0 :=
    (mul_eq_zero.mp (by rw [show θ ^ 2 * ((θ - u) ^ 2 - (m : 𝓞 K) * (θ - u) - 4) =
      θ ^ 4 - (m : 𝓞 K) * θ ^ 3 - 4 * θ ^ 2 + (θ * u) ^ 2 - 2 * θ ^ 2 * (θ * u) +
        (m : 𝓞 K) * θ * (θ * u) by ring, hθu]; linear_combination hθ)).resolve_left
      (pow_ne_zero 2 fun h0 ↦ by rw [h0, zero_mul] at hθu; exact zero_ne_one hθu)
  set t : K := (θ : K)
  have ht : t ^ 4 - (m : K) * t ^ 3 - 6 * t ^ 2 + (m : K) * t + 1 = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_intCast, map_ofNat, map_one, map_zero] using
      congrArg (algebraMap (𝓞 K) K) hθ
  have ⟨ht0, ht1, htn1⟩ : t ≠ 0 ∧ t + 1 ≠ 0 ∧ t - 1 ≠ 0 :=
    ⟨fun h ↦ by rw [h] at ht; norm_num at ht,
     fun h ↦ by rw [eq_neg_of_add_eq_zero_left h] at ht; ring_nf at ht; norm_num at ht,
     fun h ↦ by rw [sub_eq_zero.mp h] at ht; ring_nf at ht; norm_num at ht⟩
  have ht2 : t ^ 2 + 1 ≠ 0 := fun h2 ↦ (Int.cast_ne_zero (α := K).mpr (by positivity :
    (2 * (m ^ 2 + 16) : ℤ) ≠ 0)) (by push_cast; linear_combination 2 * (m : K) ^ 2 * h2 -
      ((m : K) * t - 4) * (ht - (t ^ 2 - (m : K) * t - 7) * h2))
  obtain ⟨σ, hσ⟩ := algEquiv_of_root hprim (y := (t - 1) / (t + 1)) (by
    rw [hmin, Polynomial.aeval_def, Polynomial.eval₂_map, simplestQuarticPoly_eval₂,
      RingHom.comp_apply, Int.coe_castRingHom, map_intCast]; field_simp [ht1]
    linear_combination -4 * ht)
  have hσ2 : σ (σ t) = -1 / t := by
    have hden : (t - 1) / (t + 1) + 1 ≠ 0 := fun h0 ↦ ht0 (by
      field_simp [ht1] at h0; linear_combination h0 / 2)
    rw [hσ, map_div₀, map_sub, map_add, map_one, hσ]; field_simp [ht1, ht0, hden]; ring
  refine ⟨isGalois_of_aut_pow_ne_one hdeg σ fun d hd hlt h1 ↦ ?_, hprim, hminZ, σ, u, hθu, hα, ?_⟩
  · have h2 : σ ^ 2 = 1 := by
      have := Nat.pos_of_dvd_of_pos hd (by decide)
      obtain ⟨k, hk⟩ : d ∣ 2 := by
        interval_cases d <;> [decide; decide; exact absurd hd (by decide)]
      rw [hk, pow_mul, h1, one_pow]
    have h : -1 / t = t := by rw [← hσ2]; simpa [sq] using congrArg (fun f : K ≃ₐ[ℚ] K ↦ f t) h2
    exact ht2 (by field_simp [ht0] at h; linear_combination -h)
  · apply Subtype.ext; change σ (t - (u : K)) = (m : K) - (t - (u : K))
    rw [show (u : K) = t⁻¹ from eq_inv_of_mul_eq_one_right (by dsimp [t]; exact_mod_cast hθu),
      map_sub, map_inv₀, hσ, inv_div]; field_simp [ht0, htn1, ht1]; linear_combination ht
private lemma not_three_dvd_simplestQuartic {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    {m : ℤ} (hdeg : Module.finrank ℚ K = 4) {θ : 𝓞 K}
    (hroot : aeval θ (simplestQuarticPoly m) = 0) :
    ¬ 3 ∣ fieldIndex K ∧ ¬ 3 ∣ fieldPolyValGcd K := by
  have hf_ge2 : ∀ P ∈ primesOverNat K 3, 2 ≤ P.inertiaDeg ℤ := fun P hP ↦ by
    have := inertiaDeg_pos_of_mem_primesOver Nat.prime_three hP; by_contra hlt
    obtain ⟨h10, h30, hpow⟩ := exists_quot_pow_card Nat.prime_three hP (by omega)
    set x : 𝓞 K ⧸ P := Ideal.Quotient.mk P θ; have hx3 : x ^ 3 = x := hpow x
    have h0 : x ^ 4 - (m : 𝓞 K ⧸ P) * x ^ 3 - 6 * x ^ 2 + (m : 𝓞 K ⧸ P) * x + 1 = 0 := by
      have h := congrArg (Ideal.Quotient.mk P) hroot
      rw [Polynomial.aeval_def, simplestQuarticPoly_eval₂] at h
      simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero, eq_intCast,
        map_intCast] using h
    have hx2 : x ^ 2 + 1 = 0 := by
      linear_combination h0 - (x - (m : 𝓞 K ⧸ P)) * hx3 + 2 * x ^ 2 * h30
    exact h10 (by linear_combination hx2 - x * (x * h30 - x * hx2 + hx3))
  have hfr : ∀ P ∈ primesOverNat K 3, P.inertiaDeg ℤ * (primesOverNat K 3).ncard ≤ 4 :=
    fun P hP ↦ by
      have := hdeg ▸ galois_efr Nat.prime_three hP
      have := ramificationIdx_pos_of_mem_primesOver Nat.prime_three hP; nlinarith
  obtain ⟨P₀, hP₀⟩ := exists_mem_primesOver (K := K) Nat.prime_three
  have := hfr P₀ hP₀; have := hf_ge2 P₀ hP₀
  exact ⟨fun hd ↦ by
      obtain ⟨P, hP, h⟩ := exists_prime_of_dvd_fieldIndex Nat.prime_three hd
      have := hfr P hP; have := hf_ge2 P hP; omega,
    not_prime_dvd_fieldPolyValGcd_of_ncard_lt Nat.prime_three
      (show (primesOverNat K 3).ncard < 3 by nlinarith)⟩
private lemma simplestQuartic_ncard_two_eq_one {K : Type*} [Field K] [NumberField K]
    {m : ℤ} (hm_pos : 0 < m) (hm3 : m ≠ 3) (hdeg : Module.finrank ℚ K = 4)
    {θ : 𝓞 K} (hroot : aeval θ (simplestQuarticPoly m) = 0)
    (hv_lo : 1 ≤ padicValInt 2 m) (hv_hi : padicValInt 2 m ≤ 3) :
    (primesOverNat K 2).ncard = 1 := by
  have hns : ¬ IsSquare ((m ^ 2 + 16 : ℤ) : ℚ_[2]) := by
    set v := padicValInt 2 m; set u : ℤ := m / (2 : ℤ) ^ v
    have hmu : m = (2 : ℤ) ^ v * u :=
      (Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (pow_multiplicity_dvd 2 m.natAbs))).symm
    have hu_odd : ¬ (2 : ℤ) ∣ u := fun ⟨t, ht⟩ ↦ by
      have hdvd : ((2 ^ (v + 1) : ℕ) : ℤ) ∣ m := ⟨t, by push_cast; rw [hmu, ht, pow_succ]; ring⟩
      have : v + 1 ≤ v := (Nat.pow_dvd_iff_le_multiplicity (by decide)
        (Int.natAbs_ne_zero.mpr hm_pos.ne')).mp (Int.ofNat_dvd_left.mp hdvd)
      omega
    have hu_sq8 : u ^ 2 % 8 = 1 := by
      rcases (by omega : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7) with h | h | h | h <;>
        (rw [sq, Int.mul_emod, h]; norm_num)
    have h8 : ∀ c w : ℤ, c ≠ 0 → m ^ 2 + 16 = c ^ 2 * w → (w % 8 = 2 ∨ w % 8 = 5) →
        ¬ IsSquare ((m ^ 2 + 16 : ℤ) : ℚ_[2]) := fun c w hc heq hm8 ↦
      padic2_not_isSquare_int (k := 3) hc heq (by
        rw [← ZMod.intCast_mod _ 8, Nat.cast_ofNat]; rcases hm8 with h | h <;> (rw [h]; decide))
    rcases (by omega : v = 1 ∨ v = 2 ∨ v = 3) with hv | hv | hv
    · exact h8 2 (u ^ 2 + 4) (by norm_num) (by rw [hmu, hv]; ring) (by omega)
    · exact h8 4 (u ^ 2 + 1) (by norm_num) (by rw [hmu, hv]; ring) (by omega)
    · exact h8 4 (4 * u ^ 2 + 1) (by norm_num) (by rw [hmu, hv]; ring) (by omega)
  refine ncard_primesOver_eq_one_of_irreducible_padic (simplestQuarticPoly_monic m)
    (irreducible_simplestQuarticPoly_rat hm_pos hm3) (by rw [simplestQuarticPoly_natDegree, hdeg])
    hroot (irreducible_simplestQuarticPoly_map (by norm_num) m (fun r hr ↦ ?_) hns)
  rw [Polynomial.eval_map, simplestQuarticPoly_eval₂, Int.coe_castRingHom] at hr
  have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0] at hr; norm_num at hr
  have hα := (mul_eq_zero.mp (show r ^ 2 * ((r - r⁻¹) ^ 2 - (m : ℚ_[2]) * (r - r⁻¹) - 4) = 0 by
    field_simp [hr0]; linear_combination hr)).resolve_left (pow_ne_zero 2 hr0)
  exact hns ⟨2 * (r - r⁻¹) - (m : ℚ_[2]), by push_cast; linear_combination -4 * hα⟩
private lemma simplestQuartic_odd_case {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    {m : ℤ} (hodd : Odd m) (hdeg : Module.finrank ℚ K = 4) {θ u : 𝓞 K}
    (hprim : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hminZ : minpoly ℤ θ = simplestQuarticPoly m)
    (σ : K ≃ₐ[ℚ] K) (hθu : θ * u = 1) (hα : (θ - u) ^ 2 - (m : 𝓞 K) * (θ - u) - 4 = 0)
    (hσα : NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv (θ - u) = (m : 𝓞 K) - (θ - u)) :
    2 ∣ fieldIndex K ∧ ¬ 4 ∣ fieldIndex K ∧ (fieldPolyValGcd K).factorization 2 = 2 := by
  let σO := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv; let α : 𝓞 K := θ - u
  have hr_ne1 : (primesOverNat K 2).ncard ≠ 1 := ncard_primesOver_two_ne_one σ (x := α) (s := m)
    (p := -2) (by dsimp [α]; rw [hσα]; ring)
    (by dsimp [α]; rw [hσα]; push_cast; linear_combination -hα) hodd
  have hf_ge2 : ∀ P ∈ primesOverNat K 2, 2 ≤ P.inertiaDeg ℤ := fun P hP ↦ by
    have h2P : (2 : 𝓞 K) ∈ P := natCast_mem_of_mem_primesOver hP
    have hm1P : (m : 𝓞 K) - 1 ∈ P := by
      obtain ⟨k, rfl⟩ := hodd; convert P.mul_mem_left (k : 𝓞 K) h2P using 1; push_cast; ring
    have hmk : ∀ w β : 𝓞 K, w ^ 2 - β * w - 1 = 0 → β - 1 ∈ P →
        (Ideal.Quotient.mk P w) ^ 2 + Ideal.Quotient.mk P w + 1 = 0 := fun w β hwb hβ1 ↦ by
      rw [← map_pow, ← map_one (Ideal.Quotient.mk P), ← map_add, ← map_add,
        Ideal.Quotient.eq_zero_iff_mem, show w ^ 2 + w + 1 = (w ^ 2 - β * w - 1) + (β - 1) * w +
          2 * (w + 1) by ring, hwb, zero_add]
      exact P.add_mem (P.mul_mem_right _ hβ1) (P.mul_mem_right _ h2P)
    have hex_z : ∃ z : 𝓞 K ⧸ P, z ^ 2 + z + 1 = 0 := by
      rcases hP.1.mem_or_mem (show α * ((m : 𝓞 K) - α) ∈ P by
        rw [show α * ((m : 𝓞 K) - α) = (-2 : 𝓞 K) * 2 by dsimp [α]; linear_combination -hα]
        exact P.mul_mem_left _ h2P) with hαP | hmaP
      · exact ⟨Ideal.Quotient.mk P (σO θ), hmk (σO θ) (σO α)
          (by have h1 : σO θ * σO u = 1 := by rw [← map_mul, hθu, map_one]
              dsimp [α]; rw [map_sub]; linear_combination h1)
          (by rw [hσα, show (m : 𝓞 K) - α - 1 = ((m : 𝓞 K) - 1) - α by ring]
              exact P.sub_mem hm1P hαP)⟩
      · exact ⟨Ideal.Quotient.mk P θ, hmk θ α (by dsimp [α]; linear_combination hθu)
          (by rw [show α - 1 = ((m : 𝓞 K) - 1) - ((m : 𝓞 K) - α) by ring]
              exact P.sub_mem hm1P hmaP)⟩
    have := inertiaDeg_pos_of_mem_primesOver Nat.prime_two hP; by_contra hlt
    obtain ⟨h10, h20, hpow⟩ := exists_quot_pow_card Nat.prime_two hP (by omega)
    obtain ⟨z, hz⟩ := hex_z; exact h10 (by linear_combination hz - hpow z - z * h20)
  obtain ⟨hr2, hvi, hef2⟩ := quartic_two_split_of_ne_one hdeg hr_ne1 fun P hP ↦ by
    have := ramificationIdx_pos_of_mem_primesOver Nat.prime_two hP; have := hf_ge2 P hP; nlinarith
  refine ⟨dvd_fieldIndex_of_ncard_lt (d := 2) (by
      rw [ncard_monicIrreduciblesOfDegree_two_two, show primesOverOfInertiaDeg K 2 2 = Set.univ by
        ext Q; simp only [mem_primesOverOfInertiaDeg_iff 2, Set.mem_univ, iff_true]
        have := hef2 Q.1 Q.2; have := hf_ge2 Q.1 Q.2
        have := ramificationIdx_pos_of_mem_primesOver Nat.prime_two Q.2; nlinarith,
        Set.ncard_univ, Nat.card_coe_set_eq, hr2]; decide),
    fun h4 ↦ by
      let θp : IntegralPrimitiveElement K := ⟨θ, hprim⟩
      obtain ⟨t, ht⟩ := h4.trans (fieldIndex_dvd_index θp)
      obtain ⟨q, hq⟩ : (16 : ℤ) ∣ 4 * (m ^ 2 + 16) ^ 3 := by
        rw [← simplestQuarticPoly_discr, ← hminZ, θp.discr_minpoly_eq_index_sq_mul_discr, ht]
        exact ⟨(t : ℤ) ^ 2 * NumberField.discr K, by push_cast; ring⟩
      obtain ⟨r, hr⟩ : Odd ((m ^ 2 + 16) ^ 3) :=
        ((hodd.pow (n := 2)).add_even (by decide : Even (16 : ℤ))).pow
      omega, hvi⟩
private lemma simplestQuartic_dvd16_case {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    {m : ℤ} (h16 : (16 : ℤ) ∣ m) (hdeg : Module.finrank ℚ K = 4) {θ u₀ : 𝓞 K} (σ : K ≃ₐ[ℚ] K)
    (hθu : θ * u₀ = 1) (hα : (θ - u₀) ^ 2 - (m : 𝓞 K) * (θ - u₀) - 4 = 0)
    (hσα : NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv (θ - u₀) = (m : 𝓞 K) - (θ - u₀)) :
    ¬ 2 ∣ fieldIndex K ∧ (fieldPolyValGcd K).factorization 2 = 2 := by
  obtain ⟨t, rfl⟩ := h16; let σO := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let α : 𝓞 K := θ - u₀
  obtain ⟨β, h2β, hβ_poly⟩ := exists_half_of_quad (x := α) (b := -8 * t) (c := -1)
    (by dsimp [α]; push_cast at hα ⊢; linear_combination hα)
  obtain ⟨γ, h2γ, hγ_poly⟩ := exists_half_of_quad (x := β - 1) (b := 1 - 4 * t) (c := -2 * t)
    (by push_cast at hβ_poly ⊢; linear_combination hβ_poly)
  have hγ_sum : σO γ + γ = ((4 * t - 1 : ℤ) : 𝓞 K) := sub_eq_zero.mp ((mul_eq_zero.mp (by
    have h1 : 2 * σO γ = σO β - 1 := by simpa [map_mul, map_sub, map_ofNat] using congrArg σO h2γ
    have h2 : 2 * σO β = σO α := by simpa [map_mul, map_ofNat] using congrArg σO h2β
    push_cast at hσα ⊢; linear_combination 2 * h1 + 2 * h2γ + h2 + h2β + hσα
    : (4 : 𝓞 K) * (σO γ + γ - ((4 * t - 1 : ℤ) : 𝓞 K)) = 0)).resolve_left (by norm_num))
  have hr_ne1 : (primesOverNat K 2).ncard ≠ 1 := ncard_primesOver_two_ne_one σ (x := γ)
    (s := 4 * t - 1) (p := -t) hγ_sum
    (by push_cast at hγ_sum hγ_poly ⊢; linear_combination γ * hγ_sum - hγ_poly) ⟨2 * t - 1, by ring⟩
  have he_ge2 : ∀ P ∈ primesOverNat K 2, 2 ≤ P.ramificationIdx ℤ := fun P hP ↦ by
    have h2P : (2 : 𝓞 K) ∈ P := by exact_mod_cast natCast_mem_of_mem_primesOver hP
    have hθ_sq : (θ - 1) ^ 2 = 2 * (β * θ - θ + 1) := by
      have h1 : θ ^ 2 - 2 * β * θ - 1 = 0 := by rw [h2β]; dsimp [α]; linear_combination hθu
      linear_combination h1
    have hθ1P : θ - 1 ∈ P := hP.1.mem_of_pow_mem 2 (hθ_sq.symm ▸ P.mul_mem_right _ h2P)
    have hβ1P : β - 1 ∈ P := hP.1.mem_of_pow_mem 2
      ((by push_cast at hβ_poly; linear_combination hβ_poly :
        (β - 1) ^ 2 = 2 * (4 * (t : 𝓞 K) * β - β + 1)).symm ▸ P.mul_mem_right _ h2P)
    have hcop : IsCoprime (P ^ 2) (Ideal.span {β * θ - θ + 1}) :=
      (Ideal.isCoprime_iff_sup_eq.mpr (by
        by_contra hne
        have hmem : β * θ - θ + 1 ∈ P :=
          ((isMaximal_of_mem_primesOver Nat.prime_two hP).eq_of_le hne le_sup_left).symm ▸
            Ideal.mem_sup_right (Ideal.subset_span rfl)
        exact hP.1.ne_top (Ideal.eq_top_of_isUnit_mem P (by
          rw [show (1 : 𝓞 K) = (β * θ - θ + 1) - (β - 1) * θ by ring]
          exact P.sub_mem hmem (P.mul_mem_right _ hβ1P)) isUnit_one))).pow_left
    have h2_in_P2 : (2 : 𝓞 K) ∈ P ^ 2 := (Ideal.span_singleton_le_iff_mem _).mp
      (Ideal.dvd_iff_le.mp (hcop.dvd_of_dvd_mul_right (Ideal.dvd_iff_le.mpr (by
        rw [Ideal.span_singleton_mul_span_singleton, ← hθ_sq, Ideal.span_singleton_le_iff_mem]
        exact Ideal.pow_mem_pow hθ1P 2))))
    rw [← multiplicity_span_nat_eq_ramificationIdx Nat.prime_two hP]
    exact (mem_prime_pow_iff_le_multiplicity Nat.prime_two hP (by norm_num) 2).mp
      (by exact_mod_cast h2_in_P2)
  obtain ⟨hr2, hvi, hef2⟩ := quartic_two_split_of_ne_one hdeg hr_ne1 fun P hP ↦ by
    have := he_ge2 P hP; have := inertiaDeg_pos_of_mem_primesOver Nat.prime_two hP; nlinarith
  exact ⟨fun hd ↦ by
      obtain ⟨P, hP, h⟩ := exists_prime_of_dvd_fieldIndex Nat.prime_two hd
      have := hef2 P hP; have := he_ge2 P hP
      have := inertiaDeg_pos_of_mem_primesOver Nat.prime_two hP; rw [hr2] at h; nlinarith, hvi⟩

/-- For `m > 0`, `m ≠ 3`, and a quartic number field `K` generated by a root `θ ∈ 𝓞 K` of
`P_m(X) = X^4 - m X^3 - 6 X^2 + m X + 1`:
- `fieldIndex K = if Odd m then 2 else 1`;
- `fieldPolyValGcd K = if 1 ≤ padicValInt 2 m ∧ padicValInt 2 m ≤ 3 then 1 else 4`.
This holds unconditionally without any odd-squarefree hypothesis on `m^2 + 16`. -/
theorem simplest_quartic_fieldIndex_and_fieldPolyValGcd
    {K : Type*} [Field K] [NumberField K] {m : ℤ} (hm_pos : 0 < m) (hm3 : m ≠ 3)
    (hdeg : Module.finrank ℚ K = 4) {θ : 𝓞 K}
    (hroot : aeval θ (simplestQuarticPoly m) = 0) :
    fieldIndex K = (if Odd m then 2 else 1) ∧
    fieldPolyValGcd K = (if 1 ≤ padicValInt 2 m ∧ padicValInt 2 m ≤ 3 then 1 else 4) := by
  obtain ⟨_, hprim, hminZ, σ, u, hθu, hα, hσα⟩ :=
    isGalois_of_simplestQuarticPoly hm_pos hm3 hdeg hroot
  have ⟨hndvd3_I, hndvd3_i⟩ := not_three_dvd_simplestQuartic hdeg hroot
  have honly2_I : ∀ p : ℕ, p.Prime → p ∣ fieldIndex K → p = 2 := fun p hp hpd ↦ by
    have := lt_finrank_of_dvd_fieldIndex hp hpd; have := hp.two_le
    exact (by omega : p = 2 ∨ p = 3).resolve_right fun h3 ↦ hndvd3_I (h3 ▸ hpd)
  have honly2_i : ∀ p : ℕ, p.Prime → p ∣ fieldPolyValGcd K → p = 2 := fun p hp hpd ↦ by
    have : p ≤ 4 := le_of_not_gt fun hgt ↦
      not_prime_dvd_fieldPolyValGcd_of_finrank_lt hp (by omega) hpd
    have := hp.two_le
    interval_cases p <;> [rfl; exact absurd hpd hndvd3_i; exact absurd hp (by decide)]
  have hI_pow := eq_prime_pow_of_only_prime_dvd (fieldIndex_pos K) honly2_I
  have hi_pow := eq_prime_pow_of_only_prime_dvd (fieldPolyValGcd_pos K) honly2_i
  by_cases hodd : Odd m
  · have hv0 : padicValInt 2 m = 0 :=
      padicValInt.eq_zero_of_not_dvd fun h2 ↦ by obtain ⟨k, rfl⟩ := hodd; omega
    obtain ⟨hd2, hnd4, hv2_i⟩ := simplestQuartic_odd_case hodd hdeg hprim hminZ σ hθu hα hσα
    have hI_pos := (fieldIndex_pos K).ne'
    have h1 := (Nat.prime_two.dvd_iff_one_le_factorization hI_pos).mp hd2
    have h2 : ¬ 2 ≤ (fieldIndex K).factorization 2 :=
      mt (Nat.prime_two.pow_dvd_iff_le_factorization hI_pos).mpr hnd4
    simp only [hodd, ↓reduceIte, hv0, show ¬ (1 ≤ 0 ∧ 0 ≤ 3) by decide]
    exact ⟨by rw [hI_pow, show (fieldIndex K).factorization 2 = 1 by omega]; norm_num,
      by rw [hi_pow, hv2_i]; norm_num⟩
  · have hv_ge1 : 1 ≤ padicValInt 2 m :=
      (Nat.pow_dvd_iff_le_multiplicity (by decide) (Int.natAbs_ne_zero.mpr hm_pos.ne')).mp
        (by simpa using Int.natCast_dvd.mp (Int.not_odd_iff_even.mp hodd).two_dvd)
    by_cases hv3 : padicValInt 2 m ≤ 3
    · have hr1 := simplestQuartic_ncard_two_eq_one hm_pos hm3 hdeg hroot hv_ge1 hv3
      simp only [hodd, ↓reduceIte, hv_ge1, hv3, and_self]
      exact ⟨eq_one_of_forall_not_prime_dvd fun p hp hpd ↦
          not_prime_dvd_fieldIndex_of_ncard_eq_one Nat.prime_two hr1 (honly2_I p hp hpd ▸ hpd),
        eq_one_of_forall_not_prime_dvd fun p hp hpd ↦
          not_prime_dvd_fieldPolyValGcd_of_ncard_lt Nat.prime_two (hr1.trans_lt (by decide))
            (honly2_i p hp hpd ▸ hpd)⟩
    · have h16 : (16 : ℤ) ∣ m := by
        simpa using Int.ofNat_dvd_left.mpr ((Nat.pow_dvd_iff_le_multiplicity (by decide)
          (Int.natAbs_ne_zero.mpr hm_pos.ne')).mpr (show 4 ≤ padicValInt 2 m by omega))
      obtain ⟨hnd2_I, hv2_i⟩ := simplestQuartic_dvd16_case h16 hdeg σ hθu hα hσα
      simp only [hodd, ↓reduceIte, hv3, and_false]
      exact ⟨eq_one_of_forall_not_prime_dvd fun p hp hpd ↦ hnd2_I (honly2_I p hp hpd ▸ hpd),
        by rw [hi_pow, hv2_i]; norm_num⟩

/-! ### Lehmer's quintic fields -/

/-- Emma Lehmer's parametric quintic polynomial $h_m(X) \in \mathbb{Z}[X]$ defining the cyclic
quintic field $\mathbb{H}_m$. -/
def lehmerQuinticPoly (m : ℤ) : ℤ[X] :=
  X ^ 5 + C (m ^ 2) * X ^ 4 - C (2 * m ^ 3 + 6 * m ^ 2 + 10 * m + 10) * X ^ 3 +
    C (m ^ 4 + 5 * m ^ 3 + 11 * m ^ 2 + 15 * m + 5) * X ^ 2 +
    C (m ^ 3 + 4 * m ^ 2 + 10 * m + 10) * X + 1

/-- `lehmerQuinticPoly m` is monic. -/
theorem lehmerQuinticPoly_monic (m : ℤ) : (lehmerQuinticPoly m).Monic := by
  dsimp only [lehmerQuinticPoly]; monicity!

/-- `lehmerQuinticPoly m` has degree `5`. -/
theorem lehmerQuinticPoly_natDegree (m : ℤ) : (lehmerQuinticPoly m).natDegree = 5 := by
  dsimp only [lehmerQuinticPoly]; compute_degree!

private lemma lehmerQuinticPoly_eval₂ {R : Type*} [CommRing R] (f : ℤ →+* R) (m : ℤ) (x : R) :
    (lehmerQuinticPoly m).eval₂ f x = x ^ 5 + f m ^ 2 * x ^ 4 -
      (2 * f m ^ 3 + 6 * f m ^ 2 + 10 * f m + 10) * x ^ 3 +
      (f m ^ 4 + 5 * f m ^ 3 + 11 * f m ^ 2 + 15 * f m + 5) * x ^ 2 +
      (f m ^ 3 + 4 * f m ^ 2 + 10 * f m + 10) * x + 1 := by
  simp only [lehmerQuinticPoly, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    eval₂_one]; simp only [map_add, map_mul, map_pow, map_ofNat]
private lemma irreducible_lehmer_mod {p : ℕ} [Fact p.Prime] (m : ℤ)
    (hchk : lehmerCheckPred p (m : ZMod p)) :
    Irreducible ((lehmerQuinticPoly m).map (Int.castRingHom (ZMod p))) := by
  set r : ZMod p := (m : ZMod p); set c4 : ZMod p := r ^ 2
  set c3 : ZMod p := -(2 * r ^ 3 + 6 * r ^ 2 + 10 * r + 10)
  set c2 : ZMod p := r ^ 4 + 5 * r ^ 3 + 11 * r ^ 2 + 15 * r + 5
  set c1 : ZMod p := r ^ 3 + 4 * r ^ 2 + 10 * r + 10
  set f : (ZMod p)[X] := (lehmerQuinticPoly m).map (Int.castRingHom (ZMod p))
  have hfeq : f = X ^ 5 + C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + 1 := by
    simp only [f, lehmerQuinticPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
    simp only [Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      c4, c3, c2, c1, r, map_neg]; ring
  have hfm : f.Monic := (lehmerQuinticPoly_monic m).map _
  refine hfm.irreducible_of_degree_le_five_of_not_isRoot_of_not_quadratic_dvd
    (by rw [(lehmerQuinticPoly_monic m).natDegree_map, lehmerQuinticPoly_natDegree]; decide)
    (fun x ↦ by rw [hfeq, Polynomial.IsRoot.def]
                simpa only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one] using hchk.1 x)
    fun a b hdvd ↦ ?_
  let u := c4 - a; let v := c3 - a * u - b; let w := c2 - a * v - b * u
  let q : (ZMod p)[X] := X ^ 3 + C u * X ^ 2 + C v * X + C w
  let rem : (ZMod p)[X] := C (c1 - a * w - b * v) * X + C (1 - b * w)
  have hdiv : f = (X ^ 2 + C a * X + C b) * q + rem := by
    rw [hfeq]; simp only [q, rem, u, v, w, map_sub, map_mul, map_one]; ring
  have hrem0 : rem = 0 := by
    by_contra hne
    have : rem.natDegree ≤ 1 := by dsimp [rem]; compute_degree
    have : (X ^ 2 + C a * X + C b : (ZMod p)[X]).natDegree = 2 := by compute_degree!
    exact (by monicity! : (X ^ 2 + C a * X + C b : (ZMod p)[X]).Monic).not_dvd_of_natDegree_lt hne
      (by omega) ((dvd_add_right (dvd_mul_right _ q)).mp (hdiv ▸ hdvd))
  have h1 : c1 - a * w - b * v = 0 := by simpa [rem, coeff_one] using congrArg (·.coeff 1) hrem0
  have h0 : 1 - b * w = 0 := by simpa [rem] using congrArg (·.coeff 0) hrem0
  exact hchk.2 a b ⟨by linear_combination -h1, by linear_combination -h0⟩

/-- Lehmer's quintic polynomial `h_m(X)` is irreducible over `ℚ` for every integer `m`. -/
theorem irreducible_lehmerQuinticPoly_rat (m : ℤ) :
    Irreducible ((lehmerQuinticPoly m).map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    (lehmerQuinticPoly_monic m).isPrimitive).mp
    (Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
      (lehmerQuinticPoly m) (lehmerQuinticPoly_monic m)
      (irreducible_lehmer_mod m (lehmer_check_two _)))

private lemma isGalois_of_lehmerQuinticPoly {K : Type*} [Field K] [NumberField K]
    {m : ℤ} (hdeg : Module.finrank ℚ K = 5) {θ : 𝓞 K}
    (hroot : aeval θ (lehmerQuinticPoly m) = 0) : IsGalois ℚ K := by
  obtain ⟨hmin, hprim⟩ := minpoly_rat_and_adjoin_of_root (lehmerQuinticPoly_monic m)
    (irreducible_lehmerQuinticPoly_rat m) (by rw [lehmerQuinticPoly_natDegree, hdeg]) hroot
  set t : K := (θ : K); have hd : (minpoly ℚ t).natDegree = 5 := by
    rw [hmin, (lehmerQuinticPoly_monic m).natDegree_map, lehmerQuinticPoly_natDegree]
  have ht : t ^ 5 + (m : K) ^ 2 * t ^ 4 - (2 * (m : K) ^ 3 + 6 * (m : K) ^ 2 + 10 * (m : K) + 10) *
      t ^ 3 + ((m : K) ^ 4 + 5 * (m : K) ^ 3 + 11 * (m : K) ^ 2 + 15 * (m : K) + 5) * t ^ 2 +
      ((m : K) ^ 3 + 4 * (m : K) ^ 2 + 10 * (m : K) + 10) * t + 1 = 0 := by
    rw [Polynomial.aeval_def, lehmerQuinticPoly_eval₂] at hroot
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero, eq_intCast,
      map_intCast] using congrArg (algebraMap (𝓞 K) K) hroot
  set den : K := t ^ 2 - (m : K) * t - ((m : K) + 2)
  have hden0 : den ≠ 0 := by
    let g : ℚ[X] := X ^ 2 - C (m : ℚ) * X - C ((m : ℚ) + 2)
    simpa only [g, den, map_sub, map_mul, map_pow, map_add, aeval_X, aeval_C, eq_ratCast,
      Rat.cast_add, Rat.cast_intCast, Rat.cast_ofNat] using aeval_ne_zero_of_natDegree_lt (α := t)
      (g := g) (by dsimp [g]; monicity! : g.Monic).ne_zero (by rw [hd]; dsimp [g]; compute_degree!)
  obtain ⟨σ, hσ⟩ := algEquiv_of_root hprim
      (y := (((m : K) + 1) * t - ((m : K) ^ 2 + 3 * (m : K) + 3)) / den) (by
    rw [hmin, Polynomial.aeval_def, Polynomial.eval₂_map, lehmerQuinticPoly_eval₂,
      RingHom.comp_apply, Int.coe_castRingHom, map_intCast]; field_simp [hden0]
    let Q : K := t ^ 5 + ((m : K) ^ 4 + 5 * (m : K) ^ 3 + 13 * (m : K) ^ 2 + 15 * (m : K) + 10) *
      t ^ 4 + (-3 * (m : K) ^ 5 - 18 * (m : K) ^ 4 - 52 * (m : K) ^ 3 - 80 * (m : K) ^ 2 -
      70 * (m : K) - 25) * t ^ 3 + (3 * (m : K) ^ 6 + 20 * (m : K) ^ 5 + 59 * (m : K) ^ 4 +
      87 * (m : K) ^ 3 + 55 * (m : K) ^ 2 - 10 * (m : K) - 25) * t ^ 2 + (-(m : K) ^ 7 -
      6 * (m : K) ^ 6 - 9 * (m : K) ^ 5 + 29 * (m : K) ^ 4 + 145 * (m : K) ^ 3 +
      260 * (m : K) ^ 2 + 225 * (m : K) + 75) * t + (-(m : K) ^ 7 - 11 * (m : K) ^ 6 -
      54 * (m : K) ^ 5 - 152 * (m : K) ^ 4 - 262 * (m : K) ^ 3 - 273 * (m : K) ^ 2 -
      155 * (m : K) - 35)
    dsimp only [den]; linear_combination Q * ht)
  refine isGalois_of_aut_pow_ne_one hdeg σ fun d hdv hlt h1 ↦ ?_
  rw [((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdv).resolve_right hlt.ne, pow_one] at h1
  have hyt : (((m : K) + 1) * t - ((m : K) ^ 2 + 3 * (m : K) + 3)) / den = t := by
    rw [← hσ, h1]; rfl
  field_simp [hden0] at hyt
  let g : ℚ[X] := X ^ 3 - C (m : ℚ) * X ^ 2 - C (2 * (m : ℚ) + 3) * X +
    C ((m : ℚ) ^ 2 + 3 * (m : ℚ) + 3)
  apply aeval_ne_zero_of_natDegree_lt (by dsimp [g]; monicity! : g.Monic).ne_zero
    (by rw [hd]; dsimp [g]; compute_degree!)
  simp only [g, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast,
    Rat.cast_intCast, Rat.cast_ofNat]; dsimp only [den] at hyt; linear_combination -hyt
private lemma lehmerQuintic_ncard_five_of_mod_zero {K : Type*} [Field K] [NumberField K]
    {m : ℤ} (hm0 : m % 5 = 0) (hdeg : Module.finrank ℚ K = 5)
    {θ : 𝓞 K} (hroot : aeval θ (lehmerQuinticPoly m) = 0) :
    (primesOverNat K 5).ncard = 1 := by
  set k : ℤ := m / 5; have hm5 : m = 5 * k := by omega
  let g : ℤ[X] := (lehmerQuinticPoly m).comp (X - 1)
  have hx1d : (X - 1 : ℤ[X]).natDegree = 1 := by compute_degree!
  have hgd : g.natDegree = Module.finrank ℚ K := by
    rw [Polynomial.natDegree_comp, lehmerQuinticPoly_natDegree, hx1d, mul_one, hdeg]
  have h5 : g.map (Int.castRingHom (ZMod 5)) = X ^ 5 := by
    have hm0' : (m : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m 5).mpr ⟨k, hm5⟩
    have h0 : (5 : ZMod 5) = 0 ∧ (10 : ZMod 5) = 0 := by decide
    have h50 : (5 : (ZMod 5)[X]) = 0 := by rw [← map_ofNat C 5, h0.1, map_zero]
    rw [Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
    have hmap : (lehmerQuinticPoly m).map (Int.castRingHom (ZMod 5)) = X ^ 5 + 1 := by
      simp only [lehmerQuinticPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
      simp [hm0', h0.1, h0.2]
    rw [hmap, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
    linear_combination (-X ^ 4 + 2 * X ^ 3 - 2 * X ^ 2 + X) * h50
  refine ncard_primesOver_eq_one_of_eisenstein (by decide : Nat.Prime 5)
    ((lehmerQuinticPoly_monic m).comp (by monicity!) (by omega)) hgd
    (fun i hi ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by
      change Int.castRingHom (ZMod 5) (g.coeff i) = 0
      rw [← Polynomial.coeff_map, h5, coeff_X_pow]
      simp [show i ≠ 5 by rw [hgd, hdeg] at hi; omega]))
    (by rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, eval_sub, eval_X, eval_one,
          zero_sub, hm5, ← Polynomial.eval₂_id, lehmerQuinticPoly_eval₂]
        rintro ⟨t, ht⟩; simp only [RingHom.id_apply] at ht
        have : 5 * (125 * k ^ 4 + 150 * k ^ 3 + 70 * k ^ 2 + 15 * k) + 5 = 25 * t := by
          linear_combination ht
        omega)
    (by rw [Polynomial.aeval_comp, map_sub, aeval_X, map_one, add_sub_cancel_right, hroot])

/-- For any `m : ℤ` and a quintic number field `K` generated by a root `θ ∈ 𝓞 K` of Lehmer's
quintic `h_m(X)`:
- `fieldIndex K = 1`;
- `fieldPolyValGcd K = if m % 5 = 2 then 5 else 1`.
This holds unconditionally without any squarefreeness hypothesis at primes `p ≠ 5`. -/
theorem lehmer_quintic_fieldIndex_and_fieldPolyValGcd
    {K : Type*} [Field K] [NumberField K] {m : ℤ}
    (hdeg : Module.finrank ℚ K = 5) {θ : 𝓞 K}
    (hroot : aeval θ (lehmerQuinticPoly m) = 0) :
    fieldIndex K = 1 ∧ fieldPolyValGcd K = (if m % 5 = 2 then 5 else 1) := by
  have h5p : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; have : Fact (Nat.Prime 5) := ⟨h5p⟩
  have hdegf : (lehmerQuinticPoly m).natDegree = Module.finrank ℚ K := by
    rw [lehmerQuinticPoly_natDegree, hdeg]
  have hrz : ∀ (p : ℕ) [Fact p.Prime], lehmerCheckPred p (m : ZMod p) →
      (primesOverNat K p).ncard = 1 := fun p _ hc ↦
    (ncard_primesOver_eq_one_of_irreducible_zmod (lehmerQuinticPoly_monic m) hdegf
      (irreducible_lehmer_mod m hc) hroot).1
  have hr2 := hrz 2 (lehmer_check_two _); have hr3 := hrz 3 (lehmer_check_three _)
  have hni : ∀ {p : ℕ}, p.Prime → (primesOverNat K p).ncard = 1 → ¬ p ∣ fieldPolyValGcd K :=
    fun hp h1 ↦ not_prime_dvd_fieldPolyValGcd_of_ncard_lt hp (h1.trans_lt hp.one_lt)
  have honly5 : ∀ p : ℕ, p.Prime → p ∣ fieldPolyValGcd K → p = 5 := fun p hp hpd ↦ by
    have : p ≤ 5 := le_of_not_gt fun hgt ↦
      not_prime_dvd_fieldPolyValGcd_of_finrank_lt hp (by omega) hpd
    have := hp.two_le; interval_cases p <;>
      [exact absurd hpd (hni Nat.prime_two hr2); exact absurd hpd (hni Nat.prime_three hr3);
       exact absurd hp (by decide); rfl]
  refine ⟨eq_one_of_forall_not_prime_dvd fun p hp hpd ↦ by
    have : p < 5 := hdeg ▸ lt_finrank_of_dvd_fieldIndex hp hpd; have := hp.two_le
    interval_cases p <;>
      [exact not_prime_dvd_fieldIndex_of_ncard_eq_one Nat.prime_two hr2 hpd;
       exact not_prime_dvd_fieldIndex_of_ncard_eq_one Nat.prime_three hr3 hpd;
       exact absurd hp (by decide)], ?_⟩
  by_cases hm2 : m % 5 = 2
  · simp only [hm2, ↓reduceIte]; have : IsGalois ℚ K := isGalois_of_lehmerQuinticPoly hdeg hroot
    set k : ℤ := m / 5; have hm5 : m = 5 * k + 2 := by omega
    obtain ⟨r, hr⟩ := exists_padicInt_root_of_simple_mod (p := 5) (lehmerQuinticPoly m) 2 (by
      rw [hm5, ← Polynomial.eval₂_id, lehmerQuinticPoly_eval₂]
      exact ⟨500 * k ^ 4 + 950 * k ^ 3 + 760 * k ^ 2 + 280 * k + 37, by simp; ring⟩) (by
      rw [hm5]; simp only [lehmerQuinticPoly, derivative_add, derivative_sub, derivative_mul,
        derivative_C, derivative_pow, derivative_X, derivative_one, zero_mul, zero_add, mul_one,
        eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_zero]
      rintro ⟨t, ht⟩; norm_num at ht
      have : 5 * (500 * k ^ 4 + 725 * k ^ 3 + 430 * k ^ 2 + 74 * k - 8) + 2 = 5 * t := by
        linear_combination ht
      omega)
    have hr_ge2 : 2 ≤ (primesOverNat K 5).ncard := ncard_primesOver_ge_two_of_padic_root
      (lehmerQuinticPoly_monic m) (irreducible_lehmerQuinticPoly_rat m) hdegf
      (by rw [lehmerQuinticPoly_natDegree]; decide) hroot ⟨(r : ℚ_[5]), by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using
          congrArg (PadicInt.Coe.ringHom (p := 5)) hr⟩
    obtain ⟨P₀, hP₀⟩ := exists_mem_primesOver (K := K) h5p
    have hr5 : (primesOverNat K 5).ncard = 5 := by
      have hgal5 := hdeg ▸ galois_efr h5p hP₀
      rcases (Nat.dvd_prime h5p).mp ⟨_, by rw [mul_comm, hgal5]⟩ with h | h <;> omega
    rw [eq_prime_pow_of_only_prime_dvd (fieldPolyValGcd_pos K) honly5,
      factorization_fieldPolyValGcd_eq_of_card_eq_uniform h5p hr5 (fun P hP ↦
        show P.ramificationIdx ℤ * P.inertiaDeg ℤ = 1 by
          have := galois_efr h5p hP; rw [hr5, hdeg] at this; omega), pow_one]
  · simp only [hm2, ↓reduceIte]
    have hr5 : (primesOverNat K 5).ncard = 1 := by
      rcases (by omega : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 3 ∨ m % 5 = 4) with h0 | h134
      · exact lehmerQuintic_ncard_five_of_mod_zero h0 hdeg hroot
      · exact hrz 5 (lehmer_check_five _ (by
          rw [← ZMod.intCast_mod m 5]; rcases h134 with h | h | h <;> simp [h]))
    exact eq_one_of_forall_not_prime_dvd fun p hp hpd ↦ hni h5p hr5 (honly5 p hp hpd ▸ hpd)

private lemma exists_adjoinRoot_root {f : ℤ[X]} (hmon : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      Module.finrank ℚ K = f.natDegree ∧ aeval θ f = 0 := by
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  have : Fact (Irreducible fQ) := ⟨hirr⟩
  let K : Type := AdjoinRoot fQ
  have hfin : Module.finrank ℚ K = f.natDegree := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, hmon.natDegree_map]
  have hα_eval : f.eval₂ (algebraMap ℤ K) (AdjoinRoot.root fQ) = 0 := by
    rw [RingHom.ext_int (algebraMap ℤ K) ((AdjoinRoot.of fQ).comp (Int.castRingHom ℚ)),
      ← Polynomial.eval₂_map]
    exact AdjoinRoot.eval₂_root fQ
  let θ : 𝓞 K := ⟨AdjoinRoot.root fQ, ⟨f, hmon, hα_eval⟩⟩
  have hroot : aeval θ f = 0 := NumberField.RingOfIntegers.coe_injective (by
    simpa [θ, aeval_def] using (aeval_algebraMap_apply K θ f).symm.trans hα_eval)
  exact ⟨K, inferInstance, inferInstance, θ, hfin, hroot⟩

/-- Non-vacuity witness for `simplest_quartic_fieldIndex_and_fieldPolyValGcd` at `m = 1`,
where `K = ℚ[X]/(P_1(X))` is a cyclic quartic field with `I(K) = 2` and `i(K) = 4`. -/
theorem simplest_quartic_hypotheses_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      (0 : ℤ) < 1 ∧ (1 : ℤ) ≠ 3 ∧ Module.finrank ℚ K = 4 ∧
        aeval θ (simplestQuarticPoly 1) = 0 ∧ fieldIndex K = 2 ∧ fieldPolyValGcd K = 4 := by
  have hm_pos : (0 : ℤ) < 1 := by norm_num
  have hm3 : (1 : ℤ) ≠ 3 := by norm_num
  obtain ⟨K, hF, hNF, θ, hdeg, hroot⟩ := exists_adjoinRoot_root
    (simplestQuarticPoly_monic 1) (irreducible_simplestQuarticPoly_rat hm_pos hm3)
  rw [simplestQuarticPoly_natDegree] at hdeg
  obtain ⟨hI, hi⟩ := simplest_quartic_fieldIndex_and_fieldPolyValGcd hm_pos hm3 hdeg hroot
  have hv0 : padicValInt 2 (1 : ℤ) = 0 := padicValInt.one
  simp only [show Odd (1 : ℤ) by decide, ↓reduceIte, hv0,
    show ¬ (1 ≤ 0 ∧ 0 ≤ 3) by decide] at hI hi
  exact ⟨K, hF, hNF, θ, hm_pos, hm3, hdeg, hroot, hI, hi⟩

/-- Non-vacuity witness for `lehmer_quintic_fieldIndex_and_fieldPolyValGcd` at `m = 2`,
where `K = ℚ[X]/(h_2(X))` is a cyclic quintic field with `I(K) = 1` and `i(K) = 5`. -/
theorem lehmer_quintic_hypotheses_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      Module.finrank ℚ K = 5 ∧ aeval θ (lehmerQuinticPoly 2) = 0 ∧
        fieldIndex K = 1 ∧ fieldPolyValGcd K = 5 := by
  obtain ⟨K, hF, hNF, θ, hdeg, hroot⟩ := exists_adjoinRoot_root
    (lehmerQuinticPoly_monic 2) (irreducible_lehmerQuinticPoly_rat 2)
  rw [lehmerQuinticPoly_natDegree] at hdeg
  obtain ⟨hI, hi⟩ := lehmer_quintic_fieldIndex_and_fieldPolyValGcd hdeg hroot
  simp only [show (2 : ℤ) % 5 = 2 by decide, ↓reduceIte] at hI hi
  exact ⟨K, hF, hNF, θ, hdeg, hroot, hI, hi⟩

end Papers.arxiv_1801_02231
