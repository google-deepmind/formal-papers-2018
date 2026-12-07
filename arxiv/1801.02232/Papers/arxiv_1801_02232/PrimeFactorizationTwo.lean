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

public import Papers.arxiv_1801_02232.IntegralBasis

import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind

/-!
# Even-Parameter Prime Factorization of $2$ in Simplest Quartic Fields

This module proves Theorem 2.1, Part 3 (Cases 1–4) of Mohammed Seddik, *Index, Prime
Ideal Factorization in simplest Quartic Fields and counting their discriminants*
(`arXiv:1801.02232v2`), giving the explicit prime ideal factorization of
$2\mathcal{O}_{\mathbb{K}_m}$ when $m$ is even, together with compiling non-integrality
counterexamples and repaired factorizations for $v_2(m) = 3$ and $v_2(m) \ge 4$.

## Main declarations

- **Even-parameter prime factorization of $2$ (`namespace Papers.arxiv_1801_02232`)**:
  - `twoModFourPaperGen`, `theorem1_part3_v2_eq_one`: for $v_2(m) = 1$,
    $2\mathcal{O}_{\mathbb{K}_m} =
    \langle 2, (m \theta^3 + 10 \theta^2 - m \theta + 6)/4 \rangle^2$.
  - `theorem1_part3_v2_eq_two`: for $v_2(m) = 2$,
    $2\mathcal{O}_{\mathbb{K}_m} = \langle 2, (1 + \theta + \theta^2 + \theta^3)/4 \rangle^4$.
  - `paperGenV2EqThree`, `not_isIntegral_paperGenV2EqThree`,
    `not_isIntegral_paperGenV2EqThree_eight`, `span_paperGenV2EqThree_sq_ne`,
    `span_paperGenV2EqThree_sq_ne_eight`, `theorem1_part3_v2_eq_three`: for $v_2(m) = 3$, the
    source generator is not integral over $\mathbb{Z}$ and its fractional-ideal square does not
    equal $2\mathcal{O}_{\mathbb{K}_m}$ (disproved at $m = 8$), and the repaired factorization is
    $2\mathcal{O}_{\mathbb{K}_m} = \langle 2, 1 + \theta \rangle^2$.
  - `paperGenV2GeFour`, `not_isIntegral_paperGenV2GeFour`,
    `not_isIntegral_paperGenV2GeFour_sixteen`, `span_paperGenV2GeFour_mul_ne`,
    `span_paperGenV2GeFour_mul_ne_sixteen`, `repairedGenV2GeFour`,
    `theorem1_part3_v2_ge_four`: for $v_2(m) \ge 4$, the second source generator
    $(5 + 7\theta + \theta^3)/4$ is not integral over $\mathbb{Z}$ and the literal fractional-ideal
    product does not equal $2\mathcal{O}_{\mathbb{K}_m}$ (disproved at $m = 16$), and the repaired
    factorization is
    $2\mathcal{O}_{\mathbb{K}_m} =
    \langle 2, (2 + 7\theta + \theta^3)/4 \rangle^2
    \langle 2, (6 + 7\theta + \theta^3)/4 \rangle^2$.

## Source correspondence

- Theorem 2.1, Part 3 (1)–(4): `theorem1_part3_v2_eq_one`, `theorem1_part3_v2_eq_two`,
  `theorem1_part3_v2_eq_three`, `theorem1_part3_v2_ge_four`.

## Formalization notes

In `arXiv:1801.02232v2`, Theorem 2.1, Part 3:
- Case 3 ($v_2(m) = 3$) writes the generator
  $((m^3 + 25m + 4)\theta^3 + (5m^2 + 168)\theta^2 - (m^3 + 21m - 56)\theta - m^2 + 8)/16$, which
  is not an algebraic integer in $\mathbb{K}_m$ and whose $\mathcal{O}_{\mathbb{K}_m}$-fractional
  ideal square does not equal $2\mathcal{O}_{\mathbb{K}_m}$ (explicitly disproved for all $8 \mid m$
  and at $m = 8$); the repaired factorization is $\langle 2, 1 + \theta \rangle^2$.
- Case 4 ($v_2(m) \ge 4$) writes $\langle 2, (5 + 7\theta + \theta^3)/4 \rangle$ as the second prime
  factor, which is not integral over $\mathbb{Z}$ and whose $\mathcal{O}_{\mathbb{K}_m}$-fractional
  ideal product does not equal $2\mathcal{O}_{\mathbb{K}_m}$ (disproved for all $8 \mid m$ and at
  $m = 16$); the repaired second factor is $\langle 2, (6 + 7\theta + \theta^3)/4 \rangle$.
-/

@[expose] public section

open scoped NumberField
open NumberField Polynomial Ideal UniqueFactorizationMonoid

namespace Papers.arxiv_1801_02232

/-! ### Even Parameter Case: Prime Ideal Factorization of $2$ via Kummer–Dedekind -/

section EvenCase

private lemma ideal_span_two_eq_map_int {K : Type*} [Field K] :
    Ideal.span {(2 : 𝓞 K)} = (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ (𝓞 K)) := by
  rw [Ideal.map_span, Set.image_singleton, algebraMap_int_eq, map_ofNat]

private lemma ideal_span_two_ne_bot {K : Type*} [Field K] [NumberField K] :
    Ideal.span {(2 : 𝓞 K)} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  norm_num

private lemma ideal_span_two_eq_pow_of_monicFactorsMod_singleton {K : Type*} [Field K]
    [NumberField K] {η : 𝓞 K} (hexp : ¬ 2 ∣ NumberField.RingOfIntegers.exponent η) {Q : ℤ[X]}
    (hQirr : Irreducible (Q.map (Int.castRingHom (ZMod 2))))
    (hQmon : (Q.map (Int.castRingHom (ZMod 2))).Monic) {e : ℕ}
    (hfact : (minpoly ℤ η).map (Int.castRingHom (ZMod 2)) =
      (Q.map (Int.castRingHom (ZMod 2))) ^ e) :
    let P := Ideal.span {(2 : 𝓞 K), aeval η Q}
    Ideal.span {(2 : 𝓞 K)} = P ^ e ∧ P.IsMaximal ∧ P.IsPrime ∧ P ≠ ⊥ ∧
      P.LiesOver (Ideal.span {(2 : ℤ)}) ∧ P.inertiaDeg ℤ =
        (Q.map (Int.castRingHom (ZMod 2))).natDegree ∧ P.ramificationIdx ℤ = e := by
  classical
  intro P
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2max : (Ideal.span {(2 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  let q : (ZMod 2)[X] := Q.map (Int.castRingHom (ZMod 2))
  have hnorm_fac : normalizedFactors ((minpoly ℤ η).map (Int.castRingHom (ZMod 2))) =
      Multiset.replicate e q := by
    rw [hfact, normalizedFactors_pow, normalizedFactors_irreducible hQirr, hQmon.normalize_eq_self,
      Multiset.nsmul_singleton]
  have hq_mem : q ∈ NumberField.RingOfIntegers.monicFactorsMod η 2 := by
    change q ∈ (normalizedFactors _).toFinset
    rw [Multiset.mem_toFinset, hnorm_fac, Multiset.mem_replicate]
    refine ⟨?_, rfl⟩
    intro he0
    have h0 := congrArg natDegree hfact
    have hpos : 0 < (minpoly ℤ η).natDegree :=
      natDegree_pos_iff_degree_pos.mpr (minpoly.degree_pos η.isIntegral)
    rw [he0, pow_zero, natDegree_one] at h0
    rw [← (minpoly.monic η.isIntegral).natDegree_map (Int.castRingHom (ZMod 2))] at hpos
    omega
  let equiv := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp
  have hP_eq : ((equiv.symm ⟨q, hq_mem⟩ : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)) :
      Ideal (𝓞 K)) = P :=
    NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hexp hq_mem
  have hP_prop := (equiv.symm ⟨q, hq_mem⟩).prop
  have hP_prime : P.IsPrime := hP_eq ▸ hP_prop.1
  have hP_lies : P.LiesOver (Ideal.span {(2 : ℤ)}) := hP_eq ▸ hP_prop.2
  have hP_ne : P ≠ ⊥ := hP_eq ▸ Ideal.ne_bot_of_mem_primesOver (by simp) hP_prop
  have hP_max : P.IsMaximal := hP_prime.isMaximal hP_ne
  have hP_inertia : P.inertiaDeg ℤ = q.natDegree := by
    rw [← hP_eq]
    exact NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply hexp hq_mem
  have hP_ram : P.ramificationIdx ℤ = e := by
    rw [← hP_eq,
      NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply hexp hq_mem]
    rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hQirr,
      hQmon.normalize_eq_self, hnorm_fac, Multiset.count_replicate, ite_eq_left_iff]
    intro hne; exact absurd rfl hne
  let I : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K)}
  have hI_map : I = (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ (𝓞 K)) := ideal_span_two_eq_map_int
  have hI_ne : I ≠ ⊥ := ideal_span_two_ne_bot
  have hfinset : (normalizedFactors I).toFinset = {P} := by
    ext J
    rw [Multiset.mem_toFinset, Finset.mem_singleton, hI_map,
      ← Ideal.mem_primesOver_iff_mem_normalizedFactors (𝓞 K) (by simp)]
    constructor
    · intro hJ
      have hJe : (equiv ⟨J, hJ⟩ : (ZMod 2)[X]) = q := by
        have hmem := (equiv ⟨J, hJ⟩).2
        change (equiv ⟨J, hJ⟩ : (ZMod 2)[X]) ∈ (normalizedFactors _).toFinset at hmem
        rw [Multiset.mem_toFinset, hnorm_fac, Multiset.mem_replicate] at hmem
        exact hmem.2
      have hJsub : (⟨J, hJ⟩ : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)) =
          equiv.symm ⟨q, hq_mem⟩ :=
        equiv.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext hJe)
      exact (congrArg Subtype.val hJsub).trans hP_eq
    · rintro rfl
      exact hP_eq ▸ hP_prop
  have hcount : (normalizedFactors I).count P = e := by
    rw [hI_map]
    have hc := IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      (Ideal.span {(2 : ℤ)}) P (hI_map ▸ hI_ne)
    rw [← hc, hP_ram]
  have hprod : I = P ^ e := by
    calc I = (normalizedFactors I).prod := (Ideal.prod_normalizedFactors_eq_self hI_ne).symm
      _ = ∏ J ∈ (normalizedFactors I).toFinset, J ^ (normalizedFactors I).count J :=
          Finset.prod_multiset_count (normalizedFactors I)
      _ = P ^ e := by rw [hfinset, Finset.prod_singleton, hcount]
  exact ⟨hprod, hP_max, hP_prime, hP_ne, hP_lies, hP_inertia, hP_ram⟩

private lemma ideal_span_two_eq_prod_of_monicFactorsMod_pair {K : Type*} [Field K]
    [NumberField K] {η : 𝓞 K} (hexp : ¬ 2 ∣ NumberField.RingOfIntegers.exponent η) {Q₁ Q₂ : ℤ[X]}
    (hQ₁irr : Irreducible (Q₁.map (Int.castRingHom (ZMod 2))))
    (hQ₂irr : Irreducible (Q₂.map (Int.castRingHom (ZMod 2))))
    (hQ₁mon : (Q₁.map (Int.castRingHom (ZMod 2))).Monic)
    (hQ₂mon : (Q₂.map (Int.castRingHom (ZMod 2))).Monic)
    (hQne : Q₁.map (Int.castRingHom (ZMod 2)) ≠ Q₂.map (Int.castRingHom (ZMod 2))) {e₁ e₂ : ℕ}
    (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hfact : (minpoly ℤ η).map (Int.castRingHom (ZMod 2)) =
      (Q₁.map (Int.castRingHom (ZMod 2))) ^ e₁ * (Q₂.map (Int.castRingHom (ZMod 2))) ^ e₂) :
    let P₁ := Ideal.span {(2 : 𝓞 K), aeval η Q₁}
    let P₂ := Ideal.span {(2 : 𝓞 K), aeval η Q₂}
    Ideal.span {(2 : 𝓞 K)} = P₁ ^ e₁ * P₂ ^ e₂ ∧ P₁ ≠ P₂ ∧
      P₁.IsMaximal ∧ P₂.IsMaximal ∧ P₁.IsPrime ∧ P₂.IsPrime ∧ P₁ ≠ ⊥ ∧ P₂ ≠ ⊥ ∧
      P₁.LiesOver (Ideal.span {(2 : ℤ)}) ∧ P₂.LiesOver (Ideal.span {(2 : ℤ)}) ∧
      P₁.inertiaDeg ℤ = (Q₁.map (Int.castRingHom (ZMod 2))).natDegree ∧
      P₂.inertiaDeg ℤ = (Q₂.map (Int.castRingHom (ZMod 2))).natDegree ∧
      P₁.ramificationIdx ℤ = e₁ ∧ P₂.ramificationIdx ℤ = e₂ := by
  classical
  intro P₁ P₂
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2max : (Ideal.span {(2 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  let q₁ : (ZMod 2)[X] := Q₁.map (Int.castRingHom (ZMod 2))
  let q₂ : (ZMod 2)[X] := Q₂.map (Int.castRingHom (ZMod 2))
  have hnorm_fac : normalizedFactors ((minpoly ℤ η).map (Int.castRingHom (ZMod 2))) =
      Multiset.replicate e₁ q₁ + Multiset.replicate e₂ q₂ := by
    rw [hfact, normalizedFactors_mul (pow_ne_zero e₁ hQ₁irr.ne_zero)
        (pow_ne_zero e₂ hQ₂irr.ne_zero),
      normalizedFactors_pow, normalizedFactors_pow, normalizedFactors_irreducible hQ₁irr,
      normalizedFactors_irreducible hQ₂irr, hQ₁mon.normalize_eq_self, hQ₂mon.normalize_eq_self,
      Multiset.nsmul_singleton, Multiset.nsmul_singleton]
  have hq₁_mem : q₁ ∈ NumberField.RingOfIntegers.monicFactorsMod η 2 := by
    change q₁ ∈ (normalizedFactors _).toFinset
    rw [Multiset.mem_toFinset, hnorm_fac, Multiset.mem_add]
    exact Or.inl (Multiset.mem_replicate.mpr ⟨he₁.ne', rfl⟩)
  have hq₂_mem : q₂ ∈ NumberField.RingOfIntegers.monicFactorsMod η 2 := by
    change q₂ ∈ (normalizedFactors _).toFinset
    rw [Multiset.mem_toFinset, hnorm_fac, Multiset.mem_add]
    exact Or.inr (Multiset.mem_replicate.mpr ⟨he₂.ne', rfl⟩)
  let equiv := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp
  have hP₁_eq : ((equiv.symm ⟨q₁, hq₁_mem⟩ : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)) :
      Ideal (𝓞 K)) = P₁ :=
    NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hexp hq₁_mem
  have hP₂_eq : ((equiv.symm ⟨q₂, hq₂_mem⟩ : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)) :
      Ideal (𝓞 K)) = P₂ :=
    NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hexp hq₂_mem
  have hP_ne12 : P₁ ≠ P₂ := by
    intro h
    have hsub : (equiv.symm ⟨q₁, hq₁_mem⟩ : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)) =
        equiv.symm ⟨q₂, hq₂_mem⟩ :=
      Subtype.ext (hP₁_eq.trans (h.trans hP₂_eq.symm))
    have hqeq := congrArg Subtype.val (equiv.symm.injective hsub)
    exact hQne hqeq
  have hP₁_prop := (equiv.symm ⟨q₁, hq₁_mem⟩).prop
  have hP₂_prop := (equiv.symm ⟨q₂, hq₂_mem⟩).prop
  have hP₁_prime : P₁.IsPrime := hP₁_eq ▸ hP₁_prop.1
  have hP₂_prime : P₂.IsPrime := hP₂_eq ▸ hP₂_prop.1
  have hP₁_lies : P₁.LiesOver (Ideal.span {(2 : ℤ)}) := hP₁_eq ▸ hP₁_prop.2
  have hP₂_lies : P₂.LiesOver (Ideal.span {(2 : ℤ)}) := hP₂_eq ▸ hP₂_prop.2
  have hP₁_ne : P₁ ≠ ⊥ := hP₁_eq ▸ Ideal.ne_bot_of_mem_primesOver (by simp) hP₁_prop
  have hP₂_ne : P₂ ≠ ⊥ := hP₂_eq ▸ Ideal.ne_bot_of_mem_primesOver (by simp) hP₂_prop
  have hP₁_max : P₁.IsMaximal := hP₁_prime.isMaximal hP₁_ne
  have hP₂_max : P₂.IsMaximal := hP₂_prime.isMaximal hP₂_ne
  have hP₁_inertia : P₁.inertiaDeg ℤ = q₁.natDegree := by
    rw [← hP₁_eq]
    exact NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply hexp hq₁_mem
  have hP₂_inertia : P₂.inertiaDeg ℤ = q₂.natDegree := by
    rw [← hP₂_eq]
    exact NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply hexp hq₂_mem
  have hP₁_ram : P₁.ramificationIdx ℤ = e₁ := by
    rw [← hP₁_eq,
      NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply hexp hq₁_mem]
    rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hQ₁irr,
      hQ₁mon.normalize_eq_self, hnorm_fac, Multiset.count_add, Multiset.count_replicate,
      Multiset.count_replicate]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hQne), add_zero]
  have hP₂_ram : P₂.ramificationIdx ℤ = e₂ := by
    rw [← hP₂_eq,
      NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply hexp hq₂_mem]
    rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hQ₂irr,
      hQ₂mon.normalize_eq_self, hnorm_fac, Multiset.count_add, Multiset.count_replicate,
      Multiset.count_replicate]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hQne),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
  let I : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K)}
  have hI_map : I = (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ (𝓞 K)) := ideal_span_two_eq_map_int
  have hI_ne : I ≠ ⊥ := ideal_span_two_ne_bot
  have hfinset : (normalizedFactors I).toFinset = {P₁, P₂} := by
    ext J
    rw [Multiset.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, hI_map,
      ← Ideal.mem_primesOver_iff_mem_normalizedFactors (𝓞 K) (by simp)]
    constructor
    · intro hJ
      have hmem := (equiv ⟨J, hJ⟩).2
      change (equiv ⟨J, hJ⟩ : (ZMod 2)[X]) ∈ (normalizedFactors _).toFinset at hmem
      rw [Multiset.mem_toFinset, hnorm_fac, Multiset.mem_add,
        Multiset.mem_replicate, Multiset.mem_replicate] at hmem
      rcases hmem with ⟨_, hq⟩ | ⟨_, hq⟩
      · left
        have hJsub : (⟨J, hJ⟩ : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)) =
            equiv.symm ⟨q₁, hq₁_mem⟩ :=
          equiv.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext hq)
        exact (congrArg Subtype.val hJsub).trans hP₁_eq
      · right
        have hJsub : (⟨J, hJ⟩ : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)) =
            equiv.symm ⟨q₂, hq₂_mem⟩ :=
          equiv.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext hq)
        exact (congrArg Subtype.val hJsub).trans hP₂_eq
    · rintro (rfl | rfl)
      · exact hP₁_eq ▸ hP₁_prop
      · exact hP₂_eq ▸ hP₂_prop
  have hcount₁ : (normalizedFactors I).count P₁ = e₁ := by
    rw [hI_map]
    exact (IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      (Ideal.span {(2 : ℤ)}) P₁ (hI_map ▸ hI_ne)).symm.trans hP₁_ram
  have hcount₂ : (normalizedFactors I).count P₂ = e₂ := by
    rw [hI_map]
    exact (IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      (Ideal.span {(2 : ℤ)}) P₂ (hI_map ▸ hI_ne)).symm.trans hP₂_ram
  have hprod : I = P₁ ^ e₁ * P₂ ^ e₂ := by
    calc I = (normalizedFactors I).prod := (Ideal.prod_normalizedFactors_eq_self hI_ne).symm
      _ = ∏ J ∈ (normalizedFactors I).toFinset, J ^ (normalizedFactors I).count J :=
          Finset.prod_multiset_count (normalizedFactors I)
      _ = P₁ ^ e₁ * P₂ ^ e₂ := by
          rw [hfinset, Finset.prod_pair hP_ne12, hcount₁, hcount₂]
  exact ⟨hprod, hP_ne12, hP₁_max, hP₂_max, hP₁_prime, hP₂_prime, hP₁_ne, hP₂_ne, hP₁_lies,
    hP₂_lies, hP₁_inertia, hP₂_inertia, hP₁_ram, hP₂_ram⟩

/-! #### Case 3.1: $v_2(m) = 1$ ($m \equiv 2 \pmod 4$) -/

/-- The paper's generator `(m * θ^3 + 10 * θ^2 - m * θ + 6) / 4` for `v_2(m) = 1`. -/
def twoModFourPaperGen (m : ℕ) {K : Type*} [Field K] (θ : K) : K :=
  ((m : K) * θ ^ 3 + 10 * θ ^ 2 - (m : K) * θ + 6) / 4

/-- Definitional formula for `twoModFourPaperGen`. -/
theorem twoModFourPaperGen_def (m : ℕ) {K : Type*} [Field K] (θ : K) :
    twoModFourPaperGen m θ = ((m : K) * θ ^ 3 + 10 * θ ^ 2 - (m : K) * θ + 6) / 4 :=
  rfl

/-- `twoModFourPaperGen m θ` is integral over `ℤ` when `m % 4 = 2`. -/
theorem isIntegral_twoModFourPaperGen {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : m % 4 = 2) {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    IsIntegral ℤ (twoModFourPaperGen m θ) := by
  obtain ⟨k, hmk⟩ : ∃ k : ℤ, (m : ℤ) = 2 * k := ⟨(m / 2 : ℕ), by omega⟩
  have hmK : (m : K) = 2 * (k : K) := by exact_mod_cast hmk
  let w := twoModFourBasisVecs θ
  have heq : twoModFourPaperGen m θ =
      (-1 : ℤ) • w 0 + (-k : ℤ) • w 1 + (5 : ℤ) • w 2 + k • w 3 := by
    simp only [twoModFourPaperGen_def, w, twoModFourBasisVecs_zero, twoModFourBasisVecs_one,
      twoModFourBasisVecs_two, twoModFourBasisVecs_three, zsmul_eq_mul]
    push_cast
    rw [hmK]
    ring
  rw [heq]
  have hw := isIntegral_twoModFourBasisVecs (by omega : m % 2 = 0) hroot
  exact (((((hw 0).zsmul (-1)).add ((hw 1).zsmul (-k))).add ((hw 2).zsmul 5)).add
    ((hw 3).zsmul k))

/-- Package `twoModFourPaperGen m θ` as an element of `𝓞 K` when `m % 4 = 2`. -/
noncomputable def twoModFourPaperGenInt {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : m % 4 = 2) {θ : K} (hroot : aeval θ (ratPoly m) = 0) : 𝓞 K :=
  ⟨twoModFourPaperGen m θ, isIntegral_twoModFourPaperGen hm hroot⟩

@[simp]
theorem coe_twoModFourPaperGenInt {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : m % 4 = 2)
    {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    ((twoModFourPaperGenInt hm hroot : 𝓞 K) : K) = twoModFourPaperGen m θ :=
  rfl

/-- For an admissible parameter `m` with `m % 4 = 2` (`m.factorization 2 = 1`),
`2 * 𝓞 K = ⟨2, (m θ^3 + 10 θ^2 - m θ + 6) / 4⟩ ^ 2` where the factor is a prime (maximal) ideal of
inertia degree `2` and ramification index `2`. -/
theorem theorem1_part3_v2_eq_one {K : Type*} [Field K] [NumberField K] {m : ℕ} (hm : IsParam m)
    (hm4 : m % 4 = 2) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    let P := Ideal.span {(2 : 𝓞 K), twoModFourPaperGenInt hm4 hroot}
    Ideal.span {(2 : 𝓞 K)} = P ^ 2 ∧ P.IsMaximal ∧ P.IsPrime ∧ P ≠ ⊥ ∧
      P.LiesOver (Ideal.span {(2 : ℤ)}) ∧ P.inertiaDeg ℤ = 2 ∧ P.ramificationIdx ℤ = 2 := by
  intro P
  have hm2 : m % 2 = 0 := by omega
  let η := twoModFourEtaInt hm2 hroot
  have hexp : ¬ 2 ∣ NumberField.RingOfIntegers.exponent η :=
    not_two_dvd_exponent_twoModFourEta hm.pos hm.ne_three hm4 hroot hgen
  obtain ⟨q, hmq⟩ : ∃ q : ℤ, (m : ℤ) = 4 * q + 2 := ⟨((m - 2) / 4 : ℕ), by omega⟩
  let k : ℤ := 2 * q + 1
  have hmk : (m : ℤ) = 2 * k := by dsimp [k]; omega
  have hmin : minpoly ℤ η = twoModFourEtaPoly k :=
    minpoly_twoModFourEtaInt hm.pos hm.ne_three hm2 hmk hroot hgen
  let Q : ℤ[X] := X ^ 2 + X + 1
  have hQ_map : Q.map (Int.castRingHom (ZMod 2)) = X ^ 2 + X + 1 := by
    simp [Q]
  have hfact : (minpoly ℤ η).map (Int.castRingHom (ZMod 2)) =
      (Q.map (Int.castRingHom (ZMod 2))) ^ 2 := by
    rw [hmin, hQ_map, twoModFourEtaPoly_def]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_one]
    simp only [eq_intCast]
    have hc3 : ((-8 - 2 * k - 2 * k ^ 2 : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨-4 - k - k ^ 2, by ring⟩
    have hc2 : ((14 + 5 * k ^ 2 : ℤ) : ZMod 2) = 1 := by
      rw [← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨9 + 10 * q + 10 * q ^ 2, by dsimp [k]; ring⟩
    have hc1 : ((-8 + 2 * k - 2 * k ^ 2 : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨-4 + k - k ^ 2, by ring⟩
    rw [hc3, hc2, hc1]
    simp only [C_0, C_1, zero_mul, one_mul, add_zero]
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      rw [← C_ofNat, show (2 : ZMod 2) = 0 by decide, C_0]
    linear_combination -(X ^ 3 + X ^ 2 + X) * h2
  have hQirr : Irreducible (Q.map (Int.castRingHom (ZMod 2))) := by
    rw [hQ_map]; exact irreducible_X_sq_add_X_add_one_zmod_two
  have hQmon : (Q.map (Int.castRingHom (ZMod 2))).Monic := by
    rw [hQ_map]; monicity!
  obtain ⟨hfac, hmax, hpr, hne, hlie, hinert, hram⟩ :=
    ideal_span_two_eq_pow_of_monicFactorsMod_singleton hexp hQirr hQmon hfact
  let P₀ := Ideal.span {(2 : 𝓞 K), aeval η Q}
  have hP_eq : P = P₀ := by
    let w := twoModFourBasisVecs θ
    have hw := isIntegral_twoModFourBasisVecs hm2 hroot
    let wInt : Fin 4 → 𝓞 K := fun i ↦ ⟨w i, hw i⟩
    let r₁ : 𝓞 K := (-11 - 12 * q - 6 * q ^ 2 : ℤ) • wInt 0 +
      (-9 - 22 * q - 20 * q ^ 2 - 8 * q ^ 3 : ℤ) • wInt 1 +
      (18 + 20 * q + 10 * q ^ 2 : ℤ) • wInt 2 +
      (12 + 23 * q + 20 * q ^ 2 + 8 * q ^ 3 : ℤ) • wInt 3
    let r₂ : 𝓞 K := (-7 - 9 * q - 6 * q ^ 2 : ℤ) • wInt 0 +
      (-6 - 16 * q - 16 * q ^ 2 - 8 * q ^ 3 : ℤ) • wInt 1 +
      (11 + 15 * q + 10 * q ^ 2 : ℤ) • wInt 2 +
      (7 + 17 * q + 16 * q ^ 2 + 8 * q ^ 3 : ℤ) • wInt 3
    have hmK : (m : K) = 4 * (q : K) + 2 := by exact_mod_cast hmq
    have h4 := theta_pow_four hroot
    have h5 := theta_pow_five hroot
    have haev : (aeval η Q : K) = aeval (η : K) Q := by
      have h := aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 K) K) η Q
      exact h.symm
    have hwInt : ∀ i : Fin 4, algebraMap (𝓞 K) K (wInt i) = w i := fun _ ↦ rfl
    have hq_val : aeval (η : K) Q = (η : K) ^ 2 + (η : K) + 1 := by
      simp [Q]
    have hg_eq : twoModFourPaperGenInt hm4 hroot = wInt 2 * aeval η Q - 2 * r₁ := by
      apply _root_.NumberField.RingOfIntegers.coe_injective
      simp only [map_sub, map_mul, map_ofNat]
      change (twoModFourPaperGenInt hm4 hroot : K) =
        algebraMap (𝓞 K) K (wInt 2) * (aeval η Q : K) - 2 * algebraMap (𝓞 K) K r₁
      rw [coe_twoModFourPaperGenInt, twoModFourPaperGen_def, haev, hq_val, coe_twoModFourEtaInt,
        twoModFourEta_def]
      have hr₁K : algebraMap (𝓞 K) K r₁ =
          ((-11 - 12 * q - 6 * q ^ 2 : ℤ) : K) * w 0 +
            ((-9 - 22 * q - 20 * q ^ 2 - 8 * q ^ 3 : ℤ) : K) * w 1 +
            ((18 + 20 * q + 10 * q ^ 2 : ℤ) : K) * w 2 +
            ((12 + 23 * q + 20 * q ^ 2 + 8 * q ^ 3 : ℤ) : K) * w 3 := by
        simp only [r₁, map_add, map_zsmul, hwInt]
        simp only [zsmul_eq_mul]
      rw [hr₁K, hwInt 2]
      simp only [w, twoModFourBasisVecs_zero, twoModFourBasisVecs_one,
        twoModFourBasisVecs_two, twoModFourBasisVecs_three]
      push_cast
      rw [show ((1 + θ ^ 2) / 2) * (((1 + 2 * θ + θ ^ 2) / 2) ^ 2 + (1 + 2 * θ + θ ^ 2) / 2 + 1) =
          (7 + 8 * θ + 15 * θ ^ 2 + 12 * θ ^ 3 + 9 * θ ^ 4 + 4 * θ ^ 5 + θ ^ 6) / 8 by ring,
        theta_pow_six hroot, h5, h4, hmK]
      ring
    have hp_eq : aeval η Q = η * twoModFourPaperGenInt hm4 hroot - 2 * r₂ := by
      apply _root_.NumberField.RingOfIntegers.coe_injective
      simp only [map_sub, map_mul, map_ofNat]
      change (aeval η Q : K) =
        (η : K) * (twoModFourPaperGenInt hm4 hroot : K) - 2 * algebraMap (𝓞 K) K r₂
      rw [haev, hq_val, coe_twoModFourEtaInt, twoModFourEta_def, coe_twoModFourPaperGenInt,
        twoModFourPaperGen_def]
      have hr₂K : algebraMap (𝓞 K) K r₂ =
          ((-7 - 9 * q - 6 * q ^ 2 : ℤ) : K) * w 0 +
            ((-6 - 16 * q - 16 * q ^ 2 - 8 * q ^ 3 : ℤ) : K) * w 1 +
            ((11 + 15 * q + 10 * q ^ 2 : ℤ) : K) * w 2 +
            ((7 + 17 * q + 16 * q ^ 2 + 8 * q ^ 3 : ℤ) : K) * w 3 := by
        simp only [r₂, map_add, map_zsmul, hwInt]
        simp only [zsmul_eq_mul]
      rw [hr₂K]
      simp only [w, twoModFourBasisVecs_zero, twoModFourBasisVecs_one,
        twoModFourBasisVecs_two, twoModFourBasisVecs_three]
      push_cast
      rw [show ((1 + 2 * θ + θ ^ 2) / 2) ^ 2 + (1 + 2 * θ + θ ^ 2) / 2 + 1 =
          (7 + 8 * θ + 8 * θ ^ 2 + 4 * θ ^ 3 + θ ^ 4) / 4 by ring,
        show ((1 + 2 * θ + θ ^ 2) / 2) *
          (((m : K) * θ ^ 3 + 10 * θ ^ 2 - (m : K) * θ + 6) / 4) =
          (6 + (12 - (m : K)) * θ + (16 - 2 * (m : K)) * θ ^ 2 + 20 * θ ^ 3 +
            (10 + 2 * (m : K)) * θ ^ 4 + (m : K) * θ ^ 5) / 8 by ring,
        h5, h4, hmK]
      ring
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨Ideal.subset_span (by simp), ?_⟩
      rw [hg_eq]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨Ideal.subset_span (by simp), ?_⟩
      rw [hp_eq]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  rw [hP_eq]
  have hdeg : (Q.map (Int.castRingHom (ZMod 2))).natDegree = 2 := by
    rw [hQ_map]; compute_degree!
  exact ⟨hfac, hmax, hpr, hne, hlie, hinert.trans hdeg, hram⟩

/-! #### Case 3.2: $v_2(m) = 2$ ($m \equiv 4 \pmod 8$) -/

/-- For an admissible parameter `m` with `m % 8 = 4` (`m.factorization 2 = 2`),
`2 * 𝓞 K = ⟨2, (1 + θ + θ^2 + θ^3) / 4⟩ ^ 4` where the factor is a prime (maximal) ideal of
inertia degree `1` and ramification index `4`. -/
theorem theorem1_part3_v2_eq_two {K : Type*} [Field K] [NumberField K] {m : ℕ} (hm : IsParam m)
    (hm8 : m % 8 = 4) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    let P := Ideal.span {(2 : 𝓞 K), fourModEightEtaInt (by omega : m % 4 = 0) hroot}
    Ideal.span {(2 : 𝓞 K)} = P ^ 4 ∧ P.IsMaximal ∧ P.IsPrime ∧ P ≠ ⊥ ∧
      P.LiesOver (Ideal.span {(2 : ℤ)}) ∧ P.inertiaDeg ℤ = 1 ∧ P.ramificationIdx ℤ = 4 := by
  intro P
  have hm4 : m % 4 = 0 := by omega
  let η := fourModEightEtaInt hm4 hroot
  have hexp : ¬ 2 ∣ NumberField.RingOfIntegers.exponent η :=
    not_two_dvd_exponent_fourModEightEta hm.pos hm.ne_three hm8 hroot hgen
  obtain ⟨q, hmq⟩ : ∃ q : ℤ, (m : ℤ) = 8 * q + 4 := ⟨((m - 4) / 8 : ℕ), by omega⟩
  let k : ℤ := 2 * q + 1
  have hmk : (m : ℤ) = 4 * k := by dsimp [k]; omega
  have hmin : minpoly ℤ η = fourModEightEtaPoly k :=
    minpoly_fourModEightEtaInt hm.pos hm.ne_three hm4 hmk hroot hgen
  have hfact : (minpoly ℤ η).map (Int.castRingHom (ZMod 2)) =
      (X.map (Int.castRingHom (ZMod 2))) ^ 4 := by
    rw [hmin, Polynomial.map_X, fourModEightEtaPoly_def]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    simp only [eq_intCast]
    have hc3 : ((-4 - 16 * k - 4 * k ^ 2 - 16 * k ^ 3 : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨-2 - 8 * k - 2 * k ^ 2 - 8 * k ^ 3, by ring⟩
    have hc2 : ((-12 + 20 * k - 12 * k ^ 2 + 20 * k ^ 3 : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨-6 + 10 * k - 6 * k ^ 2 + 10 * k ^ 3, by ring⟩
    have hc1 : ((8 - 4 * k + 8 * k ^ 2 - 4 * k ^ 3 : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨4 - 2 * k + 4 * k ^ 2 - 2 * k ^ 3, by ring⟩
    have hc0 : ((-1 - k ^ 2 : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine ⟨-1 - 2 * q - 2 * q ^ 2, ?_⟩
      dsimp [k]; ring
    rw [hc3, hc2, hc1, hc0]
    simp
  have hXirr : Irreducible ((X : ℤ[X]).map (Int.castRingHom (ZMod 2))) := by
    rw [Polynomial.map_X]; exact irreducible_X
  have hXmon : ((X : ℤ[X]).map (Int.castRingHom (ZMod 2))).Monic := by
    rw [Polynomial.map_X]; exact monic_X
  obtain ⟨hfac, hmax, hpr, hne, hlie, hinert, hram⟩ :=
    ideal_span_two_eq_pow_of_monicFactorsMod_singleton hexp hXirr hXmon hfact
  have hP_eq : P = Ideal.span {(2 : 𝓞 K), aeval η (X : ℤ[X])} := by
    simp [P, η]
  rw [hP_eq]
  have hdeg : ((X : ℤ[X]).map (Int.castRingHom (ZMod 2))).natDegree = 1 := by
    rw [Polynomial.map_X, natDegree_X]
  exact ⟨hfac, hmax, hpr, hne, hlie, hinert.trans hdeg, hram⟩

/-! #### Case 3.3: $v_2(m) = 3$ ($m \equiv 8 \pmod{16}$, with Counterexample and Repair) -/

/-- The source paper's claimed generator for `v_2(m) = 3`. -/
def paperGenV2EqThree (m : ℕ) {K : Type*} [Field K] (θ : K) : K :=
  (((m : K) ^ 3 + 25 * (m : K) + 4) * θ ^ 3 + (5 * (m : K) ^ 2 + 168) * θ ^ 2 -
    ((m : K) ^ 3 + 21 * (m : K) - 56) * θ - (m : K) ^ 2 + 8) / 16

/-- Definitional formula for `paperGenV2EqThree`. -/
theorem paperGenV2EqThree_def (m : ℕ) {K : Type*} [Field K] (θ : K) :
    paperGenV2EqThree m θ =
      (((m : K) ^ 3 + 25 * (m : K) + 4) * θ ^ 3 + (5 * (m : K) ^ 2 + 168) * θ ^ 2 -
        ((m : K) ^ 3 + 21 * (m : K) - 56) * θ - (m : K) ^ 2 + 8) / 16 :=
  rfl

/-- For every admissible parameter `m` divisible by `8`, `paperGenV2EqThree m θ` is not an
algebraic integer. -/
theorem not_isIntegral_paperGenV2EqThree {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm8 : m % 8 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    ¬ IsIntegral ℤ (paperGenV2EqThree m θ) := by
  intro hint
  let x : 𝓞 K := ⟨paperGenV2EqThree m θ, hint⟩
  let w : Fin 4 → 𝓞 K := fun i ↦
    ⟨eightDvdBasisVecs θ i, isIntegral_eightDvdBasisVecs hm8 hroot i⟩
  have hmem : x ∈ Submodule.span ℤ (Set.range w) := by
    have hspan := span_eightDvdBasisVecs_eq_top hm hm8 hroot hgen
    have hxtop : x ∈ (⊤ : Submodule ℤ (𝓞 K)) := Submodule.mem_top
    change Submodule.span ℤ (Set.range w) = ⊤ at hspan
    rw [hspan]
    exact hxtop
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℤ) (M := 𝓞 K)).mp hmem
  have hK : paperGenV2EqThree m θ =
      (c 0 : K) * 1 + (c 1 : K) * θ + (c 2 : K) * ((3 + 2 * θ + θ ^ 2) / 4) +
        (c 3 : K) * ((2 + 3 * θ + θ ^ 3) / 4) := by
    have hcoe := congrArg (algebraMap (𝓞 K) K) hc
    rw [map_sum] at hcoe
    have hterm : ∀ i : Fin 4,
        algebraMap (𝓞 K) K (c i • w i) = (c i : K) * eightDvdBasisVecs θ i := fun i ↦ by
      rw [map_zsmul, zsmul_eq_mul]
      rfl
    simp_rw [hterm] at hcoe
    simp only [Fin.sum_univ_four, eightDvdBasisVecs_zero, eightDvdBasisVecs_one,
      eightDvdBasisVecs_two, eightDvdBasisVecs_three] at hcoe
    exact hcoe.symm
  obtain ⟨k, hmk⟩ : ∃ k : ℤ, (m : ℤ) = 8 * k := ⟨(m / 8 : ℕ), by omega⟩
  have hmK : (m : K) = 8 * (k : K) := by exact_mod_cast hmk
  let b := thetaPowerBasis hm.pos hm.ne_three hroot hgen
  let q0 : ℚ := (c 0 : ℚ) + (3 : ℚ) / 4 * c 2 + (1 : ℚ) / 2 * c 3 - (-4 * k ^ 2 + 1 / 2)
  let q1 : ℚ :=
    (c 1 : ℚ) + (1 : ℚ) / 2 * c 2 + (3 : ℚ) / 4 * c 3 - (-32 * k ^ 3 - 21 / 2 * k + 7 / 2)
  let q2 : ℚ := (c 2 : ℚ) / 4 - (20 * k ^ 2 + 21 / 2)
  let q3 : ℚ := (c 3 : ℚ) / 4 - (32 * k ^ 3 + 25 / 2 * k + 1 / 4)
  have hsum0 : ∑ i : Fin 4, (![q0, q1, q2, q3] i) • b i = 0 := by
    have heq : (q0 : K) + (q1 : K) * θ + (q2 : K) * θ ^ 2 + (q3 : K) * θ ^ 3 = 0 := by
      have hdiff : (c 0 : K) * 1 + (c 1 : K) * θ + (c 2 : K) * ((3 + 2 * θ + θ ^ 2) / 4) +
          (c 3 : K) * ((2 + 3 * θ + θ ^ 3) / 4) - paperGenV2EqThree m θ = 0 :=
        sub_eq_zero.mpr hK.symm
      rw [paperGenV2EqThree_def, hmK] at hdiff
      simp only [q0, q1, q2, q3]
      push_cast
      linear_combination hdiff
    simp only [Fin.sum_univ_four, b, thetaPowerBasis_apply, Fin.val_zero, pow_zero,
      Fin.val_one, pow_one, Fin.val_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Algebra.smul_def]
    simpa [mul_one, add_assoc] using heq
  have hli := Fintype.linearIndependent_iff.mp b.linearIndependent ![q0, q1, q2, q3] hsum0
  have hq1 := hli 1
  have hq2 := hli 2
  have hq3 := hli 3
  dsimp [q1, q2, q3] at hq1 hq2 hq3
  have hc2 : c 2 = 80 * k ^ 2 + 42 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linarith
  have hc3 : c 3 = 128 * k ^ 3 + 50 * k + 1 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linarith
  have hc1 : (4 : ℤ) * c 1 = -512 * k ^ 3 - 160 * k ^ 2 - 192 * k - 73 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hc2q : (c 2 : ℚ) = 80 * (k : ℚ) ^ 2 + 42 := by exact_mod_cast hc2
    have hc3q : (c 3 : ℚ) = 128 * (k : ℚ) ^ 3 + 50 * (k : ℚ) + 1 := by exact_mod_cast hc3
    rw [hc2q, hc3q] at hq1
    linarith
  have hmod : 4 * (c 1 + 128 * k ^ 3 + 40 * k ^ 2 + 48 * k + 18) = -1 := by
    linarith
  omega

/-- Concrete compiling counterexample at `m = 8` (`isParam_eight`): the source generator for
`m.factorization 2 = 3` is not an algebraic integer in `simplestQuarticSubfield 8`. -/
theorem not_isIntegral_paperGenV2EqThree_eight :
    ¬ IsIntegral ℤ (paperGenV2EqThree 8 (simplestQuarticGen 8)) :=
  not_isIntegral_paperGenV2EqThree isParam_eight (by decide) (aeval_simplestQuarticGen 8)
    (adjoin_simplestQuarticGen_eq_top 8)

/-- Fractional-ideal disproof for `m` divisible by `8`: even as `𝓞 K`-submodules of `K`, the
square of the `𝓞 K`-span of `{2, paperGenV2EqThree m θ}` is not equal to `2 * 𝓞 K`. -/
theorem span_paperGenV2EqThree_sq_ne {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm8 : m % 8 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    (Submodule.span (𝓞 K) {(2 : K), paperGenV2EqThree m θ}) ^ 2 ≠
      Submodule.span (𝓞 K) {(2 : K)} := by
  intro heq
  let α : K := paperGenV2EqThree m θ
  have hα_mem : α ∈ Submodule.span (𝓞 K) {(2 : K), α} :=
    Submodule.subset_span (by simp)
  have hsq_mem : α ^ 2 ∈ Submodule.span (𝓞 K) {(2 : K)} := by
    rw [← heq, sq, sq]
    exact Submodule.mul_mem_mul hα_mem hα_mem
  rw [Submodule.mem_span_singleton] at hsq_mem
  obtain ⟨c, hc⟩ := hsq_mem
  have hc_eq : α ^ 2 = ((c * 2 : 𝓞 K) : K) := by
    rw [← hc, Algebra.smul_def]
    push_cast
    rfl
  have hint_sq : IsIntegral ℤ (α ^ 2) := by
    rw [hc_eq]
    exact (c * 2).isIntegral_coe
  obtain ⟨p, hpmon, hp⟩ := hint_sq
  have hint_α : IsIntegral ℤ α :=
    ⟨p.comp (X ^ 2), hpmon.comp (monic_X_pow 2) (by rw [natDegree_X_pow]; decide), by
      rw [eval₂_comp, eval₂_X_pow]
      exact hp⟩
  exact not_isIntegral_paperGenV2EqThree hm hm8 hroot hgen hint_α

/-- Concrete fractional-ideal disproof at `m = 8` (`m.factorization 2 = 3`). -/
theorem span_paperGenV2EqThree_sq_ne_eight :
    (Submodule.span (𝓞 (simplestQuarticSubfield 8))
        {(2 : simplestQuarticSubfield 8), paperGenV2EqThree 8 (simplestQuarticGen 8)}) ^ 2 ≠
      Submodule.span (𝓞 (simplestQuarticSubfield 8)) {(2 : simplestQuarticSubfield 8)} :=
  span_paperGenV2EqThree_sq_ne isParam_eight (by decide) (aeval_simplestQuarticGen 8)
    (adjoin_simplestQuarticGen_eq_top 8)

/-- For an admissible parameter `m` with `m % 16 = 8` (`m.factorization 2 = 3`),
`2 * 𝓞 K = ⟨2, 1 + θ⟩ ^ 2` where `⟨2, 1 + θ⟩` is a prime (maximal) ideal of inertia degree `2`
and ramification index `2`. -/
theorem theorem1_part3_v2_eq_three {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm16 : m % 16 = 8) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    let P := Ideal.span {(2 : 𝓞 K), 1 + thetaInt hroot}
    Ideal.span {(2 : 𝓞 K)} = P ^ 2 ∧ P.IsMaximal ∧ P.IsPrime ∧ P ≠ ⊥ ∧
      P.LiesOver (Ideal.span {(2 : ℤ)}) ∧ P.inertiaDeg ℤ = 2 ∧ P.ramificationIdx ℤ = 2 := by
  intro P
  have hm8 : m % 8 = 0 := by omega
  let η := eightDvdEtaInt hm8 hroot
  have hexp : ¬ 2 ∣ NumberField.RingOfIntegers.exponent η :=
    not_two_dvd_exponent_eightDvdEta hm.pos hm.ne_three hm8 hroot hgen
  obtain ⟨q, hmq⟩ : ∃ q : ℤ, (m : ℤ) = 16 * q + 8 := ⟨((m - 8) / 16 : ℕ), by omega⟩
  let k : ℤ := 2 * q + 1
  have hmk : (m : ℤ) = 8 * k := by dsimp [k]; omega
  have hmin : minpoly ℤ η = eightDvdEtaPoly k :=
    minpoly_eightDvdEtaInt hm.pos hm.ne_three hm8 hmk hroot hgen
  let Q : ℤ[X] := X ^ 2 + X + 1
  have hQ_map : Q.map (Int.castRingHom (ZMod 2)) = X ^ 2 + X + 1 := by simp [Q]
  have hfact : (minpoly ℤ η).map (Int.castRingHom (ZMod 2)) =
      (Q.map (Int.castRingHom (ZMod 2))) ^ 2 := by
    rw [hmin, hQ_map, eightDvdEtaPoly_def]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    simp only [eq_intCast]
    have hc3 : ((-2 - 44 * k - 128 * k ^ 3 : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨-1 - 22 * k - 64 * k ^ 3, by ring⟩
    have hc2 : ((-59 + 66 * k - 188 * k ^ 2 + 192 * k ^ 3 : ℤ) : ZMod 2) = 1 := by
      rw [← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨-30 + 33 * k - 94 * k ^ 2 + 96 * k ^ 3, by ring⟩
    have hc1 : ((60 + 122 * k + 188 * k ^ 2 + 416 * k ^ 3 : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨30 + 61 * k + 94 * k ^ 2 + 208 * k ^ 3, by ring⟩
    have hc0 : ((18 - 72 * k + 65 * k ^ 2 - 240 * k ^ 3 : ℤ) : ZMod 2) = 1 := by
      rw [← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨9 - 36 * k + 130 * q + 130 * q ^ 2 + 32 - 120 * k ^ 3, by dsimp [k]; ring⟩
    rw [hc3, hc2, hc1, hc0]
    simp only [C_0, C_1, zero_mul, one_mul]
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      rw [← C_ofNat, show (2 : ZMod 2) = 0 by decide, C_0]
    linear_combination -(X ^ 3 + X ^ 2 + X) * h2
  have hQirr : Irreducible (Q.map (Int.castRingHom (ZMod 2))) := by
    rw [hQ_map]; exact irreducible_X_sq_add_X_add_one_zmod_two
  have hQmon : (Q.map (Int.castRingHom (ZMod 2))).Monic := by
    rw [hQ_map]; monicity!
  obtain ⟨hfac, hmax, hpr, hne, hlie, hinert, hram⟩ :=
    ideal_span_two_eq_pow_of_monicFactorsMod_singleton hexp hQirr hQmon hfact
  let P₀ := Ideal.span {(2 : 𝓞 K), aeval η Q}
  have hP_eq : P = P₀ := by
    let w := eightDvdBasisVecs θ
    have hw := isIntegral_eightDvdBasisVecs hm8 hroot
    let wInt : Fin 4 → 𝓞 K := fun i ↦ ⟨w i, hw i⟩
    let r : 𝓞 K := (-93 - 345 * q - 512 * q ^ 2 - 256 * q ^ 3 : ℤ) • wInt 0 +
      (-118 - 512 * q - 848 * q ^ 2 - 512 * q ^ 3 : ℤ) • wInt 1 +
      (61 + 160 * q + 160 * q ^ 2 : ℤ) • wInt 2 +
      (90 + 434 * q + 768 * q ^ 2 + 512 * q ^ 3 : ℤ) • wInt 3
    have hmK : (m : K) = 16 * (q : K) + 8 := by exact_mod_cast hmq
    have h4 := theta_pow_four hroot
    have h6 := theta_pow_six hroot
    have haev : (aeval η Q : K) = aeval (η : K) Q := by
      have h := aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 K) K) η Q
      exact h.symm
    have hwInt : ∀ i : Fin 4, algebraMap (𝓞 K) K (wInt i) = w i := fun _ ↦ rfl
    have hq_val : aeval (η : K) Q = (η : K) ^ 2 + (η : K) + 1 := by simp [Q]
    have hdiff : aeval η Q = (1 + thetaInt hroot) + 2 * r := by
      apply _root_.NumberField.RingOfIntegers.coe_injective
      simp only [map_add, map_mul, map_one, map_ofNat]
      change (aeval η Q : K) = (1 + (thetaInt hroot : K)) + 2 * algebraMap (𝓞 K) K r
      rw [haev, hq_val, coe_eightDvdEtaInt, eightDvdEta_def, coe_thetaInt]
      have hrK : algebraMap (𝓞 K) K r =
          ((-93 - 345 * q - 512 * q ^ 2 - 256 * q ^ 3 : ℤ) : K) * w 0 +
            ((-118 - 512 * q - 848 * q ^ 2 - 512 * q ^ 3 : ℤ) : K) * w 1 +
            ((61 + 160 * q + 160 * q ^ 2 : ℤ) : K) * w 2 +
            ((90 + 434 * q + 768 * q ^ 2 + 512 * q ^ 3 : ℤ) : K) * w 3 := by
        simp only [r, map_add, map_zsmul, hwInt]
        simp only [zsmul_eq_mul]
      rw [hrK]
      simp only [w, eightDvdBasisVecs_zero, eightDvdBasisVecs_one,
        eightDvdBasisVecs_two, eightDvdBasisVecs_three]
      push_cast
      rw [show ((2 + 7 * θ + θ ^ 3) / 4) ^ 2 + (2 + 7 * θ + θ ^ 3) / 4 + 1 =
          (28 + 56 * θ + 49 * θ ^ 2 + 8 * θ ^ 3 + 14 * θ ^ 4 + θ ^ 6) / 16 by ring,
        h6, h4, hmK]
      ring
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨Ideal.subset_span (by simp), ?_⟩
      have heq : 1 + thetaInt hroot = aeval η Q - 2 * r := eq_sub_of_add_eq hdiff.symm
      rw [heq]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨Ideal.subset_span (by simp), ?_⟩
      rw [hdiff]
      exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  rw [hP_eq]
  have hdeg : (Q.map (Int.castRingHom (ZMod 2))).natDegree = 2 := by
    rw [hQ_map]; compute_degree!
  exact ⟨hfac, hmax, hpr, hne, hlie, hinert.trans hdeg, hram⟩

/-! #### Case 3.4: $v_2(m) \ge 4$ ($16 \mid m$, with Counterexample and Repair) -/

/-- The source paper's second generator `(5 + 7 * θ + θ^3) / 4` for `v_2(m) ≥ 4`. -/
def paperGenV2GeFour {K : Type*} [Field K] (θ : K) : K :=
  (5 + 7 * θ + θ ^ 3) / 4

/-- Definitional formula for `paperGenV2GeFour`. -/
theorem paperGenV2GeFour_def {K : Type*} [Field K] (θ : K) :
    paperGenV2GeFour θ = (5 + 7 * θ + θ ^ 3) / 4 :=
  rfl

/-- Repaired second generator `(6 + 7 * θ + θ^3) / 4 = eightDvdEta θ + 1` for `v_2(m) ≥ 4`. -/
def repairedGenV2GeFour {K : Type*} [Field K] (θ : K) : K :=
  (6 + 7 * θ + θ ^ 3) / 4

/-- Definitional formula for `repairedGenV2GeFour`. -/
theorem repairedGenV2GeFour_def {K : Type*} [Field K] (θ : K) :
    repairedGenV2GeFour θ = (6 + 7 * θ + θ ^ 3) / 4 :=
  rfl

/-- `repairedGenV2GeFour θ` is integral over `ℤ` whenever `8 ∣ m`. -/
theorem isIntegral_repairedGenV2GeFour {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm8 : m % 8 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    IsIntegral ℤ (repairedGenV2GeFour θ) := by
  have heq : repairedGenV2GeFour θ = eightDvdEta θ + 1 := by
    rw [repairedGenV2GeFour_def, eightDvdEta_def]; ring
  rw [heq]
  exact (isIntegral_eightDvdEta hm8 hroot).add isIntegral_one

/-- Package `repairedGenV2GeFour θ` as an element of `𝓞 K` when `8 ∣ m`. -/
noncomputable def repairedGenV2GeFourInt {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm8 : m % 8 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0) : 𝓞 K :=
  ⟨repairedGenV2GeFour θ, isIntegral_repairedGenV2GeFour hm8 hroot⟩

@[simp]
theorem coe_repairedGenV2GeFourInt {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm8 : m % 8 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    ((repairedGenV2GeFourInt hm8 hroot : 𝓞 K) : K) = repairedGenV2GeFour θ :=
  rfl

/-- For every `m` with `8 ∣ m`, `paperGenV2GeFour θ = (5 + 7 * θ + θ^3) / 4` is not an algebraic
integer. -/
theorem not_isIntegral_paperGenV2GeFour {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm8 : m % 8 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    ¬ IsIntegral ℤ (paperGenV2GeFour θ) := by
  intro hint
  have hdiff : ((3 / 4 : ℚ) : K) = paperGenV2GeFour θ - eightDvdEta θ := by
    rw [paperGenV2GeFour_def, eightDvdEta_def]; push_cast; ring
  have hint_rat_K : IsIntegral ℤ (algebraMap ℚ K (3 / 4 : ℚ)) := by
    rw [eq_ratCast, hdiff]
    exact hint.sub (isIntegral_eightDvdEta hm8 hroot)
  have hint_rat : IsIntegral ℤ (3 / 4 : ℚ) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := K) (R := ℤ)).mp hint_rat_K
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_rat
  change (z : ℚ) = 3 / 4 at hz
  have h4z : 4 * z = 3 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linarith [hz]
  omega

/-- Concrete compiling counterexample at `m = 16` (`isParam_sixteen`): the source generator
`(5 + 7 θ + θ^3) / 4` is not an algebraic integer in `simplestQuarticSubfield 16`. -/
theorem not_isIntegral_paperGenV2GeFour_sixteen :
    ¬ IsIntegral ℤ (paperGenV2GeFour (simplestQuarticGen 16)) :=
  not_isIntegral_paperGenV2GeFour (by decide : 16 % 8 = 0) (aeval_simplestQuarticGen 16)

/-- Fractional-ideal disproof for `8 ∣ m`: even as `𝓞 K`-submodules of `K`, the product
`⟨2, (2 + 7 θ + θ^3)/4⟩^2 * ⟨2, (5 + 7 θ + θ^3)/4⟩^2` is not equal to `2 * 𝓞 K`. -/
theorem span_paperGenV2GeFour_mul_ne {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm8 : m % 8 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    (Submodule.span (𝓞 K) {(2 : K), eightDvdEta θ}) ^ 2 *
        (Submodule.span (𝓞 K) {(2 : K), paperGenV2GeFour θ}) ^ 2 ≠
      Submodule.span (𝓞 K) {(2 : K)} := by
  intro heq
  let M₁ : Submodule (𝓞 K) K := Submodule.span (𝓞 K) {(2 : K), eightDvdEta θ}
  let M₂ : Submodule (𝓞 K) K := Submodule.span (𝓞 K) {(2 : K), paperGenV2GeFour θ}
  let ηInt : 𝓞 K := eightDvdEtaInt hm8 hroot
  have h2_M₁ : (2 : K) ∈ M₁ := Submodule.subset_span (by simp)
  have h4_M₁ : (4 : K) ∈ M₁ ^ 2 := by
    rw [show (4 : K) = (2 : K) * (2 : K) by norm_num, sq]
    exact Submodule.mul_mem_mul h2_M₁ h2_M₁
  have h2_M₂ : (2 : K) ∈ M₂ := Submodule.subset_span (by simp)
  have hβ_M₂ : paperGenV2GeFour θ ∈ M₂ := Submodule.subset_span (by simp)
  have h1_M₂ : (1 : K) ∈ M₂ := by
    have hcomb := Submodule.sub_mem M₂ (Submodule.smul_mem M₂ (4 : 𝓞 K) hβ_M₂)
      (Submodule.smul_mem M₂ (2 * ηInt + 1 : 𝓞 K) h2_M₂)
    have hcomb_eq : (4 : 𝓞 K) • paperGenV2GeFour θ - (2 * ηInt + 1 : 𝓞 K) • (2 : K) = (1 : K) := by
      rw [Algebra.smul_def, Algebra.smul_def]
      simp only [map_ofNat, map_add, map_mul, map_one,
        show algebraMap (𝓞 K) K ηInt = eightDvdEta θ from rfl,
        paperGenV2GeFour_def, eightDvdEta_def]
      ring
    rwa [hcomb_eq] at hcomb
  have hη_M₂ : eightDvdEta θ ∈ M₂ := by
    have hsmul := Submodule.smul_mem M₂ ηInt h1_M₂
    rwa [Algebra.smul_def, mul_one, show (algebraMap (𝓞 K) K ηInt) = eightDvdEta θ from rfl]
      at hsmul
  have hq_M₂ : ((1 / 4 : ℚ) : K) ∈ M₂ := by
    have hmem := Submodule.sub_mem M₂ h1_M₂ (Submodule.sub_mem M₂ hβ_M₂ hη_M₂)
    have hq_eq : (1 : K) - (paperGenV2GeFour θ - eightDvdEta θ) = ((1 / 4 : ℚ) : K) := by
      rw [paperGenV2GeFour_def, eightDvdEta_def]
      push_cast
      ring
    rwa [hq_eq] at hmem
  have h16_M₂ : ((1 / 16 : ℚ) : K) ∈ M₂ ^ 2 := by
    have hmul := Submodule.mul_mem_mul hq_M₂ hq_M₂
    rw [sq]
    convert hmul using 1
    push_cast
    ring
  have hquarter_mem : ((1 / 4 : ℚ) : K) ∈ Submodule.span (𝓞 K) {(2 : K)} := by
    rw [← heq]
    have hmul := Submodule.mul_mem_mul h4_M₁ h16_M₂
    convert hmul using 1
    push_cast
    ring
  rw [Submodule.mem_span_singleton] at hquarter_mem
  obtain ⟨c, hc⟩ := hquarter_mem
  have hc_eq : (algebraMap ℚ K (1 / 4 : ℚ)) = ((c * 2 : 𝓞 K) : K) := by
    rw [eq_ratCast, ← hc, Algebra.smul_def]
    push_cast
    rfl
  have hint_K : IsIntegral ℤ (algebraMap ℚ K (1 / 4 : ℚ)) := by
    rw [hc_eq]
    exact (c * 2).isIntegral_coe
  have hint_Q : IsIntegral ℤ (1 / 4 : ℚ) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := K) (R := ℤ)).mp hint_K
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_Q
  change (z : ℚ) = 1 / 4 at hz
  have h4z : 4 * z = 1 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linarith [hz]
  omega

/-- Concrete fractional-ideal disproof at `m = 16` (`4 ≤ m.factorization 2`). -/
theorem span_paperGenV2GeFour_mul_ne_sixteen :
    (Submodule.span (𝓞 (simplestQuarticSubfield 16))
        {(2 : simplestQuarticSubfield 16), eightDvdEta (simplestQuarticGen 16)}) ^ 2 *
      (Submodule.span (𝓞 (simplestQuarticSubfield 16))
        {(2 : simplestQuarticSubfield 16), paperGenV2GeFour (simplestQuarticGen 16)}) ^ 2 ≠
      Submodule.span (𝓞 (simplestQuarticSubfield 16)) {(2 : simplestQuarticSubfield 16)} :=
  span_paperGenV2GeFour_mul_ne (by decide : 16 % 8 = 0) (aeval_simplestQuarticGen 16)

/-- For an admissible parameter `m` with `m % 16 = 0` (`4 ≤ m.factorization 2`),
`2 * 𝓞 K = ⟨2, (2 + 7 θ + θ^3)/4⟩ ^ 2 * ⟨2, (6 + 7 θ + θ^3)/4⟩ ^ 2` where both factors are distinct
prime (maximal) ideals of inertia degree `1` and ramification index `2`. -/
theorem theorem1_part3_v2_ge_four {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm16 : m % 16 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    let hm8 : m % 8 = 0 := by omega
    let P₁ := Ideal.span {(2 : 𝓞 K), eightDvdEtaInt hm8 hroot}
    let P₂ := Ideal.span {(2 : 𝓞 K), repairedGenV2GeFourInt hm8 hroot}
    Ideal.span {(2 : 𝓞 K)} = P₁ ^ 2 * P₂ ^ 2 ∧ P₁ ≠ P₂ ∧
      P₁.IsMaximal ∧ P₂.IsMaximal ∧ P₁.IsPrime ∧ P₂.IsPrime ∧ P₁ ≠ ⊥ ∧ P₂ ≠ ⊥ ∧
      P₁.LiesOver (Ideal.span {(2 : ℤ)}) ∧ P₂.LiesOver (Ideal.span {(2 : ℤ)}) ∧
      P₁.inertiaDeg ℤ = 1 ∧ P₂.inertiaDeg ℤ = 1 ∧
      P₁.ramificationIdx ℤ = 2 ∧ P₂.ramificationIdx ℤ = 2 := by
  intro hm8 P₁ P₂
  let η := eightDvdEtaInt hm8 hroot
  have hexp : ¬ 2 ∣ NumberField.RingOfIntegers.exponent η :=
    not_two_dvd_exponent_eightDvdEta hm.pos hm.ne_three hm8 hroot hgen
  obtain ⟨q, hmq⟩ : ∃ q : ℤ, (m : ℤ) = 16 * q := ⟨(m / 16 : ℕ), by omega⟩
  let k : ℤ := 2 * q
  have hmk : (m : ℤ) = 8 * k := by dsimp [k]; omega
  have hmin : minpoly ℤ η = eightDvdEtaPoly k :=
    minpoly_eightDvdEtaInt hm.pos hm.ne_three hm8 hmk hroot hgen
  let Q₁ : ℤ[X] := X
  let Q₂ : ℤ[X] := X + 1
  have hQ₁_map : Q₁.map (Int.castRingHom (ZMod 2)) = X := by simp [Q₁]
  have hQ₂_map : Q₂.map (Int.castRingHom (ZMod 2)) = X + 1 := by simp [Q₂]
  have hirr₁ : Irreducible (Q₁.map (Int.castRingHom (ZMod 2))) := by
    rw [hQ₁_map]; exact irreducible_X
  have hirr₂ : Irreducible (Q₂.map (Int.castRingHom (ZMod 2))) := by
    rw [hQ₂_map]
    have heq : (X + 1 : (ZMod 2)[X]) = X - C (1 : ZMod 2) := by
      rw [C_1, CharTwo.sub_eq_add]
    rw [heq]
    exact irreducible_X_sub_C 1
  have hmon₁ : (Q₁.map (Int.castRingHom (ZMod 2))).Monic := by rw [hQ₁_map]; exact monic_X
  have hmon₂ : (Q₂.map (Int.castRingHom (ZMod 2))).Monic := by rw [hQ₂_map]; monicity!
  have hQne : Q₁.map (Int.castRingHom (ZMod 2)) ≠ Q₂.map (Int.castRingHom (ZMod 2)) := by
    rw [hQ₁_map, hQ₂_map]
    intro h
    have h0 := congrArg (fun p : (ZMod 2)[X] ↦ p.eval 0) h
    simp at h0
  have hfact : (minpoly ℤ η).map (Int.castRingHom (ZMod 2)) =
      (Q₁.map (Int.castRingHom (ZMod 2))) ^ 2 * (Q₂.map (Int.castRingHom (ZMod 2))) ^ 2 := by
    rw [hmin, hQ₁_map, hQ₂_map, eightDvdEtaPoly_def]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    simp only [eq_intCast]
    have hc3 : ((-2 - 44 * k - 128 * k ^ 3 : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨-1 - 22 * k - 64 * k ^ 3, by ring⟩
    have hc2 : ((-59 + 66 * k - 188 * k ^ 2 + 192 * k ^ 3 : ℤ) : ZMod 2) = 1 := by
      rw [← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨-30 + 33 * k - 94 * k ^ 2 + 96 * k ^ 3, by ring⟩
    have hc1 : ((60 + 122 * k + 188 * k ^ 2 + 416 * k ^ 3 : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨30 + 61 * k + 94 * k ^ 2 + 208 * k ^ 3, by ring⟩
    have hc0 : ((18 - 72 * k + 65 * k ^ 2 - 240 * k ^ 3 : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine ⟨9 - 36 * k + 130 * q ^ 2 - 120 * k ^ 3, ?_⟩
      dsimp [k]; ring
    rw [hc3, hc2, hc1, hc0]
    simp only [C_0, C_1, zero_mul, one_mul, add_zero]
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      rw [← C_ofNat, show (2 : ZMod 2) = 0 by decide, C_0]
    linear_combination -(X ^ 3) * h2
  obtain ⟨hfac, hne12, hmax1, hmax2, hpr1, hpr2, hne1, hne2, hlie1, hlie2, hin1, hin2, hr1, hr2⟩ :=
    ideal_span_two_eq_prod_of_monicFactorsMod_pair hexp hirr₁ hirr₂ hmon₁ hmon₂ hQne
      (by decide : 0 < 2) (by decide : 0 < 2) hfact
  have hP₁_eq : P₁ = Ideal.span {(2 : 𝓞 K), aeval η Q₁} := by
    simp [P₁, η, Q₁]
  have hP₂_eq : P₂ = Ideal.span {(2 : 𝓞 K), aeval η Q₂} := by
    have hrep : repairedGenV2GeFourInt hm8 hroot = aeval η Q₂ := by
      apply _root_.NumberField.RingOfIntegers.coe_injective
      change (repairedGenV2GeFourInt hm8 hroot : K) = (aeval η Q₂ : K)
      have haev : (aeval η Q₂ : K) = aeval (η : K) Q₂ :=
        (aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 K) K) η Q₂).symm
      rw [haev]
      simp only [coe_repairedGenV2GeFourInt, repairedGenV2GeFour_def, Q₂, map_add, aeval_X,
        map_one, coe_eightDvdEtaInt, eightDvdEta_def, η]
      ring
    simp [P₂, hrep]
  rw [hP₁_eq, hP₂_eq]
  have hdeg1 : (Q₁.map (Int.castRingHom (ZMod 2))).natDegree = 1 := by
    rw [hQ₁_map, natDegree_X]
  have hdeg2 : (Q₂.map (Int.castRingHom (ZMod 2))).natDegree = 1 := by
    rw [hQ₂_map]; compute_degree!
  exact ⟨hfac, hne12, hmax1, hmax2, hpr1, hpr2, hne1, hne2, hlie1, hlie2,
    hin1.trans hdeg1, hin2.trans hdeg2, hr1, hr2⟩

end EvenCase

end Papers.arxiv_1801_02232
