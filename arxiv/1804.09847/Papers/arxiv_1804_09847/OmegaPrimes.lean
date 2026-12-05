module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allysa Lumley, "Complex Moments and the
   distribution of Values of $L(1,\chi_D)$ over Function Fields with Applications to Class
   Numbers", arXiv:1804.09847, https://arxiv.org/abs/1804.09847, DOI:
   https://doi.org/10.1112/S0025579318000396. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_09847.PrelimAndGRH

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Prescribed-Sign Irreducible Polynomials and First Moment (`Section 6`)

Formalizes the Section 6 algebraic and character-sum machinery of Lumley (arXiv:1804.09847):
`primorialPoly`, `prescribedSignIrreds`, `prescribedSignMult`, `monicDivisorsPrimorialEquiv`,
`card_monicDivisors_primorialPoly`, `keyOmega_indicator` (`Eq. (6.1)`),
`card_prescribedSignIrreds_sub_piPoly_le`, `card_prescribedSignIrreds_sub_pow_div_le`,
`setPrimes_asymp` (`Lemma 6.1`), and `omega_sum_L1ChiD` (`Proposition 6.2`).
-/

public section

namespace Papers.arxiv_1804_09847

open Filter Asymptotics Polynomial Complex
open scoped BigOperators Topology

/-! ### 1. Primorial Polynomial `\mathcal{P}(n)`, `\mathcal{S}_N(n, \{\delta_P\})`, and
`Eq. (6.1)` -/

section PrimorialAndPrescribedSigns

private lemma two_le_card_fq (Fq : Type*) [Field Fq] [Finite Fq] : (2 : ℝ) ≤ (Nat.card Fq : ℝ) :=
  Nat.ofNat_le_cast.mpr (Finite.one_lt_card (α := Fq))

private lemma five_le_card_of_mod_four {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) : 5 ≤ Nat.card Fq := by
  have h2 := Finite.one_lt_card (α := Fq); omega

private lemma odd_card_of_mod_four_omega {Fq : Type*} (hq : Nat.card Fq % 4 = 1) :
    ¬ 2 ∣ Nat.card Fq := by omega

/-- Product `\mathcal{P}(n)` of all monic irreducible polynomials in `Fq[X]` of degree `≤ n`. -/
@[expose] noncomputable def primorialPoly (Fq : Type*) [Field Fq] [Finite Fq] [DecidableEq Fq]
    (n : ℕ) : Fq[X] :=
  ∏ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq), P

/-- The set `\mathcal{S}_N(n, \{\delta_P\})` of monic irreducible polynomials `Q` of degree `N`
such that `\chi_Q(P) = (P / Q) = \delta_P` for all monic irreducibles `P` with `1 ≤ deg P ≤ n`. -/
@[expose] noncomputable def prescribedSignIrreds (Fq : Type*) [Field Fq] [Finite Fq]
    [DecidableEq Fq] (N n : ℕ) (δ : Fq[X] → ℤ) : Finset Fq[X] :=
  @Finset.filter _ (fun Q =>
    ∀ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq),
      dirichletEval (quadDirichletChar Q) P = (δ P : ℂ))
    (Classical.decPred _) (monicIrredPolysOfNatDegree Fq N)

/-- Squarefree multiplicative extension `\delta_f = \prod_{P \mid f} \delta_P`. -/
@[expose] noncomputable def prescribedSignMult {Fq : Type*} [Field Fq] [Finite Fq]
    (δ : Fq[X] → ℤ) (f : Fq[X]) : ℤ :=
  ∏ P ∈ monicIrredDivisors f, δ P

theorem primorialPoly_def (Fq : Type*) [Field Fq] [Finite Fq] [DecidableEq Fq] (n : ℕ) :
    primorialPoly Fq n = ∏ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq), P := rfl

theorem prescribedSignMult_def {Fq : Type*} [Field Fq] [Finite Fq] (δ : Fq[X] → ℤ) (f : Fq[X]) :
    prescribedSignMult δ f = ∏ P ∈ monicIrredDivisors f, δ P := rfl

@[simp] theorem prescribedSignMult_one {Fq : Type*} [Field Fq] [Finite Fq] (δ : Fq[X] → ℤ) :
    prescribedSignMult δ (1 : Fq[X]) = 1 := by
  rw [prescribedSignMult_def, monicIrredDivisors_one, Finset.prod_empty]

theorem mem_prescribedSignIrreds {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    {N n : ℕ} {δ : Fq[X] → ℤ} {Q : Fq[X]} :
    Q ∈ prescribedSignIrreds Fq N n δ ↔ Q ∈ monicIrredPolysOfNatDegree Fq N ∧
      ∀ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq),
        dirichletEval (quadDirichletChar Q) P = (δ P : ℂ) := by simp [prescribedSignIrreds]

theorem prescribedSignIrreds_def (Fq : Type*) [Field Fq] [Finite Fq] [DecidableEq Fq]
    (N n : ℕ) (δ : Fq[X] → ℤ) [DecidablePred fun Q : Fq[X] =>
      ∀ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq),
        dirichletEval (quadDirichletChar Q) P = (δ P : ℂ)] :
    prescribedSignIrreds Fq N n δ = (monicIrredPolysOfNatDegree Fq N).filter fun Q =>
      ∀ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq),
        dirichletEval (quadDirichletChar Q) P = (δ P : ℂ) := by
  ext Q; simp [mem_prescribedSignIrreds]

private lemma mem_irredsUpTo_props {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq] {n : ℕ}
    {P : Fq[X]} (hP : P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq)) :
    P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ n := by
  obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp hP
  obtain ⟨hPm, hPi, rfl⟩ := (mem_monicIrredPolysOfNatDegree d).mp hPd
  exact ⟨hPm, hPi, (Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2⟩

private lemma isCoprime_irred_prod_of_notMem {Fq : Type*} [Field Fq] {P : Fq[X]} {S : Finset Fq[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (hS : ∀ Q ∈ S, Q.Monic ∧ Irreducible Q) (hPS : P ∉ S) :
    IsCoprime P (∏ Q ∈ S, Q) :=
  hPi.coprime_iff_not_dvd.mpr fun hdvd => by
    obtain ⟨Q, hQS, hPQ⟩ := (Prime.dvd_finsetProd_iff hPi.prime id).mp hdvd
    exact hPS (eq_of_monic_of_associated hPm (hS Q hQS).1
      (hPi.associated_of_dvd (hS Q hQS).2 hPQ) ▸ hQS)

private lemma squarefree_prod_of_monic_irred {Fq : Type*} [Field Fq] (S : Finset Fq[X])
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) : Squarefree (∏ P ∈ S, P) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert P s hPs ih =>
    obtain ⟨hPm, hPi⟩ := hS P (Finset.mem_insert_self P s)
    have hs : ∀ Q ∈ s, Q.Monic ∧ Irreducible Q := fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.prod_insert hPs]
    exact squarefree_mul_iff.mpr
      ⟨(isCoprime_irred_prod_of_notMem hPm hPi hs hPs).isRelPrime, hPi.squarefree, ih hs⟩

/-- `primorialPoly Fq n` is monic. -/
theorem primorialPoly_monic (Fq : Type*) [Field Fq] [Finite Fq] [DecidableEq Fq] (n : ℕ) :
    (primorialPoly Fq n).Monic := monic_prod_of_monic _ _ fun _ hP => (mem_irredsUpTo_props hP).1

/-- `primorialPoly Fq n` is nonzero. -/
theorem primorialPoly_ne_zero (Fq : Type*) [Field Fq] [Finite Fq] [DecidableEq Fq] (n : ℕ) :
    primorialPoly Fq n ≠ 0 := (primorialPoly_monic Fq n).ne_zero

/-- `primorialPoly Fq n` is squarefree. -/
theorem primorialPoly_squarefree (Fq : Type*) [Field Fq] [Finite Fq] [DecidableEq Fq] (n : ℕ) :
    Squarefree (primorialPoly Fq n) :=
  squarefree_prod_of_monic_irred _ fun _ hP =>
    ⟨(mem_irredsUpTo_props hP).1, (mem_irredsUpTo_props hP).2.1⟩

/-- Exact degree formula `\deg \mathcal{P}(n) = \sum_{j=1}^n j \pi_q(j)` (`Eq. (6.2)`). -/
theorem natDegree_primorialPoly (Fq : Type*) [Field Fq] [Finite Fq] [DecidableEq Fq] (n : ℕ) :
    (primorialPoly Fq n).natDegree = ∑ j ∈ Finset.Icc 1 n, j * piPoly Fq j := by
  rw [primorialPoly_def, natDegree_prod_of_monic _ _ fun _ hP => (mem_irredsUpTo_props hP).1,
    Finset.sum_biUnion fun d₁ _ d₂ _ hne =>
      pairwiseDisjoint_monicIrredPolysOfNatDegree trivial trivial hne]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl fun P hP => ((mem_monicIrredPolysOfNatDegree j).mp hP).2.2,
    Finset.sum_const, smul_eq_mul, mul_comm, piPoly_def]

/-- Sharp geometric bound `\deg \mathcal{P}(n) ≤ \frac{q}{q - 1} q^n` (`Eq. (6.2)`). -/
theorem natDegree_primorialPoly_le_div (Fq : Type*) [Field Fq] [Finite Fq] [DecidableEq Fq]
    (n : ℕ) :
    ((primorialPoly Fq n).natDegree : ℝ) ≤
      ((Nat.card Fq : ℝ) / ((Nat.card Fq : ℝ) - 1)) * (Nat.card Fq : ℝ) ^ n := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq1_pos : 0 < q - 1 := by linarith [two_le_card_fq Fq]
  have hsum_nat : (primorialPoly Fq n).natDegree ≤ ∑ j ∈ Finset.Icc 1 n, Nat.card Fq ^ j := by
    rw [natDegree_primorialPoly]
    exact Finset.sum_le_sum fun j hj => nat_mul_piPoly_le (Finset.mem_Icc.mp hj).1
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, q ^ j ≤ (q / (q - 1)) * q ^ m := fun m => by
    induction m with
    | zero =>
      simp only [Order.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, pow_zero, mul_one]
      positivity
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
      refine (add_le_add_left ih _).trans_eq ?_
      rw [pow_succ]; field_simp [hq1_pos.ne']; ring
  exact (by simpa [q] using Nat.cast_le (α := ℝ).mpr hsum_nat : _ ≤ ∑ j ∈ _, q ^ j).trans (hgeom n)

/-- Convenient degree bound `\deg \mathcal{P}(n) ≤ 2 q^n` (`Eq. (6.2)`). -/
theorem natDegree_primorialPoly_le_two_mul (Fq : Type*) [Field Fq] [Finite Fq] [DecidableEq Fq]
    (n : ℕ) :
    ((primorialPoly Fq n).natDegree : ℝ) ≤ 2 * (Nat.card Fq : ℝ) ^ n := by
  refine (natDegree_primorialPoly_le_div Fq n).trans ?_
  rw [← zetaPolyAtTwo_eq_div Fq]
  exact mul_le_mul_of_nonneg_right (zetaPolyAtTwo_le_two Fq) (by positivity)

private lemma card_fq_le_natDegree_primorialPoly {Fq : Type*} [Field Fq] [Finite Fq]
    [DecidableEq Fq] {n : ℕ} (hn : 1 ≤ n) :
    Nat.card Fq ≤ (primorialPoly Fq n).natDegree := by
  rw [natDegree_primorialPoly, ← piPoly_one, ← one_mul (piPoly Fq 1)]
  exact Finset.single_le_sum (f := fun j => j * piPoly Fq j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)

private lemma monicIrredDivisors_prod_of_irred {Fq : Type*} [Field Fq] [Finite Fq]
    {T : Finset Fq[X]} (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) :
    monicIrredDivisors (∏ P ∈ T, P) = T := by
  have hm : (∏ P ∈ T, P).Monic := monic_prod_of_monic T _ fun P hP => (hT P hP).1
  ext Q; rw [mem_monicIrredDivisors hm.ne_zero]
  refine ⟨fun ⟨hQm, hQi, hdvd⟩ => ?_, fun hQT =>
    ⟨(hT Q hQT).1, (hT Q hQT).2, Finset.dvd_prod_of_mem _ hQT⟩⟩
  obtain ⟨P, hPT, hQP⟩ := (Prime.dvd_finsetProd_iff hQi.prime id).mp hdvd
  exact eq_of_monic_of_associated hQm (hT P hPT).1 (hQi.associated_of_dvd (hT P hPT).2 hQP) ▸ hPT

private lemma exists_subset_prod_eq_of_dvd_prod {Fq : Type*} [Field Fq]
    {S : Finset Fq[X]} (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) {f : Fq[X]} (hfm : f.Monic)
    (hdvd : f ∣ ∏ P ∈ S, P) : ∃ T ⊆ S, ∏ P ∈ T, P = f := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact ⟨∅, Finset.Subset.refl _, by
      simpa using (eq_one_of_monic_natDegree_zero hfm
        (natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd))).symm⟩
  | @insert P s hPs ih =>
    obtain ⟨hPm, hPi⟩ := hS P (Finset.mem_insert_self P s)
    have hs : ∀ Q ∈ s, Q.Monic ∧ Irreducible Q := fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.prod_insert hPs] at hdvd
    by_cases hPf : P ∣ f
    · obtain ⟨g, rfl⟩ := hPf
      have hgm : g.Monic := by
        have hlc := hfm.leadingCoeff; rwa [leadingCoeff_mul, hPm.leadingCoeff, one_mul] at hlc
      obtain ⟨T', hT's, hT'prod⟩ := ih hs hgm ((mul_dvd_mul_iff_left hPm.ne_zero).mp hdvd)
      exact ⟨insert P T', Finset.insert_subset_insert P hT's,
        by rw [Finset.prod_insert (fun h => hPs (hT's h)), hT'prod]⟩
    · obtain ⟨T', hT's, hT'prod⟩ :=
        ih hs hfm ((hPi.coprime_iff_not_dvd.mpr hPf).symm.dvd_of_dvd_mul_left hdvd)
      exact ⟨T', hT's.trans (Finset.subset_insert P s), hT'prod⟩

private lemma prod_dvd_prod_of_subset {Fq : Type*} [CommSemiring Fq]
    {T S : Finset Fq[X]} (hTS : T ⊆ S) : (∏ P ∈ T, P) ∣ ∏ P ∈ S, P := by
  classical
  exact ⟨∏ P ∈ S \ T, P, by rw [← Finset.prod_sdiff hTS, mul_comm]⟩

/-- Explicit bijection between subsets of monic irreducibles of degree `≤ n` and monic divisors
of `primorialPoly Fq n`. -/
noncomputable def monicDivisorsPrimorialEquiv (Fq : Type*) [Field Fq] [Finite Fq] [DecidableEq Fq]
    (n : ℕ) :
    {T : Finset Fq[X] //
        T ∈ ((Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq)).powerset} ≃
      {f : Fq[X] // f ∈ monicDivisors (primorialPoly Fq n)} := by
  let S := (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq)
  have hS : ∀ P ∈ S, P.Monic ∧ Irreducible P := fun P hP =>
    ⟨(mem_irredsUpTo_props hP).1, (mem_irredsUpTo_props hP).2.1⟩
  refine
    { toFun := fun T => ⟨∏ P ∈ T.1, P, (mem_monicDivisors_of_ne_zero
        (primorialPoly_ne_zero Fq n)).mpr
          ⟨monic_prod_of_monic T.1 _ fun P hP => (hS P (Finset.mem_powerset.mp T.2 hP)).1, by
            rw [primorialPoly_def]; exact prod_dvd_prod_of_subset (Finset.mem_powerset.mp T.2)⟩⟩
      invFun := fun f => ⟨monicIrredDivisors f.1, Finset.mem_powerset.mpr fun P hP => by
        obtain ⟨hfm, hdvd⟩ :=
          (mem_monicDivisors_of_ne_zero (primorialPoly_ne_zero Fq n)).mp f.2
        obtain ⟨hPm, hPi, hPf⟩ := (mem_monicIrredDivisors hfm.ne_zero).mp hP
        have hmem : P ∈ monicIrredDivisors (primorialPoly Fq n) :=
          (mem_monicIrredDivisors (primorialPoly_ne_zero Fq n)).mpr ⟨hPm, hPi, hPf.trans hdvd⟩
        rwa [primorialPoly_def, monicIrredDivisors_prod_of_irred hS] at hmem⟩
      left_inv := fun T => Subtype.ext <|
        monicIrredDivisors_prod_of_irred fun P hP => hS P (Finset.mem_powerset.mp T.2 hP)
      right_inv := fun f => Subtype.ext <| by
        dsimp only
        obtain ⟨hfm, hdvd⟩ := (mem_monicDivisors_of_ne_zero (primorialPoly_ne_zero Fq n)).mp f.2
        have hdvd' : f.1 ∣ ∏ P ∈ S, P := by simpa [primorialPoly_def, S] using hdvd
        obtain ⟨T, hTS, hprod⟩ := exists_subset_prod_eq_of_dvd_prod hS hfm hdvd'
        rw [← hprod, monicIrredDivisors_prod_of_irred fun P hP => hS P (hTS hP)] }

/-- The monic divisors of `primorialPoly Fq n` are the subset products over monic irreducibles of
degree `≤ n`. -/
theorem monicDivisors_primorialPoly_eq_image (Fq : Type*) [Field Fq] [Finite Fq] [DecidableEq Fq]
    (n : ℕ) :
    monicDivisors (primorialPoly Fq n) =
      (((Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq)).powerset).image
        (fun T => ∏ P ∈ T, P) := by
  let e := monicDivisorsPrimorialEquiv Fq n
  ext f; rw [Finset.mem_image]
  exact ⟨fun hf => ⟨(e.symm ⟨f, hf⟩).1, (e.symm ⟨f, hf⟩).2,
      congrArg Subtype.val (e.apply_symm_apply ⟨f, hf⟩)⟩,
    fun ⟨T, hT, hprod⟩ => hprod ▸ (e ⟨T, hT⟩).2⟩

/-- `primorialPoly Fq n` has `2 ^ PiPoly Fq n` monic divisors. -/
theorem card_monicDivisors_primorialPoly (Fq : Type*) [Field Fq] [Finite Fq] [DecidableEq Fq]
    (n : ℕ) :
    (monicDivisors (primorialPoly Fq n)).card = 2 ^ PiPoly Fq n := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (monicDivisorsPrimorialEquiv Fq n),
    Fintype.card_coe, Finset.card_powerset, ← PiPoly_eq_card_biUnion]

private lemma sum_monicDivisors_primorialPoly_prod {Fq : Type*} [Field Fq] [Finite Fq]
    [DecidableEq Fq] (n : ℕ) (g : Fq[X] → ℂ) :
    ∑ f ∈ monicDivisors (primorialPoly Fq n), ∏ P ∈ monicIrredDivisors f, g P =
      ∏ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq), (1 + g P) := by
  let S := (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq)
  rw [show (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq) = S from rfl,
    Finset.prod_congr rfl (fun P _ => add_comm 1 (g P)), Finset.prod_add_one]
  let e := monicDivisorsPrimorialEquiv Fq n
  rw [← Finset.sum_coe_sort S.powerset, ← Finset.sum_coe_sort (monicDivisors (primorialPoly Fq n)),
    ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hinv : monicIrredDivisors (e T).1 = T.1 := congrArg Subtype.val (e.symm_apply_apply T)
  change (∏ P ∈ monicIrredDivisors (e T).1, g P) = ∏ P ∈ T.1, g P; rw [hinv]

private lemma polyNorm_finset_prod {Fq : Type*} [Field Fq] (T : Finset Fq[X]) :
    polyNorm (∏ P ∈ T, P) = ∏ P ∈ T, polyNorm P := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert P s hPs ih => rw [Finset.prod_insert hPs, Finset.prod_insert hPs, polyNorm_mul, ih]

private lemma sum_monicDivisors_primorialPoly_div_polyNorm {Fq : Type*} [Field Fq] [Finite Fq]
    [DecidableEq Fq] (n : ℕ) (δ : Fq[X] → ℤ) :
    ∑ f ∈ monicDivisors (primorialPoly Fq n), (prescribedSignMult δ f : ℂ) / (polyNorm f : ℂ) =
      ∏ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq),
        (1 + (δ P : ℂ) / (polyNorm P : ℂ)) := by
  rw [← sum_monicDivisors_primorialPoly_prod n (fun P => (δ P : ℂ) / (polyNorm P : ℂ))]
  let e := monicDivisorsPrimorialEquiv Fq n
  refine Finset.sum_congr rfl fun f hf => ?_
  have hprod : ∏ P ∈ monicIrredDivisors f, P = f :=
    congrArg Subtype.val (e.apply_symm_apply ⟨f, hf⟩)
  rw [Finset.prod_div_distrib, prescribedSignMult_def, Int.cast_prod]
  congr 1; conv_lhs => rw [← hprod, polyNorm_finset_prod, Nat.cast_prod]

private lemma norm_prescribedSignMult_eq_one {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    {n : ℕ} {δ : Fq[X] → ℤ}
    (hδ : ∀ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq), δ P = 1 ∨ δ P = -1)
    {f : Fq[X]} (hf : f ∈ monicDivisors (primorialPoly Fq n)) :
    ‖(prescribedSignMult δ f : ℂ)‖ = 1 := by
  have hsub := Finset.mem_powerset.mp ((monicDivisorsPrimorialEquiv Fq n).symm ⟨f, hf⟩).2
  rw [prescribedSignMult_def, Int.cast_prod, Complex.norm_prod]
  refine Finset.prod_eq_one fun P hP => ?_
  rcases hδ P (hsub hP) with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num

/-- **Indicator identity `Eq. (6.1)` (Section 6, L1524–1526)**:
for `¬ 2 ∣ |Fq|`, `n < N`, `δ_P ∈ {-1, 1}`, and `Q ∈ monicIrredPolysOfNatDegree Fq N`,
`∑_{f ∣ P(n)} δ_f χ_Q(f) = ∏_{deg P ≤ n} (1 + δ_P χ_Q(P))` equals `2 ^ PiPoly Fq n` if
`Q ∈ prescribedSignIrreds Fq N n δ` and `0` otherwise. -/
theorem keyOmega_indicator {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (hq : ¬ 2 ∣ Nat.card Fq) {N n : ℕ} (hnN : n < N) {δ : Fq[X] → ℤ}
    (hδ : ∀ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq), δ P = 1 ∨ δ P = -1)
    {Q : Fq[X]} (hQ : Q ∈ monicIrredPolysOfNatDegree Fq N) :
    (∑ f ∈ monicDivisors (primorialPoly Fq n),
        (prescribedSignMult δ f : ℂ) * dirichletEval (quadDirichletChar Q) f =
      ∏ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq),
        (1 + (δ P : ℂ) * dirichletEval (quadDirichletChar Q) P)) ∧
    (∏ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq),
        (1 + (δ P : ℂ) * dirichletEval (quadDirichletChar Q) P) =
      if Q ∈ prescribedSignIrreds Fq N n δ then (2 : ℂ) ^ PiPoly Fq n else 0) := by
  let S := (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq)
  let e := monicDivisorsPrimorialEquiv Fq n
  refine ⟨?_, ?_⟩
  · rw [← sum_monicDivisors_primorialPoly_prod n
      (fun P => (δ P : ℂ) * dirichletEval (quadDirichletChar Q) P)]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hprod : ∏ P ∈ monicIrredDivisors f, P = f :=
      congrArg Subtype.val (e.apply_symm_apply ⟨f, hf⟩)
    have hmap : ∏ P ∈ monicIrredDivisors f, dirichletEval (quadDirichletChar Q) P =
        dirichletEval (quadDirichletChar Q) (∏ P ∈ monicIrredDivisors f, P) := by
      classical
      induction (monicIrredDivisors f) using Finset.induction_on with
      | empty => simp
      | @insert P s hPs ih =>
        rw [Finset.prod_insert hPs, Finset.prod_insert hPs, dirichletEval_mul, ih]
    rw [Finset.prod_mul_distrib, prescribedSignMult_def, Int.cast_prod, hmap, hprod]
  · obtain ⟨hQm, hQi, hQdeg⟩ := (mem_monicIrredPolysOfNatDegree N).mp hQ
    have hval_pm : ∀ P ∈ S, dirichletEval (quadDirichletChar Q) P = 1 ∨
        dirichletEval (quadDirichletChar Q) P = -1 := fun P hP => by
      obtain ⟨hPm, hPi, _, hPn⟩ := mem_irredsUpTo_props hP
      have hcop : IsCoprime P Q := hPi.coprime_iff_not_dvd.mpr fun hdvd => by
        have heq := eq_of_monic_of_associated hPm hQm (hPi.associated_of_dvd hQi hdvd)
        rw [heq, hQdeg] at hPn; omega
      have hne0 := (dirichletEval_ne_zero_iff (quadDirichletChar Q) P).mpr hcop
      rw [quadDirichletChar_eval_of_monic hq hQm P] at hne0 ⊢
      split_ifs at hne0 ⊢ with h0 h1
      · exact absurd rfl hne0
      · exact Or.inl rfl
      · exact Or.inr rfl
    by_cases hmem : Q ∈ prescribedSignIrreds Fq N n δ
    · rw [ite_eq_left hmem]
      have hall := (mem_prescribedSignIrreds.mp hmem).2
      have htwo : ∀ P ∈ S, 1 + (δ P : ℂ) * dirichletEval (quadDirichletChar Q) P = 2 :=
        fun P hP => by
          rw [hall P hP]; rcases hδ P hP with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num
      rw [show (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq) = S from rfl,
        Finset.prod_congr rfl htwo, Finset.prod_const, ← PiPoly_eq_card_biUnion]
    · rw [ite_eq_right hmem]
      have hnot : ¬ ∀ P ∈ S, dirichletEval (quadDirichletChar Q) P = (δ P : ℂ) :=
        fun hall => hmem (mem_prescribedSignIrreds.mpr ⟨hQ, hall⟩)
      push Not at hnot; obtain ⟨P, hPS, hPne⟩ := hnot
      refine Finset.prod_eq_zero hPS ?_
      rcases hδ P hPS with h1 | hm1 <;> rcases hval_pm P hPS with hv1 | hvm1
      · exact absurd (hv1.trans (by rw [h1]; norm_num)) hPne
      · rw [h1, hvm1]; norm_num
      · rw [hm1, hv1]; norm_num
      · exact absurd (hvm1.trans (by rw [hm1]; norm_num)) hPne

end PrimorialAndPrescribedSigns

/-! ### 2. Cardinality of `\mathcal{S}_N(n, \{\delta_P\})` (`Lemma 6.1`) -/

section SetPrimes

/-- **Effective `\pi_q(N)` comparison for `|\mathcal{S}_N(n, \{\delta_P\})|` (Section 6, L1537)**:
when `|Fq| % 4 = 1`, `n < N`, and `δ_P ∈ {-1, 1}`,
`|#S_N(n, δ) - π_q(N) / 2 ^ Π_q(n)| ≤ 4 * q ^ (N / 2 + n)`. -/
theorem card_prescribedSignIrreds_sub_piPoly_le {Fq : Type*} [Field Fq] [Finite Fq]
    [DecidableEq Fq] (hq : Nat.card Fq % 4 = 1) {N n : ℕ} (hnN : n < N) {δ : Fq[X] → ℤ}
    (hδ : ∀ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq), δ P = 1 ∨ δ P = -1) :
    |((prescribedSignIrreds Fq N n δ).card : ℝ) -
        (piPoly Fq N : ℝ) / (2 : ℝ) ^ PiPoly Fq n| ≤
      4 * (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2 + (n : ℝ)) := by
  classical
  have hodd : ¬ 2 ∣ Nat.card Fq := odd_card_of_mod_four_omega hq
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq0 : 0 < q := by linarith [two_le_card_fq Fq]
  have hN1 : 1 ≤ N := by omega
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  let Dset := monicDivisors (primorialPoly Fq n)
  have h1_mem : (1 : Fq[X]) ∈ Dset :=
    (mem_monicDivisors_of_ne_zero (primorialPoly_ne_zero Fq n)).mpr ⟨monic_one, one_dvd _⟩
  have hsum_ind : (((prescribedSignIrreds Fq N n δ).card : ℂ) * (2 : ℂ) ^ PiPoly Fq n) =
      (piPoly Fq N : ℂ) +
        ∑ f ∈ Dset.erase 1, (prescribedSignMult δ f : ℂ) *
          ∑ Q ∈ monicIrredPolysOfNatDegree Fq N, dirichletEval (quadDirichletChar Q) f := by
    have hQ_eq : ∀ Q ∈ monicIrredPolysOfNatDegree Fq N,
        (if Q ∈ prescribedSignIrreds Fq N n δ then (2 : ℂ) ^ PiPoly Fq n else 0) =
          ∑ f ∈ Dset, (prescribedSignMult δ f : ℂ) * dirichletEval (quadDirichletChar Q) f :=
      fun Q hQ => ((keyOmega_indicator hodd hnN hδ hQ).1.trans
        (keyOmega_indicator hodd hnN hδ hQ).2).symm
    have hfilt : (monicIrredPolysOfNatDegree Fq N).filter
        (· ∈ prescribedSignIrreds Fq N n δ) = prescribedSignIrreds Fq N n δ := by
      ext Q; simp [mem_prescribedSignIrreds]
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← hfilt, Finset.sum_filter,
      Finset.sum_congr rfl hQ_eq, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]; rw [← Finset.add_sum_erase _ _ h1_mem]; simp [piPoly_def]
  have hterm_bd : ∀ f ∈ Dset.erase 1,
      ‖(prescribedSignMult δ f : ℂ) *
          ∑ Q ∈ monicIrredPolysOfNatDegree Fq N, dirichletEval (quadDirichletChar Q) f‖ ≤
        4 * q ^ ((N : ℝ) / 2 + (n : ℝ)) := fun f hf => by
    obtain ⟨hf_ne1, hf_mem⟩ := Finset.mem_erase.mp hf
    obtain ⟨hfm, hf_dvd⟩ :=
      (mem_monicDivisors_of_ne_zero (primorialPoly_ne_zero Fq n)).mp hf_mem
    have hf_sq : Squarefree f := by
      obtain ⟨k, hk⟩ := hf_dvd; exact (hk ▸ primorialPoly_squarefree Fq n).of_mul_left
    have hf_deg1 : 1 ≤ f.natDegree :=
      Nat.pos_of_ne_zero fun h0 => hf_ne1 (eq_one_of_monic_natDegree_zero hfm h0)
    have hχf : quadDirichletChar f ≠ 1 := quadDirichletChar_ne_one_of_squarefree hodd hf_sq hf_deg1
    have hcomm : ∑ Q ∈ monicIrredPolysOfNatDegree Fq N, dirichletEval (quadDirichletChar Q) f =
        ∑ Q ∈ monicIrredPolysOfNatDegree Fq N, dirichletEval (quadDirichletChar f) Q :=
      Finset.sum_congr rfl fun Q hQ =>
        quadDirichletChar_eval_comm hq ((mem_monicIrredPolysOfNatDegree N).mp hQ).1 hfm
    have hf_deg_le : (f.natDegree : ℝ) ≤ 2 * q ^ n :=
      (Nat.cast_le.mpr (natDegree_le_of_dvd hf_dvd (primorialPoly_ne_zero Fq n))).trans
        (natDegree_primorialPoly_le_two_mul Fq n)
    rw [norm_mul, norm_prescribedSignMult_eq_one hδ hf_mem, one_mul, hcomm]
    calc ‖∑ Q ∈ monicIrredPolysOfNatDegree Fq N, dirichletEval (quadDirichletChar f) Q‖
        ≤ 2 * (f.natDegree : ℝ) * (q ^ ((N : ℝ) / 2) / (N : ℝ)) :=
          norm_sum_monicIrredPolysOfNatDegree_dirichletEval_le_two_mul hf_deg1 hχf hN1
      _ ≤ 2 * (2 * q ^ n) * (q ^ ((N : ℝ) / 2) / 1) := by gcongr
      _ = 4 * q ^ ((N : ℝ) / 2 + (n : ℝ)) := by
          rw [div_one, Real.rpow_add hq0, Real.rpow_natCast]; ring
  have herr_bd : ‖(((prescribedSignIrreds Fq N n δ).card : ℂ) * (2 : ℂ) ^ PiPoly Fq n) -
      (piPoly Fq N : ℂ)‖ ≤ (2 : ℝ) ^ PiPoly Fq n * (4 * q ^ ((N : ℝ) / 2 + (n : ℝ))) := by
    rw [hsum_ind, add_sub_cancel_left]
    have hcard_le : ((Dset.erase 1).card : ℝ) ≤ (2 : ℝ) ^ PiPoly Fq n := by
      have h1 : (Dset.erase 1).card ≤ Dset.card := Finset.card_erase_le
      rw [card_monicDivisors_primorialPoly] at h1; exact_mod_cast h1
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_bd).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]; gcongr
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ PiPoly Fq n := by positivity
  have hreal_id : (((prescribedSignIrreds Fq N n δ).card : ℂ) * (2 : ℂ) ^ PiPoly Fq n) -
      (piPoly Fq N : ℂ) =
      (((((prescribedSignIrreds Fq N n δ).card : ℝ) -
        (piPoly Fq N : ℝ) / (2 : ℝ) ^ PiPoly Fq n) * (2 : ℝ) ^ PiPoly Fq n : ℝ) : ℂ) := by
    push_cast; field_simp [h2pos.ne']
  rw [hreal_id, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos h2pos] at herr_bd
  nlinarith

/-- **Effective `q^N / (2^{\Pi_q(n)} N)` asymptotic for `|\mathcal{S}_N(n, \{\delta_P\})|`**
valid for all `n < N`:
`|#S_N(n, δ) - q^N / (2 ^ Π_q(n) * N)| ≤ 6 * q ^ (N / 2 + n)`. -/
theorem card_prescribedSignIrreds_sub_pow_div_le {Fq : Type*} [Field Fq] [Finite Fq]
    [DecidableEq Fq] (hq : Nat.card Fq % 4 = 1) {N n : ℕ} (hnN : n < N) {δ : Fq[X] → ℤ}
    (hδ : ∀ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq), δ P = 1 ∨ δ P = -1) :
    |((prescribedSignIrreds Fq N n δ).card : ℝ) -
        (Nat.card Fq : ℝ) ^ N / ((2 : ℝ) ^ PiPoly Fq n * (N : ℝ))| ≤
      6 * (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2 + (n : ℝ)) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq Fq
  have hN1 : 1 ≤ N := by omega
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ PiPoly Fq n := one_le_pow₀ (by norm_num)
  have hpnt : |(piPoly Fq N : ℝ) / (2 : ℝ) ^ PiPoly Fq n -
      q ^ N / ((2 : ℝ) ^ PiPoly Fq n * (N : ℝ))| ≤ 2 * q ^ ((N : ℝ) / 2 + (n : ℝ)) := by
    have hdiv : (piPoly Fq N : ℝ) / (2 : ℝ) ^ PiPoly Fq n -
        q ^ N / ((2 : ℝ) ^ PiPoly Fq n * (N : ℝ)) =
        ((piPoly Fq N : ℝ) - q ^ N / (N : ℝ)) / (2 : ℝ) ^ PiPoly Fq n := by
      rw [sub_div, div_div, mul_comm ((N : ℝ)) ((2 : ℝ) ^ PiPoly Fq n)]
    have hq_le : q ^ ((N : ℝ) / 2) ≤ q ^ ((N : ℝ) / 2 + (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hpnt0 : |(piPoly Fq N : ℝ) - q ^ N / (N : ℝ)| ≤ 2 * q ^ ((N : ℝ) / 2) / (N : ℝ) :=
      abs_piPoly_sub_pow_div_le hN1
    rw [hdiv, abs_div, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _)]
    calc |(piPoly Fq N : ℝ) - q ^ N / (N : ℝ)| / (2 : ℝ) ^ PiPoly Fq n
        ≤ (2 * q ^ ((N : ℝ) / 2) / (N : ℝ)) / 1 := by gcongr
      _ ≤ 2 * q ^ ((N : ℝ) / 2) := by rw [div_one]; exact div_le_self (by positivity) hN1_r
      _ ≤ 2 * q ^ ((N : ℝ) / 2 + (n : ℝ)) := mul_le_mul_of_nonneg_left hq_le (by norm_num)
  exact (abs_sub_le _ ((piPoly Fq N : ℝ) / (2 : ℝ) ^ PiPoly Fq n) _).trans
    ((add_le_add (card_prescribedSignIrreds_sub_piPoly_le hq hnN hδ) hpnt).trans_eq (by ring))

private lemma lt_of_le_logQ_sq {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) {N n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : (n : ℝ) ≤ (logQ Fq (N : ℝ)) ^ 2) : n < N := by
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [logQ_def] at hn2; linarith
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hlq1 : 1 < Real.log (Nat.card Fq : ℝ) := by
    have hq5 : (5 : ℝ) ≤ (Nat.card Fq : ℝ) := Nat.ofNat_le_cast.mpr (five_le_card_of_mod_four hq)
    simpa using Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by linarith))
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    have hsq : (3 / 2 : ℝ) ^ 2 ≤ Real.exp 1 := by
      calc (3 / 2 : ℝ) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) (by linarith) 2
        _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlog2 : Real.log 2 < 1 := by simpa using Real.log_lt_log (by norm_num) h2_lt_e
  set t : ℝ := Real.sqrt (N : ℝ)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht_sq : t ^ 2 = (N : ℝ) := Real.sq_sqrt (by linarith)
  have hlog_t : Real.log t < t / 2 := by
    have h1 := Real.add_one_le_exp (Real.log (t / 2))
    rw [Real.exp_log (by positivity)] at h1
    have h2 : Real.log t = Real.log (t / 2) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num), div_mul_cancel₀ _ two_ne_zero]
    linarith
  have hlogN : Real.log (N : ℝ) < t := by rw [← ht_sq, Real.log_pow]; push_cast; linarith
  have hlq0 : 0 ≤ logQ Fq (N : ℝ) := div_nonneg (Real.log_nonneg hN1_r) (by linarith)
  have hlq_lt : logQ Fq (N : ℝ) < t :=
    (div_le_self (Real.log_nonneg hN1_r) hlq1.le).trans_lt hlogN
  have hn_lt : (n : ℝ) < (N : ℝ) := by nlinarith [ht_sq]
  exact_mod_cast hn_lt

/-- **`Lemma 6.1` (Section 6, L1518–1521)**:
when `|Fq| % 4 = 1`, `1 ≤ n ≤ (log_q N)^2`, and `δ_P ∈ {-1, 1}`,
`|#S_N(n, δ) - q^N / (2 ^ Π_q(n) * N)| ≤ 6 * q ^ (N / 2 + n)`. -/
theorem setPrimes_asymp {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (hq : Nat.card Fq % 4 = 1) {N n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : (n : ℝ) ≤ (logQ Fq (N : ℝ)) ^ 2) {δ : Fq[X] → ℤ}
    (hδ : ∀ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq), δ P = 1 ∨ δ P = -1) :
    |((prescribedSignIrreds Fq N n δ).card : ℝ) -
        (Nat.card Fq : ℝ) ^ N / ((2 : ℝ) ^ PiPoly Fq n * (N : ℝ))| ≤
      6 * (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2 + (n : ℝ)) :=
  card_prescribedSignIrreds_sub_pow_div_le hq (lt_of_le_logQ_sq hq hn1 hn2) hδ

end SetPrimes

/-! ### 3. First Moment over Prescribed-Sign Primes (`Proposition 6.2`) -/

section OmegaProposition

private noncomputable def monicPolysUpTo (Fq : Type*) [Field Fq] [Finite Fq] [DecidableEq Fq]
    (A : ℕ) : Finset Fq[X] :=
  (Finset.range (A + 1)).biUnion (monicPolysOfNatDegree Fq)

private lemma mem_monicPolysUpTo {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    {A : ℕ} {F : Fq[X]} :
    F ∈ monicPolysUpTo Fq A ↔ F.Monic ∧ F.natDegree ≤ A := by
  rw [monicPolysUpTo, Finset.mem_biUnion]
  refine ⟨fun ⟨k, hk, hFk⟩ => ?_, fun ⟨hFm, hFA⟩ =>
    ⟨F.natDegree, Finset.mem_range.mpr (by omega), (mem_monicPolysOfNatDegree _).mpr ⟨hFm, rfl⟩⟩⟩
  obtain ⟨hFm, rfl⟩ := (mem_monicPolysOfNatDegree k).mp hFk
  exact ⟨hFm, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩

private lemma pairwiseDisjoint_monicPolysOfNatDegree (Fq : Type*) [Field Fq] [Finite Fq] :
    (Set.univ : Set ℕ).PairwiseDisjoint (monicPolysOfNatDegree Fq) := by
  intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
  exact fun F h₁ h₂ => hne (((mem_monicPolysOfNatDegree k₁).mp h₁).2.symm.trans
    ((mem_monicPolysOfNatDegree k₂).mp h₂).2)

private lemma sum_monicPolysUpTo_inv_polyNorm (Fq : Type*) [Field Fq] [Finite Fq] [DecidableEq Fq]
    (A : ℕ) :
    ∑ F ∈ monicPolysUpTo Fq A, (1 : ℝ) / (polyNorm F : ℝ) = (A : ℝ) + 1 := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq0 : q ≠ 0 := by linarith [two_le_card_fq Fq]
  rw [monicPolysUpTo, Finset.sum_biUnion fun k₁ _ k₂ _ hne =>
    pairwiseDisjoint_monicPolysOfNatDegree Fq trivial trivial hne]
  have hslice : ∀ k ∈ Finset.range (A + 1),
      ∑ F ∈ monicPolysOfNatDegree Fq k, (1 : ℝ) / (polyNorm F : ℝ) = 1 := fun k _ => by
    have hterm : ∀ F ∈ monicPolysOfNatDegree Fq k, (1 : ℝ) / (polyNorm F : ℝ) = 1 / q ^ k :=
      fun F hF => by
        obtain ⟨hFm, hFd⟩ := (mem_monicPolysOfNatDegree k).mp hF
        rw [hFm.polyNorm, hFd, Nat.cast_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_monicPolysOfNatDegree, nsmul_eq_mul,
      Nat.cast_pow, mul_one_div_cancel (pow_ne_zero k hq0)]
  rw [Finset.sum_congr rfl hslice, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast; ring

private lemma sum_monicPolysUpTo_inv_polyNorm_sq_sub (Fq : Type*) [Field Fq] [Finite Fq]
    [DecidableEq Fq] (K : ℕ) :
    ‖(∑ h ∈ monicPolysUpTo Fq K, (1 : ℂ) / ((polyNorm h : ℂ) ^ 2)) - (zetaPolyAtTwo Fq : ℂ)‖ ≤
      2 * ((Nat.card Fq : ℝ)⁻¹) ^ (K + 1) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq Fq
  have hq0 : 0 < q := by linarith
  have hreal_sum : ∑ h ∈ monicPolysUpTo Fq K, (1 : ℝ) / ((polyNorm h : ℝ) ^ 2) =
      ∑ k ∈ Finset.range (K + 1), (q⁻¹) ^ k := by
    rw [monicPolysUpTo, Finset.sum_biUnion fun k₁ _ k₂ _ hne =>
      pairwiseDisjoint_monicPolysOfNatDegree Fq trivial trivial hne]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hterm : ∀ h ∈ monicPolysOfNatDegree Fq k,
        (1 : ℝ) / ((polyNorm h : ℝ) ^ 2) = 1 / (q ^ k) ^ 2 := fun h hh => by
      obtain ⟨hhm, hhd⟩ := (mem_monicPolysOfNatDegree k).mp hh
      rw [hhm.polyNorm, hhd, Nat.cast_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_monicPolysOfNatDegree, nsmul_eq_mul,
      Nat.cast_pow, sq, mul_one_div, div_mul_cancel_left₀ (pow_ne_zero k hq0.ne'), inv_pow]
  have hgeom_id : zetaPolyAtTwo Fq - ∑ k ∈ Finset.range (K + 1), (q⁻¹) ^ k =
      zetaPolyAtTwo Fq * (q⁻¹) ^ (K + 1) := by
    have h1q : 1 - q⁻¹ ≠ 0 := by linarith [inv_lt_one_of_one_lt₀ (by linarith : 1 < q)]
    have hmul : (1 - q⁻¹) * ∑ k ∈ Finset.range (K + 1), (q⁻¹) ^ k = 1 - (q⁻¹) ^ (K + 1) := by
      simpa [mul_comm] using geom_sum_mul_neg (q⁻¹) (K + 1)
    rw [zetaPolyAtTwo_def]
    calc (1 - q⁻¹)⁻¹ - ∑ k ∈ Finset.range (K + 1), (q⁻¹) ^ k
        = (1 - q⁻¹)⁻¹ * (1 - (1 - q⁻¹) * ∑ k ∈ Finset.range (K + 1), (q⁻¹) ^ k) := by
            rw [mul_sub, mul_one, inv_mul_cancel_left₀ h1q]
      _ = (1 - q⁻¹)⁻¹ * (q⁻¹) ^ (K + 1) := by rw [hmul]; ring
  have hcast : (∑ h ∈ monicPolysUpTo Fq K, (1 : ℂ) / ((polyNorm h : ℂ) ^ 2)) -
      (zetaPolyAtTwo Fq : ℂ) =
      (((∑ h ∈ monicPolysUpTo Fq K, (1 : ℝ) / ((polyNorm h : ℝ) ^ 2)) -
        zetaPolyAtTwo Fq : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, hreal_sum, abs_sub_comm, hgeom_id,
    abs_of_nonneg (mul_nonneg (zero_le_one.trans (one_lt_zetaPolyAtTwo Fq).le) (by positivity))]
  exact mul_le_mul_of_nonneg_right (zetaPolyAtTwo_le_two Fq) (by positivity)

private lemma L1ChiD_eq_sum_monicPolysUpTo {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (hq : ¬ 2 ∣ Nat.card Fq) {N A : ℕ} (hN1 : 1 ≤ N) (hNA : N ≤ A) {Q : Fq[X]}
    (hQ : Q ∈ monicIrredPolysOfNatDegree Fq N) :
    L1ChiD Fq Q = ∑ F ∈ monicPolysUpTo Fq A,
      dirichletEval (quadDirichletChar Q) F / (polyNorm F : ℂ) := by
  obtain ⟨hQm, hQi, hQd⟩ := (mem_monicIrredPolysOfNatDegree N).mp hQ
  have hχ : quadDirichletChar Q ≠ 1 :=
    quadDirichletChar_ne_one_of_squarefree hq hQi.squarefree (by omega)
  rw [L1ChiD_def, dirichletL_def, tsum_eq_sum (s := Finset.range (A + 1)) fun k hk => by
    have hkA : A + 1 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
    rw [dirichletLCoeff_eq_zero_of_ne_one hQm.ne_zero hχ (by omega), zero_mul],
    monicPolysUpTo, Finset.sum_biUnion fun k₁ _ k₂ _ hne =>
      pairwiseDisjoint_monicPolysOfNatDegree Fq trivial trivial hne]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dirichletLCoeff_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun F hF => ?_
  obtain ⟨hFm, hFd⟩ := (mem_monicPolysOfNatDegree k).mp hF
  rw [mul_one, Complex.cpow_neg, Complex.cpow_natCast, hFm.polyNorm, hFd, Nat.cast_pow,
    div_eq_mul_inv]

private lemma card_irred_filter_dvd_le_natDegree {Fq : Type*} [Field Fq] [Finite Fq]
    {N : ℕ} (hN1 : 1 ≤ N) {M : Fq[X]} (hMm : M.Monic)
    [DecidablePred (fun Q : Fq[X] => Q ∣ M)] :
    ((monicIrredPolysOfNatDegree Fq N).filter (· ∣ M)).card ≤ M.natDegree := by
  classical
  let B := (monicIrredPolysOfNatDegree Fq N).filter (· ∣ M)
  have hsub : B ⊆ monicIrredDivisors M := fun Q hQ => by
    obtain ⟨hQN, hQM⟩ := Finset.mem_filter.mp hQ
    obtain ⟨hQm, hQi, _⟩ := (mem_monicIrredPolysOfNatDegree N).mp hQN
    exact (mem_monicIrredDivisors hMm.ne_zero).mpr ⟨hQm, hQi, hQM⟩
  have hdeg := natDegree_le_of_dvd (prod_dvd_of_subset_monicIrredDivisors hMm.ne_zero hsub)
    hMm.ne_zero
  rw [natDegree_prod_of_monic B _ fun Q hQ =>
    ((mem_monicIrredPolysOfNatDegree N).mp (Finset.mem_filter.mp hQ).1).1,
    Finset.sum_congr rfl fun Q hQ =>
      ((mem_monicIrredPolysOfNatDegree N).mp (Finset.mem_filter.mp hQ).1).2.2,
    Finset.sum_const, smul_eq_mul] at hdeg
  exact (mul_one B.card).symm.trans_le ((Nat.mul_le_mul_left _ hN1).trans hdeg)

private lemma prod_irred_dvd_of_dvd_sq {Fq : Type*} [Field Fq] {T : Finset Fq[X]}
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) {g : Fq[X]} (hdvd : (∏ P ∈ T, P) ∣ g ^ 2) :
    (∏ P ∈ T, P) ∣ g := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert P s hPs ih =>
    rw [Finset.prod_insert hPs] at hdvd ⊢
    obtain ⟨hPm, hPi⟩ := hT P (Finset.mem_insert_self P s)
    have hs : ∀ Q ∈ s, Q.Monic ∧ Irreducible Q := fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ)
    exact (isCoprime_irred_prod_of_notMem hPm hPi hs hPs).mul_dvd
      (hPi.prime.dvd_of_dvd_pow ((dvd_mul_right P _).trans hdvd))
      (ih hs ((dvd_mul_left _ P).trans hdvd))

private lemma isSquare_mul_iff_exists_monic_sq {Fq : Type*} [Field Fq] [Finite Fq]
    [DecidableEq Fq] {n : ℕ} {f : Fq[X]} (hf : f ∈ monicDivisors (primorialPoly Fq n))
    {F : Fq[X]} (hFm : F.Monic) :
    IsSquare (F * f) ↔ ∃ h : Fq[X], h.Monic ∧ F = f * h ^ 2 := by
  obtain ⟨hfm, _⟩ := (mem_monicDivisors_of_ne_zero (primorialPoly_ne_zero Fq n)).mp hf
  refine ⟨fun hsq => ?_, fun ⟨h, _, hF⟩ => hF ▸ ⟨f * h, by ring⟩⟩
  obtain ⟨g, hgm, hg2⟩ := (isSquare_monic_iff_exists_monic_sq (hFm.mul hfm)).mp hsq
  let e := monicDivisorsPrimorialEquiv Fq n
  have hf_prod : ∏ P ∈ monicIrredDivisors f, P = f :=
    congrArg Subtype.val (e.apply_symm_apply ⟨f, hf⟩)
  have hT_irred : ∀ P ∈ monicIrredDivisors f, P.Monic ∧ Irreducible P := fun P hP => by
    have hm := (mem_monicIrredDivisors hfm.ne_zero).mp hP; exact ⟨hm.1, hm.2.1⟩
  have hfdvd_g : f ∣ g := by
    rw [← hf_prod]
    exact prod_irred_dvd_of_dvd_sq hT_irred (by rw [hf_prod, hg2]; exact dvd_mul_left f F)
  obtain ⟨h, rfl⟩ := hfdvd_g
  have hhm : h.Monic := by
    have hlc := hgm.leadingCoeff; rwa [leadingCoeff_mul, hfm.leadingCoeff, one_mul] at hlc
  exact ⟨h, hhm, mul_left_cancel₀ hfm.ne_zero (by rw [mul_comm f F, ← hg2]; ring)⟩

private lemma innerSum_isSquare_sub_le {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : ¬ 2 ∣ Nat.card Fq) {N : ℕ} (hN1 : 1 ≤ N) {M : Fq[X]} (hMm : M.Monic) :
    ‖(∑ Q ∈ monicIrredPolysOfNatDegree Fq N, dirichletEval (quadDirichletChar Q) (M ^ 2)) -
        (piPoly Fq N : ℂ)‖ ≤ (M.natDegree : ℝ) := by
  classical
  have hterm : ∀ Q ∈ monicIrredPolysOfNatDegree Fq N,
      dirichletEval (quadDirichletChar Q) (M ^ 2) = if ¬ Q ∣ M then (1 : ℂ) else 0 :=
    fun Q hQ => by
      obtain ⟨hQm, hQi, _⟩ := (mem_monicIrredPolysOfNatDegree N).mp hQ
      have hcop_iff : IsCoprime Q (M ^ 2) ↔ ¬ Q ∣ M := by
        rw [IsCoprime.pow_right_iff (by norm_num : 0 < 2), hQi.coprime_iff_not_dvd]
      have hev := quadDirichletChar_eval_of_isSquare hq hQm.ne_zero ⟨M, sq M⟩
      dsimp only at hev; rw [hev]
      by_cases hQM : Q ∣ M
      · simp [hQM, mt hcop_iff.mp (not_not.mpr hQM)]
      · simp [hQM, hcop_iff.mpr hQM]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  have hsplit : (monicIrredPolysOfNatDegree Fq N).card =
      ((monicIrredPolysOfNatDegree Fq N).filter (fun Q => ¬ Q ∣ M)).card +
        ((monicIrredPolysOfNatDegree Fq N).filter (· ∣ M)).card := by
    rw [← Finset.card_filter_add_card_filter_not (p := fun Q => ¬ Q ∣ M)]
    congr 2; ext Q; simp
  have hdiff : (((monicIrredPolysOfNatDegree Fq N).filter (fun Q => ¬ Q ∣ M)).card : ℂ) -
      (piPoly Fq N : ℂ) =
      -(((monicIrredPolysOfNatDegree Fq N).filter (· ∣ M)).card : ℂ) := by
    rw [piPoly_def, hsplit, Nat.cast_add]; ring
  rw [hdiff, norm_neg, Complex.norm_natCast]
  exact Nat.cast_le.mpr (card_irred_filter_dvd_le_natDegree hN1 hMm)

private lemma innerSum_not_isSquare_le {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) {N : ℕ} (hN1 : 1 ≤ N) {G : Fq[X]} (hGm : G.Monic)
    (hnsq : ¬ IsSquare G) :
    ‖∑ Q ∈ monicIrredPolysOfNatDegree Fq N, dirichletEval (quadDirichletChar Q) G‖ ≤
      2 * (G.natDegree : ℝ) * (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) := by
  classical
  have hodd : ¬ 2 ∣ Nat.card Fq := odd_card_of_mod_four_omega hq
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq1 : (1 : ℝ) ≤ q := by linarith [two_le_card_fq Fq]
  let h := sqPart G; let g₀ := sqFreePart G
  have hhm : h.Monic := sqPart_monic hGm.ne_zero
  have hg₀m : g₀.Monic := sqFreePart_monic hGm.ne_zero
  have hg₀_deg : 1 ≤ g₀.natDegree := one_le_natDegree_sqFreePart_of_not_isSquare hGm hnsq
  have hdecomp : h ^ 2 * g₀ = G := monic_sq_mul_squarefree_part hGm
  have hdegG : G.natDegree = 2 * h.natDegree + g₀.natDegree := by
    rw [← hdecomp, (hhm.pow 2).natDegree_mul hg₀m, hhm.natDegree_pow]
  have hχg₀ : quadDirichletChar g₀ ≠ 1 :=
    quadDirichletChar_ne_one_of_squarefree hodd (squarefree_sqFreePart hGm.ne_zero) hg₀_deg
  have hdiff_le : ‖(∑ Q ∈ monicIrredPolysOfNatDegree Fq N, dirichletEval (quadDirichletChar Q) G) -
      (∑ Q ∈ monicIrredPolysOfNatDegree Fq N, dirichletEval (quadDirichletChar g₀) Q)‖ ≤
      (h.natDegree : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ Q ∈ monicIrredPolysOfNatDegree Fq N,
        ‖dirichletEval (quadDirichletChar Q) G - dirichletEval (quadDirichletChar g₀) Q‖ ≤
          if Q ∣ h then (1 : ℝ) else 0 := fun Q hQ => by
      obtain ⟨hQm, hQi, _⟩ := (mem_monicIrredPolysOfNatDegree N).mp hQ
      rw [← hdecomp, dirichletEval_mul, quadDirichletChar_eval_comm hq hQm hg₀m]
      have hev := quadDirichletChar_eval_of_isSquare hodd hQm.ne_zero ⟨h, sq h⟩
      dsimp only at hev; rw [hev]
      have hcop_iff : IsCoprime Q (h ^ 2) ↔ ¬ Q ∣ h := by
        rw [IsCoprime.pow_right_iff (by norm_num : 0 < 2), hQi.coprime_iff_not_dvd]
      by_cases hQh : Q ∣ h
      · rw [ite_eq_left hQh, ite_eq_right (mt hcop_iff.mp (not_not.mpr hQh)), zero_mul, zero_sub,
          norm_neg]
        exact norm_dirichletEval_le_one hg₀m.ne_zero (quadDirichletChar g₀) Q
      · rw [ite_eq_right hQh, ite_eq_left (hcop_iff.mpr hQh), one_mul, sub_self, norm_zero]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_boole]; exact Nat.cast_le.mpr (card_irred_filter_dvd_le_natDegree hN1 hhm)
  have hg₀_bd : ‖∑ Q ∈ monicIrredPolysOfNatDegree Fq N, dirichletEval (quadDirichletChar g₀) Q‖ ≤
      2 * (g₀.natDegree : ℝ) * q ^ ((N : ℝ) / 2) := by
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    exact (norm_sum_monicIrredPolysOfNatDegree_dirichletEval_le_two_mul hg₀_deg hχg₀ hN1).trans
      ((mul_le_mul_of_nonneg_left (div_le_self (by positivity) hN1_r) (by positivity)))
  have hqN_ge1 : 1 ≤ q ^ ((N : ℝ) / 2) := Real.one_le_rpow hq1 (by positivity)
  have hdeg_ineq : (h.natDegree : ℝ) + 2 * (g₀.natDegree : ℝ) * q ^ ((N : ℝ) / 2) ≤
      2 * (G.natDegree : ℝ) * q ^ ((N : ℝ) / 2) := by
    have hh_le : (h.natDegree : ℝ) ≤ 4 * (h.natDegree : ℝ) * q ^ ((N : ℝ) / 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) h.natDegree]
    rw [hdegG]; push_cast; linarith
  have htri := (norm_le_insert'
    (∑ Q ∈ monicIrredPolysOfNatDegree Fq N, dirichletEval (quadDirichletChar Q) G)
    (∑ Q ∈ monicIrredPolysOfNatDegree Fq N, dirichletEval (quadDirichletChar g₀) Q)).trans_eq
    (add_comm _ _)
  exact htri.trans ((add_le_add hdiff_le hg₀_bd).trans hdeg_ineq)

private lemma omega_sum_swap_eq {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (hodd : ¬ 2 ∣ Nat.card Fq) {N n A : ℕ} (hN1 : 1 ≤ N) (hnN : n < N) (hNA : N ≤ A)
    {δ : Fq[X] → ℤ}
    (hδ : ∀ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq), δ P = 1 ∨ δ P = -1) :
    ∑ Q ∈ prescribedSignIrreds Fq N n δ, L1ChiD Fq Q =
      ((2 : ℂ) ^ PiPoly Fq n)⁻¹ *
        ∑ f ∈ monicDivisors (primorialPoly Fq n), (prescribedSignMult δ f : ℂ) *
          ∑ F ∈ monicPolysUpTo Fq A, ((1 : ℂ) / (polyNorm F : ℂ)) *
            ∑ Q ∈ monicIrredPolysOfNatDegree Fq N, dirichletEval (quadDirichletChar Q) (F * f) := by
  classical
  have h2ne : ((2 : ℂ) ^ PiPoly Fq n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hQ_term : ∀ Q ∈ monicIrredPolysOfNatDegree Fq N,
      (if Q ∈ prescribedSignIrreds Fq N n δ then L1ChiD Fq Q else 0) = ((2 : ℂ) ^ PiPoly Fq n)⁻¹ *
        ((∑ f ∈ monicDivisors (primorialPoly Fq n),
            (prescribedSignMult δ f : ℂ) * dirichletEval (quadDirichletChar Q) f) *
          ∑ F ∈ monicPolysUpTo Fq A, dirichletEval (quadDirichletChar Q) F / (polyNorm F : ℂ)) :=
    fun Q hQ => by
      obtain ⟨h1, h2⟩ := keyOmega_indicator hodd hnN hδ hQ
      rw [h1.trans h2, ← L1ChiD_eq_sum_monicPolysUpTo hodd hN1 hNA hQ]
      split_ifs <;> [rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]; rw [zero_mul, mul_zero]]
  have hfilt : (monicIrredPolysOfNatDegree Fq N).filter
      (· ∈ prescribedSignIrreds Fq N n δ) = prescribedSignIrreds Fq N n δ := by
    ext Q; simp [mem_prescribedSignIrreds]
  rw [← hfilt, Finset.sum_filter, Finset.sum_congr rfl hQ_term, ← Finset.mul_sum]
  congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun Q _ => ?_
  rw [← mul_div_assoc, ← dirichletEval_mul, mul_comm f F, div_eq_mul_inv, one_div, mul_comm]

private lemma omega_ideal_sum_eq {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    [DecidablePred (IsSquare : Fq[X] → Prop)]
    {N n A : ℕ} (hA : ∀ f ∈ monicDivisors (primorialPoly Fq n), f.natDegree ≤ A)
    (δ : Fq[X] → ℤ) :
    ((2 : ℂ) ^ PiPoly Fq n)⁻¹ *
        ∑ f ∈ monicDivisors (primorialPoly Fq n), (prescribedSignMult δ f : ℂ) *
          ∑ F ∈ monicPolysUpTo Fq A, ((1 : ℂ) / (polyNorm F : ℂ)) *
            (if IsSquare (F * f) then (piPoly Fq N : ℂ) else 0) =
      ((piPoly Fq N : ℂ) / (2 : ℂ) ^ PiPoly Fq n) *
        ∑ f ∈ monicDivisors (primorialPoly Fq n),
          ((prescribedSignMult δ f : ℂ) / (polyNorm f : ℂ)) *
            ∑ h ∈ monicPolysUpTo Fq ((A - f.natDegree) / 2), (1 : ℂ) / ((polyNorm h : ℂ) ^ 2) := by
  have hbij_f : ∀ f ∈ monicDivisors (primorialPoly Fq n),
      ∑ F ∈ monicPolysUpTo Fq A, ((1 : ℂ) / (polyNorm F : ℂ)) *
          (if IsSquare (F * f) then (piPoly Fq N : ℂ) else 0) =
        (piPoly Fq N : ℂ) * ((1 / (polyNorm f : ℂ)) *
          ∑ h ∈ monicPolysUpTo Fq ((A - f.natDegree) / 2), (1 : ℂ) / ((polyNorm h : ℂ) ^ 2)) :=
    fun f hf => by
      obtain ⟨hfm, _⟩ := (mem_monicDivisors_of_ne_zero (primorialPoly_ne_zero Fq n)).mp hf
      have hf_leA := hA f hf
      simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]; rw [← mul_assoc, Finset.mul_sum]
      refine (Finset.sum_bij (fun h _ => f * h ^ 2) ?_ ?_ ?_ ?_).symm
      · intro h hh; obtain ⟨hhm, hhdeg⟩ := mem_monicPolysUpTo.mp hh
        exact Finset.mem_filter.mpr ⟨mem_monicPolysUpTo.mpr ⟨hfm.mul (hhm.pow 2), by
          rw [hfm.natDegree_mul (hhm.pow 2), hhm.natDegree_pow]; omega⟩, ⟨f * h, by ring⟩⟩
      · intro h₁ hh₁ h₂ hh₂ heq
        exact (monic_sq_mul_squarefree_unique' (mem_monicPolysUpTo.mp hh₁).1
          (mem_monicPolysUpTo.mp hh₂).1 monic_one monic_one squarefree_one squarefree_one
          (by rw [mul_one, mul_one, mul_left_cancel₀ hfm.ne_zero heq])).1
      · intro F hF; obtain ⟨hF_mem, hsq⟩ := Finset.mem_filter.mp hF
        obtain ⟨hFm, hFA⟩ := mem_monicPolysUpTo.mp hF_mem
        obtain ⟨h, hhm, rfl⟩ := (isSquare_mul_iff_exists_monic_sq hf hFm).mp hsq
        rw [hfm.natDegree_mul (hhm.pow 2), hhm.natDegree_pow] at hFA
        exact ⟨h, mem_monicPolysUpTo.mpr ⟨hhm, by omega⟩, rfl⟩
      · intro h _; rw [polyNorm_mul, polyNorm_pow, Nat.cast_mul, Nat.cast_pow]; ring
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_; rw [hbij_f f hf]; ring

/-- **`Proposition 6.2` (`Eq. (6.3)`, Section 6, L1548–1550)**:
when `|Fq| % 4 = 1`, `1 ≤ n < N`, and `δ_P ∈ {-1, 1}`,
`‖∑_{Q ∈ S_N(n, δ)} L(1, χ_Q) - ζ_A(2) * (π_q(N) / 2 ^ Π_q(n)) * ∏_{deg P ≤ n} (1 + δ_P / |P|)‖`
`≤ 130 * N^2 * q ^ (N / 2 + 2 n)`. -/
theorem omega_sum_L1ChiD {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (hq : Nat.card Fq % 4 = 1) {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) {δ : Fq[X] → ℤ}
    (hδ : ∀ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq), δ P = 1 ∨ δ P = -1) :
    ‖(∑ Q ∈ prescribedSignIrreds Fq N n δ, L1ChiD Fq Q) -
        (zetaPolyAtTwo Fq : ℂ) * ((piPoly Fq N : ℂ) / (2 : ℂ) ^ PiPoly Fq n) *
          ∏ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq),
            (1 + (δ P : ℂ) / (polyNorm P : ℂ))‖ ≤
      130 * (N : ℝ) ^ 2 * (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2 + 2 * (n : ℝ)) := by
  classical
  have hodd : ¬ 2 ∣ Nat.card Fq := odd_card_of_mod_four_omega hq
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq0 : 0 < q := by linarith [two_le_card_fq Fq]
  have hN1 : 1 ≤ N := by omega
  let degP := (primorialPoly Fq n).natDegree
  have hdegP_ge5 : 5 ≤ degP :=
    (five_le_card_of_mod_four hq).trans (card_fq_le_natDegree_primorialPoly hn1)
  let A : ℕ := 2 * N * degP
  have hNA : N ≤ A := by dsimp only [A]; nlinarith
  have hA1 : 1 ≤ A := by omega
  let Dset := monicDivisors (primorialPoly Fq n)
  let Fset := monicPolysUpTo Fq A
  let inner (G : Fq[X]) : ℂ :=
    ∑ Q ∈ monicIrredPolysOfNatDegree Fq N, dirichletEval (quadDirichletChar Q) G
  let ideal (G : Fq[X]) : ℂ := if IsSquare G then (piPoly Fq N : ℂ) else 0
  have hf_leA_all : ∀ f ∈ Dset, f.natDegree ≤ A := fun f hf =>
    (natDegree_le_of_dvd ((mem_monicDivisors_of_ne_zero (primorialPoly_ne_zero Fq n)).mp hf).2
      (primorialPoly_ne_zero Fq n)).trans (by dsimp only [A]; nlinarith)
  have hpt_bd : ∀ f ∈ Dset, ∀ F ∈ Fset,
      ‖inner (F * f) - ideal (F * f)‖ ≤ 4 * (A : ℝ) * q ^ ((N : ℝ) / 2) := fun f hf F hF => by
    obtain ⟨hfm, _⟩ := (mem_monicDivisors_of_ne_zero (primorialPoly_ne_zero Fq n)).mp hf
    obtain ⟨hFm, hFA⟩ := mem_monicPolysUpTo.mp hF
    have hqN_ge1 : 1 ≤ q ^ ((N : ℝ) / 2) :=
      Real.one_le_rpow (by linarith [two_le_card_fq Fq]) (by positivity)
    dsimp only [ideal]
    by_cases hsq : IsSquare (F * f)
    · rw [ite_eq_left hsq]
      obtain ⟨h, hhm, rfl⟩ := (isSquare_mul_iff_exists_monic_sq hf hFm).mp hsq
      have hdeg_fh : (f * h).natDegree ≤ A := by
        rw [hfm.natDegree_mul hhm]; rw [hfm.natDegree_mul (hhm.pow 2), hhm.natDegree_pow] at hFA
        omega
      have heq_sq : f * h ^ 2 * f = (f * h) ^ 2 := by ring
      dsimp only [inner]; rw [heq_sq]
      have hAr_nn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
      exact (innerSum_isSquare_sub_le hodd hN1 (hfm.mul hhm)).trans
        ((Nat.cast_le.mpr hdeg_fh).trans (by nlinarith))
    · rw [ite_eq_right hsq, sub_zero]
      have hdeg_Ff : (F * f).natDegree ≤ 2 * A := by
        rw [hFm.natDegree_mul hfm]; have := hf_leA_all f hf; omega
      have hcast : ((F * f).natDegree : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast hdeg_Ff
      have hnsq_bd : ‖inner (F * f)‖ ≤ 2 * ((F * f).natDegree : ℝ) * q ^ ((N : ℝ) / 2) :=
        innerSum_not_isSquare_le hq hN1 (hFm.mul hfm) hsq
      exact hnsq_bd.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcast zero_le_two)
        (by positivity)).trans_eq (by ring))
  let truncMain : ℂ := ((piPoly Fq N : ℂ) / (2 : ℂ) ^ PiPoly Fq n) *
    ∑ f ∈ Dset, ((prescribedSignMult δ f : ℂ) / (polyNorm f : ℂ)) *
      ∑ h ∈ monicPolysUpTo Fq ((A - f.natDegree) / 2), (1 : ℂ) / ((polyNorm h : ℂ) ^ 2)
  have hD_card : (Dset.card : ℝ) = (2 : ℝ) ^ PiPoly Fq n := by
    exact_mod_cast card_monicDivisors_primorialPoly Fq n
  have herr1 : ‖(∑ Q ∈ prescribedSignIrreds Fq N n δ, L1ChiD Fq Q) - truncMain‖ ≤
      128 * (N : ℝ) ^ 2 * q ^ ((N : ℝ) / 2 + 2 * (n : ℝ)) := by
    dsimp only [truncMain, Dset]
    rw [omega_sum_swap_eq hodd hN1 hnN hNA hδ, ← omega_ideal_sum_eq hf_leA_all δ, ← mul_sub,
      norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, ← Finset.sum_sub_distrib]
    have hA_le : (A : ℝ) ≤ 4 * (N : ℝ) * q ^ n := by
      have hdeg_le := natDegree_primorialPoly_le_two_mul Fq n
      dsimp only [A, degP]; push_cast; nlinarith
    have hA1_le : (A : ℝ) + 1 ≤ 2 * (A : ℝ) := by
      have : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
      linarith
    have hf_bd : ∀ f ∈ Dset,
        ‖(prescribedSignMult δ f : ℂ) * ∑ F ∈ Fset, ((1 : ℂ) / (polyNorm F : ℂ)) * inner (F * f) -
          (prescribedSignMult δ f : ℂ) * ∑ F ∈ Fset, ((1 : ℂ) / (polyNorm F : ℂ)) * ideal (F * f)‖ ≤
          8 * (A : ℝ) ^ 2 * q ^ ((N : ℝ) / 2) := fun f hf => by
      rw [← mul_sub, norm_mul, norm_prescribedSignMult_eq_one hδ hf, one_mul,
        ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun F =>
        ((1 : ℝ) / (polyNorm F : ℝ)) * (4 * (A : ℝ) * q ^ ((N : ℝ) / 2))) fun F hF => ?_).trans ?_)
      · rw [← mul_sub, norm_mul, norm_div, norm_one, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hpt_bd f hf F hF) (by positivity)
      · rw [← Finset.sum_mul, sum_monicPolysUpTo_inv_polyNorm]
        exact (mul_le_mul_of_nonneg_right hA1_le (by positivity)).trans_eq (by ring)
    have hsum_f : ‖∑ f ∈ Dset, ((prescribedSignMult δ f : ℂ) *
            ∑ F ∈ Fset, ((1 : ℂ) / (polyNorm F : ℂ)) * inner (F * f) -
          (prescribedSignMult δ f : ℂ) *
            ∑ F ∈ Fset, ((1 : ℂ) / (polyNorm F : ℂ)) * ideal (F * f))‖ ≤
        (2 : ℝ) ^ PiPoly Fq n * (8 * (A : ℝ) ^ 2 * q ^ ((N : ℝ) / 2)) :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum hf_bd).trans_eq <| by
        rw [Finset.sum_const, nsmul_eq_mul, hD_card]
    calc ((2 : ℝ) ^ PiPoly Fq n)⁻¹ * ‖∑ f ∈ Dset, _‖
        ≤ 8 * (A : ℝ) ^ 2 * q ^ ((N : ℝ) / 2) :=
          (mul_le_mul_of_nonneg_left hsum_f (by positivity)).trans_eq
            (inv_mul_cancel_left₀ (by positivity) _)
      _ ≤ 8 * (4 * (N : ℝ) * q ^ n) ^ 2 * q ^ ((N : ℝ) / 2) := by gcongr
      _ = 128 * (N : ℝ) ^ 2 * q ^ ((N : ℝ) / 2 + 2 * (n : ℝ)) := by
          rw [Real.rpow_add hq0, show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast, pow_mul']; ring
  let fullMain : ℂ := (zetaPolyAtTwo Fq : ℂ) * ((piPoly Fq N : ℂ) / (2 : ℂ) ^ PiPoly Fq n) *
    ∏ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq),
      (1 + (δ P : ℂ) / (polyNorm P : ℂ))
  have herr2 : ‖truncMain - fullMain‖ ≤
      2 * (N : ℝ) ^ 2 * q ^ ((N : ℝ) / 2 + 2 * (n : ℝ)) := by
    have hfull_eq : fullMain = ((piPoly Fq N : ℂ) / (2 : ℂ) ^ PiPoly Fq n) *
        ∑ f ∈ Dset, ((prescribedSignMult δ f : ℂ) / (polyNorm f : ℂ)) * (zetaPolyAtTwo Fq : ℂ) := by
      dsimp only [fullMain]
      rw [← sum_monicDivisors_primorialPoly_div_polyNorm n δ, ← Finset.sum_mul]; ring
    rw [hfull_eq]; dsimp only [truncMain]
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, Complex.norm_natCast, norm_pow,
      Complex.norm_ofNat]
    have htail_f : ∀ f ∈ Dset,
        ‖((prescribedSignMult δ f : ℂ) / (polyNorm f : ℂ)) *
            ∑ h ∈ monicPolysUpTo Fq ((A - f.natDegree) / 2), (1 : ℂ) / ((polyNorm h : ℂ) ^ 2) -
          ((prescribedSignMult δ f : ℂ) / (polyNorm f : ℂ)) * (zetaPolyAtTwo Fq : ℂ)‖ ≤
          2 * (q⁻¹) ^ N := fun f hf => by
      obtain ⟨hfm, hf_dvd⟩ := (mem_monicDivisors_of_ne_zero (primorialPoly_ne_zero Fq n)).mp hf
      have hf_deg : f.natDegree ≤ degP :=
        natDegree_le_of_dvd hf_dvd (primorialPoly_ne_zero Fq n)
      have h2N : 2 * N + degP ≤ 2 * N * degP := by nlinarith
      have hNH : N ≤ (A - f.natDegree) / 2 + 1 := by dsimp only [A]; omega
      have hnorm_f : (1 : ℝ) ≤ (polyNorm f : ℝ) := by exact_mod_cast one_le_polyNorm hfm.ne_zero
      rw [← mul_sub, norm_mul, norm_div, norm_prescribedSignMult_eq_one hδ hf,
        Complex.norm_natCast]
      have h1div : (1 : ℝ) / (polyNorm f : ℝ) ≤ 1 := div_le_one_of_le₀ hnorm_f (by positivity)
      have hpow_le : (q⁻¹) ^ ((A - f.natDegree) / 2 + 1) ≤ (q⁻¹) ^ N :=
        pow_le_pow_of_le_one (by positivity)
          (inv_le_one_of_one_le₀ (by linarith [two_le_card_fq Fq])) hNH
      exact (mul_le_mul h1div (sum_monicPolysUpTo_inv_polyNorm_sq_sub Fq _)
        (norm_nonneg _) zero_le_one).trans (by rw [one_mul]; gcongr)
    have hsum_tail : ‖∑ f ∈ Dset, _‖ ≤ (2 : ℝ) ^ PiPoly Fq n * (2 * (q⁻¹) ^ N) :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum htail_f).trans_eq <| by
        rw [Finset.sum_const, nsmul_eq_mul, hD_card]
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hpi_le : (piPoly Fq N : ℝ) ≤ q ^ N :=
      (piPoly_le_pow_div hN1).trans (div_le_self (by positivity) hN1_r)
    have hN2_ge1 : 1 ≤ (N : ℝ) ^ 2 * q ^ ((N : ℝ) / 2 + 2 * (n : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN1_r)
        (Real.one_le_rpow (by linarith [two_le_card_fq Fq]) (by positivity))
    calc ((piPoly Fq N : ℝ) / (2 : ℝ) ^ PiPoly Fq n) * ‖∑ f ∈ Dset, _‖
        ≤ (q ^ N / (2 : ℝ) ^ PiPoly Fq n) * ((2 : ℝ) ^ PiPoly Fq n * (2 * (q⁻¹) ^ N)) := by
          gcongr
      _ = 2 := by
          rw [← mul_assoc (q ^ N / (2 : ℝ) ^ PiPoly Fq n), div_mul_cancel₀ _ (by positivity),
            ← mul_assoc, mul_comm (q ^ N) 2, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0.ne',
            one_pow, mul_one]
      _ ≤ 2 * (N : ℝ) ^ 2 * q ^ ((N : ℝ) / 2 + 2 * (n : ℝ)) := by linarith
  exact (norm_sub_le_norm_sub_add_norm_sub _ truncMain _).trans
    ((add_le_add herr1 herr2).trans_eq (by ring))

end OmegaProposition

end Papers.arxiv_1804_09847
