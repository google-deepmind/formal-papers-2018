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
public import Papers.arxiv_1804_09847.RandomModel
public import Papers.arxiv_1804_09847.ModelLogMGF

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Smooth Polynomial Dirichlet Series and Rankin's Trick Tail Bounds

Formalizes the smooth polynomial Euler-product-to-Dirichlet-series identities and Rankin's trick
tail estimates (`Lemma 3.2`, `Eq. (3.1)`, `Eq. (3.2)`) in
Section 3 of Lumley (arXiv:1804.09847).

## Main declarations

* `Papers.arxiv_1804_09847.IsSmoothMonic`, `Papers.arxiv_1804_09847.smoothMonicsLe`
* `Papers.arxiv_1804_09847.prod_trunc_dirichlet_cpow_eq_tsum`
* `Papers.arxiv_1804_09847.smooth_tail_norm_le`
* `Papers.arxiv_1804_09847.truncation_part2_term`
* `Papers.arxiv_1804_09847.truncation_part2_prod`

-/

public section

namespace Papers.arxiv_1804_09847

open Filter MeasureTheory Polynomial Complex
open scoped BigOperators Topology

/-! ### 1. Smooth Monic Polynomials and Prime Divisor Bridges -/

section SmoothMonics

/-- Predicate that `f : Fq[X]` is monic and `M`-smooth (`P ∣ f ⇒ deg P ≤ M`). -/
def IsSmoothMonic {Fq : Type*} [Field Fq] [Finite Fq] (M : ℕ) (f : Fq[X]) : Prop :=
  f.Monic ∧ ∀ P ∈ monicIrredDivisors f, P.natDegree ≤ M

theorem isSmoothMonic_def {Fq : Type*} [Field Fq] [Finite Fq] (M : ℕ) (f : Fq[X]) :
    IsSmoothMonic M f ↔ f.Monic ∧ ∀ P ∈ monicIrredDivisors f, P.natDegree ≤ M := Iff.rfl

theorem isSmoothMonic_iff_forall_irreducible {Fq : Type*} [Field Fq] [Finite Fq] (M : ℕ)
    (f : Fq[X]) :
    IsSmoothMonic M f ↔ f.Monic ∧ ∀ P : Fq[X], Irreducible P → P ∣ f → P.natDegree ≤ M := by
  refine ⟨fun ⟨hf, hP⟩ => ⟨hf, fun P hPi hPdvd => ?_⟩, fun ⟨hf, hP⟩ => ⟨hf, fun P hPm => ?_⟩⟩
  · have h0 : P ≠ 0 := hPi.ne_zero
    have hlc : P.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr h0)
    let P₀ : Fq[X] := C P.leadingCoeff⁻¹ * P
    have hP₀m : P₀.Monic := by dsimp only [P₀]; rw [mul_comm]; exact monic_mul_leadingCoeff_inv h0
    have hu : Associated P P₀ := associated_of_dvd_dvd ⟨C P.leadingCoeff⁻¹, by ring⟩
      ⟨C P.leadingCoeff, by
        calc P = (C P.leadingCoeff⁻¹ * C P.leadingCoeff) * P := by
              rw [← C.map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr h0), C_1, one_mul]
          _ = P₀ * C P.leadingCoeff := by dsimp only [P₀]; ring⟩
    exact (natDegree_C_mul hlc) ▸ hP P₀
      ((mem_monicIrredDivisors hf.ne_zero).mpr ⟨hP₀m, hu.irreducible hPi, hu.symm.dvd.trans hPdvd⟩)
  · obtain ⟨_, hPi, hPdvd⟩ := (mem_monicIrredDivisors hf.ne_zero).mp hPm; exact hP P hPi hPdvd

@[simp]
theorem isSmoothMonic_one {Fq : Type*} [Field Fq] [Finite Fq] (M : ℕ) :
    IsSmoothMonic M (1 : Fq[X]) :=
  ⟨monic_one, fun P hP => by rw [monicIrredDivisors_one] at hP; exact absurd hP (by simp)⟩

theorem toFinset_normalizedFactors_eq_monicIrredDivisors {Fq : Type*} [Field Fq] [Finite Fq]
    [DecidableEq Fq] {f : Fq[X]} (hf : f ≠ 0) :
    (UniqueFactorizationMonoid.normalizedFactors f).toFinset = monicIrredDivisors f := by
  ext P; rw [Multiset.mem_toFinset, mem_monicIrredDivisors hf]
  refine ⟨fun hm => ⟨(mem_normalizedFactors_monic_irred hm).1,
    (mem_normalizedFactors_monic_irred hm).2,
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hm⟩, fun ⟨hPm, hPi, g, hfg⟩ => ?_⟩
  subst hfg
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hPm.ne_zero (right_ne_zero_of_mul hf),
    Multiset.mem_add, UniqueFactorizationMonoid.normalizedFactors_irreducible hPi,
    hPm.normalize_eq_self]
  exact Or.inl (Multiset.mem_singleton_self P)

theorem monicIrredDivisors_mul_eq_union {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    {a b : Fq[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    monicIrredDivisors (a * b) = monicIrredDivisors a ∪ monicIrredDivisors b := by
  rw [← toFinset_normalizedFactors_eq_monicIrredDivisors (mul_ne_zero ha hb),
    ← toFinset_normalizedFactors_eq_monicIrredDivisors ha,
    ← toFinset_normalizedFactors_eq_monicIrredDivisors hb,
    UniqueFactorizationMonoid.normalizedFactors_mul ha hb, Multiset.toFinset_add]

theorem monicIrredDivisors_pow {Fq : Type*} [Field Fq] [Finite Fq] {f : Fq[X]} (hf : f ≠ 0)
    {k : ℕ} (hk : k ≠ 0) : monicIrredDivisors (f ^ k) = monicIrredDivisors f := by
  classical
  rw [← toFinset_normalizedFactors_eq_monicIrredDivisors (pow_ne_zero k hf),
    ← toFinset_normalizedFactors_eq_monicIrredDivisors hf,
    UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.toFinset_nsmul _ k hk]

theorem disjoint_monicIrredDivisors_of_isCoprime {Fq : Type*} [Field Fq] [Finite Fq] {a b : Fq[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b) :
    Disjoint (monicIrredDivisors a) (monicIrredDivisors b) := by
  rw [Finset.disjoint_left]; intro P hPa hPb
  obtain ⟨_, hPi, hdvd_a⟩ := (mem_monicIrredDivisors ha).mp hPa
  obtain ⟨_, _, hdvd_b⟩ := (mem_monicIrredDivisors hb).mp hPb
  exact hPi.not_isUnit (hab.isUnit_of_dvd' hdvd_a hdvd_b)

/-- Finite set of `M`-smooth monic polynomials `f : Fq[X]` of degree at most `K`. -/
noncomputable def smoothMonicsLe (Fq : Type*) [Field Fq] [Finite Fq] (M K : ℕ) : Finset Fq[X] := by
  classical
  exact ((Finset.range (K + 1)).biUnion (monicPolysOfNatDegree Fq)).filter
    (fun f => ∀ P ∈ monicIrredDivisors f, P.natDegree ≤ M)

@[simp]
theorem mem_smoothMonicsLe {Fq : Type*} [Field Fq] [Finite Fq] {M K : ℕ} {f : Fq[X]} :
    f ∈ smoothMonicsLe Fq M K ↔ IsSmoothMonic M f ∧ f.natDegree ≤ K := by
  classical
  simp only [smoothMonicsLe, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    mem_monicPolysOfNatDegree, IsSmoothMonic]
  exact ⟨fun ⟨⟨d, hd, hfm, hdeg⟩, hsm⟩ => ⟨⟨hfm, hsm⟩, by omega⟩,
    fun ⟨⟨hfm, hsm⟩, hdeg⟩ => ⟨⟨f.natDegree, by omega, hfm, rfl⟩, hsm⟩⟩

theorem mem_smoothMonicsLe_third_iff {Fq : Type*} [Field Fq] [Finite Fq] {n M : ℕ}
    {D : Fq[X]} (hD : D ∈ Hn Fq n) {f : Fq[X]} :
    f ∈ smoothMonicsLe Fq M (n / 3) ↔
      IsSmoothMonic M f ∧ (polyNorm f : ℝ) ≤ (polyNorm D : ℝ) ^ (1 / 3 : ℝ) := by
  rw [mem_smoothMonicsLe]
  obtain ⟨hDm, _, hDdeg⟩ := (mem_Hn (Fq := Fq)).mp hD
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq1 : (1 : ℝ) < q := by linarith [two_le_card_fq_real (Fq := Fq)]
  have hDnorm : (polyNorm D : ℝ) ^ (1 / 3 : ℝ) = q ^ ((n : ℝ) / 3) := by
    rw [hDm.polyNorm, hDdeg, Nat.cast_pow, ← Real.rpow_natCast q n, ← Real.rpow_mul (by linarith)]
    congr 1; ring
  refine ⟨fun ⟨hsm, hle⟩ => ⟨hsm, ?_⟩, fun ⟨hsm, hle⟩ => ⟨hsm, ?_⟩⟩
  · rw [hDnorm, hsm.1.polyNorm, Nat.cast_pow, ← Real.rpow_natCast q]
    have h3r : (3 : ℝ) * (f.natDegree : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 * _ ≤ n)
    exact Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
  · rw [hDnorm, hsm.1.polyNorm, Nat.cast_pow, ← Real.rpow_natCast q,
      Real.rpow_le_rpow_left_iff hq1] at hle
    have h3 : 3 * f.natDegree ≤ n := by exact_mod_cast (by linarith : (3 : ℝ) * f.natDegree ≤ n)
    omega

theorem logQ2_polyNorm_of_mem_Hn {Fq : Type*} [Field Fq] [Finite Fq] {n : ℕ}
    {D : Fq[X]} (hD : D ∈ Hn Fq n) : logQ2 Fq (polyNorm D : ℝ) = logQ Fq n := by
  obtain ⟨hDm, _, hDdeg⟩ := (mem_Hn (Fq := Fq)).mp hD
  rw [logQ2_def, logQ_polyNorm Fq hDm.ne_zero, hDdeg]

lemma one_lt_logQ_of_card_lt {Fq : Type*} [Field Fq] [Finite Fq] {n : ℕ}
    (hn : Nat.card Fq < n) : 1 < logQ Fq n ∧ 0 < Real.log (logQ Fq n) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real (Fq := Fq)
  have h1 : 1 < logQ Fq n := by
    rw [logQ_def, one_lt_div (Real.log_pos (by linarith))]
    exact Real.log_lt_log (by linarith) (Nat.cast_lt.mpr hn)
  exact ⟨h1, Real.log_pos h1⟩

end SmoothMonics

/-! ### 2. Real Majorant of `divPowPoly` -/

section DivPowMajorant

private lemma multichoose_succ_charZero {K : Type*} [Field K] [CharZero K] (x : K) (k : ℕ) :
    Ring.multichoose x (k + 1) = Ring.multichoose x k * ((x + k) / (k + 1)) := by
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer x (k + 1)
  have h0 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer x k
  rw [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_assoc] at h1
  rw [nsmul_eq_mul] at h0
  have hpoch : (ascPochhammer ℕ (k + 1)).smeval x = (ascPochhammer ℕ k).smeval x * (x + k) := by
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one]
  rw [hpoch, ← h0] at h1
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hmul : ((k : K) + 1) * Ring.multichoose x (k + 1) = Ring.multichoose x k * (x + k) :=
    mul_left_cancel₀ hk0 (by
      calc (k.factorial : K) * (((k : K) + 1) * Ring.multichoose x (k + 1))
          = (k.factorial : K) * Ring.multichoose x k * (x + k) := by
              rw [mul_comm (k.factorial : K)]; simpa [mul_assoc, mul_comm, mul_left_comm] using h1
        _ = (k.factorial : K) * (Ring.multichoose x k * (x + k)) := by ring)
  exact mul_left_cancel₀ hk1 (hmul.trans (by field_simp [hk1]))

private lemma ofReal_multichoose (κ : ℝ) (k : ℕ) :
    ((Ring.multichoose κ k : ℝ) : ℂ) = Ring.multichoose (κ : ℂ) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [multichoose_succ_charZero, multichoose_succ_charZero, ← ih]; push_cast; rfl

private lemma multichoose_real_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (k : ℕ) : 0 ≤ Ring.multichoose κ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [multichoose_succ_charZero]; exact mul_nonneg ih (div_nonneg (by positivity) (by positivity))

private lemma norm_multichoose_le_real {z : ℂ} {κ : ℝ} (hz : ‖z‖ ≤ κ) (k : ℕ) :
    ‖Ring.multichoose z k‖ ≤ Ring.multichoose κ k := by
  have hκ : 0 ≤ κ := (norm_nonneg z).trans hz
  induction k with
  | zero => simp
  | succ k ih =>
    rw [multichoose_succ_charZero, multichoose_succ_charZero, norm_mul, norm_div]
    have hden : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by norm_cast
    have hnum : ‖z + (k : ℂ)‖ ≤ κ + k := (norm_add_le _ _).trans (by simp; linarith)
    rw [hden]
    exact mul_le_mul ih (div_le_div_of_nonneg_right hnum (by positivity))
      (by positivity) (multichoose_real_nonneg hκ k)

private lemma divPowPoly_ofReal_eq_prod {Fq : Type*} [Field Fq] [DecidableEq Fq] (κ : ℝ)
    {f : Fq[X]} (hf : f.Monic) :
    divPowPoly (κ : ℂ) f =
      ((∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
        Ring.multichoose κ ((UniqueFactorizationMonoid.normalizedFactors f).count P) : ℝ) : ℂ) := by
  rw [divPowPoly_def, ite_eq_left hf, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun P _ => (ofReal_multichoose κ _).symm

theorem divPowPoly_ofReal_eq_re_and_nonneg {Fq : Type*} [Field Fq] {κ : ℝ} (hκ : 0 ≤ κ)
    (f : Fq[X]) :
    divPowPoly (κ : ℂ) f = ((divPowPoly (κ : ℂ) f).re : ℂ) ∧ 0 ≤ (divPowPoly (κ : ℂ) f).re := by
  let _ : DecidableEq Fq := Classical.decEq Fq
  by_cases hf : f.Monic
  · rw [divPowPoly_ofReal_eq_prod κ hf, Complex.ofReal_re]
    exact ⟨rfl, Finset.prod_nonneg fun _ _ => multichoose_real_nonneg hκ _⟩
  · rw [divPowPoly_of_not_monic _ hf]; simp

theorem norm_divPowPoly_le_re {Fq : Type*} [Field Fq] {z : ℂ} {κ : ℝ} (hz : ‖z‖ ≤ κ)
    (f : Fq[X]) : ‖divPowPoly z f‖ ≤ (divPowPoly (κ : ℂ) f).re := by
  let _ : DecidableEq Fq := Classical.decEq Fq
  by_cases hf : f.Monic
  · rw [divPowPoly_ofReal_eq_prod κ hf, Complex.ofReal_re, divPowPoly_def z f,
      ite_eq_left hf, Complex.norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_multichoose_le_real hz _
  · rw [divPowPoly_of_not_monic _ hf, divPowPoly_of_not_monic _ hf]; simp

end DivPowMajorant

/-! ### 3. Smooth Euler Product = Smooth Dirichlet Series -/

section SmoothEulerProduct

lemma tsum_comp_le_of_injective {α β : Type*} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b)
    (hs : Summable f) {i : α → β} (hi : Function.Injective i) :
    (∑' a : α, f (i a)) ≤ ∑' b : β, f b := by
  refine Real.tsum_le_of_sum_le (fun a => hf (i a)) fun t => ?_
  classical
  rw [← Finset.sum_image (fun x _ y _ h => hi h)]
  exact hs.sum_le_tsum (t.image i) fun b _ => hf b

private noncomputable def sSupportedMonics {Fq : Type*} [Field Fq] [DecidableEq Fq]
    (s : Finset (MonicIrred Fq)) : Set {f : Fq[X] // f.Monic} :=
  {f | ∀ P ∈ (UniqueFactorizationMonoid.normalizedFactors f.1).toFinset,
    ∃ hP : P.Monic ∧ Irreducible P, ⟨P, hP⟩ ∈ s}

private lemma sSupportedMonics_empty {Fq : Type*} [Field Fq] [DecidableEq Fq] :
    sSupportedMonics (Fq := Fq) ∅ = {⟨1, monic_one⟩} := by
  ext ⟨f, hf⟩
  simp only [sSupportedMonics, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.mk.injEq,
    Finset.notMem_empty, exists_false, imp_false]
  refine ⟨fun h => ?_, fun h => by rintro P hP; subst h; simp at hP⟩
  have hnf : UniqueFactorizationMonoid.normalizedFactors f = 0 := by
    by_contra hne; obtain ⟨P, hP⟩ := Multiset.exists_mem_of_ne_zero hne
    exact h P (Multiset.mem_toFinset.mpr hP)
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero
  rw [hnf, Multiset.prod_zero] at hassoc
  exact (eq_of_monic_of_associated monic_one hf hassoc).symm

private lemma mem_sSupportedMonics_empty {Fq : Type*} [Field Fq] [DecidableEq Fq]
    {f : {f : Fq[X] // f.Monic}} (hf : f ∈ sSupportedMonics (Fq := Fq) ∅) :
    f = ⟨1, monic_one⟩ := by simpa [sSupportedMonics_empty] using hf

private noncomputable def sSupportedMonicsEmptyEquiv {Fq : Type*} [Field Fq] [DecidableEq Fq] :
    sSupportedMonics (Fq := Fq) ∅ ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨⟨1, monic_one⟩, by rw [sSupportedMonics_empty]; rfl⟩
  left_inv x := Subtype.ext (mem_sSupportedMonics_empty x.2).symm
  right_inv _ := rfl

private noncomputable def sSupportedMonicsEquiv {Fq : Type*} [Field Fq] [DecidableEq Fq]
    {P : MonicIrred Fq} {s : Finset (MonicIrred Fq)} (hPs : P ∉ s) :
    ℕ × sSupportedMonics (Fq := Fq) s ≃ sSupportedMonics (Fq := Fq) (insert P s) := by
  refine Equiv.ofBijective (fun ⟨k, ⟨g, hg⟩⟩ =>
    ⟨⟨P.1 ^ k * g.1, (P.2.1.pow k).mul g.2⟩, fun Q hQ => ?_⟩) ⟨?_, ?_⟩
  · rw [UniqueFactorizationMonoid.normalizedFactors_mul (P.2.1.pow k).ne_zero g.2.ne_zero,
      Multiset.toFinset_add, Finset.mem_union] at hQ
    rcases hQ with hQk | hQg
    · cases k with
      | zero => simp at hQk
      | succ k =>
        rw [UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible P.2.2, P.2.1.normalize_eq_self,
          Multiset.toFinset_nsmul _ (k + 1) (Nat.succ_ne_zero k), Multiset.toFinset_singleton,
          Finset.mem_singleton] at hQk
        subst hQk; exact ⟨P.2, Finset.mem_insert_self P s⟩
    · obtain ⟨hQ, hQs⟩ := hg Q hQg; exact ⟨hQ, Finset.mem_insert_of_mem hQs⟩
  · rintro ⟨k₁, ⟨g₁, hg₁⟩⟩ ⟨k₂, ⟨g₂, hg₂⟩⟩ heq
    have hmul : P.1 ^ k₁ * g₁.1 = P.1 ^ k₂ * g₂.1 := congrArg (fun x => x.1.1) heq
    have hP_not : ∀ {g : {f : Fq[X] // f.Monic}}, g ∈ sSupportedMonics (Fq := Fq) s →
        P.1 ∉ UniqueFactorizationMonoid.normalizedFactors g.1 := fun {g} hg hPg => by
      obtain ⟨hP', hPs'⟩ := hg P.1 (Multiset.mem_toFinset.mpr hPg)
      exact hPs ((show (⟨P.1, hP'⟩ : MonicIrred Fq) = P from Subtype.ext rfl) ▸ hPs')
    have hcnt : ∀ k (g : {f : Fq[X] // f.Monic}), g ∈ sSupportedMonics (Fq := Fq) s →
        (UniqueFactorizationMonoid.normalizedFactors (P.1 ^ k * g.1)).count P.1 = k :=
      fun k g hg => by
        rw [UniqueFactorizationMonoid.normalizedFactors_mul (P.2.1.pow k).ne_zero g.2.ne_zero,
          Multiset.count_add, Multiset.count_eq_zero.mpr (hP_not hg), add_zero,
          UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible P.2.2, P.2.1.normalize_eq_self,
          Multiset.count_nsmul, Multiset.count_singleton_self, mul_one]
    have hc := congrArg (fun p => (UniqueFactorizationMonoid.normalizedFactors p).count P.1) hmul
    rw [hcnt k₁ g₁ hg₁, hcnt k₂ g₂ hg₂] at hc; subst hc
    have hg_eq : g₁ = g₂ := Subtype.ext (mul_left_cancel₀ (P.2.1.pow k₁).ne_zero hmul)
    subst hg_eq; rfl
  · rintro ⟨⟨f, hf⟩, hf_mem⟩
    let k := (UniqueFactorizationMonoid.normalizedFactors f).count P.1
    have h1 : P.1 ^ k ∣ (UniqueFactorizationMonoid.normalizedFactors f).prod := by
      rw [← Multiset.prod_replicate]
      exact Multiset.prod_dvd_prod_of_le (Multiset.le_iff_count.mpr fun a => by
        rw [Multiset.count_replicate]; split_ifs with h
        · exact h ▸ le_rfl
        · exact Nat.zero_le _)
    obtain ⟨g, hfg⟩ := h1.trans (UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero).dvd
    have hg_mon : g.Monic := (P.2.1.pow k).of_mul_monic_left (hfg ▸ hf)
    refine ⟨⟨k, ⟨⟨g, hg_mon⟩, fun Q hQ => ?_⟩⟩, Subtype.ext (Subtype.ext hfg.symm)⟩
    have hQf : Q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset := by
      rw [hfg, UniqueFactorizationMonoid.normalizedFactors_mul (P.2.1.pow k).ne_zero
        hg_mon.ne_zero, Multiset.toFinset_add, Finset.mem_union]; exact Or.inr hQ
    obtain ⟨hQ', hQ_ins⟩ := hf_mem Q hQf
    rcases Finset.mem_insert.mp hQ_ins with hQP | hQs
    · have hQP1 : Q = P.1 := congrArg Subtype.val hQP; subst hQP1
      have hc : (UniqueFactorizationMonoid.normalizedFactors f).count P.1 =
          k + (UniqueFactorizationMonoid.normalizedFactors g).count P.1 := by
        nth_rw 1 [hfg]
        rw [UniqueFactorizationMonoid.normalizedFactors_mul (P.2.1.pow k).ne_zero hg_mon.ne_zero,
          Multiset.count_add, UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible P.2.2, P.2.1.normalize_eq_self,
          Multiset.count_nsmul, Multiset.count_singleton_self, mul_one]
      have hzero : (UniqueFactorizationMonoid.normalizedFactors g).count P.1 = 0 := by
        dsimp only [k] at hc; omega
      exact absurd (Multiset.mem_toFinset.mp hQ) (Multiset.count_eq_zero.mp hzero)
    · exact ⟨hQ', hQs⟩

private lemma summable_and_hasSum_sSupportedMonics {Fq : Type*} [Field Fq] [Finite Fq]
    [DecidableEq Fq] (s : Finset (MonicIrred Fq)) (g : Fq[X] → ℂ) (hg1 : g 1 = 1)
    (hgmul : ∀ {a b : Fq[X]}, a.Monic → b.Monic → IsCoprime a b → g (a * b) = g a * g b)
    (hgsum : ∀ P ∈ s, Summable (fun k : ℕ => ‖g (P.1 ^ k)‖)) :
    Summable (fun f : sSupportedMonics (Fq := Fq) s => ‖g f.1.1‖) ∧
      HasSum (fun f : sSupportedMonics (Fq := Fq) s => g f.1.1)
        (∏ P ∈ s, ∑' k : ℕ, g (P.1 ^ k)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    let e0 := sSupportedMonicsEmptyEquiv (Fq := Fq)
    have hval : ∀ x : sSupportedMonics (Fq := Fq) ∅, x.1.1 = 1 :=
      fun x => congrArg Subtype.val (mem_sSupportedMonics_empty x.2)
    refine ⟨(e0.summable_iff.mpr (hasSum_fintype (fun _ : PUnit => (1 : ℝ))).summable).congr
      (fun x => by simp [hval x, hg1]), ?_⟩
    have h0 := hasSum_fintype (fun _ : PUnit => (1 : ℂ))
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h0
    exact (e0.hasSum_iff.mpr h0).congr_fun fun x => by simp [hval x, hg1]
  | @insert P s hPs ih =>
    have ih' := ih (fun Q hQ => hgsum Q (Finset.mem_insert_of_mem hQ))
    let e := sSupportedMonicsEquiv (Fq := Fq) hPs
    have hcop : ∀ (k : ℕ) (f : sSupportedMonics (Fq := Fq) s), IsCoprime (P.1 ^ k) f.1.1 :=
      fun k f => (P.2.2.coprime_iff_not_dvd.mpr fun hdvd => by
        have hmem := (mem_monicIrredDivisors f.1.2.ne_zero).mpr ⟨P.2.1, P.2.2, hdvd⟩
        rw [← toFinset_normalizedFactors_eq_monicIrredDivisors f.1.2.ne_zero] at hmem
        obtain ⟨hP', hPs'⟩ := f.2 P.1 hmem
        exact hPs ((show (⟨P.1, hP'⟩ : MonicIrred Fq) = P from Subtype.ext rfl) ▸ hPs')).pow_left
    have hmul : ∀ p : ℕ × sSupportedMonics (Fq := Fq) s,
        g (e p).1.1 = g (P.1 ^ p.1) * g p.2.1.1 := fun ⟨k, f⟩ =>
      hgmul (P.2.1.pow k) f.1.2 (hcop k f)
    have hsumP := hgsum P (Finset.mem_insert_self P s)
    have hsum_prod := Summable.mul_of_nonneg hsumP ih'.1
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    refine ⟨e.summable_iff.mp (hsum_prod.congr fun p => by
      dsimp only [Function.comp_apply]; rw [hmul p, norm_mul]), ?_⟩
    rw [Finset.prod_insert hPs, ← e.hasSum_iff]
    exact (hsumP.of_norm.hasSum.mul ih'.2
      (summable_mul_of_summable_norm hsumP ih'.1)).congr_fun fun p => hmul p

private noncomputable def smoothSubtypeEquiv {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (M : ℕ) :
    sSupportedMonics (Fq := Fq) (monicIrredUpTo Fq M) ≃ {f : Fq[X] // IsSmoothMonic M f} where
  toFun x := ⟨x.1.1, x.1.2, fun P hP => by
    rw [← toFinset_normalizedFactors_eq_monicIrredDivisors x.1.2.ne_zero] at hP
    exact (mem_monicIrredUpTo M).mp (x.2 P hP).2⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, fun P hP => by
    have hPi := mem_normalizedFactors_monic_irred (Multiset.mem_toFinset.mp hP)
    rw [toFinset_normalizedFactors_eq_monicIrredDivisors y.2.1.ne_zero] at hP
    exact ⟨hPi, (mem_monicIrredUpTo M (P := ⟨P, hPi⟩)).mpr (y.2.2 P hP)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem summable_and_tsum_smoothMonic_mul {Fq : Type*} [Field Fq] [Finite Fq] (M : ℕ)
    (g : Fq[X] → ℂ) (hg1 : g 1 = 1)
    (hgmul : ∀ {a b : Fq[X]}, a.Monic → b.Monic → IsCoprime a b → g (a * b) = g a * g b)
    (hgsum : ∀ P : MonicIrred Fq, P.1.natDegree ≤ M → Summable (fun k : ℕ => ‖g (P.1 ^ k)‖)) :
    Summable (fun f : {f : Fq[X] // IsSmoothMonic M f} => ‖g f.1‖) ∧
      (∑' f : {f : Fq[X] // IsSmoothMonic M f}, g f.1) =
        ∏ P ∈ monicIrredUpTo Fq M, ∑' k : ℕ, g (P.1 ^ k) := by
  classical
  have hs := summable_and_hasSum_sSupportedMonics (monicIrredUpTo Fq M) g hg1 hgmul
    (fun P hP => hgsum P ((mem_monicIrredUpTo M).mp hP))
  let e := smoothSubtypeEquiv (Fq := Fq) M
  exact ⟨e.symm.summable_iff.mpr hs.1, (e.tsum_eq _).symm.trans hs.2.tsum_eq⟩

private lemma hasSum_divPowPoly_prime_pow {Fq : Type*} [Field Fq] (z : ℂ) (P : MonicIrred Fq)
    {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ => divPowPoly z (P.1 ^ k) * w ^ k) ((1 - w) ^ (-z)) := by
  have hball : w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]; exact hw
  have hs := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero z).hasSum hball
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_div, ← Complex.cpow_neg,
    zero_add] at hs
  exact hs.congr_fun fun k => by rw [divPowPoly_prime_pow, smul_eq_mul, Ring.multichoose_eq]

private lemma summable_divPowPoly_prime_pow_norm {Fq : Type*} [Field Fq] (z : ℂ)
    (P : MonicIrred Fq) {w : ℂ} (hw : ‖w‖ ≤ 3 / 5) :
    Summable (fun k : ℕ => ‖divPowPoly z (P.1 ^ k) * w ^ k‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (9 / 10 : ℝ) < 1)).mul_left
      ((‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2)))
  rw [norm_mul, norm_pow, divPowPoly_prime_pow]
  calc ‖Ring.multichoose z k‖ * ‖w‖ ^ k
      ≤ ((‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2) * (3 / 2 : ℝ) ^ k) * (3 / 5 : ℝ) ^ k :=
        mul_le_mul (norm_multichoose_le z k) (pow_le_pow_left₀ (norm_nonneg w) hw k)
          (by positivity) (by positivity)
    _ = (‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2) * (9 / 10 : ℝ) ^ k := by rw [mul_assoc, ← mul_pow]; ring

/-- **Smooth Euler product equals Dirichlet series**: for any `D ≠ 0`, `χ : DirichletChar ℂ D`,
`M : ℕ`, and `z : ℂ`, the `M`-truncated Euler product raised to `-z` equals the `M`-smooth
Dirichlet series with coefficients `χ(f) d_z(f) / |f|`. -/
theorem prod_trunc_dirichlet_cpow_eq_tsum {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    {D : Fq[X]} (hD0 : D ≠ 0) (χ : DirichletChar ℂ D) (M : ℕ) (z : ℂ) :
    ∏ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq),
        (1 - dirichletEval χ P / (polyNorm P : ℂ)) ^ (-z) =
      ∑' f : {f : Fq[X] // IsSmoothMonic M f},
        dirichletEval χ f.1 * divPowPoly z f.1 / (polyNorm f.1 : ℂ) := by
  let g : Fq[X] → ℂ := fun f => dirichletEval χ f * divPowPoly z f / (polyNorm f : ℂ)
  have hgmul : ∀ {a b : Fq[X]}, a.Monic → b.Monic → IsCoprime a b → g (a * b) = g a * g b :=
    fun {a b} ha hb hab => by
      have hdisj : Disjoint (UniqueFactorizationMonoid.normalizedFactors a).toFinset
          (UniqueFactorizationMonoid.normalizedFactors b).toFinset := by
        rw [toFinset_normalizedFactors_eq_monicIrredDivisors ha.ne_zero,
          toFinset_normalizedFactors_eq_monicIrredDivisors hb.ne_zero]
        exact disjoint_monicIrredDivisors_of_isCoprime ha.ne_zero hb.ne_zero hab
      dsimp only [g]
      rw [dirichletEval_mul, divPowPoly_mul_of_disjoint z ha hb hdisj, polyNorm_mul, Nat.cast_mul]
      ring
  have hP_series : ∀ P : MonicIrred Fq, Summable (fun k : ℕ => ‖g (P.1 ^ k)‖) ∧
      HasSum (fun k : ℕ => g (P.1 ^ k))
        ((1 - dirichletEval χ P.1 / (polyNorm P.1 : ℂ)) ^ (-z)) := fun P => by
    let w : ℂ := dirichletEval χ P.1 / (polyNorm P.1 : ℂ)
    have hw_le : ‖w‖ ≤ 1 / 2 := by
      dsimp only [w]; rw [norm_div, Complex.norm_natCast]
      exact div_le_div₀ zero_le_one (norm_dirichletEval_le_one hD0 χ P.1) (by norm_num)
        (two_le_polyNorm_monicIrred_real P)
    have hgeq : ∀ k : ℕ, g (P.1 ^ k) = divPowPoly z (P.1 ^ k) * w ^ k := fun k => by
      dsimp only [g, w]; rw [dirichletEval_pow, polyNorm_pow, Nat.cast_pow, div_pow]; ring
    exact ⟨(summable_divPowPoly_prime_pow_norm z P (hw_le.trans (by norm_num))).congr
        fun k => by rw [hgeq k],
      (hasSum_divPowPoly_prime_pow z P (hw_le.trans_lt (by norm_num))).congr_fun hgeq⟩
  rw [(summable_and_tsum_smoothMonic_mul M g (by simp [g]) hgmul fun P _ => (hP_series P).1).2]
  symm
  refine Finset.prod_bij (fun P _ => P.1)
    (fun P hP => Finset.mem_biUnion.mpr ⟨P.1.natDegree,
      Finset.mem_Icc.mpr ⟨P.2.2.natDegree_pos, (mem_monicIrredUpTo M).mp hP⟩,
      (mem_monicIrredPolysOfNatDegree _).mpr ⟨P.2.1, P.2.2, rfl⟩⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun P hP => by
      obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp hP
      obtain ⟨hPm, hPi, hdeg⟩ := (mem_monicIrredPolysOfNatDegree d).mp hPd
      exact ⟨⟨P, hPm, hPi⟩, (mem_monicIrredUpTo M).mpr (hdeg ▸ (Finset.mem_Icc.mp hd).2), rfl⟩)
    (fun P _ => (hP_series P).2.tsum_eq)

lemma rpow_neg_lt_three_quarters {p σ : ℝ} (hp : 2 ≤ p) (hσ : 1 / 2 ≤ σ) : p ^ (-σ) < 3 / 4 := by
  have hp0 : 0 < p := by linarith
  have h1 : p ^ (-σ) ≤ p ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : p ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hp0.le, Real.rpow_neg (by norm_num)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_le_rpow (by norm_num) hp (by norm_num))
  have h3 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 3 / 4 := by
    rw [Real.rpow_neg (by norm_num), inv_lt_iff_one_lt_mul₀ (by positivity)]
    have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 2 : ℝ)]
  exact (h1.trans h2).trans_lt h3

theorem summable_and_tsum_smooth_real_majorant {Fq : Type*} [Field Fq] [Finite Fq] (M : ℕ)
    {κ σ : ℝ} (hκ : 0 ≤ κ) (hσ : 1 / 2 ≤ σ) :
    Summable (fun f : {f : Fq[X] // IsSmoothMonic M f} =>
      (divPowPoly (κ : ℂ) f.1).re / (polyNorm f.1 : ℝ) ^ σ) ∧
    (∑' f : {f : Fq[X] // IsSmoothMonic M f},
        (divPowPoly (κ : ℂ) f.1).re / (polyNorm f.1 : ℝ) ^ σ) =
      ∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ) ^ (-σ)) ^ (-κ) := by
  classical
  let gr : Fq[X] → ℝ := fun f => (divPowPoly (κ : ℂ) f).re / (polyNorm f : ℝ) ^ σ
  let g : Fq[X] → ℂ := fun f => (gr f : ℂ)
  have hgr_nn : ∀ {f : Fq[X]}, f.Monic → 0 ≤ gr f := fun {f} _ =>
    div_nonneg (divPowPoly_ofReal_eq_re_and_nonneg hκ f).2 (by positivity)
  have hgmul : ∀ {a b : Fq[X]}, a.Monic → b.Monic → IsCoprime a b → g (a * b) = g a * g b :=
    fun {a b} ha hb hab => by
      have hdisj : Disjoint (UniqueFactorizationMonoid.normalizedFactors a).toFinset
          (UniqueFactorizationMonoid.normalizedFactors b).toFinset := by
        rw [toFinset_normalizedFactors_eq_monicIrredDivisors ha.ne_zero,
          toFinset_normalizedFactors_eq_monicIrredDivisors hb.ne_zero]
        exact disjoint_monicIrredDivisors_of_isCoprime ha.ne_zero hb.ne_zero hab
      have hd := congrArg Complex.re (divPowPoly_mul_of_disjoint (κ : ℂ) ha hb hdisj)
      rw [(divPowPoly_ofReal_eq_re_and_nonneg hκ a).1,
        (divPowPoly_ofReal_eq_re_and_nonneg hκ b).1, ← Complex.ofReal_mul,
        Complex.ofReal_re] at hd
      dsimp only [g, gr]
      rw [hd, polyNorm_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      push_cast; ring
  have hP_series : ∀ P : MonicIrred Fq, Summable (fun k : ℕ => ‖g (P.1 ^ k)‖) ∧
      (∑' k : ℕ, g (P.1 ^ k)) = (((1 - (polyNorm P.1 : ℝ) ^ (-σ)) ^ (-κ) : ℝ) : ℂ) := fun P => by
    set x : ℝ := (polyNorm P.1 : ℝ) ^ (-σ)
    have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
    have hx_pos : 0 < x := Real.rpow_pos_of_pos (by linarith) _
    have hx_lt : x < 3 / 4 := rpow_neg_lt_three_quarters hP2 hσ
    have hs := hasSum_divPowPoly_prime_pow (κ : ℂ) P (w := (x : ℂ))
      (by rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]; linarith)
    have hgeq : ∀ k : ℕ, g (P.1 ^ k) = divPowPoly (κ : ℂ) (P.1 ^ k) * (x : ℂ) ^ k := fun k => by
      have hgr_eq : gr (P.1 ^ k) = (divPowPoly (κ : ℂ) (P.1 ^ k)).re * x ^ k := by
        dsimp only [gr, x]
        rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _), polyNorm_pow, Nat.cast_pow,
          ← Real.rpow_natCast (polyNorm P.1 : ℝ) k, ← Real.rpow_natCast _ k,
          ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith)]
        congr 2; ring
      dsimp only [g]
      rw [hgr_eq, Complex.ofReal_mul, ← (divPowPoly_ofReal_eq_re_and_nonneg hκ (P.1 ^ k)).1,
        Complex.ofReal_pow]
    have hs' : HasSum (fun k : ℕ => g (P.1 ^ k)) (((1 - x) ^ (-κ) : ℝ) : ℂ) := by
      refine (hs.congr_fun hgeq).trans_eq ?_
      rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
        show -(κ : ℂ) = ((-κ : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow (by linarith)]
    have hs_re : HasSum (fun k : ℕ => gr (P.1 ^ k)) ((1 - x) ^ (-κ)) := by
      simpa [g] using Complex.reCLM.hasSum hs'
    have hnorm_eq : (fun k : ℕ => ‖g (P.1 ^ k)‖) = fun k : ℕ => gr (P.1 ^ k) := funext fun k => by
      dsimp only [g]; rw [Complex.norm_real]; exact Real.norm_of_nonneg (hgr_nn (P.2.1.pow k))
    rw [hnorm_eq]; exact ⟨hs_re.summable, hs'.tsum_eq⟩
  obtain ⟨hsum, htsum⟩ := summable_and_tsum_smoothMonic_mul M g (by simp [g, gr]) hgmul
    fun P _ => (hP_series P).1
  have hnorm_f : (fun f : {f : Fq[X] // IsSmoothMonic M f} => ‖g f.1‖) = fun f => gr f.1 :=
    funext fun f => by
      dsimp only [g]; rw [Complex.norm_real]; exact Real.norm_of_nonneg (hgr_nn f.2.1)
  rw [hnorm_f] at hsum
  refine ⟨hsum, ?_⟩
  have hcast := congrArg Complex.re htsum
  have hlhs : (∑' f : {f : Fq[X] // IsSmoothMonic M f}, g f.1).re =
      ∑' f : {f : Fq[X] // IsSmoothMonic M f}, gr f.1 := by
    dsimp only [g]; rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have hp : (∏ P ∈ monicIrredUpTo Fq M, ∑' k : ℕ, g (P.1 ^ k)) =
      ((∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ) ^ (-σ)) ^ (-κ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun P _ => (hP_series P).2
  rwa [hlhs, hp, Complex.ofReal_re] at hcast

theorem summable_smooth_norm_div {Fq : Type*} [Field Fq] [Finite Fq] (M : ℕ) (z : ℂ) :
    Summable (fun f : {f : Fq[X] // IsSmoothMonic M f} =>
      ‖divPowPoly z f.1‖ / (polyNorm f.1 : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun f => ?_)
    (summable_and_tsum_smooth_real_majorant (Fq := Fq) M (norm_nonneg z)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)).1
  rw [Real.rpow_one]
  exact div_le_div_of_nonneg_right (norm_divPowPoly_le_re le_rfl f.1) (Nat.cast_nonneg _)

theorem tsum_smooth_sub_sum_le_eq_tail {Fq : Type*} [Field Fq] [Finite Fq] {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] (M K : ℕ) (g : Fq[X] → E)
    (hsum : Summable (fun f : {f : Fq[X] // IsSmoothMonic M f} => g f.1)) :
    (∑' f : {f : Fq[X] // IsSmoothMonic M f}, g f.1) -
        (∑ f ∈ smoothMonicsLe Fq M K, g f) =
      ∑' f : {f : Fq[X] // IsSmoothMonic M f ∧ K < f.natDegree}, g f.1 := by
  let S : Set {f : Fq[X] // IsSmoothMonic M f} := {f | f.1.natDegree ≤ K}
  have hsplit := (hsum.tsum_subtype_add_tsum_subtype_compl S).symm
  let eS : S ≃ {f : Fq[X] // f ∈ smoothMonicsLe Fq M K} :=
    { toFun := fun x => ⟨x.1.1, mem_smoothMonicsLe.mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun y => ⟨⟨y.1, (mem_smoothMonicsLe.mp y.2).1⟩, (mem_smoothMonicsLe.mp y.2).2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eC : (Sᶜ : Set {f : Fq[X] // IsSmoothMonic M f}) ≃
      {f : Fq[X] // IsSmoothMonic M f ∧ K < f.natDegree} :=
    { toFun := fun x => ⟨x.1.1, x.1.2, Nat.lt_of_not_ge x.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, Nat.not_le_of_gt y.2.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hS_eq : (∑' f : S, g f.1.1) = ∑ f ∈ smoothMonicsLe Fq M K, g f := by
    rw [← eS.symm.tsum_eq, tsum_fintype, ← Finset.sum_coe_sort (smoothMonicsLe Fq M K)]; rfl
  have hSc_eq : (∑' f : (Sᶜ : Set {f : Fq[X] // IsSmoothMonic M f}), g f.1.1) =
      ∑' f : {f : Fq[X] // IsSmoothMonic M f ∧ K < f.natDegree}, g f.1 := by
    rw [← eC.symm.tsum_eq]; rfl
  rw [hsplit, hS_eq, hSc_eq, add_sub_cancel_left]

end SmoothEulerProduct

/-! ### 4. Rankin's Trick and `Lemma 3.2` -/

section RankinsTrick

lemma one_sub_rpow_neg_le_exp {x κ : ℝ} (hx : x ≤ 3 / 4) (hκ : 0 ≤ κ) :
    (1 - x) ^ (-κ) ≤ Real.exp (κ * (x + 4 * x ^ 2)) := by
  have h1x : 0 < 1 - x := by linarith
  have hpoly : 1 ≤ (1 + x + 4 * x ^ 2) * (1 - x) := by
    have : (1 + x + 4 * x ^ 2) * (1 - x) = 1 + x ^ 2 * (3 - 4 * x) := by ring
    rw [this]; nlinarith [sq_nonneg x]
  have hinv : (1 - x)⁻¹ ≤ Real.exp (x + 4 * x ^ 2) :=
    ((inv_le_iff_one_le_mul₀ h1x).mpr hpoly).trans
      (by linarith [Real.add_one_le_exp (x + 4 * x ^ 2)])
  calc (1 - x) ^ (-κ) = ((1 - x)⁻¹) ^ κ := by rw [Real.inv_rpow h1x.le, Real.rpow_neg h1x.le]
    _ ≤ (Real.exp (x + 4 * x ^ 2)) ^ κ := Real.rpow_le_rpow (inv_nonneg.mpr h1x.le) hinv hκ
    _ = Real.exp (κ * (x + 4 * x ^ 2)) := by rw [← Real.exp_mul]; ring_nf

private lemma sum_inv_Icc_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ d ∈ Finset.Icc (a + 1) b, (1 / (d : ℝ)) ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self a), Finset.sum_empty,
      div_self (by exact_mod_cast (by omega : a ≠ 0)), Real.log_one]
  | succ m hm ih =>
    have hI : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ))
      rw [Real.log_div hm_pos.ne' (by positivity), Real.log_div (by positivity) hm_pos.ne'] at *
      linarith [show (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) by
        push_cast; field_simp; ring]
    exact (add_le_add hstep ih).trans_eq <|
      (Real.log_mul (by positivity) (by positivity)).symm.trans
        (by congr 1; field_simp [hm_pos.ne', ha_pos.ne'])

lemma sum_inv_Icc_one_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc 1 M, (1 / (d : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  have hI : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.sum_insert (by simp)]
  have htail := sum_inv_Icc_le_log (a := 1) (b := M) le_rfl hM
  simp only [Nat.cast_one, div_one] at htail ⊢; linarith

lemma sum_monicIrredOfNatDegree_inv_le {Fq : Type*} [Field Fq] [Finite Fq] {d : ℕ} (hd : 1 ≤ d) :
    ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ)⁻¹ ≤ 1 / (d : ℝ) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq0 : 0 < q := by linarith [two_le_card_fq_real (Fq := Fq)]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hterm : ∀ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ)⁻¹ = (q ^ d)⁻¹ :=
    fun P hP => by rw [P.2.1.polyNorm, (mem_monicIrredOfNatDegree d).mp hP, Nat.cast_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_monicIrredOfNatDegree, nsmul_eq_mul]
  have hpi : (d : ℝ) * (piPoly Fq d : ℝ) ≤ q ^ d := by
    simpa [q] using Nat.cast_le (α := ℝ).mpr (nat_mul_piPoly_le (F := Fq) hd)
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hd_pos]; linarith

private lemma sum_deg_rpow_neg_one_sub_le {Fq : Type*} [Field Fq] [Finite Fq] {d : ℕ} (hd : 1 ≤ d)
    {α c : ℝ} (hc : 0 ≤ c) (hpow : ((Nat.card Fq : ℝ) ^ d) ^ α ≤ c) :
    ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ) ^ (-(1 - α)) ≤ c * (1 / (d : ℝ)) := by
  have hP_le : ∀ P ∈ monicIrredOfNatDegree Fq d,
      (polyNorm P.1 : ℝ) ^ (-(1 - α)) ≤ c * (polyNorm P.1 : ℝ)⁻¹ := fun P hP => by
    have hPpos : 0 < (polyNorm P.1 : ℝ) := by linarith [two_le_polyNorm_monicIrred_real P]
    rw [show (polyNorm P.1 : ℝ) ^ (-(1 - α)) = (polyNorm P.1 : ℝ) ^ α * (polyNorm P.1 : ℝ)⁻¹ by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hPpos]; congr 1; ring]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rwa [P.2.1.polyNorm, (mem_monicIrredOfNatDegree d).mp hP, Nat.cast_pow]
  exact ((Finset.sum_le_sum hP_le).trans_eq (Finset.mul_sum _ _ _).symm).trans
    (mul_le_mul_of_nonneg_left (sum_monicIrredOfNatDegree_inv_le (Fq := Fq) hd) hc)

private lemma rankin_prime_sum_le {Fq : Type*} [Field Fq] [Finite Fq] {M : ℕ}
    (hM : Nat.ceil (10 * Real.log (Nat.card Fq : ℝ)) + 16 ≤ M) :
    ∑ P ∈ monicIrredUpTo Fq M, (polyNorm P.1 : ℝ) ^ (-(1 - 1 / (M : ℝ))) +
        4 * ∑ P ∈ monicIrredUpTo Fq M, ((polyNorm P.1 : ℝ) ^ (-(1 - 1 / (M : ℝ)))) ^ 2 ≤
      (5 / 4 : ℝ) * Real.log (M : ℝ) +
        (5 / 4 + (Nat.card Fq : ℝ) * Real.log (10 * Real.log (Nat.card Fq : ℝ)) +
          4 * (Nat.card Fq : ℝ) ^ 2 * ∑' P : MonicIrred Fq, (polyNorm P.1 : ℝ)⁻¹ ^ 2) := by
  classical
  set α : ℝ := 1 / (M : ℝ); set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real (Fq := Fq)
  have hq0 : 0 < q := by linarith
  have hM16 : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 16 ≤ M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM10 : 10 * Real.log q ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (10 * Real.log q) ≤ M))
  have hsq_sum : ∑ P ∈ monicIrredUpTo Fq M, ((polyNorm P.1 : ℝ) ^ (-(1 - α))) ^ 2 ≤
      q ^ 2 * ∑' P : MonicIrred Fq, (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
    have hP_le : ∀ P ∈ monicIrredUpTo Fq M,
        ((polyNorm P.1 : ℝ) ^ (-(1 - α))) ^ 2 ≤ q ^ 2 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := fun P hP => by
      have hPpos : 0 < (polyNorm P.1 : ℝ) := by linarith [two_le_polyNorm_monicIrred_real P]
      have hp_α : (polyNorm P.1 : ℝ) ^ α ≤ q := by
        rw [P.2.1.polyNorm, Nat.cast_pow, ← Real.rpow_natCast q, ← Real.rpow_mul hq0.le]
        refine (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_).trans_eq (Real.rpow_one q)
        dsimp only [α]; rw [mul_one_div, div_le_one hM_pos]
        exact Nat.cast_le.mpr ((mem_monicIrredUpTo M).mp hP)
      rw [show (polyNorm P.1 : ℝ) ^ (-(1 - α)) = (polyNorm P.1 : ℝ) ^ α * (polyNorm P.1 : ℝ)⁻¹ by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hPpos]; congr 1; ring, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp_α 2) (by positivity)
    exact ((Finset.sum_le_sum hP_le).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left ((summable_polyNorm_inv_sq_monicIrred (Fq := Fq)).sum_le_tsum _
        fun _ _ => by positivity) (by positivity))
  let M₁ : ℕ := Nat.floor ((M : ℝ) / (5 * Real.log q))
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have hM₁_ge_real : (M : ℝ) / (10 * Real.log q) ≤ (M₁ : ℝ) := by
    have hdiv2 : 2 ≤ (M : ℝ) / (5 * Real.log q) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith [Nat.sub_one_lt_floor ((M : ℝ) / (5 * Real.log q)),
      show (M : ℝ) / (5 * Real.log q) = 2 * ((M : ℝ) / (10 * Real.log q)) by ring]
  have hM₁_pos : 1 ≤ M₁ := by
    exact_mod_cast ((one_le_div (by positivity)).mpr hM10).trans hM₁_ge_real
  have hM₁_le : M₁ ≤ M := Nat.floor_le_of_le (div_le_self hM_pos.le (by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hq2]))
  have hdisj : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint (monicIrredOfNatDegree Fq) :=
    pairwiseDisjoint_monicIrredOfNatDegree.subset (Set.subset_univ _)
  have hI_split : Finset.Icc 1 M = Finset.Icc 1 M₁ ∪ Finset.Icc (M₁ + 1) M := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hI_disj : Disjoint (Finset.Icc 1 M₁) (Finset.Icc (M₁ + 1) M) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
  have hsum_split : ∑ P ∈ monicIrredUpTo Fq M, (polyNorm P.1 : ℝ) ^ (-(1 - α)) =
      (∑ d ∈ Finset.Icc 1 M₁, ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ) ^ (-(1 - α))) +
      ∑ d ∈ Finset.Icc (M₁ + 1) M,
        ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ) ^ (-(1 - α)) := by
    rw [monicIrredUpTo_def, Finset.sum_biUnion hdisj, hI_split, Finset.sum_union hI_disj]
  have hlow : ∑ d ∈ Finset.Icc 1 M₁,
      ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ) ^ (-(1 - α)) ≤
      (5 / 4 : ℝ) * (1 + Real.log (M : ℝ)) := by
    have hd_le : ∀ d ∈ Finset.Icc 1 M₁,
        ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ) ^ (-(1 - α)) ≤
          (5 / 4 : ℝ) * (1 / (d : ℝ)) := fun d hd => by
      refine sum_deg_rpow_neg_one_sub_le (Finset.mem_Icc.mp hd).1 (by norm_num) ?_
      rw [← Real.rpow_natCast q d, ← Real.rpow_mul hq0.le, Real.rpow_def_of_pos hq0]
      have hd_le' := (le_div_iff₀ (by positivity : 0 < 5 * Real.log q)).mp <|
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (Nat.floor_le (by positivity))
      have hexp : Real.log q * ((d : ℝ) * α) ≤ 1 / 5 := by
        dsimp only [α]; rw [mul_one_div, mul_div_assoc', div_le_iff₀ hM_pos]; linarith
      have h1 : (4 / 5 : ℝ) ≤ (Real.exp (1 / 5 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 5) h1; norm_num at h2
      exact (Real.exp_le_exp.mpr hexp).trans h2
    calc ∑ d ∈ Finset.Icc 1 M₁, ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ) ^ (-(1 - α))
        ≤ (5 / 4 : ℝ) * ∑ d ∈ Finset.Icc 1 M, (1 / (d : ℝ)) := by
          refine ((Finset.sum_le_sum hd_le).trans_eq (Finset.mul_sum _ _ _).symm).trans ?_
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right hM₁_le) fun _ _ _ => by positivity) (by norm_num)
      _ ≤ (5 / 4 : ℝ) * (1 + Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_one_le_one_add_log (by omega)) (by norm_num)
  have hhigh : ∑ d ∈ Finset.Icc (M₁ + 1) M,
      ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ) ^ (-(1 - α)) ≤
      q * Real.log (10 * Real.log q) := by
    have hd_le : ∀ d ∈ Finset.Icc (M₁ + 1) M,
        ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ) ^ (-(1 - α)) ≤
          q * (1 / (d : ℝ)) := fun d hd => by
      refine sum_deg_rpow_neg_one_sub_le (by have := (Finset.mem_Icc.mp hd).1; omega) hq0.le ?_
      rw [← Real.rpow_natCast q d, ← Real.rpow_mul hq0.le]
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_).trans_eq (Real.rpow_one q)
      dsimp only [α]; rw [mul_one_div, div_le_one hM_pos]
      exact Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2
    have hM₁_pos_r : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁_pos
    have hratio : (M : ℝ) / (M₁ : ℝ) ≤ 10 * Real.log q := by
      rw [div_le_iff₀ hM₁_pos_r]
      linarith [(div_le_iff₀ (by positivity : 0 < 10 * Real.log q)).mp hM₁_ge_real]
    exact (((Finset.sum_le_sum hd_le).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log hM₁_pos hM₁_le) hq0.le)).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hratio) hq0.le)
  rw [hsum_split]; linarith

private lemma smooth_tail_norm_le_large {Fq : Type*} [Field Fq] [Finite Fq] {A : ℝ} (hA : 4 < A)
    {n : ℕ} (hn : Nat.card Fq < n)
    (hM_thr : Nat.ceil (10 * Real.log (Nat.card Fq : ℝ)) + 16 ≤ Nat.floor (A * logQ Fq n))
    (hL_log : 24 * (|Real.log A| +
      |5 / 4 + (Nat.card Fq : ℝ) * Real.log (10 * Real.log (Nat.card Fq : ℝ)) +
        4 * (Nat.card Fq : ℝ) ^ 2 * ∑' P : MonicIrred Fq, (polyNorm P.1 : ℝ)⁻¹ ^ 2| + 1) ≤
      Real.log (logQ Fq n))
    {z : ℂ} (hz : ‖z‖ ≤ (n : ℝ) / (9 * A * logQ Fq n * Real.log (logQ Fq n))) :
    (∑' f : {f : Fq[X] // IsSmoothMonic (Nat.floor (A * logQ Fq n)) f ∧ n / 3 < f.natDegree},
      ‖divPowPoly z f.1‖ / (polyNorm f.1 : ℝ)) ≤
      ((Nat.card Fq : ℝ) ^ n) ^ (-1 / (9 * A * logQ Fq n)) := by
  have hA0 : 0 < A := by linarith
  set M : ℕ := Nat.floor (A * logQ Fq n); set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real (Fq := Fq)
  have hq0 : 0 < q := by linarith
  have hlq_gt : 0.69 < Real.log q := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hq2]
  obtain ⟨hlogQ_gt1, hllogQ_pos⟩ := one_lt_logQ_of_card_lt hn
  have hM16 : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 16 ≤ M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_le_A : (M : ℝ) ≤ A * logQ Fq n := Nat.floor_le (by positivity)
  set α : ℝ := 1 / (M : ℝ); set κ : ℝ := ‖z‖
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hκ : 0 ≤ κ := norm_nonneg z
  obtain ⟨hmaj_sum, hmaj_eq⟩ := summable_and_tsum_smooth_real_majorant (Fq := Fq) M hκ
    (show 1 / 2 ≤ 1 - α by linarith)
  let e_inj : {f : Fq[X] // IsSmoothMonic M f ∧ n / 3 < f.natDegree} →
      {f : Fq[X] // IsSmoothMonic M f} := fun f => ⟨f.1, f.2.1⟩
  have he_inj : Function.Injective e_inj := fun a b h => Subtype.ext (congrArg (fun x => x.1) h)
  have hterm_le : ∀ f : {f : Fq[X] // IsSmoothMonic M f ∧ n / 3 < f.natDegree},
      ‖divPowPoly z f.1‖ / (polyNorm f.1 : ℝ) ≤
        q ^ (-(α * (n : ℝ) / 3)) *
          ((divPowPoly (κ : ℂ) f.1).re / (polyNorm f.1 : ℝ) ^ (1 - α)) := fun f => by
    have hPnorm_pos : (0 : ℝ) < (polyNorm f.1 : ℝ) := by
      rw [f.2.1.1.polyNorm, Nat.cast_pow]; positivity
    have hdeg_ge : (n : ℝ) / 3 ≤ (f.1.natDegree : ℝ) := by
      have h3r : (n : ℝ) ≤ 3 * (f.1.natDegree : ℝ) := by
        exact_mod_cast (show n ≤ 3 * f.1.natDegree by have := f.2.2; omega)
      linarith
    have hpow_ge : q ^ (α * (n : ℝ) / 3) ≤ (polyNorm f.1 : ℝ) ^ α := by
      rw [f.2.1.1.polyNorm, Nat.cast_pow, ← Real.rpow_natCast q, ← Real.rpow_mul hq0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by linarith [mul_le_mul_of_nonneg_left hdeg_ge hα_pos.le])
    have hinv_le : ((polyNorm f.1 : ℝ) ^ α)⁻¹ ≤ q ^ (-(α * (n : ℝ) / 3)) := by
      rw [Real.rpow_neg hq0.le]; exact inv_anti₀ (by positivity) hpow_ge
    have hsplit_norm : (polyNorm f.1 : ℝ)⁻¹ =
        ((polyNorm f.1 : ℝ) ^ α)⁻¹ * ((polyNorm f.1 : ℝ) ^ (1 - α))⁻¹ := by
      rw [← mul_inv, ← Real.rpow_add hPnorm_pos, add_sub_cancel, Real.rpow_one]
    calc ‖divPowPoly z f.1‖ / (polyNorm f.1 : ℝ)
        ≤ (divPowPoly (κ : ℂ) f.1).re * (polyNorm f.1 : ℝ)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (norm_divPowPoly_le_re le_rfl f.1) (by positivity)
      _ = ((polyNorm f.1 : ℝ) ^ α)⁻¹ *
            ((divPowPoly (κ : ℂ) f.1).re / (polyNorm f.1 : ℝ) ^ (1 - α)) := by
          rw [hsplit_norm, div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hinv_le
          (div_nonneg (divPowPoly_ofReal_eq_re_and_nonneg hκ f.1).2 (by positivity))
  have htail_sum := Summable.of_nonneg_of_le (fun _ => by positivity) hterm_le
    ((hmaj_sum.comp_injective he_inj).mul_left _)
  have htsum_step1 : (∑' f : {f : Fq[X] // IsSmoothMonic M f ∧ n / 3 < f.natDegree},
        ‖divPowPoly z f.1‖ / (polyNorm f.1 : ℝ)) ≤
      q ^ (-(α * (n : ℝ) / 3)) *
        ∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ) ^ (-(1 - α))) ^ (-κ) := by
    rw [← hmaj_eq]
    refine ((htail_sum.tsum_le_tsum hterm_le ((hmaj_sum.comp_injective he_inj).mul_left _)).trans_eq
      (tsum_mul_left ..)).trans ?_
    exact mul_le_mul_of_nonneg_left (tsum_comp_le_of_injective
      (fun g => div_nonneg (divPowPoly_ofReal_eq_re_and_nonneg hκ g.1).2 (by positivity))
      hmaj_sum he_inj) (by positivity)
  have hnn : ∀ P ∈ monicIrredUpTo Fq M,
      0 ≤ (1 - (polyNorm P.1 : ℝ) ^ (-(1 - α))) ^ (-κ) := fun P _ => by
    have hx := rpow_neg_lt_three_quarters (two_le_polyNorm_monicIrred_real P)
      (show 1 / 2 ≤ 1 - α by linarith)
    exact Real.rpow_nonneg (by linarith) _
  have hprod_exp : ∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ) ^ (-(1 - α))) ^ (-κ) ≤
      Real.exp ((4 / (27 * A)) * ((n : ℝ) / logQ Fq n)) := by
    have hP_le : ∀ P ∈ monicIrredUpTo Fq M,
        (1 - (polyNorm P.1 : ℝ) ^ (-(1 - α))) ^ (-κ) ≤
          Real.exp (κ * ((polyNorm P.1 : ℝ) ^ (-(1 - α)) +
            4 * ((polyNorm P.1 : ℝ) ^ (-(1 - α))) ^ 2)) := fun P _ =>
      one_sub_rpow_neg_le_exp
        (rpow_neg_lt_three_quarters (two_le_polyNorm_monicIrred_real P) (by linarith)).le hκ
    refine (Finset.prod_le_prod₀ hnn hP_le).trans ?_
    rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine Real.exp_le_exp.mpr ?_
    have hps := rankin_prime_sum_le (Fq := Fq) (M := M) hM_thr
    have hlogM : Real.log (M : ℝ) ≤ Real.log A + Real.log (logQ Fq n) := by
      rw [← Real.log_mul hA0.ne' (by linarith)]; exact Real.log_le_log hM_pos hM_le_A
    set K_q : ℝ := 5 / 4 + q * Real.log (10 * Real.log q) +
      4 * q ^ 2 * ∑' P : MonicIrred Fq, (polyNorm P.1 : ℝ)⁻¹ ^ 2
    have hsum_43 : (5 / 4 : ℝ) * Real.log (M : ℝ) + K_q ≤
        (4 / 3 : ℝ) * Real.log (logQ Fq n) := by
      linarith [le_abs_self (Real.log A), abs_nonneg (Real.log A), le_abs_self K_q, abs_nonneg K_q]
    calc κ * (∑ x ∈ monicIrredUpTo Fq M, (polyNorm x.1 : ℝ) ^ (-(1 - α)) +
            4 * ∑ x ∈ monicIrredUpTo Fq M, ((polyNorm x.1 : ℝ) ^ (-(1 - α))) ^ 2)
        ≤ ((n : ℝ) / (9 * A * logQ Fq n * Real.log (logQ Fq n))) *
            ((4 / 3 : ℝ) * Real.log (logQ Fq n)) :=
          (mul_le_mul_of_nonneg_left (hps.trans hsum_43) hκ).trans
            (mul_le_mul_of_nonneg_right hz (by positivity))
      _ = (4 / (27 * A)) * ((n : ℝ) / logQ Fq n) := by
          field_simp [hllogQ_pos.ne', hA0.ne', (show logQ Fq n ≠ 0 by linarith)]; ring
  have hq_front : q ^ (-(α * (n : ℝ) / 3)) ≤
      Real.exp (-(Real.log q / (3 * A)) * ((n : ℝ) / logQ Fq n)) := by
    rw [Real.rpow_def_of_pos hq0]; refine Real.exp_le_exp.mpr ?_
    have h1 : (n : ℝ) / (A * logQ Fq n) ≤ (n : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) hM_pos hM_le_A
    have hdiv_ge : (n : ℝ) / (3 * A * logQ Fq n) ≤ α * (n : ℝ) / 3 := by
      dsimp only [α]; linarith [show (n : ℝ) / (3 * A * logQ Fq n) = ((n : ℝ) / (A * logQ Fq n)) / 3
        by ring, show ((n : ℝ) / (M : ℝ)) / 3 = 1 / (M : ℝ) * (n : ℝ) / 3 by ring]
    linarith [mul_le_mul_of_nonneg_left hdiv_ge (by linarith : 0 ≤ Real.log q),
      show Real.log q * ((n : ℝ) / (3 * A * logQ Fq n)) =
        (Real.log q / (3 * A)) * ((n : ℝ) / logQ Fq n) by ring]
  calc (∑' f : {f : Fq[X] // IsSmoothMonic M f ∧ n / 3 < f.natDegree},
          ‖divPowPoly z f.1‖ / (polyNorm f.1 : ℝ))
      ≤ Real.exp ((-(Real.log q / (3 * A)) + 4 / (27 * A)) * ((n : ℝ) / logQ Fq n)) := by
        refine (htsum_step1.trans (mul_le_mul hq_front hprod_exp (Finset.prod_nonneg hnn)
          (Real.exp_pos _).le)).trans_eq ?_
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(Real.log q / (9 * A)) * ((n : ℝ) / logQ Fq n)) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by positivity))
        rw [show -(Real.log q / (3 * A)) + 4 / (27 * A) = (-9 * Real.log q + 4) / (27 * A) by
          field_simp [hA0.ne']; ring,
          show -(Real.log q / (9 * A)) = (-3 * Real.log q) / (27 * A) by field_simp [hA0.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (q ^ n) ^ (-1 / (9 * A * logQ Fq n)) := by
        rw [← Real.rpow_natCast q n, ← Real.rpow_mul hq0.le, Real.rpow_def_of_pos hq0]
        congr 1; ring

/-- **Master Rankin's Trick Tail Bound**: for `A > 4`, there exists `C > 0` bounding the `M`-smooth
`|f| > q^{n/3}` tail of `‖d_z(f)‖ / |f|` by `C * (q ^ n) ^ (-1 / (9 A log_q n))`. -/
theorem smooth_tail_norm_le (Fq : Type*) [Field Fq] [Finite Fq] {A : ℝ} (hA : 4 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, Nat.card Fq < n →
      let M : ℕ := Nat.floor (A * logQ Fq n)
      ∀ {z : ℂ}, ‖z‖ ≤ (n : ℝ) / (9 * A * logQ Fq n * Real.log (logQ Fq n)) →
        (∑' f : {f : Fq[X] // IsSmoothMonic M f ∧ n / 3 < f.natDegree},
          ‖divPowPoly z f.1‖ / (polyNorm f.1 : ℝ)) ≤
          C * ((Nat.card Fq : ℝ) ^ n) ^ (-1 / (9 * A * logQ Fq n)) := by
  classical
  have hA0 : 0 < A := by linarith
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq0 : 0 < q := by linarith [two_le_card_fq_real (Fq := Fq)]
  have hlq : 0 < Real.log q := Real.log_pos (by linarith [two_le_card_fq_real (Fq := Fq)])
  set K_q : ℝ := 5 / 4 + q * Real.log (10 * Real.log q) +
    4 * q ^ 2 * ∑' P : MonicIrred Fq, (polyNorm P.1 : ℝ)⁻¹ ^ 2
  let M_thr : ℕ := Nat.ceil (10 * Real.log q) + 16
  let L_thr : ℝ := max ((M_thr + 1 : ℝ) / A) (Real.exp (24 * (|Real.log A| + |K_q| + 1)))
  let N₀ : ℕ := max (Nat.card Fq + 2) (Nat.ceil (q ^ L_thr) + 1)
  set n₁ : ℕ := Nat.card Fq + 1
  obtain ⟨hlog_q1, hllog_q1⟩ := one_lt_logQ_of_card_lt (Fq := Fq) (n := n₁) (by omega)
  have hlog_q1_pos : 0 < logQ Fq n₁ := by linarith
  let Z₀ : ℝ := (N₀ : ℝ) / (9 * A * logQ Fq n₁ * Real.log (logQ Fq n₁))
  have hZ₀_pos : 0 < Z₀ := by positivity
  let M_max : ℕ := Nat.floor (A * logQ Fq N₀)
  let B_small : ℝ := ∏ P ∈ monicIrredUpTo Fq M_max, (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-Z₀)
  have hB_small_pos : 0 < B_small := Finset.prod_pos fun P _ =>
    Real.rpow_pos_of_pos (one_sub_inv_polyNorm_pos P) _
  let min_rhs : ℝ := (q ^ N₀) ^ (-1 / (9 * A * logQ Fq n₁))
  have hmin_rhs_pos : 0 < min_rhs := Real.rpow_pos_of_pos (by positivity) _
  let C : ℝ := max 1 (B_small / min_rhs)
  refine ⟨C, by positivity, fun {n} hn {z} hz => ?_⟩
  set M : ℕ := Nat.floor (A * logQ Fq n)
  by_cases hn_big : N₀ ≤ n
  · have hn_ge_pow : q ^ L_thr ≤ (n : ℝ) := (Nat.le_ceil _).trans <| by
      exact_mod_cast le_trans (Nat.le_succ _) ((le_max_right _ _).trans hn_big)
    have hL_le : L_thr ≤ logQ Fq n := by
      rw [logQ_def, le_div_iff₀ hlq, ← Real.log_rpow hq0]
      exact Real.log_le_log (Real.rpow_pos_of_pos hq0 _) hn_ge_pow
    have hM_ge_thr : M_thr ≤ M := by
      have h1 := (div_le_iff₀ hA0).mp ((le_max_left _ _).trans hL_le)
      have hfl := Nat.lt_floor_add_one (A * logQ Fq n)
      exact_mod_cast (show (M_thr : ℝ) < (M : ℝ) by dsimp only [M]; linarith).le
    have hL_log : 24 * (|Real.log A| + |K_q| + 1) ≤ Real.log (logQ Fq n) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hL_le)
    refine ((smooth_tail_norm_le_large hA hn hM_ge_thr hL_log hz).trans_eq (one_mul _).symm).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hn_le : n ≤ N₀ := (lt_of_not_ge hn_big).le
    have hn_ge : n₁ ≤ n := hn
    have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by positivity
    have hlog_mono : logQ Fq n₁ ≤ logQ Fq n :=
      div_le_div_of_nonneg_right (Real.log_le_log hn₁_pos (Nat.cast_le.mpr hn_ge)) hlq.le
    have hllog_mono : Real.log (logQ Fq n₁) ≤ Real.log (logQ Fq n) :=
      Real.log_le_log hlog_q1_pos hlog_mono
    have hz_Z₀ : ‖z‖ ≤ Z₀ := hz.trans <| div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn_le)
      (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hlog_mono (by positivity))
        hllog_mono hllog_q1.le (mul_nonneg (by positivity) (hlog_q1_pos.le.trans hlog_mono)))
    have hlog_N₀ : logQ Fq n ≤ logQ Fq N₀ :=
      div_le_div_of_nonneg_right
        (Real.log_le_log (hn₁_pos.trans_le (Nat.cast_le.mpr hn_ge)) (Nat.cast_le.mpr hn_le)) hlq.le
    have hM_le_max : M ≤ M_max := Nat.floor_mono (mul_le_mul_of_nonneg_left hlog_N₀ hA0.le)
    obtain ⟨hmaj_sum, hmaj_eq⟩ := summable_and_tsum_smooth_real_majorant (Fq := Fq) M hZ₀_pos.le
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
    let e_inj : {f : Fq[X] // IsSmoothMonic M f ∧ n / 3 < f.natDegree} →
        {f : Fq[X] // IsSmoothMonic M f} := fun f => ⟨f.1, f.2.1⟩
    have he_inj : Function.Injective e_inj := fun a b h => Subtype.ext (congrArg (fun x => x.1) h)
    have hterm_Z₀ : ∀ f : {f : Fq[X] // IsSmoothMonic M f ∧ n / 3 < f.natDegree},
        ‖divPowPoly z f.1‖ / (polyNorm f.1 : ℝ) ≤
          (divPowPoly (Z₀ : ℂ) (e_inj f).1).re / (polyNorm (e_inj f).1 : ℝ) ^ (1 : ℝ) := fun f => by
      rw [Real.rpow_one]
      exact div_le_div_of_nonneg_right (norm_divPowPoly_le_re hz_Z₀ f.1) (Nat.cast_nonneg _)
    have htail_sum := Summable.of_nonneg_of_le (fun _ => by positivity) hterm_Z₀
      (hmaj_sum.comp_injective he_inj)
    have hsub : monicIrredUpTo Fq M ⊆ monicIrredUpTo Fq M_max := fun P hP =>
      (mem_monicIrredUpTo M_max).mpr (((mem_monicIrredUpTo M).mp hP).trans hM_le_max)
    have hprod_le : ∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ) ^ (-(1 : ℝ))) ^ (-Z₀) ≤
        B_small := by
      simp_rw [Real.rpow_neg_one]
      have h1_le : ∀ P ∈ monicIrredUpTo Fq M_max \ monicIrredUpTo Fq M,
          (1 : ℝ) ≤ (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-Z₀) := fun P _ =>
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (one_sub_inv_polyNorm_pos P)
          (by linarith [(inv_polyNorm_pos_and_le_half P).1]) (by linarith)
      calc ∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-Z₀)
          = (∏ _ ∈ monicIrredUpTo Fq M_max \ monicIrredUpTo Fq M, (1 : ℝ)) *
              ∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-Z₀) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => zero_le_one) h1_le)
            (Finset.prod_nonneg fun P _ => Real.rpow_nonneg (one_sub_inv_polyNorm_pos P).le _)
        _ = B_small := Finset.prod_sdiff hsub
    have hrhs_ge : min_rhs ≤ (q ^ n) ^ (-1 / (9 * A * logQ Fq n)) := by
      dsimp only [min_rhs]
      rw [← Real.rpow_natCast q N₀, ← Real.rpow_natCast q n, ← Real.rpow_mul hq0.le,
        ← Real.rpow_mul hq0.le]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith [two_le_card_fq_real (Fq := Fq)]) ?_
      have h1 : (n : ℝ) / (9 * A * logQ Fq n) ≤ (N₀ : ℝ) / (9 * A * logQ Fq n₁) :=
        div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn_le) (by positivity)
          (mul_le_mul_of_nonneg_left hlog_mono (by positivity))
      linarith [show (N₀ : ℝ) * (-1 / (9 * A * logQ Fq n₁)) =
        -((N₀ : ℝ) / (9 * A * logQ Fq n₁)) by ring,
        show (n : ℝ) * (-1 / (9 * A * logQ Fq n)) = -((n : ℝ) / (9 * A * logQ Fq n)) by ring]
    exact (((htail_sum.tsum_le_tsum hterm_Z₀ (hmaj_sum.comp_injective he_inj)).trans
      (tsum_comp_le_of_injective
        (fun g => div_nonneg (divPowPoly_ofReal_eq_re_and_nonneg hZ₀_pos.le g.1).2 (by positivity))
        hmaj_sum he_inj)).trans
      ((hmaj_eq.trans_le hprod_le).trans_eq (div_mul_cancel₀ _ hmin_rhs_pos.ne').symm)).trans
      (mul_le_mul (le_max_right _ _) hrhs_ge hmin_rhs_pos.le (by positivity))

lemma norm_tsum_smooth_sub_sum_le_of_norm_le {Fq : Type*} [Field Fq] [Finite Fq]
    (M K : ℕ) (z : ℂ) (g : Fq[X] → ℂ)
    (hgnorm : ∀ {f : Fq[X]}, f.Monic → ‖g f‖ ≤ ‖divPowPoly z f‖ / (polyNorm f : ℝ)) :
    ‖(∑' f : {f : Fq[X] // IsSmoothMonic M f}, g f.1) - (∑ f ∈ smoothMonicsLe Fq M K, g f)‖ ≤
      ∑' f : {f : Fq[X] // IsSmoothMonic M f ∧ K < f.natDegree},
        ‖divPowPoly z f.1‖ / (polyNorm f.1 : ℝ) := by
  have hg_sum : Summable (fun f : {f : Fq[X] // IsSmoothMonic M f} => ‖g f.1‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun f => hgnorm f.2.1)
      (summable_smooth_norm_div M z)
  rw [tsum_smooth_sub_sum_le_eq_tail M K g hg_sum.of_norm]
  let e_inj : {f : Fq[X] // IsSmoothMonic M f ∧ K < f.natDegree} →
      {f : Fq[X] // IsSmoothMonic M f} := fun f => ⟨f.1, f.2.1⟩
  have he_inj : Function.Injective e_inj := fun a b h => Subtype.ext (congrArg (fun x => x.1) h)
  have hg_tail := hg_sum.comp_injective he_inj
  exact (norm_tsum_le_tsum_norm hg_tail).trans
    (hg_tail.tsum_le_tsum (fun f => hgnorm f.2.1.1)
      ((summable_smooth_norm_div M z).comp_injective he_inj))

private lemma truncation_part2_of_weight {Fq : Type*} [Field Fq] [Finite Fq] {A : ℝ} (hA : 4 < A)
    (w : Fq[X] → ℂ) (hw : ∀ {f : Fq[X]}, f.Monic → ‖w f‖ ≤ 1) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ {n : ℕ}, Nat.card Fq < n → ∀ {D : Fq[X]}, D ∈ Hn Fq n →
      let M : ℕ := Nat.floor (A * logQ2 Fq (polyNorm D : ℝ))
      ∀ {z : ℂ}, ‖z‖ ≤ (n : ℝ) /
          (10 * A * logQ2 Fq (polyNorm D : ℝ) * Real.log (logQ2 Fq (polyNorm D : ℝ))) →
        ‖(∑' f : {f : Fq[X] // IsSmoothMonic M f},
            dirichletEval (chiD Fq D) f.1 * divPowPoly z f.1 / (polyNorm f.1 : ℂ) * w f.1) -
          (∑ f ∈ smoothMonicsLe Fq M (n / 3),
            dirichletEval (chiD Fq D) f * divPowPoly z f / (polyNorm f : ℂ) * w f)‖ ≤
          C * (polyNorm D : ℝ) ^ (-1 / (c₀ * logQ2 Fq (polyNorm D : ℝ))) := by
  have hA0 : 0 < A := by linarith
  obtain ⟨C, hC, htail⟩ := smooth_tail_norm_le Fq hA
  refine ⟨9 * A, C, by linarith, hC, fun {n} hn {D} hD {z} hz => ?_⟩
  obtain ⟨hDm, _, hDdeg⟩ := (mem_Hn (Fq := Fq)).mp hD
  have hlog2 : logQ2 Fq (polyNorm D : ℝ) = logQ Fq n := logQ2_polyNorm_of_mem_Hn hD
  have hDnorm : (polyNorm D : ℝ) = (Nat.card Fq : ℝ) ^ n := by
    rw [hDm.polyNorm, hDdeg, Nat.cast_pow]
  obtain ⟨hlogQ_gt1, hllogQ_pos⟩ := one_lt_logQ_of_card_lt hn
  have hprod_pos : 0 < A * logQ Fq n * Real.log (logQ Fq n) := by positivity
  have hz9 : ‖z‖ ≤ (n : ℝ) / (9 * A * logQ Fq n * Real.log (logQ Fq n)) := by
    rw [hlog2] at hz
    exact hz.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
      (by linarith [hprod_pos]))
  have hstep := norm_tsum_smooth_sub_sum_le_of_norm_le (Nat.floor (A * logQ Fq n)) (n / 3) z
    (fun f => dirichletEval (chiD Fq D) f * divPowPoly z f / (polyNorm f : ℂ) * w f)
    fun {f} hf => by
      rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast]
      refine (mul_le_of_le_one_right (by positivity) (hw hf)).trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (norm_dirichletEval_le_one hDm.ne_zero _ f))
        (Nat.cast_nonneg _)
  rw [hlog2, hDnorm]; exact hstep.trans (htail hn hz9)

/-- **`Lemma 3.2`, `Eq. (3.1)`** (`c₀ = 9 * A`). -/
theorem truncation_part2_term (Fq : Type*) [Field Fq] [Finite Fq] {A : ℝ} (hA : 4 < A) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ {n : ℕ}, Nat.card Fq < n → ∀ {D : Fq[X]}, D ∈ Hn Fq n →
      let M : ℕ := Nat.floor (A * logQ2 Fq (polyNorm D : ℝ))
      ∀ {z : ℂ}, ‖z‖ ≤ (n : ℝ) /
          (10 * A * logQ2 Fq (polyNorm D : ℝ) * Real.log (logQ2 Fq (polyNorm D : ℝ))) →
        ‖(∑' f : {f : Fq[X] // IsSmoothMonic M f},
            dirichletEval (chiD Fq D) f.1 * divPowPoly z f.1 / (polyNorm f.1 : ℂ)) -
          (∑ f ∈ smoothMonicsLe Fq M (n / 3),
            dirichletEval (chiD Fq D) f * divPowPoly z f / (polyNorm f : ℂ))‖ ≤
          C * (polyNorm D : ℝ) ^ (-1 / (c₀ * logQ2 Fq (polyNorm D : ℝ))) := by
  obtain ⟨c₀, C, hc₀, hC, h⟩ := truncation_part2_of_weight (Fq := Fq) hA (fun _ => 1)
    (fun {_} _ => by simp)
  exact ⟨c₀, C, hc₀, hC, fun {n} hn {D} hD {z} hz => by simpa [mul_one] using h hn hD hz⟩

/-- **`Lemma 3.2`, `Eq. (3.2)`** (`c₀ = 9 * A`). -/
theorem truncation_part2_prod (Fq : Type*) [Field Fq] [Finite Fq] {A : ℝ} (hA : 4 < A) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ {n : ℕ}, Nat.card Fq < n → ∀ {D : Fq[X]}, D ∈ Hn Fq n →
      let M : ℕ := Nat.floor (A * logQ2 Fq (polyNorm D : ℝ))
      ∀ {z : ℂ}, ‖z‖ ≤ (n : ℝ) /
          (10 * A * logQ2 Fq (polyNorm D : ℝ) * Real.log (logQ2 Fq (polyNorm D : ℝ))) →
        ‖(∑' f : {f : Fq[X] // IsSmoothMonic M f},
            dirichletEval (chiD Fq D) f.1 * divPowPoly z f.1 / (polyNorm f.1 : ℂ) *
              ∏ P ∈ monicIrredDivisors f.1, (1 + (polyNorm P : ℂ)⁻¹)⁻¹) -
          (∑ f ∈ smoothMonicsLe Fq M (n / 3),
            dirichletEval (chiD Fq D) f * divPowPoly z f / (polyNorm f : ℂ) *
              ∏ P ∈ monicIrredDivisors f, (1 + (polyNorm P : ℂ)⁻¹)⁻¹)‖ ≤
          C * (polyNorm D : ℝ) ^ (-1 / (c₀ * logQ2 Fq (polyNorm D : ℝ))) := by
  refine truncation_part2_of_weight (Fq := Fq) hA
    (fun f => ∏ P ∈ monicIrredDivisors f, (1 + (polyNorm P : ℂ)⁻¹)⁻¹) fun {f} hf => ?_
  rw [Complex.norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun P hP => ?_
  obtain ⟨hPm, hPi, _⟩ := (mem_monicIrredDivisors hf.ne_zero).mp hP
  have hP2 : (2 : ℝ) ≤ (polyNorm P : ℝ) := two_le_polyNorm_monicIrred_real ⟨P, hPm, hPi⟩
  have hinv_pos : 0 < (polyNorm P : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  rw [show (1 + (polyNorm P : ℂ)⁻¹)⁻¹ = (((1 + (polyNorm P : ℝ)⁻¹)⁻¹ : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith)

end RankinsTrick

end Papers.arxiv_1804_09847
