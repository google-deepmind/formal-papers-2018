module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Seddik, "Common Divisors of Values
   Polynomials and common factors of indices in a Number Field", arXiv:1801.02231v1,
   https://arxiv.org/abs/1801.02231. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_1801_02231.Defs

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.GaussLemma
import Papers.arxiv_1801_02231.ExistenceAndQuestions
import Papers.arxiv_1801_02231.HenselCriterion
import Papers.arxiv_1801_02231.PadicBridge

/-!
# Simplest Sextic Fields and Formalization Notes

Formalization of Theorem 1.6 in Section 1 of `arXiv:1801.02231v1` for the Lettl–Pethő–Voutier
simplest sextic fields, together with compiling counterexamples for the two defining-polynomial
discrepancies in `main.tex` L300–301.

## Main declarations

- `Papers.arxiv_1801_02231.simplestSexticPoly`
- `Papers.arxiv_1801_02231.simplestSexticPoly_irreducible`
- `Papers.arxiv_1801_02231.simplest_sextic_fieldIndex_and_fieldPolyValGcd_sharp`
- `Papers.arxiv_1801_02231.simplest_sextic_fieldIndex_and_fieldPolyValGcd`
- `Papers.arxiv_1801_02231.simplest_sextic_reducible_at_five`
- `Papers.arxiv_1801_02231.simplestSexticPolyTypo`
- `Papers.arxiv_1801_02231.simplest_sextic_typo_not_three_dvd_at_39`
- `Papers.arxiv_1801_02231.simplest_sextic_hypotheses_nonvacuous`

## Source correspondence

- `main.tex` (`arXiv:1801.02231v1`, Section 1):
  - Theorem 1.6 (L300–328): `simplest_sextic_fieldIndex_and_fieldPolyValGcd_sharp`,
    `simplest_sextic_fieldIndex_and_fieldPolyValGcd`

## Formalization notes

- `main.tex` L300 excludes `m ∈ {-8, -5, -3, 0}` instead of `{-8, -3, 0, 5}`;
  `simplest_sextic_reducible_at_five` proves `simplestSexticPoly 5` is reducible over `ℚ`.
- `main.tex` L301 prints a duplicate `-20 x^4` term in `s_m(x)`;
  `simplest_sextic_typo_not_three_dvd_at_39` proves the literal polynomial at `m = 39` defines a
  sextic field with `v_3(i(K)) = 0`, contradicting `β = 2`.
-/

public section
noncomputable section
open Ideal Polynomial Module NumberField TauCeti.NumberField UniqueFactorizationMonoid
open scoped NumberField
namespace Papers.arxiv_1801_02231

/-- The Lettl–Pethő–Voutier simplest sextic polynomial
`X^6 - 2m X^5 - (5m + 15) X^4 - 20 X^3 + 5m X^2 + (2m + 6) X + 1`. -/
def simplestSexticPoly (m : ℤ) : ℤ[X] :=
  X ^ 6 - C (2 * m) * X ^ 5 - C (5 * m + 15) * X ^ 4 - C 20 * X ^ 3 +
    C (5 * m) * X ^ 2 + C (2 * m + 6) * X + 1

private lemma simplestSexticPoly_monic (m : ℤ) : (simplestSexticPoly m).Monic := by
  dsimp only [simplestSexticPoly]; monicity!
private lemma simplestSexticPoly_natDegree (m : ℤ) : (simplestSexticPoly m).natDegree = 6 := by
  dsimp only [simplestSexticPoly]; compute_degree!
section
variable {R : Type*} [CommRing R]
private lemma simplestSexticPoly_map (m : ℤ) : (simplestSexticPoly m).map (Int.castRingHom R) =
    X ^ 6 - C (2 * (m : R)) * X ^ 5 - C (5 * (m : R) + 15) * X ^ 4 - C 20 * X ^ 3 +
      C (5 * (m : R)) * X ^ 2 + C (2 * (m : R) + 6) * X + 1 := by
  rw [simplestSexticPoly]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
  simp only [eq_intCast, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
private def shanksPoly (a : R) : R[X] := X ^ 3 - C a * X ^ 2 - C (a + 3) * X - 1
private lemma shanksPoly_monic (a : R) : (shanksPoly a).Monic := by unfold shanksPoly; monicity!
private lemma shanksPoly_natDegree [Nontrivial R] (a : R) : (shanksPoly a).natDegree = 3 := by
  dsimp only [shanksPoly]; compute_degree!
private lemma shanksPoly_coeff2 (a : R) : (shanksPoly a).coeff 2 = -a := by
  simp [shanksPoly, Polynomial.coeff_one]
private lemma simplestSexticPoly_eq_mul_shanksPoly (m : ℤ) {s : R}
    (hs : s ^ 2 = (m : R) ^ 2 + 3 * (m : R) + 9) : (simplestSexticPoly m).map (Int.castRingHom R) =
      shanksPoly ((m : R) + s) * shanksPoly ((m : R) - s) := by
  have h0 : C s ^ 2 = C (m : R) ^ 2 + 3 * C (m : R) + 9 := by
    rw [← map_pow, hs]; simp only [map_add, map_mul, map_pow, map_ofNat]
  rw [simplestSexticPoly_map, shanksPoly, shanksPoly]
  simp only [map_add, map_sub, map_mul, map_ofNat]; linear_combination (X ^ 2 + X) ^ 2 * h0
private lemma simplestSexticPoly_cubic_id (m : ℤ) : (simplestSexticPoly m).map (Int.castRingHom R) =
    (X ^ 2 - 1) ^ 3 - C (m : R) * (X ^ 2 - 1) ^ 2 * (2 * X + 1) -
      C ((m : R) + 3) * (X ^ 2 - 1) * (2 * X + 1) ^ 2 - (2 * X + 1) ^ 3 := by
  rw [simplestSexticPoly_map]; simp only [map_add, map_mul, map_ofNat]; ring
end
private lemma simplestSexticPoly_aut_eval {F : Type*} [Field F] (m : ℤ) {x : F} (hx : x + 2 ≠ 0) :
    aeval ((x - 1) / (x + 2)) (simplestSexticPoly m) =
      -27 * aeval x (simplestSexticPoly m) / (x + 2) ^ 6 := by
  have hev (y : F) : aeval y (simplestSexticPoly m) = y ^ 6 - 2 * (m : F) * y ^ 5 -
      (5 * (m : F) + 15) * y ^ 4 - 20 * y ^ 3 + 5 * (m : F) * y ^ 2 +
        (2 * (m : F) + 6) * y + 1 := by simp [simplestSexticPoly, map_ofNat]
  rw [hev, hev]; field_simp [hx]; ring
private lemma zmod_facts :
    ((∀ x : ZMod 2, x = 0 ∨ x = 1) ∧ (2 : ZMod 2) = 0 ∧ (1 + 1 : ZMod 2) = 0 ∧
     (1 + 1 + 1 : ZMod 2) ≠ 0 ∧ (5 : ZMod 2) = 1 ∧ (15 : ZMod 2) = 1 ∧ (20 : ZMod 2) = 0 ∧
     (6 : ZMod 2) = 0 ∧ (∀ u a : ZMod (2 ^ 3), u ^ 2 = a ^ 2 + 3 * a + 9 → a = 0 ∨ a = 5)) ∧
    ((∀ a u : ZMod 3, u ^ 3 - a * u ^ 2 - (a + 3) * u - 1 = 0 → a = 0 ∧ u = 1) ∧
     (3 : ZMod 3) = 0 ∧ (6 : ZMod 3) = 0 ∧ (12 : ZMod 3) = 0 ∧ (13 : ZMod 3) = 1 ∧
     (27 : ZMod 3) = 0 ∧ (2 * (39 : ZMod 3)) = 0 ∧ (15 : ZMod 3) = 0 ∧ (20 : ZMod 3) = 2 ∧
     (5 * (39 : ZMod 3)) = 0 ∧ -(2 : ZMod 3) = 1 ∧ (1 + 1 : ZMod 3) ≠ 0) ∧
    ((5 : ZMod 5) = 0 ∧ (6 : ZMod 5) = 1 ∧ (15 : ZMod 5) = 0 ∧ (20 : ZMod 5) = 0 ∧
     (∀ v y : ZMod 5, y ^ 6 - 2 * v * y ^ 5 + (2 * v + 1) * y + 1 ≠ 0)) := by decide
private lemma zmod3_typo_facts : (∀ x : ZMod 3, x ^ 6 + x ^ 4 + x ^ 3 + 1 ≠ 0) ∧
    (∀ a c : ZMod 3, a + c = 0 → ∀ b d : ZMod 3, b + a * c + d = 1 → ∀ e : ZMod 3,
      b * c + a * d + e = 1 → ∀ f : ZMod 3, b * d + a * e + f = 0 → b * e + a * f = 0 → b * f ≠ 1) ∧
    (∀ a d : ZMod 3, a + d = 0 → ∀ b e : ZMod 3, b + a * d + e = 1 → ∀ c f : ZMod 3,
      c + b * d + a * e + f = 1 → c * d + b * e + a * f = 0 → c * e + b * f = 0 → c * f ≠ 1) :=
  ⟨by decide, by decide, by decide⟩
private lemma padicInt_dvd_of_toZMod_eq_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : PadicInt.toZMod x = 0) : (p : ℤ_[p]) ∣ x :=
  (PadicInt.norm_lt_one_iff_dvd x).mp (lt_of_le_of_ne (PadicInt.norm_le_one x) fun h1 ↦
    ((IsLocalRing.mem_maximalIdeal x).mp (by rw [← PadicInt.ker_toZMod]; exact hx))
      (PadicInt.isUnit_iff.mpr h1))
private lemma toZMod_eq_zero_of_norm_lt_one {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : ‖x‖ < 1) :
    PadicInt.toZMod x = 0 := by obtain ⟨w, hw⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp hx; simp [hw]
private lemma norm_eq_one_of_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : PadicInt.toZMod x ≠ 0) : ‖x‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one x) (le_of_not_gt fun h ↦ hx (toZMod_eq_zero_of_norm_lt_one h))
private lemma irreducible_of_no_irred_dvd_deg_le_three {F : Type*} [Field F] {f : F[X]}
    (hf : f.Monic) (hd : f.natDegree = 6)
    (hno : ∀ g : F[X], g.Monic → Irreducible g → 1 ≤ g.natDegree → g.natDegree ≤ 3 → ¬ g ∣ f) :
    Irreducible f := by
  classical
  refine irreducible_iff.mpr ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
    fun a b hab ↦ by_contra fun hnot ↦ ?_⟩
  obtain ⟨ha, hb⟩ := not_or.mp hnot
  have ⟨ha0, hb0⟩ := mul_ne_zero_iff.mp (hab ▸ hf.ne_zero)
  have hsum : a.natDegree + b.natDegree = 6 := by rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hd]
  have hkill {u : F[X]} (hu0 : u ≠ 0) (hun : ¬ IsUnit u) (hud : u ∣ f) (hle : u.natDegree ≤ 3) :=
    (WfDvdMonoid.exists_irreducible_factor hun hu0).elim fun r ⟨hri, hrd⟩ ↦ hno (normalize r)
      (Polynomial.monic_normalize hri.ne_zero) ((normalize_associated r).symm.irreducible hri)
      ((natDegree_normalize (p := r)).symm ▸ Polynomial.natDegree_pos_iff_degree_pos.mpr
        (Polynomial.degree_pos_of_irreducible hri))
      ((natDegree_normalize (p := r)).symm ▸ (Polynomial.natDegree_le_of_dvd hrd hu0).trans hle)
      (((normalize_associated r).dvd.trans hrd).trans hud)
  exact if h : a.natDegree ≤ 3 then hkill ha0 ha ⟨b, hab⟩ h
    else hkill hb0 hb ⟨a, mul_comm b a ▸ hab⟩ (by omega)
private lemma ncard_monicIrreducibleFactors_of_prod {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    {q : ι → F[X]} (hq_inj : Function.Injective q) (hq_mon : ∀ i, (q i).Monic)
    (hq_irr : ∀ i, Irreducible (q i)) {f : F[X]} (hf : f = ∏ i, q i) :
    {p : F[X] | p.Monic ∧ Irreducible p ∧ p ∣ f}.ncard = Fintype.card ι := by
  rw [show {p : F[X] | p.Monic ∧ Irreducible p ∧ p ∣ f} = Set.range q by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨fun ⟨hpm, hpi, hpd⟩ ↦ ?_, fun ⟨i, hi⟩ ↦
      hi ▸ ⟨hq_mon i, hq_irr i, hf ▸ Finset.dvd_prod_of_mem q (Finset.mem_univ i)⟩⟩
    obtain ⟨i, -, hdi⟩ := (irreducible_iff_prime.mp hpi).exists_mem_finset_dvd (hf ▸ hpd)
    exact ⟨i, (Polynomial.eq_of_monic_of_associated hpm (hq_mon i)
      (hpi.associated_of_dvd (hq_irr i) hdi)).symm⟩,
    Set.ncard_range_of_injective hq_inj, Nat.card_eq_fintype_card]
private lemma simplestSexticPoly_map_zmod2 (m : ℤ) :
    ∃ q : (ZMod 2)[X], q.Monic ∧ Irreducible q ∧ q.natDegree = 3 ∧
      (simplestSexticPoly m).map (Int.castRingHom (ZMod 2)) = q ^ 2 := by
  obtain ⟨⟨hz2, h2, h11, h111, h5, h15, h20, h6, -⟩, -, -⟩ := zmod_facts
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2p : (2 : (ZMod 2)[X]) = 0 := by rw [← map_ofNat C 2, h2, map_zero]
  have hirr3 (p : (ZMod 2)[X]) (hd : p.natDegree = 3) (h0 : p.eval 0 ≠ 0) (h1 : p.eval 1 ≠ 0) :
      Irreducible p := Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide)
    fun x hx ↦ by rcases hz2 x with rfl | rfl <;> [exact h0 hx; exact h1 hx]
  rw [simplestSexticPoly_map, h2, h5, h15, h20, h6]
  rcases hz2 (m : ZMod 2) with hm | hm <;> rw [hm]
  · refine ⟨X ^ 3 + X ^ 2 + 1, by monicity!, hirr3 _ (by compute_degree!) (by simp)
      (by simpa using h111), by compute_degree!, sub_eq_zero.mp ?_⟩
    simp only [mul_zero, zero_mul, zero_add, map_zero, map_one, sub_zero, one_mul, add_zero]
    linear_combination -(X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2) * h2p
  · refine ⟨X ^ 3 + X + 1, by monicity!, hirr3 _ (by compute_degree!) (by simp)
      (by simpa using h111), by compute_degree!, sub_eq_zero.mp ?_⟩
    simp only [mul_one, zero_mul, h11, map_zero, map_one, sub_zero, one_mul, add_zero]
    linear_combination -(X ^ 4 + X ^ 3 + X) * h2p
section
variable {R F : Type*} [CommRing R] [IsIntegrallyClosed R] [Field F] [Algebra R F]
  [IsFractionRing R F] (φ : R →+* ZMod 2) (m : ℤ)
include R φ
private lemma natDegree_dvd_simplestSextic_mod2 {g : F[X]} (hg : g.Monic)
    (hdvd : g ∣ (simplestSexticPoly m).map (Int.castRingHom F)) :
    g.natDegree = 0 ∨ g.natDegree = 3 ∨ g.natDegree = 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let fR : R[X] := (simplestSexticPoly m).map (Int.castRingHom R)
  have hfR : fR.Monic := (simplestSexticPoly_monic m).map _
  rw [← show fR.map (algebraMap R F) = (simplestSexticPoly m).map (Int.castRingHom F) by
    rw [Polynomial.map_map, RingHom.ext_int ((algebraMap R F).comp _) (Int.castRingHom F)]] at hdvd
  obtain ⟨h, hh⟩ := hdvd; have hhm : h.Monic := by
    simpa [Polynomial.Monic, (hfR.map _).leadingCoeff, hg.leadingCoeff] using
      congrArg Polynomial.leadingCoeff hh.symm
  obtain ⟨g', hg'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F hfR ⟨h, hh⟩
  obtain ⟨h', hh'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F hfR ⟨g, mul_comm h g ▸ hh⟩
  simp only [hg.leadingCoeff, hhm.leadingCoeff, map_one, mul_one] at hg' hh'
  have hinj := IsFractionRing.injective R F
  have hmul : g' * h' = fR := map_injective _ hinj (by rw [Polynomial.map_mul, hg', hh', ← hh])
  have hg'm : g'.Monic := hinj
    (by rw [← Polynomial.leadingCoeff_map_of_injective hinj, hg', hg.leadingCoeff, map_one])
  obtain ⟨q, hqm, hqi, hqd, hf2⟩ := simplestSexticPoly_map_zmod2 m
  obtain ⟨i, hi, ha⟩ := (dvd_prime_pow (irreducible_iff_prime.mp hqi) 2).mp (⟨h'.map φ, by
    rw [← hf2, ← Polynomial.map_mul, hmul, Polynomial.map_map,
      RingHom.ext_int (φ.comp _) (Int.castRingHom (ZMod 2))]⟩ : g'.map φ ∣ q ^ 2)
  have hdeg : g.natDegree = i * 3 := by
    rw [← hg', hg'm.natDegree_map, ← hg'm.natDegree_map (f := φ),
      le_antisymm (natDegree_le_of_dvd ha.dvd (hqm.pow i).ne_zero)
        (natDegree_le_of_dvd ha.symm.dvd (hg'm.map φ).ne_zero), natDegree_pow, hqd]
  interval_cases i <;> simp [hdeg]
private lemma simplestSexticPoly_irreducible_of_not_isSquare [CharZero F]
    (hnsq : ¬ IsSquare ((m ^ 2 + 3 * m + 9 : ℤ) : F)) :
    Irreducible ((simplestSexticPoly m).map (Int.castRingHom F)) := by
  refine irreducible_of_no_irred_dvd_deg_le_three ((simplestSexticPoly_monic m).map _)
    (by rw [(simplestSexticPoly_monic m).natDegree_map, simplestSexticPoly_natDegree])
    fun g hgm _ hg1 hg3 hgd ↦ ?_
  have hg_deg : g.natDegree = 3 := by
    rcases natDegree_dvd_simplestSextic_mod2 φ m hgm hgd with h | h | h <;> omega
  let qd : F[X] := X ^ 2 - C ((m ^ 2 + 3 * m + 9 : ℤ) : F)
  have hqd_deg : qd.natDegree = 2 := by dsimp only [qd]; compute_degree!
  have hqd_irr : Irreducible qd := Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hqd_deg]; decide) fun x hx ↦ hnsq ⟨x, by
      simp only [qd, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hx; simpa [sq] using hx.symm⟩
  have : Fact (Irreducible qd) := ⟨hqd_irr⟩; let E := AdjoinRoot qd; let s : E := AdjoinRoot.root qd
  have hs_sq : s ^ 2 = (m : E) ^ 2 + 3 * (m : E) + 9 := by
    have h0 := AdjoinRoot.eval₂_root qd
    simp only [qd, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, sub_eq_zero] at h0
    exact h0.trans (by change AdjoinRoot.of qd _ = _; rw [map_intCast]; push_cast; rfl)
  let pbE := AdjoinRoot.powerBasis hqd_irr.ne_zero
  have : Module.Finite F E := Module.Finite.of_basis pbE.basis
  have hshanks_irr (c : E) (hcd : shanksPoly c ∣ (simplestSexticPoly m).map (Int.castRingHom E)) :
      Irreducible (shanksPoly c) := Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [shanksPoly_natDegree]; decide) fun r hr ↦ by
      obtain ⟨u, hu⟩ := hcd; have hint := IsIntegral.of_finite F r
      have h1 := Polynomial.natDegree_pos_iff_degree_pos.mpr (minpoly.degree_pos hint)
      have hle2 : (minpoly F r).natDegree ≤ 2 := (IntermediateField.adjoin.finrank hint).symm ▸
        (Submodule.finrank_le (IntermediateField.adjoin F {r}).toSubalgebra.toSubmodule).trans_eq
          (by rw [pbE.finrank, AdjoinRoot.powerBasis_dim, hqd_deg])
      rcases natDegree_dvd_simplestSextic_mod2 φ m (minpoly.monic hint) (minpoly.dvd F r (by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_map,
          RingHom.ext_int ((algebraMap F E).comp _) (Int.castRingHom E), hu,
          Polynomial.eval_mul, hr, zero_mul])) with h | h | h <;> omega
  have hfacE := simplestSexticPoly_eq_mul_shanksPoly m hs_sq
  have hgE_dvd : g.map (algebraMap F E) ∣ shanksPoly ((m : E) + s) * shanksPoly ((m : E) - s) := by
    rw [← hfacE, ← RingHom.ext_int ((algebraMap F E).comp _) (Int.castRingHom E),
      ← Polynomial.map_map]; exact Polynomial.map_dvd (algebraMap F E) hgd
  have hgE_mon := hgm.map (algebraMap F E)
  obtain ⟨r, hr_irr, hr_dvd⟩ := WfDvdMonoid.exists_irreducible_factor (fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu; rw [hgm.natDegree_map] at this; omega) hgE_mon.ne_zero
  have hsh {a : E} (had : shanksPoly a ∣ (simplestSexticPoly m).map (Int.castRingHom E))
      (hrd : r ∣ shanksPoly a) : algebraMap F E (g.coeff 2) = -a := by
    have hc2 := congrArg (fun p : E[X] ↦ p.coeff 2) (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (shanksPoly_monic a) hgE_mon ((hr_irr.associated_of_dvd (hshanks_irr a had) hrd).symm.dvd
        |>.trans hr_dvd) (by rw [shanksPoly_natDegree, hgm.natDegree_map, hg_deg]))
    rwa [Polynomial.coeff_map, shanksPoly_coeff2] at hc2
  have hgo {c : F} (hc : algebraMap F E c = s) : False := hnsq ⟨c, (algebraMap F E).injective
    (by rw [map_intCast, map_mul, hc, ← sq, hs_sq]; push_cast; rfl)⟩
  rcases (irreducible_iff_prime.mp hr_irr).dvd_or_dvd (hr_dvd.trans hgE_dvd) with h1 | h2
  · have hc2 := hsh ⟨_, hfacE⟩ h1
    exact hgo (c := -g.coeff 2 - m) (by rw [map_sub, map_neg, map_intCast]; linear_combination -hc2)
  · have hc2 := hsh ⟨_, by rw [hfacE, mul_comm]⟩ h2
    exact hgo (c := g.coeff 2 + m) (by rw [map_add, map_intCast]; linear_combination hc2)
private lemma simplestSexticPoly_two_factors_of_isSquare [CharZero F] {s : F}
    (hs : s ^ 2 = (m : F) ^ 2 + 3 * (m : F) + 9) : {q : F[X] | q.Monic ∧ Irreducible q ∧
      q ∣ (simplestSexticPoly m).map (Int.castRingHom F)}.ncard = 2 := by
  let q : Fin 2 → F[X] := ![shanksPoly ((m : F) + s), shanksPoly ((m : F) - s)]
  have hfac : (simplestSexticPoly m).map (Int.castRingHom F) = ∏ i, q i := by
    rw [Fin.prod_univ_two]; exact simplestSexticPoly_eq_mul_shanksPoly m hs
  have hirr3 (i : Fin 2) : Irreducible (q i) :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by fin_cases i <;> simp [q, shanksPoly_natDegree]) fun r hr ↦ by
        rcases natDegree_dvd_simplestSextic_mod2 φ m (Polynomial.monic_X_sub_C r)
          ((Polynomial.dvd_iff_isRoot.mpr hr).trans
            (hfac ▸ Finset.dvd_prod_of_mem q (Finset.mem_univ i))) with h | h | h <;>
          rw [Polynomial.natDegree_X_sub_C] at * <;> omega
  have hq01 : q 0 ≠ q 1 := fun heq ↦ by
    have hc2 := congrArg (fun p : F[X] ↦ p.coeff 2) heq
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, shanksPoly_coeff2] at hc2
    have hs0 : s = 0 := by linear_combination -hc2 / 2
    rw [hs0, zero_pow two_ne_zero] at hs
    exact (by nlinarith : (0 : ℤ) < 4 * (m ^ 2 + 3 * m + 9)).ne' (Int.cast_eq_zero.mp (by
      push_cast; linear_combination -4 * hs : ((4 * (m ^ 2 + 3 * m + 9) : ℤ) : F) = 0))
  simpa using ncard_monicIrreducibleFactors_of_prod (fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hq01 h).elim | exact (hq01 h.symm).elim)
    (fun i ↦ by fin_cases i <;> exact shanksPoly_monic _) hirr3 hfac
end
private lemma isSquare_sexticDisc_rat_iff (m : ℤ) :
    IsSquare ((m ^ 2 + 3 * m + 9 : ℤ) : ℚ) ↔ m ∈ ({-8, -3, 0, 5} : Set ℤ) := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp (⟨X ^ 2 - C (m ^ 2 + 3 * m + 9),
      by monicity!, by rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eq_intCast, sq, ← hq, sub_self]⟩
      : IsIntegral ℤ q)
    have hdk : m ^ 2 + 3 * m + 9 = k ^ 2 :=
      Int.cast_injective (α := ℚ) (by rw [hq, ← hk, eq_intCast, sq, Int.cast_mul])
    set a : ℤ := 2 * |k| - (2 * m + 3); set b : ℤ := 2 * |k| + (2 * m + 3)
    have hab : a * b = 27 := by have := sq_abs k; linear_combination 4 * this - 4 * hdk
    have ⟨ha, hb⟩ : 0 < a ∧ 0 < b := ⟨by nlinarith [abs_nonneg k], by nlinarith [abs_nonneg k]⟩
    have ⟨ha27, hba⟩ : a ≤ 27 ∧ b - a = 4 * m + 6 := ⟨by nlinarith, by dsimp [a, b]; ring⟩
    interval_cases a <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> omega
  · rintro (rfl | rfl | rfl | rfl) <;>
    [exact ⟨7, by norm_num⟩; exact ⟨3, by norm_num⟩; exact ⟨3, by norm_num⟩; exact ⟨7, by norm_num⟩]

/-- `simplestSexticPoly m` is irreducible over `ℚ` for every `m ∉ {-8, -3, 0, 5}`. -/
theorem simplestSexticPoly_irreducible {m : ℤ} (hm : m ∉ ({-8, -3, 0, 5} : Set ℤ)) :
    Irreducible ((simplestSexticPoly m).map (Int.castRingHom ℚ)) :=
  simplestSexticPoly_irreducible_of_not_isSquare (R := ℤ) (Int.castRingHom (ZMod 2)) m
    (fun hsq ↦ hm ((isSquare_sexticDisc_rat_iff m).mp hsq))

section
variable {K : Type*} [Field K] [NumberField K]
private lemma simplest_sextic_isGalois {m : ℤ} (hm : m ∉ ({-8, -3, 0, 5} : Set ℤ))
    (hdeg : Module.finrank ℚ K = 6) {θ : 𝓞 K} (hroot : aeval θ (simplestSexticPoly m) = 0) :
    IsGalois ℚ K := by
  have hirr := simplestSexticPoly_irreducible hm; have hmon := simplestSexticPoly_monic m
  set fQ : ℚ[X] := (simplestSexticPoly m).map (Int.castRingHom ℚ); let α : K := (θ : K)
  have hmin : minpoly ℚ α = fQ :=
    (minpoly_rat_and_adjoin_of_root hmon hirr (by rw [simplestSexticPoly_natDegree, hdeg]) hroot).1
  have hα_root : aeval α (simplestSexticPoly m) = 0 := by
    simpa [α, Polynomial.aeval_algebraMap_apply] using congrArg (algebraMap (𝓞 K) K) hroot
  have hno (p : ℚ[X]) (hp : p.natDegree = 1 ∨ p.natDegree = 2) (h : aeval α p = 0) : False := by
    have := Polynomial.natDegree_le_of_dvd (hmin ▸ minpoly.dvd ℚ α h) (by rintro rfl; simp at hp)
    rw [hmon.natDegree_map, simplestSexticPoly_natDegree] at this; omega
  have hx2 : α + 2 ≠ 0 := fun h ↦ hno (X + 2) (.inl (by compute_degree!)) (by simp [map_ofNat, h])
  have hx1 : α + 1 ≠ 0 := fun h ↦ hno (X + 1) (.inl (by compute_degree!)) (by simp [h])
  have h2x1 : 2 * α + 1 ≠ 0 := fun h ↦
    hno (2 * X + 1) (.inl (by compute_degree!)) (by simp [map_ofNat, h])
  have hq0 : α ^ 2 + α + 1 ≠ 0 := fun h ↦
    hno (X ^ 2 + X + 1) (.inr (by compute_degree!)) (by simp [h])
  have : Fact (Irreducible fQ) := ⟨hirr⟩; let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have : Module.Finite ℚ (AdjoinRoot fQ) := Module.Finite.of_basis pb.basis
  let mkE (r : K) (hr : aeval r fQ = 0) : AdjoinRoot fQ ≃ₐ[ℚ] K :=
    let φ := AdjoinRoot.liftAlgHom fQ (Algebra.ofId ℚ K) r hr
    AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap) (by
        rw [pb.finrank, AdjoinRoot.powerBasis_dim, hmon.natDegree_map,
          simplestSexticPoly_natDegree, hdeg])).mp φ.toRingHom.injective⟩
  have hα_fQ : aeval α fQ = 0 := hmin ▸ minpoly.aeval ℚ α
  have hτ_fQ : aeval ((α - 1) / (α + 2)) fQ = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      RingHom.ext_int ((algebraMap ℚ K).comp _) (algebraMap ℤ K)]
    change aeval _ (simplestSexticPoly m) = 0; rw [simplestSexticPoly_aut_eval m hx2, hα_root]; simp
  let e₁ := mkE α hα_fQ; let e₂ := mkE _ hτ_fQ; let σ := e₁.symm.trans e₂
  have he₁_r : e₁ (AdjoinRoot.root fQ) = α := AdjoinRoot.liftAlgHom_root fQ _ _ hα_fQ
  have hσ1 : σ α = (α - 1) / (α + 2) := (congrArg e₂ (he₁_r ▸ e₁.symm_apply_apply
    (AdjoinRoot.root fQ))).trans (AdjoinRoot.liftAlgHom_root fQ _ _ hτ_fQ)
  have hσ2 : (σ ^ 2) α = -1 / (α + 1) := by
    simp only [sq, AlgEquiv.mul_apply, hσ1, map_div₀, map_sub, map_add, map_one, map_ofNat]
    rw [div_eq_div_iff (fun h ↦ hx1 (by field_simp [hx2] at h; linear_combination h / 3)) hx1]
    field_simp [hx2]; ring
  have hσ3 : (σ ^ 3) α = -(α + 2) / (2 * α + 1) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', AlgEquiv.mul_apply, hσ2]
    simp only [hσ1, map_div₀, map_neg, map_add, map_one]
    rw [div_eq_div_iff (fun h ↦ h2x1 (by field_simp [hx2] at h; linear_combination h)) h2x1]
    field_simp [hx2]; ring
  have hσ6 : (σ ^ 6) α = α := by
    rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, AlgEquiv.mul_apply, hσ3]
    simp only [map_div₀, map_neg, map_add, map_mul, map_ofNat, map_one, hσ3]
    rw [div_eq_iff (fun h ↦ (by norm_num : (3 : K) ≠ 0) (by
      field_simp [h2x1] at h; linear_combination -h))]
    apply mul_right_cancel₀ h2x1; linear_combination (-1 - 2 * α) * div_mul_cancel₀ (-(α + 2)) h2x1
  have hσ6_eq : σ ^ 6 = 1 := AlgEquiv.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := e₁.surjective x; obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    change (σ ^ 6).toAlgHom (e₁ (AdjoinRoot.mk fQ p)) = e₁ (AdjoinRoot.mk fQ p)
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply, he₁_r,
      ← Polynomial.aeval_algHom_apply]; exact congrArg (aeval · p) hσ6
  have hord : orderOf σ = 6 := by
    have hdvd6 : orderOf σ ∣ 6 := orderOf_dvd_of_pow_eq_one hσ6_eq
    have h2 : ¬ orderOf σ ∣ 2 := fun h ↦ hq0 (by
      have h1 : (σ ^ 2) α = α := congrArg (· α) (orderOf_dvd_iff_pow_eq_one.mp h)
      rw [hσ2, div_eq_iff hx1] at h1; linear_combination -h1)
    have h3 : ¬ orderOf σ ∣ 3 := fun h ↦ hq0 (by
      have h1 : (σ ^ 3) α = α := congrArg (· α) (orderOf_dvd_iff_pow_eq_one.mp h)
      rw [hσ3, div_eq_iff h2x1] at h1; linear_combination -h1 / 2)
    have := Nat.le_of_dvd (by decide) hdvd6; interval_cases orderOf σ <;>
      first | exact absurd hdvd6 (by decide) | exact absurd (by decide) h2
            | exact absurd (by decide) h3 | rfl
  exact IsGalois.of_card_aut_eq_finrank ℚ K (le_antisymm
    (by rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le)
    (hdeg ▸ hord ▸ Nat.le_of_dvd (by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos)
      (orderOf_dvd_natCard σ)))
private lemma not_dvd_fieldIndex_of_forall_inertia {p : ℕ} (hp : p.Prime)
    (h : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard ≤
        (monicIrreduciblesOfDegree (ZMod p) (P.inertiaDeg ℤ)).ncard) : ¬ p ∣ fieldIndex K := by
  classical
  have : Fact p.Prime := ⟨hp⟩; let : Fintype _ := (finite_primesOver_nat (K := K) hp).fintype
  refine not_dvd_fieldIndex_of_forall_ncard_le hp fun d ↦ ?_
  by_cases hem : (primesOverOfInertiaDeg K p d).Nonempty
  · obtain ⟨P, hPd⟩ := hem; rw [mem_primesOverOfInertiaDeg_iff] at hPd
    exact ((Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
      (by rw [Set.ncard_univ, Nat.card_coe_set_eq])).trans (hPd ▸ h P.1 P.2)
  · rw [Set.not_nonempty_iff_eq_empty.mp hem, Set.ncard_empty]; exact Nat.zero_le _
private lemma not_dvd_of_ncard_primesOver_le_one {p : ℕ} (hp : p.Prime)
    (hcard : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard ≤ 1) :
    ¬ p ∣ fieldIndex K ∧ ¬ p ∣ fieldPolyValGcd K :=
  ⟨not_dvd_fieldIndex_of_forall_inertia hp fun P hP ↦ hcard.trans (by
    have h := le_mul_ncard_monicIrreduciblesOfDegree hp (inertiaDeg_pos_of_mem_primesOver hp hP)
    by_contra h0; rw [show (monicIrreduciblesOfDegree (ZMod p) (P.inertiaDeg ℤ)).ncard = 0 by
      omega, mul_zero] at h; exact hp.ne_zero (Nat.eq_zero_of_le_zero h)),
   not_prime_dvd_fieldPolyValGcd_of_ncard_lt hp (lt_of_le_of_lt hcard hp.one_lt)⟩
private lemma galois_sextic_uniform [IsGalois ℚ K] (hdeg : Module.finrank ℚ K = 6) {p : ℕ}
    (hp : p.Prime) {P : Ideal (𝓞 K)} (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    P.ramificationIdx ℤ * P.inertiaDeg ℤ * ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 6 :=
  hdeg ▸ ramificationIdx_mul_inertiaDeg_mul_ncard_primesOver_of_isGalois hp hP
private lemma uniform_galois_prime_val {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcard : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = p)
    (hunif : ∀ P ∈ (span {(p : ℤ)}).primesOver (𝓞 K), P.ramificationIdx ℤ * P.inertiaDeg ℤ = q)
    (hNq : p ≤ (monicIrreduciblesOfDegree (ZMod p) q).ncard) :
    ¬ p ∣ fieldIndex K ∧ (fieldPolyValGcd K).factorization p = q :=
  ⟨not_dvd_fieldIndex_of_forall_inertia hp fun P hP ↦ by
    rw [hcard]; rcases (Nat.dvd_prime hq).mp (⟨P.ramificationIdx ℤ,
      by rw [mul_comm]; exact (hunif P hP).symm⟩ : P.inertiaDeg ℤ ∣ q) with h1 | hq'
    · rw [h1]; have := le_mul_ncard_monicIrreduciblesOfDegree hp (d := 1) le_rfl; omega
    · rwa [hq'], factorization_fieldPolyValGcd_eq_of_card_eq_uniform hp hcard hunif⟩
private lemma isSquare_sexticDisc_padic2_iff (m : ℤ) :
    IsSquare ((m ^ 2 + 3 * m + 9 : ℤ) : ℚ_[2]) ↔ m % 8 = 0 ∨ m % 8 = 5 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; set d : ℤ := m ^ 2 + 3 * m + 9; constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (⟨X ^ 2 - C (d : ℤ_[2]), by monicity!,
      by rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        map_intCast, sq, ← hx, sub_self]⟩ : IsIntegral ℤ_[2] x)
    have h8 := congrArg (PadicInt.toZModPow 3) (IsFractionRing.injective ℤ_[2] ℚ_[2]
      (by rw [map_pow, hy, sq, ← hx]; simp) : y ^ 2 = (d : ℤ_[2]))
    rw [map_pow, map_intCast] at h8
    simp only [d, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h8
    rcases zmod_facts.1.2.2.2.2.2.2.2.2 (PadicInt.toZModPow 3 y) (m : ZMod (2 ^ 3)) h8 with h | h
    · left; have := (ZMod.intCast_zmod_eq_zero_iff_dvd m (2 ^ 3)).mp h; omega
    · right; have := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - 5) (2 ^ 3)).mp (by simp [h]); omega
  · intro hm
    obtain ⟨k, hk⟩ : (8 : ℤ) ∣ (1 - d) := by
      have hdiv := Int.mul_ediv_add_emod m 8; set q := m / 8; rcases hm with h | h <;>
        rw [h] at hdiv <;> [exact ⟨-q * (8 * q + 3) - 1, by dsimp [d]; rw [← hdiv]; ring⟩;
          exact ⟨-q * (8 * q + 13) - 6, by dsimp [d]; rw [← hdiv]; ring⟩]
    let F : ℤ_[2][X] := X ^ 2 - C (d : ℤ_[2])
    have hF1 : ‖F.aeval (1 : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-3 : ℤ) := by
      rw [show F.aeval (1 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 3 * (k : ℤ_[2]) by
        change F.eval 1 = _; rw [show F.eval 1 = ((1 - d : ℤ) : ℤ_[2]) by simp [F], hk]
        push_cast; ring, norm_mul, norm_pow, PadicInt.norm_p]
      exact (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)).trans_eq (by norm_num)
    have hF'1 : ‖F.derivative.aeval (1 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
      change ‖F.derivative.eval 1‖ = _; rw [show F.derivative.eval (1 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2])
        by simp [F]; norm_num, PadicInt.norm_p]; norm_num
    obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (lt_of_le_of_lt hF1 (by rw [hF'1]; norm_num))
    exact ⟨(z : ℚ_[2]), by simpa [sq] using (congrArg (Subtype.val : ℤ_[2] → ℚ_[2])
      (sub_eq_zero.mp (by simpa [F] using hz) : z ^ 2 = (d : ℤ_[2]))).symm⟩
private lemma simplest_sextic_at_two [IsGalois ℚ K] {m : ℤ} (hm : m ∉ ({-8, -3, 0, 5} : Set ℤ))
    (hdeg : Module.finrank ℚ K = 6) {θ : 𝓞 K} (hroot : aeval θ (simplestSexticPoly m) = 0) :
    ¬ 2 ∣ fieldIndex K ∧
      (fieldPolyValGcd K).factorization 2 = if m % 8 = 0 ∨ m % 8 = 5 then 3 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmon := simplestSexticPoly_monic m; have hirr := simplestSexticPoly_irreducible hm
  have hfdeg := (simplestSexticPoly_natDegree m).trans hdeg.symm
  by_cases hcond : m % 8 = 0 ∨ m % 8 = 5
  · simp only [hcond, ↓reduceIte]; obtain ⟨s, hs⟩ := (isSquare_sexticDisc_padic2_iff m).mpr hcond
    have hr2 : ((Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K)).ncard = 2 := by
      rw [ncard_primesOver_eq_ncard_monicIrreducibleFactors_padic hmon hirr hfdeg hroot]
      exact simplestSexticPoly_two_factors_of_isSquare (R := ℤ_[2]) PadicInt.toZMod m (s := s)
        (by rw [sq, ← hs]; push_cast; ring)
    exact uniform_galois_prime_val Nat.prime_two Nat.prime_three hr2 (fun P hP ↦ by
      have h := galois_sextic_uniform hdeg Nat.prime_two hP; rw [hr2] at h; omega)
      two_le_ncard_monicIrreduciblesOfDegree_two_three
  · simp only [hcond, ↓reduceIte]
    have h := not_dvd_of_ncard_primesOver_le_one Nat.prime_two
      (ncard_primesOver_eq_one_of_irreducible_padic hmon hirr hfdeg hroot
        (simplestSexticPoly_irreducible_of_not_isSquare (R := ℤ_[2]) PadicInt.toZMod m
          (fun h ↦ hcond ((isSquare_sexticDisc_padic2_iff m).mp h)))).le
    exact ⟨h.1, Nat.factorization_eq_zero_of_not_dvd h.2⟩
private lemma shanksPoly_padic3_no_root {m : ℤ} (hm : m % 81 ≠ 39) :
    ∀ y : ℚ_[3], ¬ (shanksPoly (m : ℚ_[3])).IsRoot y := by
  obtain ⟨-, ⟨hz3_1, -, -, -, -, -, -, -, -, -, -, h11⟩, -⟩ := zmod_facts
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; intro y hy
  have hy_eq : y ^ 3 - (m : ℚ_[3]) * y ^ 2 - ((m : ℚ_[3]) + 3) * y - 1 = 0 := by
    simpa [shanksPoly, Polynomial.IsRoot.def] using hy
  obtain ⟨y₀, hy₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp (⟨shanksPoly (m : ℤ_[3]),
    shanksPoly_monic _, by
      simp only [shanksPoly, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one]
      simp only [map_add, map_intCast, map_ofNat]; exact hy_eq⟩ : IsIntegral ℤ_[3] y)
  have hy₀_eq : y₀ ^ 3 - (m : ℤ_[3]) * y₀ ^ 2 - ((m : ℤ_[3]) + 3) * y₀ - 1 = 0 :=
    IsFractionRing.injective ℤ_[3] ℚ_[3] (by simp only [map_sub, map_pow, map_mul, map_add,
      map_intCast, map_ofNat, map_one, map_zero, hy₀]; exact hy_eq)
  have hmod3 := congrArg PadicInt.toZMod hy₀_eq
  simp only [map_sub, map_pow, map_mul, map_add, map_intCast, map_ofNat, map_one, map_zero] at hmod3
  obtain ⟨-, hu1⟩ := hz3_1 (m : ZMod 3) (PadicInt.toZMod y₀) hmod3
  obtain ⟨z, hz⟩ := padicInt_dvd_of_toZMod_eq_zero (p := 3) (x := y₀ - 1) (by simp [hu1])
  obtain ⟨w, hw⟩ := padicInt_dvd_of_toZMod_eq_zero (p := 3) (x := z ^ 3 - z) (by simp)
  have hu : IsUnit (y₀ ^ 2 + y₀) := PadicInt.isUnit_iff.mpr
    (norm_eq_one_of_toZMod_ne_zero (by simpa [hu1] using h11))
  obtain ⟨c, hc⟩ := hu.dvd_mul_right.mp (⟨w - (4 * z ^ 2 + 4 * z + 1), by
    rw [show y₀ = 1 + 3 * z by linear_combination hz] at hy₀_eq ⊢
    push_cast; linear_combination -hy₀_eq + 27 * hw⟩ :
    ((3 ^ 4 : ℕ) : ℤ_[3]) ∣ ((m - 39 : ℤ) : ℤ_[3]) * (y₀ ^ 2 + y₀))
  have h81 := congrArg (PadicInt.toZModPow 4) hc
  rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul, map_intCast] at h81
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - 39) (3 ^ 4)).mp h81; omega
private lemma shanksPoly_padic3_three_roots {m : ℤ} (hm : m % 81 = 39) :
    ∃ z : Fin 3 → ℤ_[3], Function.Injective z ∧
      ∀ i, (shanksPoly (m : ℚ_[3])).IsRoot ((1 + 3 * z i : ℤ_[3]) : ℚ_[3]) := by
  obtain ⟨-, ⟨-, h30, h60, h120, h131, h270, -⟩, -⟩ := zmod_facts
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let j : ℤ := (m - 39) / 81; have hm_eq : m = 39 + 81 * j := by omega
  let g : ℤ_[3][X] := X ^ 3 - C (12 + 27 * (j : ℤ_[3])) * X ^ 2 -
      C (13 + 27 * (j : ℤ_[3])) * X - C (3 + 6 * (j : ℤ_[3]))
  have hlift (c : Fin 3) : ∃ z : ℤ_[3], g.aeval z = 0 ∧ PadicInt.toZMod z = (c.1 : ZMod 3) := by
    have hg'_norm : ‖g.derivative.aeval ((c.1 : ℕ) : ℤ_[3])‖ = 1 :=
      norm_eq_one_of_toZMod_ne_zero fun h0 ↦ by
        change PadicInt.toZMod (g.derivative.eval ((c.1 : ℕ) : ℤ_[3])) = 0 at h0
        rw [show g.derivative.eval ((c.1 : ℕ) : ℤ_[3]) = 3 * ((c.1 : ℕ) : ℤ_[3]) ^ 2 -
          2 * (12 + 27 * (j : ℤ_[3])) * ((c.1 : ℕ) : ℤ_[3]) - (13 + 27 * (j : ℤ_[3])) by
            simp [g]; ring] at h0; simp [map_ofNat, h30, h120, h270, h131] at h0
    obtain ⟨z, hz0, hzdist, -⟩ := hensels_lemma (F := g) (by
      rw [hg'_norm, one_pow]
      exact (PadicInt.norm_lt_one_iff_dvd _).mpr (padicInt_dvd_of_toZMod_eq_zero
        (by simp [g, map_ofNat, h120, h270, h131, h30, h60])))
    have hsub0 := toZMod_eq_zero_of_norm_lt_one (hg'_norm ▸ hzdist)
    exact ⟨z, hz0, sub_eq_zero.mp (by rwa [map_sub, map_natCast] at hsub0)⟩
  choose z hz using hlift; refine ⟨z, fun a b hab ↦ Fin.ext <| by
    have hlt := (ZMod.natCast_eq_natCast_iff' a.1 b.1 3).mp
      (by rw [← (hz a).2, hab, (hz b).2] : ((a.1 : ℕ) : ZMod 3) = ((b.1 : ℕ) : ZMod 3))
    rwa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hlt, fun i ↦ ?_⟩
  have hz_eq : z i ^ 3 - (12 + 27 * (j : ℤ_[3])) * z i ^ 2 -
      (13 + 27 * (j : ℤ_[3])) * z i - (3 + 6 * (j : ℤ_[3])) = 0 := by simpa [g] using (hz i).1
  set y : ℤ_[3] := 1 + 3 * z i; have hval := congrArg (algebraMap ℤ_[3] ℚ_[3]) (by
    rw [show (m : ℤ_[3]) = 39 + 81 * (j : ℤ_[3]) by rw [hm_eq]; push_cast; rfl]
    dsimp only [y]; linear_combination 27 * hz_eq :
      y ^ 3 - (m : ℤ_[3]) * y ^ 2 - ((m : ℤ_[3]) + 3) * y - 1 = 0)
  simp only [map_sub, map_pow, map_mul, map_add, map_intCast, map_ofNat, map_one, map_zero] at hval
  simpa [shanksPoly, Polynomial.IsRoot.def] using hval
private lemma simplest_sextic_at_three [IsGalois ℚ K] {m : ℤ} (hm : m ∉ ({-8, -3, 0, 5} : Set ℤ))
    (hdeg : Module.finrank ℚ K = 6) {θ : 𝓞 K} (hroot : aeval θ (simplestSexticPoly m) = 0) :
    ¬ 3 ∣ fieldIndex K ∧ (fieldPolyValGcd K).factorization 3 =
      if m % 243 = 39 ∨ m % 243 = 120 ∨ m % 243 = 201 then 2 else 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmon := simplestSexticPoly_monic m; have hirr := simplestSexticPoly_irreducible hm
  have hfdeg := (simplestSexticPoly_natDegree m).trans hdeg.symm
  have hcond_iff : (m % 243 = 39 ∨ m % 243 = 120 ∨ m % 243 = 201) ↔ m % 81 = 39 := by omega
  by_cases hcond : m % 243 = 39 ∨ m % 243 = 120 ∨ m % 243 = 201
  · simp only [hcond, ↓reduceIte]
    obtain ⟨z, hz_inj, hr⟩ := shanksPoly_padic3_three_roots (hcond_iff.mp hcond)
    let yz : Fin 3 → ℤ_[3] := fun i ↦ 1 + 3 * z i; let y : Fin 3 → ℚ_[3] := fun i ↦ (yz i : ℚ_[3])
    let q : Fin 3 → ℚ_[3][X] := fun i ↦ X ^ 2 - C (2 * y i) * X - C (y i + 1)
    have hq_mon (i : Fin 3) : (q i).Monic := by dsimp only [q]; monicity!
    have hq_deg (i : Fin 3) : (q i).natDegree = 2 := by dsimp only [q]; compute_degree!
    have hq_dvd (i : Fin 3) : q i ∣ (simplestSexticPoly m).map (Int.castRingHom ℚ_[3]) :=
      ⟨(X ^ 2 - 1) ^ 2 + C (y i - (m : ℚ_[3])) * (X ^ 2 - 1) * (2 * X + 1) +
        C (y i ^ 2 - (m : ℚ_[3]) * y i - (m : ℚ_[3]) - 3) * (2 * X + 1) ^ 2, sub_eq_zero.mp <| by
        have hyr : y i ^ 3 - (m : ℚ_[3]) * y i ^ 2 - ((m : ℚ_[3]) + 3) * y i - 1 = 0 := by
          simpa [y, yz, shanksPoly, Polynomial.IsRoot.def] using hr i
        calc _ = C (y i ^ 3 - (m : ℚ_[3]) * y i ^ 2 - ((m : ℚ_[3]) + 3) * y i - 1) *
              (2 * X + 1) ^ 3 := by rw [simplestSexticPoly_cubic_id]; simp only [q, map_add,
                map_sub, map_mul, map_pow, map_ofNat, map_one]; ring
          _ = 0 := by rw [hyr, map_zero, zero_mul]⟩
    have hq_irr (i : Fin 3) : Irreducible (q i) :=
      Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hq_deg i]; decide)
        fun r hr ↦ by
          simp only [q, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hr
          let u : ℤ_[3] := 1 + 3 * (z i + z i ^ 2)
          have hyz : (r - y i) ^ 2 = (3 : ℚ_[3]) * (u : ℚ_[3]) := by
            have h := congrArg (algebraMap ℤ_[3] ℚ_[3])
              (by dsimp only [yz, u]; ring : yz i ^ 2 + yz i + 1 = 3 * u)
            simp only [map_add, map_pow, map_mul, map_one, map_ofNat] at h
            change y i ^ 2 + y i + 1 = (3 : ℚ_[3]) * (u : ℚ_[3]) at h; linear_combination hr + h
          have hu1 : ‖(u : ℚ_[3])‖ = 1 :=
            norm_eq_one_of_toZMod_ne_zero (by simp [u, map_ofNat, zmod_facts.2.1.2.1])
          have hnsq : ‖r - y i‖ ^ 2 = (3 : ℝ) ^ (-1 : ℤ) := by
            rw [← norm_pow, hyz, norm_mul, hu1, mul_one,
              show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by rfl, Padic.norm_p]; norm_num
          have hne0 : r - y i ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnsq; norm_num at hnsq
          rw [Padic.norm_eq_zpow_neg_valuation hne0, ← zpow_natCast, ← zpow_mul] at hnsq
          have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 3) (by norm_num) hnsq; omega
    have hq_inj : Function.Injective q := fun i j heq ↦ hz_inj (mul_left_cancel₀
      (by norm_num : (3 : ℤ_[3]) ≠ 0) (add_left_cancel (Subtype.ext
        (by simpa [q] using congrArg (Polynomial.eval 0) heq : y i = y j) : yz i = yz j)))
    have hf_fac : (simplestSexticPoly m).map (Int.castRingHom ℚ_[3]) = ∏ i, q i :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hq_mon i) (hmon.map _)
        (Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ (hq_irr i).coprime_iff_not_dvd.mpr fun hd ↦
          hij (hq_inj (Polynomial.eq_of_monic_of_associated (hq_mon i) (hq_mon j)
            ((hq_irr i).associated_of_dvd (hq_irr j) hd)))) fun i _ ↦ hq_dvd i)
        (by rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ hq_mon i, hmon.natDegree_map,
          simplestSexticPoly_natDegree]; simp [hq_deg])
    have hr3 : ((Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K)).ncard = 3 := by
      rw [ncard_primesOver_eq_ncard_monicIrreducibleFactors_padic hmon hirr hfdeg hroot]
      simpa using ncard_monicIrreducibleFactors_of_prod hq_inj hq_mon hq_irr hf_fac
    exact uniform_galois_prime_val Nat.prime_three Nat.prime_two hr3 (fun P hP ↦ by
      have h := galois_sextic_uniform hdeg Nat.prime_three hP; rw [hr3] at h; omega)
      three_le_ncard_monicIrreduciblesOfDegree_three_two
  · simp only [hcond, ↓reduceIte]
    have hl_irr : Irreducible (shanksPoly (m : ℚ_[3])) :=
      Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [shanksPoly_natDegree]; decide)
        (shanksPoly_padic3_no_root fun h ↦ hcond (hcond_iff.mpr h))
    set f3 : ℚ_[3][X] := (simplestSexticPoly m).map (Int.castRingHom ℚ_[3])
    have hf3_mon : f3.Monic := hmon.map _
    have hfac_deg (q : ℚ_[3][X]) (hq_irr : Irreducible q) (hd : q ∣ f3) : 3 ≤ q.natDegree := by
      obtain ⟨u, hu⟩ := hd; have : Fact (Irreducible q) := ⟨hq_irr⟩
      let E := AdjoinRoot q; let α : E := AdjoinRoot.root q
      have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[3] E).injective
      have hcub0 : (0 : E) = (α ^ 2 - 1) ^ 3 - (m : E) * (α ^ 2 - 1) ^ 2 * (2 * α + 1) -
          ((m : E) + 3) * (α ^ 2 - 1) * (2 * α + 1) ^ 2 - (2 * α + 1) ^ 3 := by
        have h : aeval α f3 = _ := congrArg (aeval α) (simplestSexticPoly_cubic_id (R := ℚ_[3]) m)
        rw [hu, map_mul, show aeval α q = 0 from AdjoinRoot.eval₂_root q, zero_mul] at h
        simpa only [map_sub, map_pow, map_mul, map_add, aeval_X, aeval_C, map_one,
          map_ofNat, map_intCast] using h
      have h2α1 : 2 * α + 1 ≠ 0 := fun h0 ↦ (by norm_num : (3 : E) ≠ 0) (by
        have hα1 : α ^ 2 - 1 = 0 := eq_zero_of_pow_eq_zero (n := 3) (by
          rw [h0, mul_zero, zero_pow two_ne_zero, zero_pow (by decide : 3 ≠ 0)] at hcub0
          linear_combination -hcub0)
        linear_combination (2 * α - 1) * h0 - 4 * hα1)
      let η : E := (α ^ 2 - 1) / (2 * α + 1)
      have hη_root : aeval η (shanksPoly (m : ℚ_[3])) = 0 := by
        simp only [shanksPoly, map_sub, map_pow, map_mul, map_add, aeval_X, map_one,
          map_ofNat, map_intCast]; apply mul_right_cancel₀ (pow_ne_zero 3 h2α1); rw [zero_mul]
        calc _ = (η * (2 * α + 1)) ^ 3 - (m : E) * (η * (2 * α + 1)) ^ 2 * (2 * α + 1) -
              ((m : E) + 3) * (η * (2 * α + 1)) * (2 * α + 1) ^ 2 - (2 * α + 1) ^ 3 := by ring
          _ = 0 := by rw [div_mul_cancel₀ _ h2α1]; linear_combination -hcub0
      let pb := AdjoinRoot.powerBasis hq_irr.ne_zero
      have : Module.Finite ℚ_[3] E := Module.Finite.of_basis pb.basis
      have hle : finrank ℚ_[3] (IntermediateField.adjoin ℚ_[3] {η}) ≤ finrank ℚ_[3] E :=
        Submodule.finrank_le (IntermediateField.adjoin ℚ_[3] {η}).toSubalgebra.toSubmodule
      rwa [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ_[3] η),
        (minpoly.eq_of_irreducible_of_monic hl_irr hη_root (shanksPoly_monic _)).symm,
        shanksPoly_natDegree, pb.finrank, AdjoinRoot.powerBasis_dim] at hle
    have hr3_le2 : ((Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K)).ncard ≤ 2 := by
      classical
      rw [ncard_primesOver_eq_ncard_monicIrreducibleFactors_padic hmon hirr hfdeg hroot]
      set M := normalizedFactors f3; have ha := prod_normalizedFactors hf3_mon.ne_zero
      have hsum : ∀ t : Multiset ℚ_[3][X], (∀ q ∈ t, 3 ≤ q.natDegree) →
          3 * t.card ≤ (t.map natDegree).sum := fun t ↦ t.induction_on (by simp) fun a s ih h ↦ by
        have := h a (by simp); have := ih fun q hq ↦ h q (by simp [hq]); simp; omega
      have h0M : (0 : ℚ_[3][X]) ∉ M := fun h ↦ (irreducible_of_normalized_factor 0 h).ne_zero rfl
      have h3c : 3 * M.card ≤ 6 := (hsum M fun q hq ↦ hfac_deg q
        (irreducible_of_normalized_factor q hq) (dvd_of_mem_normalizedFactors hq)).trans_eq (by
          rw [← Polynomial.natDegree_multiset_prod M h0M,
            le_antisymm (Polynomial.natDegree_le_of_dvd ha.dvd hf3_mon.ne_zero)
              (Polynomial.natDegree_le_of_dvd ha.symm.dvd (Multiset.prod_ne_zero h0M)),
            hmon.natDegree_map, simplestSexticPoly_natDegree])
      rw [show {q | q.Monic ∧ Irreducible q ∧ q ∣ f3} = (M.toFinset : Set _) by
        ext q; simp only [M, Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_normalizedFactors_iff hf3_mon.ne_zero]; tauto, Set.ncard_coe_finset]
      have := Multiset.toFinset_card_le M; omega
    rcases Nat.le_iff_lt_or_eq.mp hr3_le2 with hlt | heq2
    · have h := not_dvd_of_ncard_primesOver_le_one Nat.prime_three (Nat.lt_succ_iff.mp hlt)
      exact ⟨h.1, Nat.factorization_eq_zero_of_not_dvd h.2⟩
    · obtain ⟨hI0, hi0⟩ := degree_six_two_primes_over_three_valuations_zero hdeg heq2
      exact ⟨fun h ↦ by have := (Nat.prime_three.dvd_iff_one_le_factorization
        (fieldIndex_pos K).ne').mp h; omega, hi0⟩
private lemma simplest_sextic_at_five [IsGalois ℚ K] {m : ℤ} (hdeg : Module.finrank ℚ K = 6)
    {θ : 𝓞 K} (hroot : aeval θ (simplestSexticPoly m) = 0) :
    ¬ 5 ∣ fieldIndex K ∧ ¬ 5 ∣ fieldPolyValGcd K := by
  obtain ⟨-, -, ⟨h50, h61, h150, h200, hno_root⟩⟩ := zmod_facts
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hf_ge2 : ∀ P ∈ (Ideal.span {((5 : ℕ) : ℤ)}).primesOver (𝓞 K), 2 ≤ P.inertiaDeg ℤ := by
    intro P hP; by_contra hlt; have hf1 : P.inertiaDeg ℤ = 1 :=
      le_antisymm (by omega) (inertiaDeg_pos_of_mem_primesOver Nat.prime_five hP)
    have : P.IsMaximal := isMaximal_of_mem_primesOver Nat.prime_five hP
    have : Infinite (𝓞 K) := Infinite.of_injective Int.cast Int.cast_injective
    have : Finite (𝓞 K ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp
      (Ideal.absNorm_eq_zero_iff.not.mpr (ne_bot_of_mem_primesOver Nat.prime_five hP))
    let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _; let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field _
    have : CharP (𝓞 K ⧸ P) 5 := ⟨fun n ↦ by
      rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem, ← Int.cast_natCast]
      exact (intCast_mem_primesOver_iff hP (n : ℤ)).trans Int.ofNat_dvd⟩
    let φ : ZMod 5 →+* 𝓞 K ⧸ P := ZMod.castHom dvd_rfl (𝓞 K ⧸ P)
    obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨φ.injective, by
      rw [ZMod.card, ← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard,
        absNorm_prime_eq_pow_inertiaDeg Nat.prime_five hP, hf1, pow_one]⟩).2 (Ideal.Quotient.mk P θ)
    have hev0 : ((simplestSexticPoly m).map (Int.castRingHom (ZMod 5))).eval x = 0 := φ.injective
      (by rw [Polynomial.eval_map, Polynomial.hom_eval₂, RingHom.ext_int (φ.comp _)
        ((Ideal.Quotient.mk P).comp (algebraMap ℤ (𝓞 K))), hx, ← Polynomial.hom_eval₂]
          change Ideal.Quotient.mk P (aeval θ _) = _; rw [hroot, map_zero, map_zero])
    rw [simplestSexticPoly_map, h50, h150, h200, h61] at hev0
    exact hno_root (m : ZMod 5) x (by simpa using hev0)
  have hfc (P : Ideal (𝓞 K)) (hP : P ∈ (Ideal.span {((5 : ℕ) : ℤ)}).primesOver (𝓞 K)) :
      P.inertiaDeg ℤ * ((Ideal.span {((5 : ℕ) : ℤ)}).primesOver (𝓞 K)).ncard ≤ 6 := by
    have := galois_sextic_uniform hdeg Nat.prime_five hP
    have := ramificationIdx_pos_of_mem_primesOver Nat.prime_five hP; nlinarith
  refine ⟨not_dvd_fieldIndex_of_forall_inertia Nat.prime_five fun P hP ↦ ?_,
    not_prime_dvd_fieldPolyValGcd_of_ncard_lt Nat.prime_five (by
      by_cases h0 : ((Ideal.span {((5 : ℕ) : ℤ)}).primesOver (𝓞 K)).ncard = 0; · omega
      obtain ⟨P, hP⟩ := Set.nonempty_of_ncard_ne_zero h0; nlinarith [hfc P hP, hf_ge2 P hP])⟩
  have hd2 := hf_ge2 P hP; have hmul := hfc P hP
  have hN := le_mul_ncard_monicIrreduciblesOfDegree Nat.prime_five (d := P.inertiaDeg ℤ) (by omega)
  generalize P.inertiaDeg ℤ = d at hd2 hmul hN ⊢
  rcases (by omega : d = 2 ∨ d = 3 ∨ 4 ≤ d) with rfl | rfl | hd4 <;> nlinarith
end

/-- Sharp valuation formula for simplest sextic fields: for `m ∉ {-8, -3, 0, 5}`, `I(K) = 1` and
`i(K) = 2^α * 3^β` (`α = 3` iff `m ≡ 0, 5 mod 8`; `β = 2` iff `m ≡ 39, 120, 201 mod 243`). -/
theorem simplest_sextic_fieldIndex_and_fieldPolyValGcd_sharp {K : Type*} [Field K] [NumberField K]
    {m : ℤ} (hm : m ∉ ({-8, -3, 0, 5} : Set ℤ)) (hdeg : Module.finrank ℚ K = 6) {θ : 𝓞 K}
    (hroot : aeval θ (simplestSexticPoly m) = 0) :
    fieldIndex K = 1 ∧ fieldPolyValGcd K = 2 ^ (if m % 8 = 0 ∨ m % 8 = 5 then 3 else 0) *
      3 ^ (if m % 243 = 39 ∨ m % 243 = 120 ∨ m % 243 = 201 then 2 else 0) := by
  have : IsGalois ℚ K := simplest_sextic_isGalois hm hdeg hroot
  obtain ⟨hI2, hi2⟩ := simplest_sextic_at_two hm hdeg hroot
  obtain ⟨hI3, hi3⟩ := simplest_sextic_at_three hm hdeg hroot
  obtain ⟨hI5, hi5⟩ := simplest_sextic_at_five hdeg hroot
  have hzero {n : ℕ} (h5 : ¬ 5 ∣ n) (hbig : ∀ p, p.Prime → 7 ≤ p → ¬ p ∣ n) {p : ℕ}
      (hp2 : p ≠ 2) (hp3 : p ≠ 3) : n.factorization p = 0 := by
    by_cases hp : p.Prime; swap; · exact Nat.factorization_eq_zero_of_not_prime _ hp
    refine Nat.factorization_eq_zero_of_not_dvd (if h : p ≤ 6 then ?_ else hbig p hp (by omega))
    have := hp.two_le; interval_cases p <;>
      first | exact absurd rfl hp2 | exact absurd rfl hp3 | exact h5 | exact absurd hp (by decide)
  refine ⟨Nat.eq_of_factorization_eq (fieldIndex_pos K).ne' one_ne_zero fun p ↦ ?_,
    Nat.eq_of_factorization_eq (fieldPolyValGcd_pos K).ne' (by positivity) fun p ↦ ?_⟩
  · rw [Nat.factorization_one, Finsupp.zero_apply]
    by_cases hp2 : p = 2; · subst hp2; exact Nat.factorization_eq_zero_of_not_dvd hI2
    by_cases hp3 : p = 3; · subst hp3; exact Nat.factorization_eq_zero_of_not_dvd hI3
    exact hzero hI5 (fun q hq _ hd ↦ by have := lt_finrank_of_dvd_fieldIndex hq hd; omega) hp2 hp3
  · rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hp2 : p = 2; · subst hp2; simp [hi2]
    by_cases hp3 : p = 3; · subst hp3; simp [hi3]
    simp only [Ne.symm hp2, Ne.symm hp3, ite_false, add_zero]
    exact hzero hi5 (fun q hq _ ↦ not_prime_dvd_fieldPolyValGcd_of_finrank_lt hq (by omega)) hp2 hp3

/-- Verbatim congruence-case form for simplest sextic fields: `I(K) = 1` and `i(K) = 2^α * 3^β`
with `α ∈ {3, 4}` on the `mod 8`/`mod 24` cases and `β = 2` for `m ≡ 39, 120, 201 mod 243`. -/
theorem simplest_sextic_fieldIndex_and_fieldPolyValGcd {K : Type*} [Field K] [NumberField K]
    {m : ℤ} (hm : m ∉ ({-8, -3, 0, 5} : Set ℤ)) (hdeg : Module.finrank ℚ K = 6) {θ : 𝓞 K}
    (hroot : aeval θ (simplestSexticPoly m) = 0) : fieldIndex K = 1 ∧ ∃ α : ℕ,
    (if ((m % 8 = 0 ∨ m % 8 = 5) ∧ ¬ (3 : ℤ) ∣ m) ∨ m % 24 = 0 ∨ m % 24 = 21 then α = 3 ∨ α = 4
      else α = 0) ∧ fieldPolyValGcd K =
      2 ^ α * 3 ^ (if m % 243 = 39 ∨ m % 243 = 120 ∨ m % 243 = 201 then 2 else 0) := by
  obtain ⟨hI, hi⟩ := simplest_sextic_fieldIndex_and_fieldPolyValGcd_sharp hm hdeg hroot
  exact ⟨hI, if m % 8 = 0 ∨ m % 8 = 5 then 3 else 0,
    by split_ifs <;> first | exact Or.inl rfl | rfl | omega, hi⟩

/-- Counterexample for the excluded-parameter discrepancy (`main.tex` L300):
`simplestSexticPoly 5` is reducible over `ℚ`. -/
theorem simplest_sextic_reducible_at_five :
    ¬ Irreducible ((simplestSexticPoly 5).map (Int.castRingHom ℚ)) := fun hirr ↦ by
  rcases hirr.isUnit_or_isUnit (simplestSexticPoly_eq_mul_shanksPoly (R := ℚ) 5 (s := 7)
    (by norm_num)) with h | h <;>
    (have := Polynomial.natDegree_eq_zero_of_isUnit h; rw [shanksPoly_natDegree] at this; omega)

/-- The literal polynomial printed in `main.tex` L301 (`-20 X^4`). -/
def simplestSexticPolyTypo (m : ℤ) : ℤ[X] := simplestSexticPoly m - C 20 * X ^ 4
private lemma simplestSexticPolyTypo_39_irred_mod3 :
    Irreducible ((simplestSexticPolyTypo 39).map (Int.castRingHom (ZMod 3))) := by
  obtain ⟨-, ⟨-, -, h6, -, -, -, h78, h15, h20, h195, hneg2, -⟩, -⟩ := zmod_facts
  obtain ⟨hd1f, hd2f, hd3f⟩ := zmod3_typo_facts
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; set f3 : (ZMod 3)[X] := X ^ 6 + X ^ 4 + X ^ 3 + 1
  have hf3m : f3.Monic := by dsimp only [f3]; monicity!
  have hf3d : f3.natDegree = 6 := by dsimp only [f3]; compute_degree!
  rw [show (simplestSexticPolyTypo 39).map (Int.castRingHom (ZMod 3)) = f3 by
    rw [simplestSexticPolyTypo, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, simplestSexticPoly_map]
    simp only [eq_intCast, Int.cast_ofNat, h78, h15, h20, h195, h6, map_zero, zero_mul, sub_zero,
      add_zero, f3]
    linear_combination (X ^ 4 + X ^ 3) * (by rw [← map_neg, hneg2, map_one] : -C (2 : ZMod 3) = 1)]
  refine irreducible_of_no_irred_dvd_deg_le_three hf3m hf3d fun g hg _ hg1 hg3 ⟨u, hu⟩ ↦ ?_
  have hum : u.Monic := by
    simpa [Monic, hf3m.leadingCoeff, hg.leadingCoeff] using congrArg Polynomial.leadingCoeff hu.symm
  have hud : g.natDegree + u.natDegree = 6 := by
    rw [← Polynomial.natDegree_mul hg.ne_zero hum.ne_zero, ← hu, hf3d]
  have hc (k : ℕ) : ∑ i ∈ Finset.range (k + 1), g.coeff i * u.coeff (k - i) = f3.coeff k := by
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ g.coeff i * u.coeff j),
      ← Polynomial.coeff_mul, ← hu]
  have hcz {p : (ZMod 3)[X]} {j : ℕ} := Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (n := j)
  by_cases hd1 : g.natDegree = 1
  · obtain ⟨c, hg1e⟩ : ∃ c, g = X + C c := ⟨g.coeff 0, by
      simpa [(congrArg g.coeff hd1).symm.trans hg.coeff_natDegree] using
        Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hd1.le)⟩
    exact hd1f (-c) (by simpa [f3, hg1e] using congrArg (Polynomial.eval (-c)) hu)
  have h5 := hc 5; have h4 := hc 4; have h3 := hc 3
  have h2 := hc 2; have h1 := hc 1; have h0 := hc 0
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_self,
    Nat.reduceSub, hcz (by omega : g.natDegree < 4), hcz (by omega : g.natDegree < 5),
    hcz (by omega : u.natDegree < 5), zero_mul, mul_zero, add_zero, f3, coeff_add, coeff_X_pow,
    coeff_one, Nat.reduceEqDiff, ↓reduceIte] at h5 h4 h3 h2 h1 h0
  rcases (by omega : g.natDegree = 2 ∨ g.natDegree = 3) with hd | hd
  · simp only [show g.coeff 2 = 1 from (congrArg g.coeff hd).symm.trans hg.coeff_natDegree,
      show u.coeff 4 = 1 from (congrArg u.coeff (by omega)).symm.trans hum.coeff_natDegree,
      hcz (by omega : g.natDegree < 3), zero_mul, one_mul, mul_one, add_zero] at h5 h4 h3 h2 h1 h0
    exact hd2f _ _ h5 _ _ h4 _ h3 _ h2 h1 h0
  · simp only [show g.coeff 3 = 1 from (congrArg g.coeff hd).symm.trans hg.coeff_natDegree,
      show u.coeff 3 = 1 from (congrArg u.coeff (by omega)).symm.trans hum.coeff_natDegree,
      hcz (by omega : u.natDegree < 4), mul_zero, one_mul, mul_one, zero_add] at h5 h4 h3 h2 h1 h0
    exact hd3f _ _ h5 _ _ h4 _ _ h3 h2 h1 h0

/-- Counterexample for the duplicate `-20 X^4` term (`main.tex` L301): `simplestSexticPolyTypo 39`
is irreducible over `ℚ` and defines a sextic field `K` with `v_3(i(K)) = 0`. -/
theorem simplest_sextic_typo_not_three_dvd_at_39 :
    Irreducible ((simplestSexticPolyTypo 39).map (Int.castRingHom ℚ)) ∧
      ∀ [Fact (Irreducible ((simplestSexticPolyTypo 39).map (Int.castRingHom ℚ)))],
        Module.finrank ℚ (AdjoinRoot ((simplestSexticPolyTypo 39).map (Int.castRingHom ℚ))) = 6 ∧
        (fieldPolyValGcd (AdjoinRoot
          ((simplestSexticPolyTypo 39).map (Int.castRingHom ℚ)))).factorization 3 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; set f := simplestSexticPolyTypo 39
  have hmon : f.Monic := by dsimp only [f, simplestSexticPolyTypo, simplestSexticPoly]; monicity!
  have hdeg : f.natDegree = 6 := by
    dsimp only [f, simplestSexticPolyTypo, simplestSexticPoly]; compute_degree!
  have hirrQ : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hmon.isPrimitive).mp
      (Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ hmon
        simplestSexticPolyTypo_39_irred_mod3)
  refine ⟨hirrQ, fun {hfact} ↦ ?_⟩
  let fQ := f.map (Int.castRingHom ℚ); let K : Type := AdjoinRoot fQ
  have hfin : Module.finrank ℚ K = 6 := by rw [(AdjoinRoot.powerBasis hirrQ.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, hmon.natDegree_map, hdeg]
  have hα_eval : f.eval₂ (algebraMap ℤ K) (AdjoinRoot.root fQ) = 0 := by
    rw [RingHom.ext_int (algebraMap ℤ K) ((AdjoinRoot.of fQ).comp (Int.castRingHom ℚ)),
      ← Polynomial.eval₂_map]; exact AdjoinRoot.eval₂_root fQ
  let θ : 𝓞 K := ⟨AdjoinRoot.root fQ, ⟨f, hmon, hα_eval⟩⟩
  have hroot : aeval θ f = 0 := NumberField.RingOfIntegers.coe_injective (by
    simpa [θ, aeval_def] using (aeval_algebraMap_apply K θ f).symm.trans hα_eval)
  exact ⟨hfin, Nat.factorization_eq_zero_of_not_dvd (not_dvd_of_ncard_primesOver_le_one
    Nat.prime_three (ncard_primesOver_eq_one_of_irreducible_zmod (p := 3) hmon
      (hdeg.trans hfin.symm) simplestSexticPolyTypo_39_irred_mod3 hroot).1.le).2⟩

/-- Unconditional non-vacuity witness for `simplest_sextic_fieldIndex_and_fieldPolyValGcd_sharp`
and `simplest_sextic_fieldIndex_and_fieldPolyValGcd` at `m = 120` (where `120 ≡ 0 (mod 8)` and
`120 ≡ 120 (mod 243)`), via `K = ℚ[X]/(s_{120}(X))` with `I(K) = 1` and `i(K) = 72`. -/
theorem simplest_sextic_hypotheses_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      (120 : ℤ) ∉ ({-8, -3, 0, 5} : Set ℤ) ∧
      Module.finrank ℚ K = 6 ∧
      aeval θ (simplestSexticPoly 120) = 0 ∧
      fieldIndex K = 1 ∧ fieldPolyValGcd K = 72 := by
  have hm : (120 : ℤ) ∉ ({-8, -3, 0, 5} : Set ℤ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; norm_num
  let f := simplestSexticPoly 120
  let fQ := f.map (Int.castRingHom ℚ)
  have hmon : f.Monic := simplestSexticPoly_monic 120
  have hdeg : f.natDegree = 6 := simplestSexticPoly_natDegree 120
  have hirrQ : Irreducible fQ := simplestSexticPoly_irreducible hm
  have : Fact (Irreducible fQ) := ⟨hirrQ⟩
  let K : Type := AdjoinRoot fQ
  have hfin : Module.finrank ℚ K = 6 := by
    rw [(AdjoinRoot.powerBasis hirrQ.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      hmon.natDegree_map, hdeg]
  have hα_eval : f.eval₂ (algebraMap ℤ K) (AdjoinRoot.root fQ) = 0 := by
    rw [RingHom.ext_int (algebraMap ℤ K) ((AdjoinRoot.of fQ).comp (Int.castRingHom ℚ)),
      ← Polynomial.eval₂_map]
    exact AdjoinRoot.eval₂_root fQ
  let θ : 𝓞 K := ⟨AdjoinRoot.root fQ, ⟨f, hmon, hα_eval⟩⟩
  have hroot : aeval θ f = 0 := NumberField.RingOfIntegers.coe_injective (by
    simpa [θ, aeval_def] using (aeval_algebraMap_apply K θ f).symm.trans hα_eval)
  obtain ⟨hI, hi⟩ := simplest_sextic_fieldIndex_and_fieldPolyValGcd_sharp hm hfin hroot
  exact ⟨K, inferInstance, inferInstance, θ, hm, hfin, hroot, hI, by
    rw [hi, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h)]; norm_num⟩
end Papers.arxiv_1801_02231
