module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Ashouri, "Design of a New
   Stream Cipher: PALS", arXiv:1807.01115, https://arxiv.org/abs/1807.01115. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Crypto.Primitives.PRG.LFSR
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import CslibFrontier.Foundations.Data.BitString.Sign
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primitive Polynomials, LFSR Maximal Period, and the PALS Message-Key Generator

This module formalizes the finite-field and LFSR period theory used in Sections V.B, VII, and
VII.B of Mohammadreza Ashouri, *Design of a New Stream Cipher: PALS* (`arXiv:1807.01115`),
connecting directly to `Cslib.Crypto.PRG.LFSR.step` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1807_01115.IsPrimitivePoly`: primitive polynomials over `ZMod 2` (monic,
  irreducible, positive degree `d`, whose root in `AdjoinRoot p` has multiplicative order
  `2 ^ d - 1`).
* `Papers.arxiv_1807_01115.primPolyCount`: `U_L = φ(2 ^ L - 1) / L` (Section VII.B, Eq. (6)).
* `Papers.arxiv_1807_01115.tapsOfPoly`: the LFSR tap mask associated with a polynomial over
  `ZMod 2`.
* `Papers.arxiv_1807_01115.palsMessageKeyPoly`: the explicit degree-32 message-key feedback
  polynomial `C(x) = x^32 + x^29 + x^24 + x^23 + x^21 + x^19 + x^17 + x^16 + x^14 + x^13 + x^11 +
  x^9 + x^6 + x^3 + 1` (Section V.B).

## Main results

* `Papers.arxiv_1807_01115.gcd_two_pow_sub_one`: `gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ gcd a b - 1`.
* `Papers.arxiv_1807_01115.dvd_totient_two_pow_sub_one` and
  `Papers.arxiv_1807_01115.natCard_primitivePoly_eq_totient_div`: exact count `φ(2 ^ L - 1) / L`
  of primitive polynomials of degree `L ≥ 1` over `ZMod 2` (Section VII.B, Eq. (6)).
* `Papers.arxiv_1807_01115.lfsr_step_minimalPeriod` and
  `Papers.arxiv_1807_01115.lfsr_output_minimal_period`: every nonzero initial state of an
  LFSR with primitive feedback polynomial of degree `n` has exact minimal period `2 ^ n - 1`
  (Section VII).
* `Papers.arxiv_1807_01115.palsMessageKeyPoly_isPrimitive`: kernel-verified proof that the
  explicit PALS 32-bit polynomial `C(x)` is primitive over `ZMod 2` (Section V.B).
* `Papers.arxiv_1807_01115.palsMessageKeyLFSR_minimalPeriod` and
  `Papers.arxiv_1807_01115.palsMessageKey_years_bound`: period `2 ^ 32 - 1` and the `> 4.25`
  years changeover period calculation (Section V.B).
-/

public section

namespace Papers.arxiv_1807_01115

open Polynomial Finset
open scoped BigOperators

/-! ### 0. Elementary Mersenne-number GCD identity -/

/-- For all natural numbers `a` and `b`, `gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ gcd a b - 1`. -/
theorem gcd_two_pow_sub_one (a b : ℕ) :
    Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ Nat.gcd a b - 1 := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simp
  | H1 a b ha ih =>
    have hmod : (2 ^ b - 1) % (2 ^ a - 1) = 2 ^ (b % a) - 1 := by
      have hdiv := Nat.div_add_mod b a
      have hpow_mod : 2 ^ b ≡ 2 ^ (b % a) [MOD 2 ^ a - 1] := by
        conv_lhs => rw [← hdiv, pow_add, pow_mul]
        have h1 : 2 ^ a ≡ 1 [MOD 2 ^ a - 1] := by
          have hpos : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
          rw [Nat.modEq_iff_dvd]
          refine ⟨-1, ?_⟩
          rw [Int.ofNat_sub hpos]
          ring
        simpa using (h1.pow (b / a)).mul_right (2 ^ (b % a))
      have hle2 : 1 ≤ 2 ^ (b % a) := Nat.one_le_pow _ _ (by decide)
      have hsub_mod : 2 ^ b - 1 ≡ 2 ^ (b % a) - 1 [MOD 2 ^ a - 1] := by
        have hle1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by decide)
        rw [Nat.modEq_iff_dvd] at hpow_mod ⊢
        simpa [Int.ofNat_sub hle1, Int.ofNat_sub hle2] using hpow_mod
      have hlt : 2 ^ (b % a) - 1 < 2 ^ a - 1 := by
        have : 2 ^ (b % a) < 2 ^ a := Nat.pow_lt_pow_right (by decide) (Nat.mod_lt b ha)
        omega
      rw [Nat.ModEq] at hsub_mod
      rw [hsub_mod, Nat.mod_eq_of_lt hlt]
    rw [Nat.gcd_rec a b, ← ih, Nat.gcd_rec (2 ^ a - 1) (2 ^ b - 1), hmod]

/-! ### 1. Primitive polynomials over `ZMod 2` -/

/-- A polynomial `p ∈ (ZMod 2)[X]` is *primitive* if it is monic, irreducible, of positive degree
`d`, and its canonical root in `AdjoinRoot p` is a primitive `(2 ^ d - 1)`-st root of unity. -/
def IsPrimitivePoly (p : Polynomial (ZMod 2)) : Prop :=
  p.Monic ∧ Irreducible p ∧ 0 < p.natDegree ∧
    IsPrimitiveRoot (AdjoinRoot.root p) (2 ^ p.natDegree - 1)

/-- Unfolding characterization of `IsPrimitivePoly`. -/
theorem isPrimitivePoly_iff (p : Polynomial (ZMod 2)) :
    IsPrimitivePoly p ↔
      p.Monic ∧ Irreducible p ∧ 0 < p.natDegree ∧
        IsPrimitiveRoot (AdjoinRoot.root p) (2 ^ p.natDegree - 1) := by
  rfl

/-- A primitive polynomial is monic. -/
theorem IsPrimitivePoly.monic {p : Polynomial (ZMod 2)} (hp : IsPrimitivePoly p) : p.Monic := by
  exact hp.1

/-- A primitive polynomial is irreducible. -/
theorem IsPrimitivePoly.irreducible {p : Polynomial (ZMod 2)} (hp : IsPrimitivePoly p) :
    Irreducible p := by
  exact hp.2.1

/-- A primitive polynomial has positive degree. -/
theorem IsPrimitivePoly.natDegree_pos {p : Polynomial (ZMod 2)} (hp : IsPrimitivePoly p) :
    0 < p.natDegree := by
  exact hp.2.2.1

/-- The canonical root of a primitive polynomial has multiplicative order `2 ^ natDegree p - 1`. -/
theorem IsPrimitivePoly.isPrimitiveRoot {p : Polynomial (ZMod 2)} (hp : IsPrimitivePoly p) :
    IsPrimitiveRoot (AdjoinRoot.root p) (2 ^ p.natDegree - 1) := by
  exact hp.2.2.2

/-- A primitive polynomial is nonzero. -/
theorem IsPrimitivePoly.ne_zero {p : Polynomial (ZMod 2)} (hp : IsPrimitivePoly p) : p ≠ 0 :=
  hp.monic.ne_zero

/-- Every primitive polynomial over `ZMod 2` has constant term `1` (nonsingular LFSR). -/
theorem IsPrimitivePoly.coeff_zero_eq_one {p : Polynomial (ZMod 2)} (hp : IsPrimitivePoly p) :
    p.coeff 0 = 1 := by
  have : Fact (Irreducible p) := ⟨hp.irreducible⟩
  have hroot_ne : AdjoinRoot.root p ≠ 0 := by
    intro h0
    have hpow := hp.isPrimitiveRoot.pow_eq_one
    have hpos : 0 < 2 ^ p.natDegree - 1 := by
      have : 2 ≤ 2 ^ p.natDegree := by
        calc
          2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ p.natDegree := Nat.pow_le_pow_right (by decide) hp.natDegree_pos
      omega
    rw [h0, zero_pow hpos.ne'] at hpow
    exact zero_ne_one hpow
  have hc0 : p.coeff 0 ≠ 0 := by
    intro h0
    have hdvd : (X : Polynomial (ZMod 2)) ∣ p := X_dvd_iff.mpr h0
    have hX_irr : Irreducible (X : Polynomial (ZMod 2)) := irreducible_X
    have hassoc : Associated (X : Polynomial (ZMod 2)) p :=
      hX_irr.associated_of_dvd hp.irreducible hdvd
    have heq : (X : Polynomial (ZMod 2)) = p :=
      eq_of_monic_of_associated monic_X hp.monic hassoc
    have hmk : AdjoinRoot.root p = 0 := by
      change AdjoinRoot.mk p X = 0
      rw [heq, AdjoinRoot.mk_self]
    exact hroot_ne hmk
  have hcases : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  exact hcases (p.coeff 0) hc0

/-! ### 2. Exact count of primitive polynomials of degree `L` (Section VII.B, Eq. (6)) -/

/-- Number of primitive feedback polynomials of degree `L` over `ZMod 2`
(Section VII.B, Eq. (6)). -/
noncomputable def primPolyCount (L : ℕ) : ℕ :=
  Nat.card {p : Polynomial (ZMod 2) // IsPrimitivePoly p ∧ p.natDegree = L}

private theorem aeval_pow_two_zmod2 {K : Type*} [Field K] [Algebra (ZMod 2) K] [CharP K 2]
    (p : Polynomial (ZMod 2)) (x : K) :
    aeval (x ^ 2) p = (aeval x p) ^ 2 := by
  have hchar : ∀ (a b : K), (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ add_pow_char a b 2
  have hscalar : ∀ c : ZMod 2, (algebraMap (ZMod 2) K c) ^ 2 = algebraMap (ZMod 2) K c := by
    intro c
    fin_cases c
    · change (algebraMap (ZMod 2) K 0) ^ 2 = algebraMap (ZMod 2) K 0
      simp
    · change (algebraMap (ZMod 2) K 1) ^ 2 = algebraMap (ZMod 2) K 1
      simp
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, hchar]
  | monomial n a =>
    simp only [aeval_monomial, mul_pow, hscalar, ← pow_mul, mul_comm n 2]

private theorem aeval_pow_two_pow_zmod2 {K : Type*} [Field K] [Algebra (ZMod 2) K] [CharP K 2]
    (p : Polynomial (ZMod 2)) (x : K) :
    ∀ k : ℕ, aeval (x ^ (2 ^ k)) p = (aeval x p) ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_mul, aeval_pow_two_zmod2, aeval_pow_two_pow_zmod2 p x k, ← pow_mul,
      ← pow_succ]

private theorem card_primitivePoly_aux {L : ℕ} (hL : 1 ≤ L) :
    L ∣ Nat.totient (2 ^ L - 1) ∧
      Nat.card {p : Polynomial (ZMod 2) // IsPrimitivePoly p ∧ p.natDegree = L} =
        Nat.totient (2 ^ L - 1) / L := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hL0 : L ≠ 0 := by omega
  let K := GaloisField 2 L
  let _instFinK : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ L := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 L hL0
  have hfinrankK : Module.finrank (ZMod 2) K = L := GaloisField.finrank 2 hL0
  have hposN : 0 < 2 ^ L - 1 := by
    have : 2 ≤ 2 ^ L := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
    omega
  have hcardUnits : Fintype.card Kˣ = 2 ^ L - 1 := by
    rw [Fintype.card_units, hcardK]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_g : orderOf (g : K) = 2 ^ L - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      hcardUnits]
  have hprim_g : IsPrimitiveRoot (g : K) (2 ^ L - 1) :=
    (IsPrimitiveRoot.iff_orderOf).mpr hord_g
  let R : Finset K := primitiveRoots (2 ^ L - 1) K
  have hcardR : #R = Nat.totient (2 ^ L - 1) := hprim_g.card_primitiveRoots
  let Φ : K → Polynomial (ZMod 2) := minpoly (ZMod 2)
  let S : Finset (Polynomial (ZMod 2)) := R.image Φ
  have hmemS : ∀ p : Polynomial (ZMod 2), p ∈ S ↔ IsPrimitivePoly p ∧ p.natDegree = L := by
    intro p
    constructor
    · intro hpS
      obtain ⟨ζ, hζR, rfl⟩ := Finset.mem_image.mp hpS
      have hζ : IsPrimitiveRoot ζ (2 ^ L - 1) := (mem_primitiveRoots hposN).mp hζR
      have hint : IsIntegral (ZMod 2) ζ := Algebra.IsIntegral.isIntegral ζ
      have hmon : (minpoly (ZMod 2) ζ).Monic := minpoly.monic hint
      have hirr : Irreducible (minpoly (ZMod 2) ζ) := minpoly.irreducible hint
      have : Fact (Irreducible (minpoly (ZMod 2) ζ)) := ⟨hirr⟩
      have haeval_min : (minpoly (ZMod 2) ζ).eval₂ (Algebra.ofId (ZMod 2) K) ζ = 0 :=
        minpoly.aeval (ZMod 2) ζ
      let φ : AdjoinRoot (minpoly (ZMod 2) ζ) →ₐ[ZMod 2] K :=
        AdjoinRoot.liftAlgHom (minpoly (ZMod 2) ζ) (Algebra.ofId (ZMod 2) K) ζ haeval_min
      have hinj : Function.Injective φ := φ.toRingHom.injective
      have hsurj : Function.Surjective φ := by
        intro y
        by_cases hy : y = 0
        · exact ⟨0, by rw [map_zero, hy]⟩
        · let uζ : Kˣ := Units.mk0 ζ (hζ.ne_zero hposN.ne')
          have hord_uζ : orderOf uζ = Fintype.card Kˣ := by
            rw [← orderOf_units, hcardUnits]
            exact hζ.eq_orderOf.symm
          have htop : Subgroup.zpowers uζ = ⊤ := by
            apply Subgroup.eq_top_of_card_eq
            rw [Nat.card_zpowers, hord_uζ, Nat.card_eq_fintype_card]
          have hmem : Units.mk0 y hy ∈ Subgroup.zpowers uζ := htop ▸ Subgroup.mem_top _
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
          have hk_nat : ∃ n : ℕ, uζ ^ n = Units.mk0 y hy := by
            refine ⟨(k % (orderOf uζ : ℤ)).toNat, ?_⟩
            have hord_pos : 0 < (orderOf uζ : ℤ) := by
              have : 0 < orderOf uζ := by rw [hord_uζ, hcardUnits]; exact hposN
              exact_mod_cast this
            have hmod_nonneg : 0 ≤ k % (orderOf uζ : ℤ) := Int.emod_nonneg k hord_pos.ne'
            have hcast : ((k % (orderOf uζ : ℤ)).toNat : ℤ) = k % (orderOf uζ : ℤ) :=
              Int.toNat_of_nonneg hmod_nonneg
            rw [← zpow_natCast, hcast, zpow_mod_orderOf, hk]
          obtain ⟨n, hn⟩ := hk_nat
          refine ⟨AdjoinRoot.root (minpoly (ZMod 2) ζ) ^ n, ?_⟩
          rw [map_pow]
          have hroot : φ (AdjoinRoot.root (minpoly (ZMod 2) ζ)) = ζ :=
            AdjoinRoot.liftAlgHom_root _ _ _ haeval_min
          rw [hroot]
          have hval := congrArg Units.val hn
          simpa [uζ] using hval
      let e : AdjoinRoot (minpoly (ZMod 2) ζ) ≃ₐ[ZMod 2] K :=
        AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
      have hdeg : (minpoly (ZMod 2) ζ).natDegree = L := by
        let pb := AdjoinRoot.powerBasis hmon.ne_zero
        have hfr1 : Module.finrank (ZMod 2) (AdjoinRoot (minpoly (ZMod 2) ζ)) =
            (minpoly (ZMod 2) ζ).natDegree := by
          rw [pb.finrank]
          exact AdjoinRoot.powerBasis_dim hmon.ne_zero
        have hfr2 : Module.finrank (ZMod 2) (AdjoinRoot (minpoly (ZMod 2) ζ)) =
            Module.finrank (ZMod 2) K := e.toLinearEquiv.finrank_eq
        omega
      have hroot_prim : IsPrimitiveRoot (AdjoinRoot.root (minpoly (ZMod 2) ζ))
          (2 ^ (minpoly (ZMod 2) ζ).natDegree - 1) := by
        rw [hdeg]
        have hmap : e (AdjoinRoot.root (minpoly (ZMod 2) ζ)) = ζ :=
          AdjoinRoot.liftAlgHom_root _ _ _ haeval_min
        exact IsPrimitiveRoot.of_map_of_injective (f := e.toMonoidHom)
          (hmap.symm ▸ hζ) e.injective
      have hposdeg : 0 < (minpoly (ZMod 2) ζ).natDegree := by
        rw [hdeg]
        exact hL
      exact ⟨(isPrimitivePoly_iff _).mpr ⟨hmon, hirr, hposdeg, hroot_prim⟩, hdeg⟩
    · rintro ⟨hp, hdeg⟩
      have : Fact (Irreducible p) := ⟨hp.irreducible⟩
      let pb := AdjoinRoot.powerBasis hp.ne_zero
      let _instFinA : Fintype (AdjoinRoot p) :=
        Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.toEquiv.symm
      have hcardA : Fintype.card (AdjoinRoot p) = 2 ^ L := by
        rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card,
          Fintype.card_fin, AdjoinRoot.powerBasis_dim, hdeg]
      let e : AdjoinRoot p ≃ₐ[ZMod 2] K := GaloisField.algEquivGaloisFieldOfFintype 2 L hcardA
      let ζ : K := e (AdjoinRoot.root p)
      have hζ_prim : IsPrimitiveRoot ζ (2 ^ L - 1) := by
        have hpr := hp.isPrimitiveRoot
        rw [hdeg] at hpr
        exact hpr.map_of_injective e.injective
      have hζR : ζ ∈ R := (mem_primitiveRoots hposN).mpr hζ_prim
      have haeval : aeval ζ p = 0 := by
        have h1 : aeval (AdjoinRoot.root p) p = 0 := by
          rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
        calc
          aeval ζ p = e (aeval (AdjoinRoot.root p) p) :=
            Polynomial.aeval_algHom_apply e.toAlgHom (AdjoinRoot.root p) p
          _ = 0 := by rw [h1, map_zero]
      have hmin : minpoly (ZMod 2) ζ = p :=
        (minpoly.eq_of_irreducible_of_monic hp.irreducible haeval hp.monic).symm
      exact Finset.mem_image.mpr ⟨ζ, hζR, hmin⟩
  have hfiber : ∀ p ∈ S, #{α ∈ R | Φ α = p} = L := by
    intro p hpS
    obtain ⟨hp, hdeg⟩ := (hmemS p).mp hpS
    obtain ⟨ζ, hζR, hζ_min⟩ := Finset.mem_image.mp hpS
    have hζ : IsPrimitiveRoot ζ (2 ^ L - 1) := (mem_primitiveRoots hposN).mp hζR
    apply le_antisymm
    · have hsub : R.filter (fun α ↦ Φ α = p) ⊆ (p.map (algebraMap (ZMod 2) K)).roots.toFinset := by
        intro α hα
        rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hp.ne_zero), IsRoot,
          Polynomial.eval_map, ← aeval_def]
        have hmin : minpoly (ZMod 2) α = p := (Finset.mem_filter.mp hα).2
        rw [← hmin]
        exact minpoly.aeval (ZMod 2) α
      calc
        #{α ∈ R | Φ α = p}
          ≤ #(p.map (algebraMap (ZMod 2) K)).roots.toFinset := Finset.card_le_card hsub
        _ ≤ Multiset.card (p.map (algebraMap (ZMod 2) K)).roots := Multiset.toFinset_card_le _
        _ ≤ (p.map (algebraMap (ZMod 2) K)).natDegree := Polynomial.card_roots' _
        _ = L := by
          rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective _), hdeg]
    · let f : Fin L → K := fun k ↦ ζ ^ (2 ^ k.val)
      have hf_mem : ∀ k : Fin L, f k ∈ R.filter (fun α ↦ Φ α = p) := by
        intro k
        rw [Finset.mem_filter]
        have hcop : Nat.Coprime (2 ^ k.val) (2 ^ L - 1) := by
          apply Nat.Coprime.pow_left
          have hodd : (2 ^ L - 1) % 2 = 1 := by
            have h2dvd : 2 ∣ 2 ^ L := dvd_pow_self 2 hL0
            omega
          exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)
        have hfprim : IsPrimitiveRoot (f k) (2 ^ L - 1) := hζ.pow_of_coprime (2 ^ k.val) hcop
        have haeval : aeval (f k) p = 0 := by
          change aeval (ζ ^ (2 ^ k.val)) p = 0
          rw [aeval_pow_two_pow_zmod2, ← hζ_min, minpoly.aeval, zero_pow (by positivity)]
        have hmin : minpoly (ZMod 2) (f k) = p :=
          (minpoly.eq_of_irreducible_of_monic hp.irreducible haeval hp.monic).symm
        exact ⟨(mem_primitiveRoots hposN).mpr hfprim, hmin⟩
      have hf_inj : Function.Injective f := by
        intro i j hij
        by_contra hne
        wlog hlt : i.val < j.val generalizing i j
        · exact this hij.symm (Ne.symm hne) (by omega)
        have hpow_eq : ζ ^ (2 ^ i.val) = ζ ^ (2 ^ j.val) := hij
        have hsub_eq : 2 ^ j.val = 2 ^ i.val + 2 ^ i.val * (2 ^ (j.val - i.val) - 1) := by
          have hdiff : 2 ^ j.val = 2 ^ i.val * 2 ^ (j.val - i.val) := by
            rw [← pow_add, Nat.add_sub_of_le hlt.le]
          have hpos : 1 ≤ 2 ^ (j.val - i.val) := Nat.one_le_pow _ _ (by decide)
          calc
            2 ^ j.val = 2 ^ i.val * 2 ^ (j.val - i.val) := hdiff
            _ = 2 ^ i.val * (1 + (2 ^ (j.val - i.val) - 1)) := by congr 1; omega
            _ = 2 ^ i.val + 2 ^ i.val * (2 ^ (j.val - i.val) - 1) := by ring
        rw [hsub_eq, pow_add] at hpow_eq
        have hne0 : ζ ^ (2 ^ i.val) ≠ 0 := pow_ne_zero _ (hζ.ne_zero hposN.ne')
        have hone : ζ ^ (2 ^ i.val * (2 ^ (j.val - i.val) - 1)) = 1 :=
          mul_left_cancel₀ hne0 (by simpa using hpow_eq.symm)
        have hdvd : (2 ^ L - 1) ∣ 2 ^ i.val * (2 ^ (j.val - i.val) - 1) :=
          hζ.dvd_of_pow_eq_one _ hone
        have hcop : Nat.Coprime (2 ^ L - 1) (2 ^ i.val) := by
          apply Nat.Coprime.pow_right
          have hodd : (2 ^ L - 1) % 2 = 1 := by
            have h2dvd : 2 ∣ 2 ^ L := dvd_pow_self 2 hL0
            omega
          exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)).symm
        have hdvd' : (2 ^ L - 1) ∣ (2 ^ (j.val - i.val) - 1) :=
          hcop.dvd_of_dvd_mul_left hdvd
        have hpos_d : 0 < 2 ^ (j.val - i.val) - 1 := by
          have : 2 ≤ 2 ^ (j.val - i.val) := by
            calc
              2 = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ (j.val - i.val) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hlt_d : 2 ^ (j.val - i.val) - 1 < 2 ^ L - 1 := by
          have h1 : 2 ^ (j.val - i.val) < 2 ^ L :=
            Nat.pow_lt_pow_right (by decide) (by omega)
          omega
        have hle := Nat.le_of_dvd hpos_d hdvd'
        omega
      calc
        L = #(Finset.univ : Finset (Fin L)) := by simp
        _ = #(Finset.univ.image f) := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ #{α ∈ R | Φ α = p} := Finset.card_le_card (by
            intro x hx
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
            exact hf_mem k)
  have hsum : #R = #S * L := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Φ) (t := S)
      (fun α hα ↦ Finset.mem_image_of_mem Φ hα)]
    rw [Finset.sum_congr rfl fun p hp ↦ hfiber p hp, Finset.sum_const, smul_eq_mul]
  have htot : Nat.totient (2 ^ L - 1) = #S * L := hcardR.symm.trans hsum
  have hdvd : L ∣ Nat.totient (2 ^ L - 1) := ⟨#S, by rw [htot, mul_comm]⟩
  have hdiv : #S = Nat.totient (2 ^ L - 1) / L := by
    rw [htot, Nat.mul_div_cancel _ (by omega)]
  have hequiv : {p : Polynomial (ZMod 2) // IsPrimitivePoly p ∧ p.natDegree = L} ≃ S :=
    { toFun := fun x ↦ ⟨x.1, (hmemS x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨y.1, (hmemS y.1).mp y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨hdvd, ?_⟩
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe, hdiv]

/-- For every `L ≥ 1`, `L` divides Euler's totient `φ(2 ^ L - 1)`. -/
theorem dvd_totient_two_pow_sub_one {L : ℕ} (hL : 1 ≤ L) :
    L ∣ Nat.totient (2 ^ L - 1) :=
  (card_primitivePoly_aux hL).1

/-- **Section VII.B, Eq. (6)**: `primPolyCount L = φ(2 ^ L - 1) / L`. -/
theorem primPolyCount_eq_totient_div {L : ℕ} (hL : 1 ≤ L) :
    primPolyCount L = Nat.totient (2 ^ L - 1) / L :=
  (card_primitivePoly_aux hL).2

/-- For every `L ≥ 1`, `L * primPolyCount L = φ(2 ^ L - 1)`. -/
theorem mul_primPolyCount {L : ℕ} (hL : 1 ≤ L) :
    L * primPolyCount L = Nat.totient (2 ^ L - 1) := by
  rw [primPolyCount_eq_totient_div hL]
  exact Nat.mul_div_cancel' (dvd_totient_two_pow_sub_one hL)

/-- **Section VII.B, Eq. (6)**: the exact number of primitive feedback polynomials of degree `L`
over `ZMod 2` is `U_L = φ(2 ^ L - 1) / L`. -/
theorem natCard_primitivePoly_eq_totient_div {L : ℕ} (hL : 1 ≤ L) :
    Nat.card {p : Polynomial (ZMod 2) // IsPrimitivePoly p ∧ p.natDegree = L} =
      Nat.totient (2 ^ L - 1) / L :=
  (card_primitivePoly_aux hL).2

/-! ### 3. LFSR maximal period theorem (Section VII) -/

/-- The tap mask `[c_0, c_1, …, c_{n-1}]` for an LFSR with feedback polynomial
`p(X) = X^n + ∑_{j < n} c_j X^j` over `ZMod 2`, compatible with `Cslib.Crypto.PRG.LFSR.step`. -/
def tapsOfPoly (p : Polynomial (ZMod 2)) : List Bool :=
  List.ofFn (fun i : Fin p.natDegree ↦ decide (p.coeff i.val = 1))

private theorem foldl_xor_init (l : List Bool) (x : Bool) :
    l.foldl Bool.xor x = (x ^^ l.foldl Bool.xor false) := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (x ^^ a), ih a, Bool.xor_assoc]

private theorem listDot_ofFn_zmod2 {n : ℕ} (t s : Fin n → Bool) :
    Cslib.BitString.bitVal (ZMod 2)
        (Cslib.BitString.listDot (List.ofFn t) (List.ofFn s)) =
      ∑ i : Fin n, Cslib.BitString.bitVal (ZMod 2) (t i) *
        Cslib.BitString.bitVal (ZMod 2) (s i) := by
  induction n with
  | zero => simp [Cslib.BitString.listDot, Cslib.BitString.bitVal]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, Fin.sum_univ_succ]
    have hcons : Cslib.BitString.listDot (t 0 :: List.ofFn (fun i : Fin n ↦ t i.succ))
        (s 0 :: List.ofFn (fun i : Fin n ↦ s i.succ)) =
        ((t 0 && s 0) ^^ Cslib.BitString.listDot (List.ofFn (fun i : Fin n ↦ t i.succ))
          (List.ofFn (fun i : Fin n ↦ s i.succ))) := by
      simp only [Cslib.BitString.listDot, List.zipWith_cons_cons, List.foldl_cons, Bool.false_xor]
      exact foldl_xor_init _ _
    rw [hcons]
    have hxor : ∀ a b : Bool,
        Cslib.BitString.bitVal (ZMod 2) (a ^^ b) =
          Cslib.BitString.bitVal (ZMod 2) a + Cslib.BitString.bitVal (ZMod 2) b := by
      intro a b; cases a <;> cases b <;> decide
    have hand : ∀ a b : Bool,
        Cslib.BitString.bitVal (ZMod 2) (a && b) =
          Cslib.BitString.bitVal (ZMod 2) a * Cslib.BitString.bitVal (ZMod 2) b := by
      intro a b; cases a <;> cases b <;> decide
    rw [hxor, hand, ih (fun i ↦ t i.succ) (fun i ↦ s i.succ)]

private theorem zmod2_bitVal_decide (x : ZMod 2) :
    Cslib.BitString.bitVal (ZMod 2) (decide (x = 1)) = x := by
  have hlt : x.val < 2 := ZMod.val_lt x
  have hval : x = (x.val : ZMod 2) := (ZMod.natCast_zmod_val x).symm
  have hcases : x.val = 0 ∨ x.val = 1 := by omega
  rcases hcases with h0 | h1
  · rw [hval, h0]; simp [Cslib.BitString.bitVal]
  · rw [hval, h1]; simp [Cslib.BitString.bitVal]

private theorem zmod2_decide_bitVal (b : Bool) :
    decide (Cslib.BitString.bitVal (ZMod 2) b = 1) = b := by
  cases b <;> decide

/-- Auxiliary linear-functional orbit representation of `Cslib.Crypto.PRG.LFSR.step` in
`AdjoinRoot p`. -/
private theorem lfsr_step_iterate_eq_dual {p : Polynomial (ZMod 2)} (hp : IsPrimitivePoly p)
    (s : Cslib.BitString p.natDegree) :
    ∃ ℓ : AdjoinRoot p →ₗ[ZMod 2] ZMod 2,
      (∀ i : Fin p.natDegree, ℓ (AdjoinRoot.root p ^ i.val) =
        Cslib.BitString.bitVal (ZMod 2) (s i)) ∧
      (∀ t : ℕ, (Cslib.Crypto.PRG.LFSR.step (tapsOfPoly p))^[t] (List.ofFn s) =
        List.ofFn (fun i : Fin p.natDegree ↦
          decide (ℓ (AdjoinRoot.root p ^ (t + i.val)) = 1))) := by
  have : Fact (Irreducible p) := ⟨hp.irreducible⟩
  let pb := AdjoinRoot.powerBasis hp.ne_zero
  have hdim : pb.dim = p.natDegree := AdjoinRoot.powerBasis_dim hp.ne_zero
  let ℓ : AdjoinRoot p →ₗ[ZMod 2] ZMod 2 :=
    pb.basis.constr (ZMod 2) (fun i ↦ Cslib.BitString.bitVal (ZMod 2) (s (Fin.cast hdim i)))
  have hℓ_pow : ∀ i : Fin p.natDegree,
      ℓ (AdjoinRoot.root p ^ i.val) = Cslib.BitString.bitVal (ZMod 2) (s i) := by
    intro i
    let j : Fin pb.dim := Fin.cast hdim.symm i
    have hgen : pb.basis j = AdjoinRoot.root p ^ i.val := by
      rw [pb.basis_eq_pow, AdjoinRoot.powerBasis_gen]
      rfl
    rw [← hgen, Module.Basis.constr_basis]
    simp [j]
  have hrec : AdjoinRoot.root p ^ p.natDegree =
      ∑ i : Fin p.natDegree, (p.coeff i.val) • (AdjoinRoot.root p ^ i.val) := by
    have haeval : aeval (AdjoinRoot.root p) p = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [aeval_eq_sum_range, Finset.sum_range_succ, hp.monic.coeff_natDegree, one_smul] at haeval
    have hneg : ∀ x : AdjoinRoot p, -x = x := by
      intro x
      have h2 : (2 : AdjoinRoot p) = 0 := by
        have := map_ofNat (algebraMap (ZMod 2) (AdjoinRoot p)) 2
        have h0 : (2 : ZMod 2) = 0 := by decide
        rw [h0, map_zero] at this
        exact this.symm
      calc
        -x = -x + 0 := (add_zero _).symm
        _ = -x + (1 + 1) * x := by rw [show (1 + 1 : AdjoinRoot p) = 2 by ring, h2, zero_mul]
        _ = x := by ring
    have hsum : AdjoinRoot.root p ^ p.natDegree =
        -(∑ i ∈ Finset.range p.natDegree, p.coeff i • AdjoinRoot.root p ^ i) :=
      eq_neg_of_add_eq_zero_right haeval
    rw [hsum, hneg, ← Fin.sum_univ_eq_sum_range]
  refine ⟨ℓ, hℓ_pow, fun t ↦ ?_⟩
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, zero_add]
    congr 1
    funext i
    rw [hℓ_pow i, zmod2_decide_bitVal]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    set cur : Fin p.natDegree → Bool :=
      fun i ↦ decide (ℓ (AdjoinRoot.root p ^ (t + i.val)) = 1)
    have hstep_dot :
        Cslib.BitString.listDot (tapsOfPoly p) (List.ofFn cur) =
          decide (ℓ (AdjoinRoot.root p ^ (t + p.natDegree)) = 1) := by
      have hval : Cslib.BitString.bitVal (ZMod 2)
          (Cslib.BitString.listDot (tapsOfPoly p) (List.ofFn cur)) =
          ℓ (AdjoinRoot.root p ^ (t + p.natDegree)) := by
        unfold tapsOfPoly
        rw [listDot_ofFn_zmod2]
        simp_rw [zmod2_bitVal_decide, cur, zmod2_bitVal_decide]
        rw [pow_add, hrec, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul, pow_add]
      rw [← hval, zmod2_decide_bitVal]
    apply List.ext_getElem
    · rw [Cslib.Crypto.PRG.LFSR.length_step, List.length_ofFn, List.length_ofFn]
    · intro k hk1 hk2
      rw [List.length_ofFn] at hk2
      simp only [Cslib.Crypto.PRG.LFSR.step] at hk1 ⊢
      rw [List.getElem_tail]
      by_cases hlast : k + 1 < p.natDegree
      · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hlast), List.getElem_ofFn,
          List.getElem_ofFn]
        dsimp only [cur]
        exact congrArg (fun n ↦ decide (ℓ (AdjoinRoot.root p ^ n) = 1)) (by omega)
      · have hk_eq : k + 1 = p.natDegree := by omega
        rw [List.getElem_append_right (by rw [List.length_ofFn]; omega)]
        have hsub : k + 1 - (List.ofFn cur).length = 0 := by rw [List.length_ofFn]; omega
        simp only [hsub, List.getElem_singleton, List.getElem_ofFn, hstep_dot]
        exact congrArg (fun n ↦ decide (ℓ (AdjoinRoot.root p ^ n) = 1)) (by omega)

/-- **Section VII Maximal LFSR Period Theorem**: every nonzero initial state `s` of an `n`-bit
LFSR whose feedback polynomial `p` is primitive of degree `n` has exact minimal period
`2 ^ n - 1` under `Cslib.Crypto.PRG.LFSR.step`. -/
theorem lfsr_step_minimalPeriod {p : Polynomial (ZMod 2)} (hp : IsPrimitivePoly p)
    (s : Cslib.BitString p.natDegree) (hs : s ≠ fun _ ↦ false) :
    Function.minimalPeriod (Cslib.Crypto.PRG.LFSR.step (tapsOfPoly p)) (List.ofFn s) =
      2 ^ p.natDegree - 1 := by
  have : Fact (Irreducible p) := ⟨hp.irreducible⟩
  obtain ⟨ℓ, hℓ_pow, hiter⟩ := lfsr_step_iterate_eq_dual hp s
  have hℓ_ne : ℓ ≠ 0 := by
    intro h0
    apply hs
    funext i
    have h1 := hℓ_pow i
    rw [h0, LinearMap.zero_apply] at h1
    cases hsi : s i with
    | false => rfl
    | true =>
      rw [hsi, Cslib.BitString.bitVal_true] at h1
      exact absurd h1 zero_ne_one
  have hperiod_iff : ∀ t : ℕ,
      (Cslib.Crypto.PRG.LFSR.step (tapsOfPoly p))^[t] (List.ofFn s) = List.ofFn s ↔
        (2 ^ p.natDegree - 1) ∣ t := by
    intro t
    rw [hiter t]
    constructor
    · intro heq
      have hcoord : ∀ i : Fin p.natDegree,
          ℓ ((AdjoinRoot.root p ^ t - 1) * AdjoinRoot.root p ^ i.val) = 0 := by
        intro i
        have hget := congrArg (fun l ↦ l[i.val]?) heq
        simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
        have hbit : ℓ (AdjoinRoot.root p ^ (t + i.val)) = ℓ (AdjoinRoot.root p ^ i.val) := by
          rw [← zmod2_bitVal_decide (ℓ (AdjoinRoot.root p ^ (t + i.val))), hget, hℓ_pow i]
        rw [sub_mul, one_mul, map_sub, ← pow_add, hbit, sub_self]
      have hroot_pow : AdjoinRoot.root p ^ t = 1 := by
        by_contra hne1
        have hsub_ne : AdjoinRoot.root p ^ t - 1 ≠ 0 := sub_ne_zero.mpr hne1
        have hker : ∀ x : AdjoinRoot p, ℓ ((AdjoinRoot.root p ^ t - 1) * x) = 0 := by
          let pb := AdjoinRoot.powerBasis hp.ne_zero
          have hdim : pb.dim = p.natDegree := AdjoinRoot.powerBasis_dim hp.ne_zero
          intro x
          rw [← pb.basis.sum_repr x, Finset.mul_sum, map_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [Algebra.mul_smul_comm, map_smul, pb.basis_eq_pow, AdjoinRoot.powerBasis_gen]
          have h0 := hcoord (Fin.cast hdim j)
          simpa using congrArg ((pb.basis.repr x j) • ·) h0
        obtain ⟨y, hy⟩ : ∃ y : AdjoinRoot p, ℓ y ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hℓ_ne (LinearMap.ext hall)
        have h0 := hker ((AdjoinRoot.root p ^ t - 1)⁻¹ * y)
        rw [← mul_assoc, mul_inv_cancel₀ hsub_ne, one_mul] at h0
        exact hy h0
      exact hp.isPrimitiveRoot.dvd_of_pow_eq_one t hroot_pow
    · intro hdvd
      have hroot_pow : AdjoinRoot.root p ^ t = 1 :=
        (hp.isPrimitiveRoot.pow_eq_one_iff_dvd t).mpr hdvd
      congr 1
      funext i
      rw [pow_add, hroot_pow, one_mul, hℓ_pow i, zmod2_decide_bitVal]
  have hposN : 0 < 2 ^ p.natDegree - 1 := by
    have : 2 ≤ 2 ^ p.natDegree := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ p.natDegree := Nat.pow_le_pow_right (by decide) hp.natDegree_pos
    omega
  have hper : Function.IsPeriodicPt (Cslib.Crypto.PRG.LFSR.step (tapsOfPoly p))
      (2 ^ p.natDegree - 1) (List.ofFn s) := (hperiod_iff _).mpr (dvd_refl _)
  have hmin_pos : 0 < Function.minimalPeriod (Cslib.Crypto.PRG.LFSR.step (tapsOfPoly p))
      (List.ofFn s) :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨2 ^ p.natDegree - 1, hposN, hper⟩
  apply le_antisymm
  · exact Function.IsPeriodicPt.minimalPeriod_le hposN hper
  · exact Nat.le_of_dvd hmin_pos
      ((hperiod_iff _).mp (Function.iterate_minimalPeriod))

/-- The infinite output bit sequence of the LFSR `t ↦ (step^[t] state).headD false` has exact
period `2 ^ n - 1` and no strictly smaller positive period for every nonzero initial state. -/
theorem lfsr_output_minimal_period {p : Polynomial (ZMod 2)} (hp : IsPrimitivePoly p)
    (s : Cslib.BitString p.natDegree) (hs : s ≠ fun _ ↦ false) :
    let out : ℕ → Bool :=
      fun t ↦ ((Cslib.Crypto.PRG.LFSR.step (tapsOfPoly p))^[t] (List.ofFn s)).headD false
    Function.Periodic out (2 ^ p.natDegree - 1) ∧
      ∀ k : ℕ, 0 < k → Function.Periodic out k → 2 ^ p.natDegree - 1 ≤ k := by
  intro out
  have hmin := lfsr_step_minimalPeriod hp s hs
  have hiter_per : (Cslib.Crypto.PRG.LFSR.step (tapsOfPoly p))^[2 ^ p.natDegree - 1]
      (List.ofFn s) = List.ofFn s := by
    rw [← hmin]
    exact Function.iterate_minimalPeriod
  constructor
  · intro t
    dsimp only [out]
    rw [Function.iterate_add_apply, hiter_per]
  · intro k hk hper_k
    obtain ⟨ℓ, _, hiter⟩ := lfsr_step_iterate_eq_dual hp s
    have hstate_eq : (Cslib.Crypto.PRG.LFSR.step (tapsOfPoly p))^[k] (List.ofFn s) =
        List.ofFn s := by
      rw [hiter k]
      have h0 := hiter 0
      rw [Function.iterate_zero, id_eq] at h0
      rw [h0]
      congr 1
      funext i
      have hi := hper_k i.val
      dsimp only [out] at hi
      rw [hiter (i.val + k), hiter i.val] at hi
      have hhead : ∀ m : ℕ,
          (List.ofFn (fun j : Fin p.natDegree ↦
            decide (ℓ (AdjoinRoot.root p ^ (m + j.val)) = 1))).headD false =
          decide (ℓ (AdjoinRoot.root p ^ m) = 1) := by
        intro m
        have hpos := hp.natDegree_pos
        rw [List.headD_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [hpos]
      rw [hhead, hhead, add_comm] at hi
      simpa [zero_add] using hi
    have hle := Function.IsPeriodicPt.minimalPeriod_le hk hstate_eq
    omega

/-! ### 4. Primitivity of the PALS 32-bit message-key polynomial (Section V.B) -/

/-- The explicit degree-32 message-key feedback polynomial from Section V.B:
`C(x) = x^32 + x^29 + x^24 + x^23 + x^21 + x^19 + x^17 + x^16 + x^14 + x^13 + x^11 + x^9 + x^6 +
x^3 + 1 ∈ (ZMod 2)[X]`. -/
noncomputable def palsMessageKeyPoly : Polynomial (ZMod 2) :=
  X ^ 32 + X ^ 29 + X ^ 24 + X ^ 23 + X ^ 21 + X ^ 19 + X ^ 17 + X ^ 16 +
    X ^ 14 + X ^ 13 + X ^ 11 + X ^ 9 + X ^ 6 + X ^ 3 + 1

/-- Lower 32-bit mask of `palsMessageKeyPoly`: `0x21ab6a49#32`. -/
private def maskC : BitVec 32 := 0x21ab6a49#32

/-- Decode a 32-bit vector into a polynomial of degree `< 32` over `ZMod 2`. -/
private noncomputable def polyOfBits32 (v : BitVec 32) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range 32, if v.getLsbD i then (X : Polynomial (ZMod 2)) ^ i else 0

private theorem natDegree_polyOfBits32_lt (v : BitVec 32) :
    (polyOfBits32 v).natDegree < 32 := by
  unfold polyOfBits32
  have hle :
      (∑ i ∈ Finset.range 32,
        if v.getLsbD i then (X : Polynomial (ZMod 2)) ^ i else 0).natDegree ≤ 31 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    have hi' : i < 32 := Finset.mem_range.mp hi
    split_ifs
    · rw [Polynomial.natDegree_X_pow]; omega
    · simp
  omega

private theorem palsMessageKeyPoly_eq_X_pow_add_mask :
    palsMessageKeyPoly = X ^ 32 + polyOfBits32 maskC := by
  unfold palsMessageKeyPoly polyOfBits32 maskC
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hbits : ∀ i : Fin 32, (0x21ab6a49#32 : BitVec 32).getLsbD i.val =
      decide (i.val ∈ ({0, 3, 6, 9, 11, 13, 14, 16, 17, 19, 21, 23, 24, 29} : Finset ℕ)) := by
    decide
  have hb : ∀ (k : ℕ) (hk : k < 32),
      (0x21ab6a49#32 : BitVec 32).getLsbD k =
        decide (k ∈ ({0, 3, 6, 9, 11, 13, 14, 16, 17, 19, 21, 23, 24, 29} : Finset ℕ)) :=
    fun k hk ↦ hbits ⟨k, hk⟩
  simp only [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
    hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide),
    hb 8 (by decide), hb 9 (by decide), hb 10 (by decide), hb 11 (by decide),
    hb 12 (by decide), hb 13 (by decide), hb 14 (by decide), hb 15 (by decide),
    hb 16 (by decide), hb 17 (by decide), hb 18 (by decide), hb 19 (by decide),
    hb 20 (by decide), hb 21 (by decide), hb 22 (by decide), hb 23 (by decide),
    hb 24 (by decide), hb 25 (by decide), hb 26 (by decide), hb 27 (by decide),
    hb 28 (by decide), hb 29 (by decide), hb 30 (by decide), hb 31 (by decide)]
  norm_num
  ring

/-- `palsMessageKeyPoly` has degree `32`. -/
theorem palsMessageKeyPoly_natDegree : palsMessageKeyPoly.natDegree = 32 := by
  rw [palsMessageKeyPoly_eq_X_pow_add_mask,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow 32
  · rw [Polynomial.natDegree_X_pow]
    exact natDegree_polyOfBits32_lt maskC

/-- `palsMessageKeyPoly` is monic. -/
theorem palsMessageKeyPoly_monic : palsMessageKeyPoly.Monic := by
  rw [palsMessageKeyPoly_eq_X_pow_add_mask]
  apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 32)
  have hlt := natDegree_polyOfBits32_lt maskC
  rw [Polynomial.degree_X_pow]
  exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)

private theorem polyOfBits32_xor (a b : BitVec 32) :
    polyOfBits32 (a ^^^ b) = polyOfBits32 a + polyOfBits32 b := by
  unfold polyOfBits32
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i
  · simp
  · simp
  · simp
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [← Polynomial.C_ofNat]
      have hz : (2 : ZMod 2) = 0 := by decide
      rw [hz, map_zero]
    symm
    calc
      (X : Polynomial (ZMod 2)) ^ i + X ^ i = 2 * X ^ i := by ring
      _ = 0 := by rw [h2, zero_mul]

private theorem polyOfBits32_zero : polyOfBits32 0#32 = 0 := by
  unfold polyOfBits32
  simp

private theorem polyOfBits32_one : polyOfBits32 1#32 = 1 := by
  unfold polyOfBits32
  rw [Finset.sum_eq_single 0]
  · simp [BitVec.getLsbD]
  · intro i hi hi0
    have hi' : i < 32 := Finset.mem_range.mp hi
    have hall : ∀ j : Fin 32, j.val ≠ 0 → (1#32 : BitVec 32).getLsbD j.val = false := by decide
    simp [hall ⟨i, hi'⟩ hi0]
  · simp

private theorem polyOfBits32_two : polyOfBits32 2#32 = X := by
  unfold polyOfBits32
  rw [Finset.sum_eq_single 1]
  · simp
  · intro i hi hi1
    have hi' : i < 32 := Finset.mem_range.mp hi
    have hall : ∀ j : Fin 32, j.val ≠ 1 → (2#32 : BitVec 32).getLsbD j.val = false := by decide
    simp [hall ⟨i, hi'⟩ hi1]
  · simp

private theorem two_eq_zero_adjoinRoot : (2 : AdjoinRoot palsMessageKeyPoly) = 0 := by
  have h := map_ofNat (algebraMap (ZMod 2) (AdjoinRoot palsMessageKeyPoly)) 2
  have hz : (2 : ZMod 2) = 0 := by decide
  rw [hz, map_zero] at h
  exact h.symm

private theorem neg_eq_self_adjoinRoot (y : AdjoinRoot palsMessageKeyPoly) : -y = y := by
  calc
    -y = -y + 0 := (add_zero _).symm
    _ = -y + (1 + 1) * y := by
      rw [show (1 + 1 : AdjoinRoot palsMessageKeyPoly) = 2 by ring, two_eq_zero_adjoinRoot,
        zero_mul]
    _ = y := by ring

private def bvMulXModP (a : BitVec 32) : BitVec 32 :=
  if a.getLsbD 31 then (a <<< 1) ^^^ maskC else a <<< 1

private theorem mk_polyOfBits32_bvMulXModP (a : BitVec 32) :
    AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 (bvMulXModP a)) =
      AdjoinRoot.root palsMessageKeyPoly *
        AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 a) := by
  have hshift :
      X * polyOfBits32 a =
        (if a.getLsbD 31 then (X : Polynomial (ZMod 2)) ^ 32 else 0) +
          polyOfBits32 (a <<< 1) := by
    unfold polyOfBits32
    rw [Finset.mul_sum, Finset.sum_range_succ (n := 31)]
    have hrhs :
        (∑ i ∈ Finset.range 32, if (a <<< 1).getLsbD i then (X : Polynomial (ZMod 2)) ^ i else 0) =
          ∑ i ∈ Finset.range 31,
            if (a <<< 1).getLsbD (i + 1) then (X : Polynomial (ZMod 2)) ^ (i + 1) else 0 := by
      rw [Finset.sum_range_succ' (n := 31)]
      simp
    rw [hrhs, add_comm]
    congr 1
    · split_ifs <;> ring
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < 31 := Finset.mem_range.mp hi
      have hbit : (a <<< 1).getLsbD (i + 1) = a.getLsbD i := by
        simp [show i + 1 < 32 by omega, show i < 32 by omega, BitVec.getLsbD_eq_getElem]
      rw [hbit]
      split_ifs <;> ring
  have hX32 : AdjoinRoot.mk palsMessageKeyPoly (X ^ 32) =
      AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 maskC) := by
    have h0 : AdjoinRoot.mk palsMessageKeyPoly (X ^ 32 + polyOfBits32 maskC) = 0 := by
      rw [← palsMessageKeyPoly_eq_X_pow_add_mask]
      exact AdjoinRoot.mk_self
    rw [map_add] at h0
    have heq := eq_neg_of_add_eq_zero_left h0
    rwa [neg_eq_self_adjoinRoot] at heq
  change AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 (bvMulXModP a)) =
    AdjoinRoot.mk palsMessageKeyPoly X * AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 a)
  rw [← map_mul, hshift, map_add]
  unfold bvMulXModP
  cases h31 : a.getLsbD 31 with
  | false => simp
  | true =>
    simp only [↓reduceIte, polyOfBits32_xor, map_add, hX32, add_comm]

private def bvMulModAux (a b : BitVec 32) : ℕ → BitVec 32
  | 0 => 0#32
  | k + 1 =>
    let rest := bvMulModAux (bvMulXModP a) (b >>> 1) k
    if b.getLsbD 0 then a ^^^ rest else rest

private def bvMulModP (a b : BitVec 32) : BitVec 32 :=
  bvMulModAux a b 32

private theorem mk_polyOfBits32_bvMulModAux :
    ∀ (k : ℕ) (a b : BitVec 32),
      AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 (bvMulModAux a b k)) =
        AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 a) *
          AdjoinRoot.mk palsMessageKeyPoly
            (∑ i ∈ Finset.range k, if b.getLsbD i then (X : Polynomial (ZMod 2)) ^ i else 0)
  | 0, a, b => by
    simp [bvMulModAux, polyOfBits32_zero]
  | k + 1, a, b => by
    simp only [bvMulModAux]
    have ih := mk_polyOfBits32_bvMulModAux k (bvMulXModP a) (b >>> 1)
    rw [mk_polyOfBits32_bvMulXModP] at ih
    have hsum :
        (∑ i ∈ Finset.range (k + 1), if b.getLsbD i then (X : Polynomial (ZMod 2)) ^ i else 0) =
          (if b.getLsbD 0 then (1 : Polynomial (ZMod 2)) else 0) +
            X * ∑ i ∈ Finset.range k,
              if (b >>> 1).getLsbD i then (X : Polynomial (ZMod 2)) ^ i else 0 := by
      rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [BitVec.getLsbD_ushiftRight, add_comm 1 i]
      split_ifs <;> ring
    rw [hsum, map_add, map_mul, mul_add]
    have hX : AdjoinRoot.mk palsMessageKeyPoly X = AdjoinRoot.root palsMessageKeyPoly := rfl
    rw [hX]
    cases h0 : b.getLsbD 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, map_zero, mul_zero, zero_add]
      rw [ih]
      ring
    | true =>
      simp only [↓reduceIte, polyOfBits32_xor, map_add, map_one, mul_one]
      rw [ih]
      ring

private theorem mk_polyOfBits32_bvMulModP (a b : BitVec 32) :
    AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 (bvMulModP a b)) =
      AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 a) *
        AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 b) :=
  mk_polyOfBits32_bvMulModAux 32 a b

private theorem bvMul_step {a b c : BitVec 32} {m n : ℕ}
    (ha : AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 a) =
      AdjoinRoot.root palsMessageKeyPoly ^ m)
    (hb : AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 b) =
      AdjoinRoot.root palsMessageKeyPoly ^ n)
    (hc : bvMulModP a b = c) :
    AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 c) =
      AdjoinRoot.root palsMessageKeyPoly ^ (m + n) := by
  rw [← hc, mk_polyOfBits32_bvMulModP, ha, hb, pow_add]

private theorem bvSq_step {a b : BitVec 32} {k : ℕ}
    (ha : AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 a) =
      AdjoinRoot.root palsMessageKeyPoly ^ (2 ^ k))
    (hb : bvMulModP a a = b) :
    AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 b) =
      AdjoinRoot.root palsMessageKeyPoly ^ (2 ^ (k + 1)) := by
  have h := bvMul_step ha ha hb
  rwa [← two_mul, ← pow_succ'] at h

private theorem palsC_sq16_and_sq32 :
    AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 0x5448b1a6#32) =
        AdjoinRoot.root palsMessageKeyPoly ^ (2 ^ 16) ∧
      AdjoinRoot.root palsMessageKeyPoly ^ (2 ^ 32) = AdjoinRoot.root palsMessageKeyPoly := by
  have h0 : AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 0x00000002#32) =
      AdjoinRoot.root palsMessageKeyPoly ^ (2 ^ 0) := by
    rw [polyOfBits32_two, pow_zero, pow_one]; rfl
  have h1 := bvSq_step h0 (b := 0x00000004#32) (by decide)
  have h2 := bvSq_step h1 (b := 0x00000010#32) (by decide)
  have h3 := bvSq_step h2 (b := 0x00000100#32) (by decide)
  have h4 := bvSq_step h3 (b := 0x00010000#32) (by decide)
  have h5 := bvSq_step h4 (b := 0x21ab6a49#32) (by decide)
  have h6 := bvSq_step h5 (b := 0x4d80d824#32) (by decide)
  have h7 := bvSq_step h6 (b := 0x99ea6a20#32) (by decide)
  have h8 := bvSq_step h7 (b := 0xd3159355#32) (by decide)
  have h9 := bvSq_step h8 (b := 0x45f108d2#32) (by decide)
  have h10 := bvSq_step h9 (b := 0x8ffe00c1#32) (by decide)
  have h11 := bvSq_step h10 (b := 0xd9e76bde#32) (by decide)
  have h12 := bvSq_step h11 (b := 0xa1c7a11b#32) (by decide)
  have h13 := bvSq_step h12 (b := 0x0789a255#32) (by decide)
  have h14 := bvSq_step h13 (b := 0x16dafa14#32) (by decide)
  have h15 := bvSq_step h14 (b := 0x890fc201#32) (by decide)
  have h16 := bvSq_step h15 (b := 0x5448b1a6#32) (by decide)
  have h17 := bvSq_step h16 (b := 0x3b302f68#32) (by decide)
  have h18 := bvSq_step h17 (b := 0x994b5fef#32) (by decide)
  have h19 := bvSq_step h18 (b := 0xbad3328a#32) (by decide)
  have h20 := bvSq_step h19 (b := 0x75596009#32) (by decide)
  have h21 := bvSq_step h20 (b := 0x870ff8b3#32) (by decide)
  have h22 := bvSq_step h21 (b := 0x62c8d7d8#32) (by decide)
  have h23 := bvSq_step h22 (b := 0xeb2406ca#32) (by decide)
  have h24 := bvSq_step h23 (b := 0xa6f264cc#32) (by decide)
  have h25 := bvSq_step h24 (b := 0x6ef19a88#32) (by decide)
  have h26 := bvSq_step h25 (b := 0x8a29b922#32) (by decide)
  have h27 := bvSq_step h26 (b := 0x64e06d1c#32) (by decide)
  have h28 := bvSq_step h27 (b := 0x76d1c31b#32) (by decide)
  have h29 := bvSq_step h28 (b := 0x32fcc9ac#32) (by decide)
  have h30 := bvSq_step h29 (b := 0x26ef57c0#32) (by decide)
  have h31 := bvSq_step h30 (b := 0x7ff4df96#32) (by decide)
  have h32 := bvSq_step h31 (b := 0x00000002#32) (by decide)
  refine ⟨h16, ?_⟩
  rw [← h32, polyOfBits32_two]
  rfl

private theorem palsC_factor_pows :
    AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 0x83e14435#32) =
        AdjoinRoot.root palsMessageKeyPoly ^ ((2 ^ 32 - 1) / 3) ∧
    AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 0xbd33a020#32) =
        AdjoinRoot.root palsMessageKeyPoly ^ ((2 ^ 32 - 1) / 5) ∧
    AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 0x90c7b4e6#32) =
        AdjoinRoot.root palsMessageKeyPoly ^ ((2 ^ 32 - 1) / 17) ∧
    AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 0x2ecab17c#32) =
        AdjoinRoot.root palsMessageKeyPoly ^ ((2 ^ 32 - 1) / 257) ∧
    AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 0x2a2458d3#32) =
        AdjoinRoot.root palsMessageKeyPoly ^ ((2 ^ 32 - 1) / 65537) := by
  have h0 : AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 0x00000002#32) =
      AdjoinRoot.root palsMessageKeyPoly ^ (2 ^ 0) := by
    rw [polyOfBits32_two, pow_zero, pow_one]; rfl
  have h1 := bvSq_step h0 (b := 0x00000004#32) (by decide)
  have h2 := bvSq_step h1 (b := 0x00000010#32) (by decide)
  have h3 := bvSq_step h2 (b := 0x00000100#32) (by decide)
  have h4 := bvSq_step h3 (b := 0x00010000#32) (by decide)
  have h5 := bvSq_step h4 (b := 0x21ab6a49#32) (by decide)
  have h6 := bvSq_step h5 (b := 0x4d80d824#32) (by decide)
  have h7 := bvSq_step h6 (b := 0x99ea6a20#32) (by decide)
  have h8 := bvSq_step h7 (b := 0xd3159355#32) (by decide)
  have h9 := bvSq_step h8 (b := 0x45f108d2#32) (by decide)
  have h10 := bvSq_step h9 (b := 0x8ffe00c1#32) (by decide)
  have h11 := bvSq_step h10 (b := 0xd9e76bde#32) (by decide)
  have h12 := bvSq_step h11 (b := 0xa1c7a11b#32) (by decide)
  have h13 := bvSq_step h12 (b := 0x0789a255#32) (by decide)
  have h14 := bvSq_step h13 (b := 0x16dafa14#32) (by decide)
  have h15 := bvSq_step h14 (b := 0x890fc201#32) (by decide)
  have h16 := bvSq_step h15 (b := 0x5448b1a6#32) (by decide)
  have h17 := bvSq_step h16 (b := 0x3b302f68#32) (by decide)
  have h18 := bvSq_step h17 (b := 0x994b5fef#32) (by decide)
  have h19 := bvSq_step h18 (b := 0xbad3328a#32) (by decide)
  have h20 := bvSq_step h19 (b := 0x75596009#32) (by decide)
  have h21 := bvSq_step h20 (b := 0x870ff8b3#32) (by decide)
  have h22 := bvSq_step h21 (b := 0x62c8d7d8#32) (by decide)
  have h23 := bvSq_step h22 (b := 0xeb2406ca#32) (by decide)
  have h24 := bvSq_step h23 (b := 0xa6f264cc#32) (by decide)
  have h25 := bvSq_step h24 (b := 0x6ef19a88#32) (by decide)
  have h26 := bvSq_step h25 (b := 0x8a29b922#32) (by decide)
  have h27 := bvSq_step h26 (b := 0x64e06d1c#32) (by decide)
  have h28 := bvSq_step h27 (b := 0x76d1c31b#32) (by decide)
  have h29 := bvSq_step h28 (b := 0x32fcc9ac#32) (by decide)
  have h30 := bvSq_step h29 (b := 0x26ef57c0#32) (by decide)
  -- Binary-tree products for all 5 Fermat prime factors:
  have p0 := bvMul_step h0 h1 (c := 0x00000008#32) (by decide)
  have p1 := bvMul_step h2 h3 (c := 0x00001000#32) (by decide)
  have p2 := bvMul_step h4 h5 (c := 0xe6b88f4e#32) (by decide)
  have p3 := bvMul_step h6 h7 (c := 0x98c7b47c#32) (by decide)
  have p4 := bvMul_step h8 h9 (c := 0x5af5d443#32) (by decide)
  have p5 := bvMul_step h10 h11 (c := 0x96f89a4d#32) (by decide)
  have p6 := bvMul_step h12 h13 (c := 0xb4f5e3b2#32) (by decide)
  have p7 := bvMul_step h14 h15 (c := 0x242517cb#32) (by decide)
  have p8 := bvMul_step h16 h17 (c := 0x820fef7b#32) (by decide)
  have p9 := bvMul_step h18 h19 (c := 0xb9b53515#32) (by decide)
  have p10 := bvMul_step h20 h21 (c := 0x1fb7de65#32) (by decide)
  have p11 := bvMul_step h22 h23 (c := 0xcdde390f#32) (by decide)
  have p12 := bvMul_step h24 h25 (c := 0xd3755c82#32) (by decide)
  have p13 := bvMul_step h26 h27 (c := 0x3bbf7ac2#32) (by decide)
  have p14 := bvMul_step h28 h29 (c := 0x78a7313e#32) (by decide)
  have q0 := bvMul_step p0 p1 (c := 0x00008000#32) (by decide)
  have q1 := bvMul_step p2 p3 (c := 0x830c4116#32) (by decide)
  have q2 := bvMul_step p4 p5 (c := 0x04f916a3#32) (by decide)
  have q3 := bvMul_step p6 p7 (c := 0x19865a3a#32) (by decide)
  have q4 := bvMul_step p8 p9 (c := 0x5466f390#32) (by decide)
  have q5 := bvMul_step p10 p11 (c := 0x470e5f4d#32) (by decide)
  have q6 := bvMul_step p12 p13 (c := 0xb76838fb#32) (by decide)
  have o0 := bvMul_step q0 q1 (c := 0xf95f7c8e#32) (by decide)
  have o1 := bvMul_step q2 q3 (c := 0x2e1314f7#32) (by decide)
  have o2 := bvMul_step q4 q5 (c := 0xc540e2fa#32) (by decide)
  have e65537 := bvMul_step o0 o1 (c := 0x2a2458d3#32) (by decide)
  have e257 := bvMul_step o0 o2 (c := 0x2ecab17c#32) (by decide)
  have t17a := bvMul_step q0 q2 (c := 0xff05adf8#32) (by decide)
  have t17b := bvMul_step q4 q6 (c := 0x5d3ddee0#32) (by decide)
  have e17 := bvMul_step t17a t17b (c := 0x90c7b4e6#32) (by decide)
  have p02 := bvMul_step p0 p2 (c := 0xd1946d8f#32) (by decide)
  have p46 := bvMul_step p4 p6 (c := 0xbe9f3f7a#32) (by decide)
  have p810 := bvMul_step p8 p10 (c := 0xe954ffca#32) (by decide)
  have p1214 := bvMul_step p12 p14 (c := 0x1e01338e#32) (by decide)
  have t5a := bvMul_step p02 p46 (c := 0x13214a6c#32) (by decide)
  have t5b := bvMul_step p810 p1214 (c := 0xd6e2e93d#32) (by decide)
  have e5 := bvMul_step t5a t5b (c := 0xbd33a020#32) (by decide)
  have ev0 := bvMul_step h0 h2 (c := 0x00000020#32) (by decide)
  have ev1 := bvMul_step h4 h6 (c := 0xc9a97c2d#32) (by decide)
  have ev2 := bvMul_step h8 h10 (c := 0x6371ebe8#32) (by decide)
  have ev3 := bvMul_step h12 h14 (c := 0x93f95b4e#32) (by decide)
  have ev4 := bvMul_step h16 h18 (c := 0x2384ccb0#32) (by decide)
  have ev5 := bvMul_step h20 h22 (c := 0xf052ed12#32) (by decide)
  have ev6 := bvMul_step h24 h26 (c := 0x28b86c7f#32) (by decide)
  have ev7 := bvMul_step h28 h30 (c := 0x6898a929#32) (by decide)
  have ev01 := bvMul_step ev0 ev1 (c := 0x6194a7ea#32) (by decide)
  have ev23 := bvMul_step ev2 ev3 (c := 0x84b8f680#32) (by decide)
  have ev45 := bvMul_step ev4 ev5 (c := 0x5f5c2728#32) (by decide)
  have ev67 := bvMul_step ev6 ev7 (c := 0x7bfc58ff#32) (by decide)
  have ev03 := bvMul_step ev01 ev23 (c := 0x4c7c8a5f#32) (by decide)
  have ev47 := bvMul_step ev45 ev67 (c := 0x730212fe#32) (by decide)
  have e3 := bvMul_step ev03 ev47 (c := 0x83e14435#32) (by decide)
  exact ⟨by convert e3 using 2, by convert e5 using 2, by convert e17 using 2,
    by convert e257 using 2, by convert e65537 using 2⟩

private theorem palsC_bezout : bvMulModP 0x8400edbf#32 0x5448b1a4#32 = 1#32 := by decide

private theorem sub_one_dvd_pow_sub_one (a k : ℕ) : (a - 1) ∣ (a ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · obtain ⟨m, hm⟩ := ih
      refine ⟨m * a + 1, ?_⟩
      have h1 : 1 ≤ a ^ k := Nat.one_le_pow k a ha
      have h2 : a ^ (k + 1) - 1 = (a ^ k - 1) * a + (a - 1) := by
        rw [pow_succ]
        have hmul : (a ^ k - 1) * a = a ^ k * a - a := by simpa using Nat.sub_mul (a ^ k) 1 a
        have hle : a ≤ a ^ k * a := Nat.le_mul_of_pos_left a h1
        omega
      rw [h2, hm]
      ring

private theorem palsMessageKeyPoly_irreducible : Irreducible palsMessageKeyPoly := by
  have hdvd32 : palsMessageKeyPoly ∣ X ^ (2 ^ 32) - X := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow]
    exact sub_eq_zero.mpr palsC_sq16_and_sq32.2
  have hcop16 : IsCoprime (X ^ (2 ^ 16) - X : Polynomial (ZMod 2)) palsMessageKeyPoly := by
    have h1 := congrArg (fun v ↦ AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 v)) palsC_bezout
    have hxor : (0x5448b1a6#32 : BitVec 32) ^^^ 2#32 = 0x5448b1a4#32 := by decide
    rw [mk_polyOfBits32_bvMulModP, polyOfBits32_one, map_one, ← hxor, polyOfBits32_xor,
      map_add, palsC_sq16_and_sq32.1, polyOfBits32_two] at h1
    have hsub : AdjoinRoot.mk palsMessageKeyPoly (X ^ (2 ^ 16) - X) =
        AdjoinRoot.root palsMessageKeyPoly ^ (2 ^ 16) + AdjoinRoot.root palsMessageKeyPoly := by
      rw [map_sub, map_pow, sub_eq_add_neg, neg_eq_self_adjoinRoot]
      rfl
    change AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 0x8400edbf#32) *
        (AdjoinRoot.root palsMessageKeyPoly ^ (2 ^ 16) + AdjoinRoot.root palsMessageKeyPoly) = 1
      at h1
    rw [← hsub, ← map_mul] at h1
    have hdvd : palsMessageKeyPoly ∣ polyOfBits32 0x8400edbf#32 * (X ^ (2 ^ 16) - X) - 1 := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, h1, map_one, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨polyOfBits32 0x8400edbf#32, -q, ?_⟩
    calc
      polyOfBits32 0x8400edbf#32 * (X ^ (2 ^ 16) - X) + -q * palsMessageKeyPoly
        = (polyOfBits32 0x8400edbf#32 * (X ^ (2 ^ 16) - X) - 1) - palsMessageKeyPoly * q + 1 := by
          ring
      _ = 1 := by rw [hq, sub_self, zero_add]
  have hnotunit : ¬IsUnit palsMessageKeyPoly := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree
      palsMessageKeyPoly_monic.ne_zero, palsMessageKeyPoly_natDegree]
    decide
  obtain ⟨q, hq_irr, hq_dvd⟩ :=
    WfDvdMonoid.exists_irreducible_factor hnotunit palsMessageKeyPoly_monic.ne_zero
  have hq_ne : q ≠ 0 := hq_irr.ne_zero
  have hq_deg_pos : 0 < q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    exact hq_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hq_ne, hdeg0]; rfl))
  have : Fact (Irreducible q) := ⟨hq_irr⟩
  have : CharP (AdjoinRoot q) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot q)).injective 2
  have hq_dvd32 : q ∣ X ^ (2 ^ 32) - X := hq_dvd.trans hdvd32
  let α : AdjoinRoot q := AdjoinRoot.root q
  have hα32 : α ^ (2 ^ 32) = α := by
    have h0 : aeval α (X ^ (2 ^ 32) - X : Polynomial (ZMod 2)) = 0 := by
      obtain ⟨r, hr⟩ := hq_dvd32
      rw [hr, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    simpa [sub_eq_zero] using h0
  have hall32 : ∀ x : AdjoinRoot q, x ^ (2 ^ 32) = x := by
    intro x
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    have hf : AdjoinRoot.mk q f = aeval α f := (AdjoinRoot.aeval_eq f).symm
    rw [hf, ← aeval_pow_two_pow_zmod2 f α 32, hα32]
  let pb := AdjoinRoot.powerBasis hq_ne
  let _instFinA : Fintype (AdjoinRoot q) :=
    Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.toEquiv.symm
  have hcardA : Fintype.card (AdjoinRoot q) = 2 ^ q.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, AdjoinRoot.powerBasis_dim]
  have hd_dvd_32 : q.natDegree ∣ 32 := by
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (AdjoinRoot q)ˣ)
    have hord : orderOf (u : AdjoinRoot q) = 2 ^ q.natDegree - 1 := by
      rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
        Fintype.card_units, hcardA]
    have hu32 : (u : AdjoinRoot q) ^ (2 ^ 32 - 1) = 1 := by
      have h1 := hall32 (u : AdjoinRoot q)
      have hpow : (u : AdjoinRoot q) ^ (2 ^ 32) = (u : AdjoinRoot q) ^ (2 ^ 32 - 1) * u := by
        rw [← pow_succ, Nat.sub_add_cancel (by decide)]
      rw [hpow] at h1
      exact mul_right_cancel₀ u.ne_zero (by simpa using h1)
    have hdvd_pow : (2 ^ q.natDegree - 1) ∣ (2 ^ 32 - 1) := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hu32
    have hpow_eq : 2 ^ q.natDegree - 1 = 2 ^ Nat.gcd q.natDegree 32 - 1 := by
      rw [← gcd_two_pow_sub_one, Nat.gcd_eq_left hdvd_pow]
    have hpow_eq' : 2 ^ q.natDegree = 2 ^ Nat.gcd q.natDegree 32 := by
      have h1 : 1 ≤ 2 ^ q.natDegree := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ Nat.gcd q.natDegree 32 := Nat.one_le_pow _ _ (by decide)
      omega
    have hgcd_d : q.natDegree = Nat.gcd q.natDegree 32 :=
      Nat.pow_right_injective (by decide : 1 < 2) hpow_eq'
    rw [hgcd_d]
    exact Nat.gcd_dvd_right q.natDegree 32
  have hdeg32 : q.natDegree = 32 := by
    have hcases : q.natDegree = 32 ∨ q.natDegree ∣ 16 := by
      have hdiv_cases : ∀ d : ℕ, d ∣ 32 → d = 32 ∨ d ∣ 16 := by
        intro d hd
        have hle' : d ≤ 32 := Nat.le_of_dvd (by decide) hd
        interval_cases d <;> simp_all
      exact hdiv_cases q.natDegree hd_dvd_32
    rcases hcases with h32 | hd16
    · exact h32
    · exfalso
      have hα16 : α ^ (2 ^ 16) = α := by
        by_cases hα0 : α = 0
        · simp [hα0]
        · have hord : (2 ^ q.natDegree - 1) ∣ (2 ^ 16 - 1) := by
            obtain ⟨k, hk⟩ := hd16
            rw [hk, pow_mul]
            exact sub_one_dvd_pow_sub_one (2 ^ q.natDegree) k
          have hpow_d : α ^ (2 ^ q.natDegree - 1) = 1 := by
            have hu : (Units.mk0 α hα0) ^ (Fintype.card (AdjoinRoot q)ˣ) = 1 := pow_card_eq_one
            rw [Fintype.card_units, hcardA] at hu
            exact congrArg Units.val hu
          obtain ⟨m, hm⟩ := hord
          have hpow16 : α ^ (2 ^ 16 - 1) = 1 := by rw [hm, pow_mul, hpow_d, one_pow]
          calc
            α ^ (2 ^ 16) = α ^ (2 ^ 16 - 1) * α := by
              rw [← pow_succ, Nat.sub_add_cancel (by decide)]
            _ = α := by rw [hpow16, one_mul]
      have hq_dvd16 : q ∣ X ^ (2 ^ 16) - X := by
        rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow]
        exact sub_eq_zero.mpr hα16
      exact hq_irr.not_isUnit (hcop16.isUnit_of_dvd' hq_dvd16 hq_dvd)
  obtain ⟨r, hr⟩ := hq_dvd
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    exact palsMessageKeyPoly_monic.ne_zero hr
  have hr_deg : r.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hr
    rw [palsMessageKeyPoly_natDegree, Polynomial.natDegree_mul hq_ne hr_ne, hdeg32] at hdeg
    omega
  have hr_unit : IsUnit r :=
    Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hr_ne, hr_deg]; rfl)
  rw [hr]
  exact Associated.irreducible ⟨hr_unit.unit, by simp⟩ hq_irr

/-- **Section V.B Primitivity Theorem**: the explicit 32-bit PALS message-key feedback polynomial
`C(x)` is primitive over `ZMod 2`. -/
theorem palsMessageKeyPoly_isPrimitive : IsPrimitivePoly palsMessageKeyPoly := by
  have hirr := palsMessageKeyPoly_irreducible
  have hmon := palsMessageKeyPoly_monic
  have hdeg := palsMessageKeyPoly_natDegree
  have : Fact (Irreducible palsMessageKeyPoly) := ⟨hirr⟩
  have hroot_ne : AdjoinRoot.root palsMessageKeyPoly ≠ 0 := by
    intro h0
    have hdvd : palsMessageKeyPoly ∣ (X : Polynomial (ZMod 2)) := AdjoinRoot.mk_eq_zero.mp h0
    have hle := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
    rw [hdeg, Polynomial.natDegree_X] at hle
    omega
  have hpowN : (AdjoinRoot.root palsMessageKeyPoly) ^ (2 ^ 32 - 1) = 1 := by
    have h := palsC_sq16_and_sq32.2
    have hsplit : AdjoinRoot.root palsMessageKeyPoly ^ (2 ^ 32) =
        AdjoinRoot.root palsMessageKeyPoly ^ (2 ^ 32 - 1) * AdjoinRoot.root palsMessageKeyPoly := by
      rw [← pow_succ, Nat.sub_add_cancel (by decide)]
    rw [hsplit] at h
    exact mul_right_cancel₀ hroot_ne (by simpa using h)
  have hmk_inj : ∀ a b : BitVec 32,
      AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 a) =
        AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 b) → a = b := by
    intro a b heq
    have hdvd : palsMessageKeyPoly ∣ polyOfBits32 (a ^^^ b) := by
      rw [polyOfBits32_xor, ← AdjoinRoot.mk_eq_zero, map_add, heq]
      calc
        AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 b) +
            AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 b)
          = 2 * AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 b) := by ring
        _ = 0 := by rw [two_eq_zero_adjoinRoot, zero_mul]
    have hzero : polyOfBits32 (a ^^^ b) = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      have hlt := natDegree_polyOfBits32_lt (a ^^^ b)
      omega
    have hxor0 : a ^^^ b = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hcoeff := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff i) hzero
      simp only [Polynomial.coeff_zero] at hcoeff
      unfold polyOfBits32 at hcoeff
      have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (ZMod 2)),
          (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp only [Finset.sum_insert ha, Polynomial.coeff_add, ih]
      rw [hcoeff_sum, Finset.sum_eq_single i] at hcoeff
      · simp only [BitVec.getLsbD_zero]
        cases hbi : (a ^^^ b).getLsbD i with
        | false => rfl
        | true => simp [hbi] at hcoeff
      · intro j _ hji
        split_ifs
        · simp [Polynomial.coeff_X_pow, hji.symm]
        · simp
      · intro hnot
        exact absurd (Finset.mem_range.mpr hi) hnot
    calc
      a = a ^^^ (b ^^^ b) := by simp
      _ = (a ^^^ b) ^^^ b := by simp [BitVec.xor_assoc]
      _ = b := by rw [hxor0]; simp
  have hnot_pow : ∀ q ∈ ({3, 5, 17, 257, 65537} : Finset ℕ),
      (AdjoinRoot.root palsMessageKeyPoly) ^ ((2 ^ 32 - 1) / q) ≠ 1 := by
    intro q hq h1
    have h1' : AdjoinRoot.mk palsMessageKeyPoly (polyOfBits32 1#32) = 1 := by
      rw [polyOfBits32_one, map_one]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by decide : (0x83e14435#32 : BitVec 32) ≠ 1#32)
        (hmk_inj _ _ (palsC_factor_pows.1.trans (h1.trans h1'.symm)))
    · exact (by decide : (0xbd33a020#32 : BitVec 32) ≠ 1#32)
        (hmk_inj _ _ (palsC_factor_pows.2.1.trans (h1.trans h1'.symm)))
    · exact (by decide : (0x90c7b4e6#32 : BitVec 32) ≠ 1#32)
        (hmk_inj _ _ (palsC_factor_pows.2.2.1.trans (h1.trans h1'.symm)))
    · exact (by decide : (0x2ecab17c#32 : BitVec 32) ≠ 1#32)
        (hmk_inj _ _ (palsC_factor_pows.2.2.2.1.trans (h1.trans h1'.symm)))
    · exact (by decide : (0x2a2458d3#32 : BitVec 32) ≠ 1#32)
        (hmk_inj _ _ (palsC_factor_pows.2.2.2.2.trans (h1.trans h1'.symm)))
  have hord : orderOf (AdjoinRoot.root palsMessageKeyPoly) = 2 ^ 32 - 1 := by
    have hdvd : orderOf (AdjoinRoot.root palsMessageKeyPoly) ∣ 2 ^ 32 - 1 :=
      orderOf_dvd_of_pow_eq_one hpowN
    by_contra hne
    have hpos_ord : 0 < orderOf (AdjoinRoot.root palsMessageKeyPoly) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 ^ 32 - 1, by decide, hpowN⟩)
    have hquot_gt : 1 < (2 ^ 32 - 1) / orderOf (AdjoinRoot.root palsMessageKeyPoly) := by
      have hlt : orderOf (AdjoinRoot.root palsMessageKeyPoly) < 2 ^ 32 - 1 :=
        lt_of_le_of_ne (Nat.le_of_dvd (by decide) hdvd) hne
      obtain ⟨k, hk⟩ := hdvd
      have hk_gt : 1 < k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp at hk
        · rcases eq_or_ne k 1 with rfl | hk1
          · omega
          · omega
      rw [hk, Nat.mul_div_cancel_left _ hpos_ord]
      exact hk_gt
    let q := ((2 ^ 32 - 1) / orderOf (AdjoinRoot.root palsMessageKeyPoly)).minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_dvd_quot : q ∣ (2 ^ 32 - 1) / orderOf (AdjoinRoot.root palsMessageKeyPoly) :=
      Nat.minFac_dvd _
    have hq_dvd_N : q ∣ 2 ^ 32 - 1 := hq_dvd_quot.trans (Nat.div_dvd_of_dvd hdvd)
    have hq_mem : q ∈ ({3, 5, 17, 257, 65537} : Finset ℕ) := by
      have hfac : 2 ^ 32 - 1 = 3 * (5 * (17 * (257 * 65537))) := by norm_num
      rw [hfac] at hq_dvd_N
      have hprime_eq : ∀ p : ℕ, Nat.Prime p → q ∣ p → q = p := fun p hp hd ↦
        (hp.eq_one_or_self_of_dvd q hd).resolve_left hq_prime.ne_one
      rcases hq_prime.dvd_mul.mp hq_dvd_N with h3 | hrest
      · simp [hprime_eq 3 (by norm_num) h3]
      · rcases hq_prime.dvd_mul.mp hrest with h5 | hrest
        · simp [hprime_eq 5 (by norm_num) h5]
        · rcases hq_prime.dvd_mul.mp hrest with h17 | hrest
          · simp [hprime_eq 17 (by norm_num) h17]
          · rcases hq_prime.dvd_mul.mp hrest with h257 | h65537
            · simp [hprime_eq 257 (by norm_num) h257]
            · simp [hprime_eq 65537 (by norm_num) h65537]
    have hord_dvd : orderOf (AdjoinRoot.root palsMessageKeyPoly) ∣ (2 ^ 32 - 1) / q := by
      obtain ⟨k, hk⟩ := hq_dvd_quot
      refine ⟨k, ?_⟩
      have hmul := Nat.mul_div_cancel' hdvd
      have hqpos : 0 < q := hq_prime.pos
      have hN : 2 ^ 32 - 1 = q * (orderOf (AdjoinRoot.root palsMessageKeyPoly) * k) := by
        calc
          2 ^ 32 - 1 = orderOf (AdjoinRoot.root palsMessageKeyPoly) * (q * k) := by
            rw [← hk, hmul]
          _ = q * (orderOf (AdjoinRoot.root palsMessageKeyPoly) * k) := by ring
      rw [hN, Nat.mul_div_cancel_left _ hqpos]
    exact hnot_pow q hq_mem (orderOf_dvd_iff_pow_eq_one.mp hord_dvd)
  refine ⟨hmon, hirr, by omega, ?_⟩
  rw [hdeg]
  exact IsPrimitiveRoot.iff_orderOf.mpr hord

/-- **Section V.B Message-Key LFSR Period**: for every nonzero 32-bit initial state, the PALS
message-key LFSR has exact minimal period `2 ^ 32 - 1 = 4294967295`. -/
theorem palsMessageKeyLFSR_minimalPeriod (s : Cslib.BitString 32) (hs : s ≠ fun _ ↦ false) :
    Function.minimalPeriod
      (Cslib.Crypto.PRG.LFSR.step (tapsOfPoly palsMessageKeyPoly))
      (List.ofFn (s ∘ Fin.cast palsMessageKeyPoly_natDegree)) =
      2 ^ 32 - 1 := by
  have hs' : (s ∘ Fin.cast palsMessageKeyPoly_natDegree) ≠ fun _ ↦ false := by
    intro h0
    apply hs
    funext i
    have := congrFun h0 (Fin.cast palsMessageKeyPoly_natDegree.symm i)
    simpa using this
  have h := lfsr_step_minimalPeriod palsMessageKeyPoly_isPrimitive
    (s ∘ Fin.cast palsMessageKeyPoly_natDegree) hs'
  simpa [palsMessageKeyPoly_natDegree] using h

/-- **Section V.B Changeover-Period Calculation**: drawing one 32-bit message key per second from
the 1-bit-per-clock degree-32 LFSR yields `(2 ^ 32 - 1) / 32 = 2 ^ 27 - 1 = 134217727` seconds,
which strictly exceeds `4.25` Julian years (`4.25 * 365.25 * 86400 = 134120000` seconds). -/
theorem palsMessageKey_years_bound :
    (2 ^ 32 - 1) / 32 = 2 ^ 27 - 1 ∧
      425 * (36525 * 864) < 100 * ((2 ^ 32 - 1) / 32) := by
  norm_num

end Papers.arxiv_1807_01115
