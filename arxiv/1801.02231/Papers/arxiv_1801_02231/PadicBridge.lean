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
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Papers.arxiv_1801_02231.LocalCriteria

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic

/-!
# The `ℚ_[p]` Splitting Bridge and Cubic `p`-adic Splitting

This module connects global prime splitting in $\mathcal{O}_K$ to factorization over the $p$-adic
field $\mathbb{Q}_p$:

1. **General $\mathbb{Q}_p$ factorization bridge**: for a defining monic polynomial
   $f \in \mathbb{Z}[X]$ of a number field $K$ irreducible over $\mathbb{Q}$, the number of prime
   ideals of $\mathcal{O}_K$ above $p$ equals the number of distinct monic irreducible factors of
   $f$ over $\mathbb{Q}_p$ (`ncard_primesOver_eq_ncard_monicIrreducibleFactors_padic`), with
   corollaries for existence of $\mathbb{Q}_p$-roots (`ncard_primesOver_ge_two_of_padic_root`) and
   irreducibility over $\mathbb{Q}_p$ (`ncard_primesOver_eq_one_of_irreducible_padic`).
2. **Cubic $\mathbb{Q}_p$ splitting characterization**: for a cubic number field defined by
   $X^3 - a X + b$, $r_p \ge 2$ iff $X^3 - a X + b$ has a root in $\mathbb{Q}_p$, and $r_p = 3$ iff
   it has a root in $\mathbb{Q}_p$ and $4 a^3 - 27 b^2$ is a square in $\mathbb{Q}_p$
   (`ncard_primesOver_cubic_iff_padic`).

## Main declarations

- `Papers.arxiv_1801_02231.ncard_primesOver_eq_ncard_monicIrreducibleFactors_padic`
- `Papers.arxiv_1801_02231.ncard_primesOver_ge_two_of_padic_root`
- `Papers.arxiv_1801_02231.ncard_primesOver_eq_one_of_irreducible_padic`
- `Papers.arxiv_1801_02231.ncard_primesOver_cubic_iff_padic`

## Source correspondence

- Local-global splitting bridge for Theorems 1.2–1.6 and Corollary 1.1 in `main.tex`
  (`arXiv:1801.02231v2`, Section 1).

## Formalization notes

None.
-/

public section

noncomputable section

open Ideal Polynomial Module NumberField TauCeti.NumberField UniqueFactorizationMonoid
open IsDedekindDomain
open scoped NumberField TensorProduct

namespace Papers.arxiv_1801_02231

section PadicSplittingBridge

/-- In a finite product of integral domains `∏ i : ι, R i`, the cardinality of the set of
idempotents `{x | x * x = x}` equals `2 ^ Fintype.card ι`. -/
private lemma card_idempotents_pi_domain {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)] :
    Nat.card {x : ∀ i, R i // x * x = x} = 2 ^ Fintype.card ι := by
  classical
  let e : {x : ∀ i, R i // x * x = x} ≃ (ι → Bool) :=
    { toFun := fun x i ↦ decide (x.1 i = 1)
      invFun := fun b ↦ ⟨fun i ↦ if b i then 1 else 0, by
        funext i; change (if b i then (1 : R i) else 0) * (if b i then 1 else 0) =
          if b i then 1 else 0
        cases b i <;> simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        funext i
        have hi : x i * x i = x i := congrFun hx i
        have hfac : x i * (x i - 1) = 0 := by linear_combination hi
        rcases mul_eq_zero.mp hfac with h0 | h1
        · simp [h0]
        · have h1' : x i = 1 := sub_eq_zero.mp h1
          simp [h1']
      right_inv := fun b ↦ by
        funext i
        change decide ((if b i then (1 : R i) else 0) = 1) = b i
        cases b i <;> simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]

/-- Any ring isomorphism between finite products of integral domains forces the index sets to
have equal cardinality. -/
private lemma card_eq_of_ringEquiv_pi_domain {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {R₁ : ι₁ → Type*} {R₂ : ι₂ → Type*}
    [∀ i, CommRing (R₁ i)] [∀ i, IsDomain (R₁ i)]
    [∀ j, CommRing (R₂ j)] [∀ j, IsDomain (R₂ j)]
    (e : (∀ i, R₁ i) ≃+* (∀ j, R₂ j)) :
    Fintype.card ι₁ = Fintype.card ι₂ := by
  let e_idem : {x : ∀ i, R₁ i // x * x = x} ≃ {y : ∀ j, R₂ j // y * y = y} :=
    { toFun := fun x ↦ ⟨e x.1, by rw [← map_mul, x.2]⟩
      invFun := fun y ↦ ⟨e.symm y.1, by rw [← map_mul, y.2]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  have h1 := Nat.card_congr e_idem
  rw [card_idempotents_pi_domain, card_idempotents_pi_domain] at h1
  exact Nat.pow_right_injective (by decide : 1 < 2) h1

/-- Every factor in `normalizedFactors` of a nonzero polynomial over a field is monic. -/
private lemma monic_of_mem_normalizedFactors_field {F : Type*} [Field F] [DecidableEq F]
    {p q : F[X]} (hp : p ≠ 0) (hq : q ∈ normalizedFactors p) : q.Monic :=
  ((Polynomial.mem_normalizedFactors_iff hp).mp hq).2.1

/-- Bridge between `(p : ℤ).primesOver (𝓞 K)` and places above `(primesEquiv.symm p)`. -/
private def primesOverNatEquivPlaces {K : Type*} [Field K] [NumberField K] (p : Nat.Primes) :
    (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 K) ≃
      {w : HeightOneSpectrum (𝓞 K) //
        w.asIdeal.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).asIdeal} := by
  let v : HeightOneSpectrum (𝓞 ℚ) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
  have hv_comap : ∀ P : Ideal (𝓞 K),
      P.LiesOver (Ideal.span {(p.1 : ℤ)}) ↔ P.LiesOver v.asIdeal := by
    intro P
    have heq_map : algebraMap ℤ (𝓞 K) = (algebraMap (𝓞 ℚ) (𝓞 K)).comp (algebraMap ℤ (𝓞 ℚ)) :=
      IsScalarTower.algebraMap_eq ℤ (𝓞 ℚ) (𝓞 K)
    have hbij : Function.Bijective (algebraMap ℤ (𝓞 ℚ)) :=
      ⟨Rat.int_algebraMap_injective (𝓞 ℚ), Rat.int_algebraMap_surjective (𝓞 ℚ)⟩
    have hv_span : v.asIdeal = (Ideal.span {(p.1 : ℤ)}).map (algebraMap ℤ (𝓞 ℚ)) := by
      have hgen : Rat.HeightOneSpectrum.natGenerator v = p.1 :=
        congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p)
      have h1 := Rat.HeightOneSpectrum.span_natGenerator v
      rw [hgen] at h1
      have he_eq : (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.toRingHom = algebraMap ℤ (𝓞 ℚ) :=
        RingHom.ext_int _ _
      rw [h1]
      have h2 : (Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) v.asIdeal).map
          (algebraMap ℤ (𝓞 ℚ)) =
          (Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).toRingHom v.asIdeal).map
          (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.toRingHom := by
        rw [← he_eq]; rfl
      rw [h2, Ideal.map_map]
      have hid : (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.toRingHom.comp
          (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).toRingHom = RingHom.id (𝓞 ℚ) := by
        ext y
        simp
      rw [hid, Ideal.map_id]
    constructor
    · intro hL
      refine ⟨?_⟩
      rw [Ideal.under_def, hv_span]
      have h1 : Ideal.span {(p.1 : ℤ)} = P.comap (algebraMap ℤ (𝓞 K)) := hL.over
      rw [h1, heq_map, ← Ideal.comap_comap]
      exact Ideal.map_comap_of_surjective (algebraMap ℤ (𝓞 ℚ)) hbij.2
        (P.comap (algebraMap (𝓞 ℚ) (𝓞 K)))
    · intro hL
      refine ⟨?_⟩
      have h1 : v.asIdeal = P.comap (algebraMap (𝓞 ℚ) (𝓞 K)) := hL.over
      rw [Ideal.under_def, heq_map, ← Ideal.comap_comap, ← h1, hv_span]
      exact ((Ideal.span {(p.1 : ℤ)}).comap_map_of_bijective (algebraMap ℤ (𝓞 ℚ)) hbij).symm
  exact
    { toFun := fun P ↦ ⟨⟨P.1, P.2.1, ne_bot_of_mem_primesOver p.2 P.2⟩, (hv_comap P.1).mp P.2.2⟩
      invFun := fun w ↦ ⟨w.1.asIdeal, w.1.isPrime, (hv_comap w.1.asIdeal).mpr w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }

/-- Ring isomorphism between `ℚ_[p]` and `((primesEquiv.symm p).adicCompletion ℚ)` using the
explicit adic-completion `ℚ`-algebra instance. -/
private def padicRingEquivAdicCompletion (p : ℕ) [Fact p.Prime] :
    ℚ_[p] ≃+*
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).adicCompletion ℚ := by
  let _ : Algebra ℚ (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
      ⟨p, Fact.out⟩).adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
  exact (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).toAlgEquiv.toRingEquiv

/-- Ring isomorphism `A ⊗[ℚ] K ≃+* B ⊗[ℚ] K` induced by a ring isomorphism `φ : A ≃+* B` between
arbitrary `ℚ`-algebras `A` and `B` (avoiding `Algebra.TensorProduct.congr` `IsScalarTower`
diamonds). -/
private def tensorRatRingEquiv {A B K : Type*} [CommRing A] [CommRing B] [CommRing K]
    [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ K] (φ : A ≃+* B) :
    A ⊗[ℚ] K ≃+* B ⊗[ℚ] K := by
  have hcommA : ∀ q : ℚ, φ (algebraMap ℚ A q) = algebraMap ℚ B q := fun q ↦ by
    have hsub : Subsingleton (ℚ →+* B) := inferInstance
    exact RingHom.congr_fun (hsub.elim (φ.toRingHom.comp (algebraMap ℚ A)) (algebraMap ℚ B)) q
  have hcommB : ∀ q : ℚ, φ.symm (algebraMap ℚ B q) = algebraMap ℚ A q := fun q ↦ by
    have hsub : Subsingleton (ℚ →+* A) := inferInstance
    exact RingHom.congr_fun (hsub.elim (φ.symm.toRingHom.comp (algebraMap ℚ B))
      (algebraMap ℚ A)) q
  let fwd : A ⊗[ℚ] K →ₐ[ℚ] B ⊗[ℚ] K :=
    Algebra.TensorProduct.lift
      ({ toRingHom := (Algebra.TensorProduct.includeLeftRingHom (R := ℚ) (A := B) (B := K)).comp
           φ.toRingHom
         commutes' := fun q ↦ by
           change (φ ((algebraMap ℚ A) q)) ⊗ₜ[ℚ] (1 : K) = algebraMap ℚ (B ⊗[ℚ] K) q
           rw [hcommA q]
           exact (Algebra.TensorProduct.includeLeft
             (R := ℚ) (S := ℚ) (A := B) (B := K)).commutes q })
      Algebra.TensorProduct.includeRight
      (fun _ _ ↦ .all _ _)
  let bwd : B ⊗[ℚ] K →ₐ[ℚ] A ⊗[ℚ] K :=
    Algebra.TensorProduct.lift
      ({ toRingHom := (Algebra.TensorProduct.includeLeftRingHom (R := ℚ) (A := A) (B := K)).comp
           φ.symm.toRingHom
         commutes' := fun q ↦ by
           change (φ.symm ((algebraMap ℚ B) q)) ⊗ₜ[ℚ] (1 : K) = algebraMap ℚ (A ⊗[ℚ] K) q
           rw [hcommB q]
           exact (Algebra.TensorProduct.includeLeft
             (R := ℚ) (S := ℚ) (A := A) (B := K)).commutes q })
      Algebra.TensorProduct.includeRight
      (fun _ _ ↦ .all _ _)
  have hfb : bwd.comp fwd = AlgHom.id ℚ (A ⊗[ℚ] K) := by
    ext x
    · simp [fwd, bwd]
    · simp [fwd, bwd]
  have hbf : fwd.comp bwd = AlgHom.id ℚ (B ⊗[ℚ] K) := by
    ext y
    · simp [fwd, bwd]
    · simp [fwd, bwd]
  exact RingEquiv.ofRingHom fwd.toRingHom bwd.toRingHom
    (congrArg AlgHom.toRingHom hbf) (congrArg AlgHom.toRingHom hfb)

/-- Composite ring isomorphism `ℚ_[p] ⊗[ℚ] K ≃+* ∏_{w ∣ v} K_w` via `TauCeti.semilocalEquiv`. -/
private def padicTensorSemilocalRingEquiv (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] :
    ℚ_[p] ⊗[ℚ] K ≃+*
      ((w : {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal}) →
        w.1.adicCompletion K) := by
  open scoped AdicCompletionExtension in
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩
  let _ : Algebra ℚ (v.adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  exact (@tensorRatRingEquiv ℚ_[p] (v.adicCompletion ℚ) K _ _ _ _
    (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v) _
    (padicRingEquivAdicCompletion p)).trans
    (v.adicCompletionSemilocalEquiv ℚ (𝓞 K) K).toRingEquiv

variable {K : Type*} [Field K] [NumberField K]

/-- **The `ℚ_[p]` splitting bridge**: if `f ∈ ℤ[X]` is a monic polynomial irreducible over `ℚ`
of degree `[K : ℚ]` with a root `θ ∈ 𝓞 K`, then the number of prime ideals of `𝓞 K` above `p`
equals the number of distinct monic irreducible factors of `f` over `ℚ_[p]`. -/
theorem ncard_primesOver_eq_ncard_monicIrreducibleFactors_padic {p : ℕ} [Fact p.Prime]
    {f : ℤ[X]} (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hdeg : f.natDegree = Module.finrank ℚ K) {θ : 𝓞 K} (hroot : aeval θ f = 0) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard =
      {q : ℚ_[p][X] | q.Monic ∧ Irreducible q ∧ q ∣ f.map (Int.castRingHom ℚ_[p])}.ncard := by
  classical
  have hp : p.Prime := Fact.out
  let pPrime : Nat.Primes := ⟨p, hp⟩
  let v : HeightOneSpectrum (𝓞 ℚ) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm pPrime
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (finite_primesOver_nat (K := K) hp).fintype
  let e_places := primesOverNatEquivPlaces (K := K) pPrime
  let : Fintype {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal} :=
    Fintype.ofEquiv _ e_places
  -- Step 1: Build `AdjoinRoot fp ≃+* ℚ_[p] ⊗[ℚ] K`.
  set fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  set fp : ℚ_[p][X] := f.map (Int.castRingHom ℚ_[p])
  have hfp_eq : fp = fQ.map (algebraMap ℚ ℚ_[p]) := by
    rw [Polynomial.map_map]; congr 1
  obtain ⟨hmin_rat, hprim_θ⟩ := minpoly_rat_and_adjoin_of_root hf hirr hdeg hroot
  let ψ : ℚ_[p][X] →ₐ[ℚ_[p]] ℚ_[p] ⊗[ℚ] K := Polynomial.aeval (1 ⊗ₜ[ℚ] (θ : K))
  have hψ_map : ∀ g : ℚ[X], ψ (g.map (algebraMap ℚ ℚ_[p])) = 1 ⊗ₜ[ℚ] aeval (θ : K) g := by
    intro g
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ => simp [h₁, h₂, TensorProduct.tmul_add]
    | monomial n c =>
        simp only [Polynomial.map_monomial, aeval_monomial, ψ, Algebra.TensorProduct.tmul_pow,
          one_pow]
        have h1 : (algebraMap ℚ_[p] (ℚ_[p] ⊗[ℚ] K)) ((algebraMap ℚ ℚ_[p]) c) =
            (c • (1 : ℚ_[p])) ⊗ₜ[ℚ] (1 : K) := by
          rw [Algebra.algebraMap_eq_smul_one]; rfl
        rw [h1, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          TensorProduct.smul_tmul, Algebra.smul_def]
  have hψ_fp : ψ fp = 0 := by
    have hmin_fQ : minpoly ℚ (θ : K) = fQ := hmin_rat
    rw [hfp_eq, hψ_map fQ, ← hmin_fQ, minpoly.aeval, TensorProduct.tmul_zero]
  let ψbar : AdjoinRoot fp →ₐ[ℚ_[p]] ℚ_[p] ⊗[ℚ] K :=
    AdjoinRoot.liftAlgHom fp (Algebra.ofId ℚ_[p] (ℚ_[p] ⊗[ℚ] K)) (1 ⊗ₜ[ℚ] (θ : K))
      (by simpa [ψ, Polynomial.aeval_def] using hψ_fp)
  have hmk_ψbar : ∀ q : ℚ_[p][X], ψbar (AdjoinRoot.mk fp q) = ψ q := by
    intro q
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply]
    congr 1
    apply Polynomial.algHom_ext
    simp [ψbar, ψ]
  have hψbar_surj : Function.Surjective ψbar := by
    intro z
    have hmem_range : z ∈ ψbar.range := by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => exact ψbar.range.add_mem hx hy
      | tmul a x =>
          have hx_mem : x ∈ Algebra.adjoin ℚ {(θ : K)} := by rw [hprim_θ]; trivial
          rw [Algebra.adjoin_singleton_eq_range_aeval] at hx_mem
          obtain ⟨g, rfl⟩ := hx_mem
          refine ⟨AdjoinRoot.mk fp (C a * g.map (algebraMap ℚ ℚ_[p])), ?_⟩
          change ψbar (AdjoinRoot.mk fp (C a * g.map (algebraMap ℚ ℚ_[p]))) =
            a ⊗ₜ[ℚ] aeval (θ : K) g
          rw [hmk_ψbar, map_mul, hψ_map g]
          have hCa : ψ (C a) = a ⊗ₜ[ℚ] 1 := by simp [ψ]
          rw [hCa, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    exact hmem_range
  have hfp_ne : fp ≠ 0 := (hf.map _).ne_zero
  let pbA := AdjoinRoot.powerBasis hfp_ne
  have hfinA : Module.finrank ℚ_[p] (AdjoinRoot fp) = Module.finrank ℚ K := by
    rw [pbA.finrank, AdjoinRoot.powerBasis_dim, hf.natDegree_map, hdeg]
  have hfinT : Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℚ] K) = Module.finrank ℚ K := by
    let bT := (Module.finBasis ℚ K).baseChange ℚ_[p]
    rw [Module.finrank_eq_card_basis bT, Fintype.card_fin]
  have : Module.Finite ℚ_[p] (AdjoinRoot fp) := Module.Finite.of_basis pbA.basis
  have : Module.Finite ℚ_[p] (ℚ_[p] ⊗[ℚ] K) :=
    Module.Finite.of_basis ((Module.finBasis ℚ K).baseChange ℚ_[p])
  have hψbar_bij : Function.Bijective ψbar :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ψbar.toLinearMap) (hfinA.trans hfinT.symm)).mpr hψbar_surj, hψbar_surj⟩
  let e_tens : AdjoinRoot fp ≃+* ℚ_[p] ⊗[ℚ] K :=
    (AlgEquiv.ofBijective ψbar hψbar_bij).toRingEquiv
  -- Step 2: Build `ℚ_[p] ⊗[ℚ] K ≃+* ∏_{w ∣ v} K_w`.
  let e_padic_semi := padicTensorSemilocalRingEquiv K p
  -- Step 3: Decompose `AdjoinRoot fp = ℚ_[p][X] ⧸ span {fp}` via CRT into a product of fields.
  have hfp_sep : fp.Separable := by
    rw [hfp_eq]; exact hirr.separable.map
  have hfp_sqf : Squarefree fp := hfp_sep.squarefree
  set S : Finset ℚ_[p][X] := (normalizedFactors fp).toFinset
  have hnodup : (normalizedFactors fp).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hfp_ne).mp hfp_sqf
  have hprod_S : ∏ q ∈ S, q = fp := by
    have hmon_S : (∏ q ∈ S, q).Monic :=
      Polynomial.monic_prod_of_monic S id fun q hq ↦
        monic_of_mem_normalizedFactors_field hfp_ne (Multiset.mem_toFinset.mp hq)
    have h2 : ∏ q ∈ S, q = (normalizedFactors fp).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hnodup]
    exact Polynomial.eq_of_monic_of_associated hmon_S (hf.map _)
      (h2 ▸ prod_normalizedFactors hfp_ne)
  have hcop_S : Pairwise fun q₁ q₂ : S ↦
      IsCoprime (Ideal.span ({q₁.1} : Set ℚ_[p][X])) (Ideal.span ({q₂.1} : Set ℚ_[p][X])) := by
    intro q₁ q₂ hne
    have hmem1 : q₁.1 ∈ normalizedFactors fp := Multiset.mem_toFinset.mp q₁.2
    have hmem2 : q₂.1 ∈ normalizedFactors fp := Multiset.mem_toFinset.mp q₂.2
    have hirr1 : Irreducible q₁.1 := irreducible_of_normalized_factor q₁.1 hmem1
    have hirr2 : Irreducible q₂.1 := irreducible_of_normalized_factor q₂.1 hmem2
    have hmon1 : q₁.1.Monic := monic_of_mem_normalizedFactors_field hfp_ne hmem1
    have hmon2 : q₂.1.Monic := monic_of_mem_normalizedFactors_field hfp_ne hmem2
    have hcop_poly : IsCoprime q₁.1 q₂.1 := by
      rw [hirr1.coprime_iff_not_dvd]
      intro hdvd
      exact hne (Subtype.ext (Polynomial.eq_of_monic_of_associated hmon1 hmon2
        (hirr1.associated_of_dvd hirr2 hdvd)))
    rw [Ideal.isCoprime_span_singleton_iff]
    exact hcop_poly
  have hspan_prod : ∀ T : Finset ℚ_[p][X],
      Ideal.span ({∏ q ∈ T, q} : Set ℚ_[p][X]) = ∏ q ∈ T, Ideal.span ({q} : Set ℚ_[p][X]) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [Ideal.one_eq_top]
    | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih,
          Ideal.span_singleton_mul_span_singleton]
  have hspan_fp : Ideal.span ({fp} : Set ℚ_[p][X]) =
      ⨅ q : S, Ideal.span ({q.1} : Set ℚ_[p][X]) := by
    rw [← hprod_S, hspan_prod S, ← Finset.prod_coe_sort S,
      Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun q₁ _ q₂ _ hne ↦ hcop_S hne)]
    ext x
    simp
  let e_crt : AdjoinRoot fp ≃+* ((q : S) → (ℚ_[p][X] ⧸ Ideal.span ({q.1} : Set ℚ_[p][X]))) :=
    (Ideal.quotientEquivAlgOfEq ℚ_[p] hspan_fp).toRingEquiv.trans
      (Ideal.quotientInfRingEquivPiQuotient
        (fun q : S ↦ Ideal.span ({q.1} : Set ℚ_[p][X])) hcop_S)
  have : ∀ q : S, IsDomain (ℚ_[p][X] ⧸ Ideal.span ({q.1} : Set ℚ_[p][X])) := by
    intro q
    have hirr_q : Irreducible q.1 :=
      irreducible_of_normalized_factor q.1 (Multiset.mem_toFinset.mp q.2)
    have : (Ideal.span ({q.1} : Set ℚ_[p][X])).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hirr_q
    let : Field (ℚ_[p][X] ⧸ Ideal.span ({q.1} : Set ℚ_[p][X])) := Ideal.Quotient.field _
    infer_instance
  let e_all := e_crt.symm.trans (e_tens.trans e_padic_semi)
  have hcard_eq := card_eq_of_ringEquiv_pi_domain e_all
  have hcard_places : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard =
      Fintype.card {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal} := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_congr e_places]
  have hS_set : (S : Set ℚ_[p][X]) =
      {q : ℚ_[p][X] | q.Monic ∧ Irreducible q ∧ q ∣ fp} := by
    ext q
    simp only [S, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_normalizedFactors_iff hfp_ne, Set.mem_ofPred_eq]
    tauto
  rw [hcard_places, ← hcard_eq, Fintype.card_coe, ← Set.ncard_coe_finset, hS_set]

/-- If a defining polynomial `f` of degree `≥ 2` has a root in `ℚ_[p]`, then `p` has at least `2`
distinct prime ideals in `𝓞 K`. -/
theorem ncard_primesOver_ge_two_of_padic_root {p : ℕ} [Fact p.Prime]
    {f : ℤ[X]} (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hdeg : f.natDegree = Module.finrank ℚ K) (hdeg2 : 2 ≤ f.natDegree)
    {θ : 𝓞 K} (hroot : aeval θ f = 0) (hr : ∃ r : ℚ_[p], aeval r f = 0) :
    2 ≤ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard := by
  classical
  rw [ncard_primesOver_eq_ncard_monicIrreducibleFactors_padic hf hirr hdeg hroot]
  obtain ⟨r, hr⟩ := hr
  set fp : ℚ_[p][X] := f.map (Int.castRingHom ℚ_[p])
  have hfp_ne : fp ≠ 0 := (hf.map _).ne_zero
  have hfp_sep : fp.Separable := by
    have : fp = (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[p]) := by
      rw [Polynomial.map_map]; congr 1
    rw [this]; exact hirr.separable.map
  have hroot_fp : fp.IsRoot r := by simpa [fp, Polynomial.aeval_def, Polynomial.eval_map] using hr
  obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hroot_fp
  have hg_ne : g ≠ 0 := fun h0 ↦ hfp_ne (by rw [hg, h0, mul_zero])
  have hg_deg : 1 ≤ g.natDegree := by
    have h1 := congrArg Polynomial.natDegree hg
    rw [hf.natDegree_map, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hg_ne,
      Polynomial.natDegree_X_sub_C] at h1
    omega
  have hg_not_unit : ¬ IsUnit g := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg_not_unit hg_ne
  have hq_mon : (normalize q).Monic := Polynomial.monic_normalize hq_irr.ne_zero
  have hq_norm_irr : Irreducible (normalize q) :=
    (normalize_associated q).symm.irreducible hq_irr
  have hq_norm_dvd : normalize q ∣ fp :=
    ((normalize_associated q).dvd.trans hq_dvd).trans ⟨X - C r, by rw [hg, mul_comm]⟩
  have hq_ne_lin : normalize q ≠ X - C r := by
    intro heq
    have hdvd_sq : (X - C r) * (X - C r) ∣ fp := by
      rw [hg]
      refine mul_dvd_mul_left (X - C r) ?_
      rw [← heq]
      exact (normalize_associated q).dvd.trans hq_dvd
    have hsqf := hfp_sep.squarefree (X - C r) hdvd_sq
    exact (Polynomial.irreducible_X_sub_C r).not_isUnit hsqf
  set M : Set ℚ_[p][X] := {u : ℚ_[p][X] | u.Monic ∧ Irreducible u ∧ u ∣ fp}
  have hM_fin : M.Finite := by
    have heq : M = ((normalizedFactors fp).toFinset : Set ℚ_[p][X]) := by
      ext u
      simp only [M, Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_normalizedFactors_iff hfp_ne]
      tauto
    rw [heq]
    exact Finset.finite_toSet _
  have hsub : ({X - C r, normalize q} : Set ℚ_[p][X]) ⊆ M := by
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨Polynomial.monic_X_sub_C r, Polynomial.irreducible_X_sub_C r, ⟨g, hg⟩⟩
    · exact ⟨hq_mon, hq_norm_irr, hq_norm_dvd⟩
  calc 2 = ({X - C r, normalize q} : Set ℚ_[p][X]).ncard := (Set.ncard_pair hq_ne_lin.symm).symm
    _ ≤ M.ncard := Set.ncard_le_ncard hsub hM_fin

/-- If a defining polynomial `f` is irreducible over `ℚ_[p]`, then `p` has a unique prime ideal in
`𝓞 K`. -/
theorem ncard_primesOver_eq_one_of_irreducible_padic {p : ℕ} [Fact p.Prime]
    {f : ℤ[X]} (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hdeg : f.natDegree = Module.finrank ℚ K) {θ : 𝓞 K} (hroot : aeval θ f = 0)
    (hirr_p : Irreducible (f.map (Int.castRingHom ℚ_[p]))) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1 := by
  rw [ncard_primesOver_eq_ncard_monicIrreducibleFactors_padic hf hirr hdeg hroot]
  set fp : ℚ_[p][X] := f.map (Int.castRingHom ℚ_[p])
  have heq : {q : ℚ_[p][X] | q.Monic ∧ Irreducible q ∧ q ∣ fp} = {fp} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hq_mon, hq_irr, hq_dvd⟩
      exact Polynomial.eq_of_monic_of_associated hq_mon (hf.map _)
        (hq_irr.associated_of_dvd hirr_p hq_dvd)
    · rintro rfl
      exact ⟨hf.map _, hirr_p, dvd_rfl⟩
  rw [heq, Set.ncard_singleton]

/-- **Cubic `ℚ_[p]` splitting characterization**: for a cubic number field `K` defined by an
irreducible polynomial `f(X) = X^3 - a X + b`,
- `p` has at least `2` prime ideals in `𝓞 K` iff `f` has a root in `ℚ_[p]`;
- `p` splits into `3` prime ideals in `𝓞 K` iff `f` has a root in `ℚ_[p]` and the discriminant
  `4 a^3 - 27 b^2` is a square in `ℚ_[p]`. -/
theorem ncard_primesOver_cubic_iff_padic {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (hdegK : Module.finrank ℚ K = 3)
    (hirr : Irreducible ((X ^ 3 - C a * X + C b : ℤ[X]).map (Int.castRingHom ℚ)))
    {θ : 𝓞 K} (hroot : aeval θ (X ^ 3 - C a * X + C b : ℤ[X]) = 0) :
    (2 ≤ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard ↔
      ∃ r : ℚ_[p], aeval r (X ^ 3 - C a * X + C b : ℤ[X]) = 0) ∧
    (((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 3 ↔
      (∃ r : ℚ_[p], aeval r (X ^ 3 - C a * X + C b : ℤ[X]) = 0) ∧
      IsSquare ((4 * a ^ 3 - 27 * b ^ 2 : ℤ) : ℚ_[p])) := by
  classical
  set f : ℤ[X] := X ^ 3 - C a * X + C b
  have hf_deg_3 : f.natDegree = 3 := by dsimp only [f]; compute_degree!
  have hf_mon : f.Monic := by dsimp only [f]; monicity!
  have hf_deg : f.natDegree = Module.finrank ℚ K := by rw [hf_deg_3, hdegK]
  set fp : ℚ_[p][X] := f.map (Int.castRingHom ℚ_[p])
  have hfp_ne : fp ≠ 0 := (hf_mon.map _).ne_zero
  have hfp_deg : fp.natDegree = 3 := by rw [hf_mon.natDegree_map, hf_deg_3]
  have hfp_sep : fp.Separable := by
    have : fp = (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[p]) := by
      rw [Polynomial.map_map]; congr 1
    rw [this]; exact hirr.separable.map
  have hfp_sqf : Squarefree fp := hfp_sep.squarefree
  have hfp_eq : fp = X ^ 3 - C (a : ℚ_[p]) * X + C (b : ℚ_[p]) := by simp [fp, f]
  have hroot_iff : ∀ r : ℚ_[p], aeval r f = 0 ↔ fp.IsRoot r := fun r ↦ by
    simp [fp, Polynomial.aeval_def, Polynomial.eval_map, Polynomial.IsRoot.def]
  have hpart1 : 2 ≤ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard ↔
      ∃ r : ℚ_[p], aeval r f = 0 := by
    constructor
    · intro hge2
      by_contra hno
      push Not at hno
      have hirr_p : Irreducible fp :=
        Polynomial.irreducible_of_degree_le_three_of_not_isRoot
          (by rw [hfp_deg]; decide) fun r hr ↦ hno r ((hroot_iff r).mpr hr)
      have h1 := ncard_primesOver_eq_one_of_irreducible_padic hf_mon hirr hf_deg hroot hirr_p
      omega
    · intro hr
      exact ncard_primesOver_ge_two_of_padic_root hf_mon hirr hf_deg (by omega) hroot hr
  refine ⟨hpart1, ?_⟩
  have hdisc_id : ∀ r : ℚ_[p], r ^ 3 - (a : ℚ_[p]) * r + (b : ℚ_[p]) = 0 →
      (3 * r ^ 2 - (a : ℚ_[p])) ^ 2 * (4 * (a : ℚ_[p]) - 3 * r ^ 2) =
        ((4 * a ^ 3 - 27 * b ^ 2 : ℤ) : ℚ_[p]) := by
    intro r hr
    push_cast
    linear_combination -(27 * (r ^ 3 - (a : ℚ_[p]) * r - (b : ℚ_[p]))) * hr
  have hfac_id : ∀ r : ℚ_[p], r ^ 3 - (a : ℚ_[p]) * r + (b : ℚ_[p]) = 0 →
      fp = (X - C r) * (X ^ 2 + C r * X + C (r ^ 2 - (a : ℚ_[p]))) := by
    intro r hr
    rw [hfp_eq]
    have h1 : (X - C r) * (X ^ 2 + C r * X + C (r ^ 2 - (a : ℚ_[p]))) =
        X ^ 3 - C (a : ℚ_[p]) * X + C (b : ℚ_[p]) -
        C (r ^ 3 - (a : ℚ_[p]) * r + (b : ℚ_[p])) := by
      simp only [map_add, map_sub, map_mul, map_pow]
      ring
    rw [h1, hr, map_zero, sub_zero]
  have hderiv_ne : ∀ r : ℚ_[p], r ^ 3 - (a : ℚ_[p]) * r + (b : ℚ_[p]) = 0 →
      3 * r ^ 2 - (a : ℚ_[p]) ≠ 0 := by
    intro r hr h0
    have hfac := hfac_id r hr
    have hqr : (X ^ 2 + C r * X + C (r ^ 2 - (a : ℚ_[p]))).IsRoot r := by
      simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      linear_combination h0
    have hdvd_sq : (X - C r) * (X - C r) ∣ fp := by
      rw [hfac]
      exact mul_dvd_mul_left _ (Polynomial.dvd_iff_isRoot.mpr hqr)
    exact (Polynomial.irreducible_X_sub_C r).not_isUnit (hfp_sqf _ hdvd_sq)
  have hnc_eq :=
    ncard_primesOver_eq_ncard_monicIrreducibleFactors_padic (p := p) hf_mon hirr hf_deg hroot
  have hM_eq : {q : ℚ_[p][X] | q.Monic ∧ Irreducible q ∧ q ∣ fp}.ncard =
      (normalizedFactors fp).toFinset.card := by
    have heq : {q : ℚ_[p][X] | q.Monic ∧ Irreducible q ∧ q ∣ fp} =
        ((normalizedFactors fp).toFinset : Set ℚ_[p][X]) := by
      ext q
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_normalizedFactors_iff hfp_ne]
      tauto
    rw [heq, Set.ncard_coe_finset]
  constructor
  · intro h3
    have hge2 : 2 ≤ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard := by omega
    obtain ⟨r, hr⟩ := hpart1.mp hge2
    have hr' : r ^ 3 - (a : ℚ_[p]) * r + (b : ℚ_[p]) = 0 := by simpa [f] using hr
    refine ⟨⟨r, hr⟩, ?_⟩
    set q : ℚ_[p][X] := X ^ 2 + C r * X + C (r ^ 2 - (a : ℚ_[p]))
    have hfac : fp = (X - C r) * q := hfac_id r hr'
    have hq_deg : q.natDegree = 2 := by dsimp only [q]; compute_degree!
    have hq_mon : q.Monic := by dsimp only [q]; monicity!
    have hq_not_irr : ¬ Irreducible q := by
      intro hq_irr
      have hnf : normalizedFactors fp = {X - C r, q} := by
        rw [hfac, normalizedFactors_mul (Polynomial.X_sub_C_ne_zero r) hq_mon.ne_zero,
          normalizedFactors_irreducible (Polynomial.irreducible_X_sub_C r),
          normalizedFactors_irreducible hq_irr,
          (Polynomial.monic_X_sub_C r).normalize_eq_self, hq_mon.normalize_eq_self]
        rfl
      have hle2 : (normalizedFactors fp).toFinset.card ≤ 2 := by
        rw [hnf]
        exact (Multiset.toFinset_card_le _).trans (by simp)
      have hcard3 : (normalizedFactors fp).toFinset.card = 3 := by
        simpa [fp, hM_eq] using hnc_eq.symm.trans h3
      omega
    have hex_s : ∃ s : ℚ_[p], q.IsRoot s := by
      by_contra hno
      push Not at hno
      exact hq_not_irr (Polynomial.irreducible_of_degree_le_three_of_not_isRoot
        (by rw [hq_deg]; decide) hno)
    obtain ⟨s, hs⟩ := hex_s
    simp only [q, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hs
    have hsq_quad : (2 * s + r) ^ 2 = 4 * (a : ℚ_[p]) - 3 * r ^ 2 := by linear_combination 4 * hs
    refine ⟨(3 * r ^ 2 - (a : ℚ_[p])) * (2 * s + r), ?_⟩
    rw [← hdisc_id r hr', ← hsq_quad]
    ring
  · rintro ⟨⟨r, hr⟩, ⟨d, hd⟩⟩
    have hr' : r ^ 3 - (a : ℚ_[p]) * r + (b : ℚ_[p]) = 0 := by simpa [f] using hr
    have hdn : 3 * r ^ 2 - (a : ℚ_[p]) ≠ 0 := hderiv_ne r hr'
    set u : ℚ_[p] := d / (3 * r ^ 2 - (a : ℚ_[p]))
    have hu_sq : u ^ 2 = 4 * (a : ℚ_[p]) - 3 * r ^ 2 := by
      have h1 : (3 * r ^ 2 - (a : ℚ_[p])) ^ 2 * u ^ 2 =
          (3 * r ^ 2 - (a : ℚ_[p])) ^ 2 * (4 * (a : ℚ_[p]) - 3 * r ^ 2) := by
        rw [hdisc_id r hr', hd, ← mul_pow, mul_div_cancel₀ _ hdn, sq]
      exact mul_left_cancel₀ (pow_ne_zero 2 hdn) h1
    let s₁ : ℚ_[p] := (-r + u) / 2
    let s₂ : ℚ_[p] := (-r - u) / 2
    have hfac3 : fp = (X - C r) * ((X - C s₁) * (X - C s₂)) := by
      rw [hfac_id r hr']
      congr 1
      have hsum : s₁ + s₂ = -r := by simp [s₁, s₂]; ring
      have hprod : s₁ * s₂ = r ^ 2 - (a : ℚ_[p]) := by
        have h4 : 4 * (s₁ * s₂) = 4 * (r ^ 2 - (a : ℚ_[p])) := by
          calc 4 * (s₁ * s₂) = (-r + u) * (-r - u) := by
                dsimp only [s₁, s₂]; ring
            _ = r ^ 2 - u ^ 2 := by ring
            _ = 4 * (r ^ 2 - (a : ℚ_[p])) := by linear_combination -hu_sq
        exact mul_left_cancel₀ (by norm_num : (4 : ℚ_[p]) ≠ 0) h4
      have heq : (X - C s₁) * (X - C s₂) = X ^ 2 - C (s₁ + s₂) * X + C (s₁ * s₂) := by
        simp only [map_add, map_mul]; ring
      rw [heq, hsum, hprod, map_neg]
      ring
    have hnf : normalizedFactors fp = {X - C r, X - C s₁, X - C s₂} := by
      rw [hfac3, normalizedFactors_mul (Polynomial.X_sub_C_ne_zero r)
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero s₁) (Polynomial.X_sub_C_ne_zero s₂)),
        normalizedFactors_mul (Polynomial.X_sub_C_ne_zero s₁) (Polynomial.X_sub_C_ne_zero s₂),
        normalizedFactors_irreducible (Polynomial.irreducible_X_sub_C r),
        normalizedFactors_irreducible (Polynomial.irreducible_X_sub_C s₁),
        normalizedFactors_irreducible (Polynomial.irreducible_X_sub_C s₂),
        (Polynomial.monic_X_sub_C r).normalize_eq_self,
        (Polynomial.monic_X_sub_C s₁).normalize_eq_self,
        (Polynomial.monic_X_sub_C s₂).normalize_eq_self]
      rfl
    have hnodup : (normalizedFactors fp).Nodup :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hfp_ne).mp hfp_sqf
    rw [hnc_eq, hM_eq, Multiset.toFinset_card_of_nodup hnodup, hnf]
    simp

end PadicSplittingBridge

end Papers.arxiv_1801_02231
