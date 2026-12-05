module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kayal, Chandan Saha, Sébastien
   Tavenas, "On the Size of Homogeneous and of Depth-Four Formulas with Low Individual Degree",
   toc-v014a016, DOI: https://doi.org/10.4086/toc.2018.v014a016. Original paper copyright (c)
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.toc_v014a016.Defs
public import Papers.toc_v014a016.Circuits
public import CslibFrontier.Computability.Circuit.Arithmetic.WordPolynomial
public import Papers.toc_v014a016.IMMProjection
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Foundations.Data.MvPolynomial.PartialDerivatives

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for Multi-r-ic Depth-Three Circuits (Section 6, Theorem 1.7, Corollary 1.8)

This module formalizes Section 6, Theorem 1.7, and Corollary 1.8 of Kayal, Saha, and Tavenas,
*On the Size of Homogeneous and of Depth-Four Formulas with Low Individual Degree*
(`toc-v014a016`, `doi:10.4086/toc.2018.v014a016`), together with the variable-injective projection
of `IMM_{n, d}` from the generic determinant `Det_M` used for both Corollary 1.8 and Corollary 1.5.

## Main definitions

* `Papers.toc_v014a016.skpSpace`, `Papers.toc_v014a016.skpComplexity`: the skewed partials
  subspace and complexity measure `dim(σ_Y(∂_Y^{=k} f))` (Section 6.1).
* `Papers.toc_v014a016.DepthThreeVar`, `Papers.toc_v014a016.depthThreeHardPoly`: the explicit
  multilinear polynomial family `f_{n, k}` of Lemma 6.3.
* `Papers.toc_v014a016.immABP`: the layered variable-distinct ABP computing `IMM_{n, d}`.

## Main results

* `Papers.toc_v014a016.skpComplexity_add_le`: **Proposition 6.1** (sub-additivity of `SkP_Y`).
* `Papers.toc_v014a016.skpComplexity_depthThree_le`: **Lemma 6.2** (`SkP_Y` upper bound for
  multi-`r`-ic `ΣΠΣ` circuits).
* `Papers.toc_v014a016.lemma_6_3`: **Lemma 6.3** (`SkP_Y(f_{n, k}) = n^(2k)`, small `ΠΣΠ`
  circuit, and `0`/`1`-restriction from `IMM_{n, 5k}`).
* `Papers.toc_v014a016.theorem_6_4`: **Theorem 6.4** (`s ≥ (1/k) * (n / (2 * e * r))^k`).
* `Papers.toc_v014a016.imm_is_injective_projection_det`: variable-injective projection from
  `(genericMatrix K M).det` to `imm K n d` for `M ≥ (d - 1) * n + 1`.
* `Papers.toc_v014a016.theorem_1_7`: **Theorem 1.7** (multi-`r`-ic `ΣΠΣ` lower bound for `IMM`).
* `Papers.toc_v014a016.corollary_1_8`: **Corollary 1.8** (`2^Ω(n/r)` multi-`r`-ic `ΣΠΣ` lower
  bound for `Det_n`).
-/

public section

namespace Papers.toc_v014a016

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial
open scoped Matrix

/-! ### Partial Derivative and Monomial Linear Independence Helpers -/

section PartialHelpers

variable {K σ : Type*}

/-- Partial derivatives commute on `MvPolynomial`. -/
theorem pderiv_comm_apply [CommSemiring K] (a b : σ) (f : MvPolynomial σ K) :
    pderiv a (pderiv b f) = pderiv b (pderiv a f) := by
  by_cases hab : a = b
  · subst hab; rfl
  · ext m
    simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne hab,
      Finsupp.single_eq_of_ne (Ne.symm hab), add_zero]
    rw [add_right_comm, mul_right_comm]

/-- A single partial derivative commutes with `iteratedPDeriv`. -/
theorem pderiv_iteratedPDeriv_comm [CommSemiring K] {k : ℕ} (a : σ) (α : Fin k → σ)
    (f : MvPolynomial σ K) :
    pderiv a (iteratedPDeriv α f) = iteratedPDeriv α (pderiv a f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedPDeriv_succ_apply, iteratedPDeriv_succ_apply, pderiv_comm_apply, ih]

/-- Separating out the `j`-th variable from `iteratedPDeriv`. -/
theorem iteratedPDeriv_succAbove [CommSemiring K] {k : ℕ} (j : Fin (k + 1))
    (α : Fin (k + 1) → σ) (f : MvPolynomial σ K) :
    iteratedPDeriv α f = pderiv (α j) (iteratedPDeriv (α ∘ j.succAbove) f) := by
  induction k generalizing f with
  | zero =>
    fin_cases j
    rw [iteratedPDeriv_succ_apply]
    rfl
  | succ k ih =>
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [iteratedPDeriv_succ_apply]
      rfl
    · rw [iteratedPDeriv_succ_apply, ih j' (Fin.tail α) f, pderiv_comm_apply]
      congr 1
      rw [iteratedPDeriv_succ_apply]
      have h0 : (α ∘ j'.succ.succAbove) 0 = α 0 := by simp
      have htail : Fin.tail (α ∘ j'.succ.succAbove) = Fin.tail α ∘ j'.succAbove := by
        ext t; simp [Fin.tail, Fin.succ_succAbove_succ]
      rw [h0, htail]

/-- Permuting the tuple of variables does not change `iteratedPDeriv`. -/
theorem iteratedPDeriv_comp_equiv [CommSemiring K] {k : ℕ} (e : Equiv.Perm (Fin k))
    (α : Fin k → σ) (f : MvPolynomial σ K) :
    iteratedPDeriv (α ∘ e) f = iteratedPDeriv α f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    let i₀ : Fin (k + 1) := e 0
    have hbij : ∀ j : Fin k, e j.succ ≠ i₀ := fun j h ↦ Fin.succ_ne_zero j (e.injective h)
    let fwd : Fin k → Fin k := fun j ↦ (Fin.exists_succAbove_eq (hbij j)).choose
    have hfwd : ∀ j : Fin k, i₀.succAbove (fwd j) = e j.succ := fun j ↦
      (Fin.exists_succAbove_eq (hbij j)).choose_spec
    have hfwd_inj : Function.Injective fwd := fun j₁ j₂ h ↦ by
      have h1 : e j₁.succ = e j₂.succ := by rw [← hfwd j₁, ← hfwd j₂, h]
      exact Fin.succ_injective _ (e.injective h1)
    let e' : Equiv.Perm (Fin k) :=
      Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp hfwd_inj)
    have htail : Fin.tail (α ∘ e) = (α ∘ i₀.succAbove) ∘ e' := by
      ext j
      simp only [Fin.tail, Function.comp_apply, e', Equiv.ofBijective_apply, hfwd j]
    rw [iteratedPDeriv_succ_apply, htail, ih e' (α ∘ i₀.succAbove) f]
    exact (iteratedPDeriv_succAbove i₀ α f).symm

/-- Differentiating a polynomial supported on `Y` keeps it supported on `Y`. -/
theorem pderiv_mem_supported [CommSemiring K] {Y : Set σ} {f : MvPolynomial σ K}
    (hf : f ∈ MvPolynomial.supported K Y) (v : σ) :
    pderiv v f ∈ MvPolynomial.supported K Y := by
  classical
  rw [MvPolynomial.mem_supported] at hf ⊢
  intro x hx
  obtain ⟨e, he, hxe⟩ := (MvPolynomial.mem_vars_iff_mem_support x).mp (Finset.mem_coe.mp hx)
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at he
  have hne : f.coeff (e + Finsupp.single v 1) ≠ 0 := by
    intro h0; simp [h0] at he
  have hx' : x ∈ (e + Finsupp.single v 1).support := by
    rw [Finsupp.mem_support_iff] at hxe ⊢
    rw [Finsupp.add_apply]
    omega
  exact hf (Finset.mem_coe.mpr ((MvPolynomial.mem_vars_iff_mem_support x).mpr
    ⟨e + Finsupp.single v 1, MvPolynomial.mem_support_iff.mpr hne, hx'⟩))

/-- Leibniz rule for the partial derivative of a finite product of polynomials. -/
theorem pderiv_finset_prod [CommSemiring K] {ι : Type*} [DecidableEq ι] (v : σ) (s : Finset ι)
    (g : ι → MvPolynomial σ K) :
    pderiv v (∏ i ∈ s, g i) = ∑ i ∈ s, (∏ j ∈ s.erase i, g j) * pderiv v (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
    ring

/-- If every monomial in `f` has total `B`-degree at most `1` and `v₁, v₂ ∈ B`, then
`pderiv v₁ (pderiv v₂ f) = 0`. -/
theorem pderiv_pderiv_eq_zero_of_finset_zDeg_le_one [CommSemiring K] {B : Finset σ}
    {f : MvPolynomial σ K} (hf : ∀ e ∈ f.support, (∑ v ∈ B, e v) ≤ 1)
    {v₁ v₂ : σ} (h1 : v₁ ∈ B) (h2 : v₂ ∈ B) :
    pderiv v₁ (pderiv v₂ f) = 0 := by
  classical
  ext m
  rw [coeff_pderiv, coeff_pderiv, AddMonoidAlgebra.coeff_zero]
  by_cases hcoeff : f.coeff (m + Finsupp.single v₁ 1 + Finsupp.single v₂ 1) = 0
  · simp [hcoeff]
  · exfalso
    have hmem : m + Finsupp.single v₁ 1 + Finsupp.single v₂ 1 ∈ f.support :=
      MvPolynomial.mem_support_iff.mpr hcoeff
    have hle1 := hf _ hmem
    have hsum : ∑ v ∈ B, (m + Finsupp.single v₁ 1 + Finsupp.single v₂ 1 : σ →₀ ℕ) v =
        (∑ v ∈ B, m v) + 1 + 1 := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
        Finset.sum_ite_eq, h1, h2, ↓reduceIte]
    omega

/-- Distinct monomials `monomial e 1` are linearly independent over any field `K`. -/
theorem linearIndependent_monomial_one [Field K] {ι : Type*} (e : ι → (σ →₀ ℕ))
    (he : Function.Injective e) :
    LinearIndependent K (fun i ↦ (MvPolynomial.monomial (e i) 1 : MvPolynomial σ K)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum i hi
  have hcoeff := congrArg (fun p : MvPolynomial σ K ↦ p.coeff (e i)) hsum
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
    MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · simpa using hcoeff
  · intro j _ hji
    have hne : e j ≠ e i := fun h ↦ hji (he h)
    simp [hne]
  · intro h; exact absurd hi h

/-- If a polynomial has zero partial derivative in variable `v` for all factors except one,
differentiating a product hits only that factor. -/
theorem pderiv_prod_unique [CommSemiring K] {ι : Type*} [DecidableEq ι] (v : σ) (s : Finset ι)
    (g : ι → MvPolynomial σ K) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hzero : ∀ j ∈ s, j ≠ i₀ → pderiv v (g j) = 0) :
    pderiv v (∏ i ∈ s, g i) = (∏ j ∈ s.erase i₀, g j) * pderiv v (g i₀) := by
  rw [pderiv_finset_prod]
  rw [Finset.sum_eq_single i₀]
  · intro j hj hne
    rw [hzero j hj hne, mul_zero]
  · intro h; exact absurd hi₀ h

/-- Differentiating a product `∏ i : Fin k, g i` along `α : Fin k → σ` when `pderiv (α i) (g j) = 0`
for all `j ≠ i` yields `∏ i, pderiv (α i) (g i)`. -/
theorem iteratedPDeriv_prod_disjoint [CommSemiring K] {k : ℕ}
    (α : Fin k → σ) (g : Fin k → MvPolynomial σ K)
    (hzero : ∀ i j : Fin k, j ≠ i → pderiv (α i) (g j) = 0) :
    iteratedPDeriv α (∏ i : Fin k, g i) = ∏ i : Fin k, pderiv (α i) (g i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedPDeriv_succ_apply, Fin.prod_univ_succ]
    have hinner : iteratedPDeriv (Fin.tail α) (g 0 * ∏ i : Fin k, g i.succ) =
        g 0 * iteratedPDeriv (Fin.tail α) (∏ i : Fin k, g i.succ) := by
      have haux : ∀ (m : ℕ) (β : Fin m → σ) (p q : MvPolynomial σ K),
          (∀ t, pderiv (β t) p = 0) →
          iteratedPDeriv β (p * q) = p * iteratedPDeriv β q := by
        intro m
        induction m with
        | zero => intro _ _ _ _; simp
        | succ m ihm =>
          intro β p q hp
          rw [iteratedPDeriv_succ_apply, ihm (Fin.tail β) p q (fun t ↦ hp t.succ),
            Derivation.leibniz, hp 0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
            iteratedPDeriv_succ_apply]
      exact haux k (Fin.tail α) (g 0) _ (fun t ↦ hzero t.succ 0 (Fin.succ_ne_zero t).symm)
    rw [hinner, ih (Fin.tail α) (fun i ↦ g i.succ)
      (fun i j hij ↦ hzero i.succ j.succ (fun h ↦ hij (Fin.succ_injective _ h)))]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hprod_zero :
        pderiv (α 0) (∏ i : Fin k, pderiv (Fin.tail α i) (g i.succ)) = 0 := by
      rw [pderiv_finset_prod]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [pderiv_comm_apply, hzero 0 i.succ (Fin.succ_ne_zero i), map_zero, mul_zero]
    rw [hprod_zero, mul_zero, zero_add, mul_comm]
    exact (Fin.prod_univ_succ fun i ↦ pderiv (α i) (g i)).symm

end PartialHelpers

/-! ### Section 6.1: Skewed Partials Complexity (`SkP_Y`) and Proposition 6.1 -/

section SkP

variable {K σ : Type*}

/-- The `K`-subspace `span_K(σ_Y(∂_Y^{=k} f))` of skewed `k`-th order `Y`-partial derivatives
(Section 6.1, Eq. (6.1)). -/
@[expose] noncomputable def skpSpace (K : Type*) [Field K] (Y : Set σ) (k : ℕ)
    (f : MvPolynomial σ K) : Submodule K (MvPolynomial σ K) :=
  Submodule.span K (Set.range fun α : Fin k → Y ↦ zeroOut K Y (iteratedPDeriv (fun t ↦ (α t).1) f))

/-- The skewed partials complexity `SkP_Y(k, f) = dim_K(σ_Y(∂_Y^{=k} f))` (Eq. (6.2)). -/
@[expose] noncomputable def skpComplexity (K : Type*) [Field K] (Y : Set σ) (k : ℕ)
    (f : MvPolynomial σ K) : ℕ :=
  Module.finrank K (skpSpace K Y k f)

/-- `skpSpace` is finite-dimensional whenever the variable type `σ` is finite. -/
theorem skpSpace_finite [Field K] [Finite σ] (Y : Set σ) (k : ℕ) (f : MvPolynomial σ K) :
    Module.Finite K (skpSpace K Y k f) :=
  Module.Finite.span_of_finite K (Set.finite_range _)

/-- The skewed partials space of `0` is `⊥`. -/
@[simp] theorem skpSpace_zero [Field K] (Y : Set σ) (k : ℕ) :
    skpSpace K Y k (0 : MvPolynomial σ K) = ⊥ := by
  rw [skpSpace, Submodule.span_eq_bot]
  rintro _ ⟨α, rfl⟩
  simp

/-- The skewed partials complexity of `0` is `0`. -/
@[simp] theorem skpComplexity_zero [Field K] (Y : Set σ) (k : ℕ) :
    skpComplexity K Y k (0 : MvPolynomial σ K) = 0 := by
  rw [skpComplexity, skpSpace_zero, finrank_bot]

/-- Scalar multiplication does not enlarge `skpSpace`. -/
theorem skpSpace_C_mul_le [Field K] (Y : Set σ) (k : ℕ) (c : K) (f : MvPolynomial σ K) :
    skpSpace K Y k (C c * f) ≤ skpSpace K Y k f := by
  rw [skpSpace, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  dsimp only
  have hsmul : C c * f = c • f := by rw [smul_eq_C_mul]
  rw [hsmul, map_smul, map_smul]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨α, rfl⟩)

/-- Sub-additivity of `skpSpace`. -/
theorem skpSpace_add_le [Field K] (Y : Set σ) (k : ℕ) (g h : MvPolynomial σ K) :
    skpSpace K Y k (g + h) ≤ skpSpace K Y k g ⊔ skpSpace K Y k h := by
  rw [skpSpace, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  dsimp only
  rw [map_add, map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨α, rfl⟩) (Submodule.subset_span ⟨α, rfl⟩)

/-- **Proposition 6.1**: sub-additivity of skewed partials complexity. -/
theorem skpComplexity_add_le [Field K] [Finite σ] (Y : Set σ) (k : ℕ) (g h : MvPolynomial σ K) :
    skpComplexity K Y k (g + h) ≤ skpComplexity K Y k g + skpComplexity K Y k h := by
  have : Module.Finite K (skpSpace K Y k g) := skpSpace_finite Y k g
  have : Module.Finite K (skpSpace K Y k h) := skpSpace_finite Y k h
  have hmono : Module.finrank K (skpSpace K Y k (g + h)) ≤
      Module.finrank K (skpSpace K Y k g ⊔ skpSpace K Y k h : Submodule K _) :=
    Submodule.finrank_mono (skpSpace_add_le Y k g h)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (skpSpace K Y k g) (skpSpace K Y k h)
  rw [skpComplexity, skpComplexity, skpComplexity]
  omega

/-- Sub-additivity of `skpComplexity` over finite sums. -/
theorem skpComplexity_sum_le [Field K] [Finite σ] {ι : Type*} (Y : Set σ) (k : ℕ)
    (s : Finset ι) (f : ι → MvPolynomial σ K) :
    skpComplexity K Y k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, skpComplexity K Y k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (skpComplexity_add_le Y k (f a) _).trans (Nat.add_le_add_left ih _)

end SkP

/-! ### Section 6.2: Upper Bound for Multi-r-ic Depth-Three Circuits (Lemma 6.2) -/

section Lemma62

variable {K σ : Type*}

/-- Equation (6.8): every `k`-th order `Y`-partial derivative of `(∏ j ∈ I, ℓ j) * Q` (where each
`ℓ j` is an affine form and `Q ∈ supported K Y`) lies in the span of products omitting at most `k`
factors multiplied by polynomials in `supported K Y`. -/
private theorem iteratedPDeriv_prod_affine_mul_mem_span [Field K] [Fintype σ] {ι : Type*}
    [DecidableEq ι] (Y : Set σ) (I : Finset ι) (ℓ : ι → AffineForm K σ) (k : ℕ)
    (α : Fin k → Y) {Q : MvPolynomial σ K} (hQ : Q ∈ MvPolynomial.supported K Y) :
    iteratedPDeriv (fun t ↦ (α t).1) ((∏ j ∈ I, (ℓ j).polynomial) * Q) ∈
      Submodule.span K { p : MvPolynomial σ K |
        ∃ R ∈ I.powerset, R.card ≤ k ∧ ∃ q ∈ MvPolynomial.supported K Y,
          p = (∏ j ∈ I \ R, (ℓ j).polynomial) * q } := by
  induction k with
  | zero =>
    simp only [iteratedPDeriv_zero, one_apply_eq_self]
    refine Submodule.subset_span ⟨∅, Finset.empty_mem_powerset I, by simp, Q, hQ, ?_⟩
    simp
  | succ k ih =>
    rw [iteratedPDeriv_succ_apply]
    have hprev := ih (Fin.tail α)
    have hmap : pderiv (α 0).1 (iteratedPDeriv (fun t ↦ (Fin.tail α t).1)
        ((∏ j ∈ I, (ℓ j).polynomial) * Q)) ∈
        Submodule.map (pderiv (α 0).1).toLinearMap
          (Submodule.span K { p : MvPolynomial σ K |
            ∃ R ∈ I.powerset, R.card ≤ k ∧ ∃ q ∈ MvPolynomial.supported K Y,
              p = (∏ j ∈ I \ R, (ℓ j).polynomial) * q }) :=
      Submodule.mem_map_of_mem hprev
    rw [Submodule.map_span] at hmap
    refine Submodule.span_le.mpr ?_ hmap
    rintro _ ⟨p, ⟨R, hR, hRcard, q, hq, rfl⟩, rfl⟩
    change pderiv (α 0).1 ((∏ j ∈ I \ R, (ℓ j).polynomial) * q) ∈ _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_finset_prod, Finset.mul_sum]
    refine Submodule.add_mem _ ?_ ?_
    · -- Derivative hits `q`
      refine Submodule.subset_span ⟨R, hR, Nat.le_succ_of_le hRcard, pderiv (α 0).1 q,
        pderiv_mem_supported hq (α 0).1, rfl⟩
    · -- Derivative hits one factor `ℓ j` with `j ∈ I \ R`
      refine Submodule.sum_mem _ fun j hj ↦ ?_
      have hjI : j ∈ I := (Finset.mem_sdiff.mp hj).1
      have hjR : j ∉ R := (Finset.mem_sdiff.mp hj).2
      rw [AffineForm.pderiv_polynomial]
      refine Submodule.subset_span
        ⟨insert j R, Finset.mem_powerset.mpr (Finset.insert_subset hjI (Finset.mem_powerset.mp hR)),
          by rw [Finset.card_insert_of_notMem hjR]; omega,
          C ((ℓ j).coeffs (α 0).1) * q,
          Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hq, ?_⟩
      rw [Finset.sdiff_insert]
      ring

/-- Equation (6.6): `SkP_Y` upper bound for a single product term of a multi-`r`-ic
`ΣΠΣ` circuit. -/
theorem skpComplexity_depthThreeTerm_le [Field K] [Fintype σ] {Y : Set σ} {Z : Finset σ}
    (hpart : ∀ v, v ∈ Y ↔ v ∉ Z) {r k : ℕ} (T : DepthThreeTerm K σ)
    (hT : ∀ z ∈ Z, T.formalDeg z ≤ r) :
    skpComplexity K Y k T.polynomial ≤ ∑ i ∈ Finset.range (k + 1), (Z.card * r).choose i := by
  classical
  let IZ : Finset (Fin T.fanIn) :=
    Finset.univ.filter fun j ↦ ∃ z ∈ Z, (T.factors j).coeffs z ≠ 0
  let IY : Finset (Fin T.fanIn) :=
    Finset.univ.filter fun j ↦ ¬ ∃ z ∈ Z, (T.factors j).coeffs z ≠ 0
  have hT_split : T.polynomial =
      (∏ j ∈ IZ, (T.factors j).polynomial) * (∏ j ∈ IY, (T.factors j).polynomial) := by
    rw [DepthThreeTerm.polynomial_eq,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun j : Fin T.fanIn ↦ ∃ z ∈ Z, (T.factors j).coeffs z ≠ 0)]
  have hQ_supp : (∏ j ∈ IY, (T.factors j).polynomial) ∈ MvPolynomial.supported K Y := by
    refine Subalgebra.prod_mem _ fun j hj ↦ ?_
    have hcoeff0 : ∀ z ∈ Z, (T.factors j).coeffs z = 0 := by
      intro z hz
      have hnot := (Finset.mem_filter.mp hj).2
      push Not at hnot
      exact hnot z hz
    have hsupp := AffineForm.polynomial_mem_supported_compl (Z := (Z : Set σ)) hcoeff0
    have hYc : (Z : Set σ)ᶜ = Y := by
      ext v; simp [hpart v]
    rwa [hYc] at hsupp
  have hIZ_card : IZ.card ≤ Z.card * r := by
    have h1 : IZ.card ≤ ∑ j ∈ IZ, ∑ z ∈ Z, (T.factors j).formalDeg z := by
      calc
        IZ.card = ∑ _j ∈ IZ, 1 := by simp
        _ ≤ ∑ j ∈ IZ, ∑ z ∈ Z, (T.factors j).formalDeg z := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨z, hz, hne⟩ := (Finset.mem_filter.mp hj).2
          have hdeg1 : (T.factors j).formalDeg z = 1 := AffineForm.formalDeg_eq_one hne
          calc
            1 = (T.factors j).formalDeg z := hdeg1.symm
            _ ≤ ∑ z' ∈ Z, (T.factors j).formalDeg z' :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hz
    calc
      IZ.card ≤ ∑ j ∈ IZ, ∑ z ∈ Z, (T.factors j).formalDeg z := h1
      _ = ∑ z ∈ Z, ∑ j ∈ IZ, (T.factors j).formalDeg z := Finset.sum_comm
      _ ≤ ∑ z ∈ Z, T.formalDeg z := Finset.sum_le_sum fun z _ ↦
          Finset.sum_le_sum_of_subset (Finset.subset_univ IZ)
      _ ≤ ∑ _z ∈ Z, r := Finset.sum_le_sum fun z hz ↦ hT z hz
      _ = Z.card * r := by simp
  -- Equation (6.7): `skpSpace` lies in the span of at most `∑_{i=0}^k choose IZ.card i` elements.
  let omitSets : Finset (Finset (Fin T.fanIn)) :=
    (Finset.range (k + 1)).biUnion fun i ↦ IZ.powersetCard i
  have hspan : skpSpace K Y k T.polynomial ≤
      Submodule.span K (Set.image (fun R ↦ ∏ j ∈ IZ \ R, zeroOut K Y (T.factors j).polynomial)
        (omitSets : Set (Finset (Fin T.fanIn)))) := by
    rw [skpSpace, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    rw [hT_split]
    have h68 := iteratedPDeriv_prod_affine_mul_mem_span Y IZ T.factors k α hQ_supp
    have hmap : zeroOut K Y (iteratedPDeriv (fun t ↦ (α t).1)
        ((∏ j ∈ IZ, (T.factors j).polynomial) * ∏ j ∈ IY, (T.factors j).polynomial)) ∈
        Submodule.map (zeroOut K Y).toLinearMap
          (Submodule.span K { p : MvPolynomial σ K |
            ∃ R ∈ IZ.powerset, R.card ≤ k ∧ ∃ q ∈ MvPolynomial.supported K Y,
              p = (∏ j ∈ IZ \ R, (T.factors j).polynomial) * q }) :=
      Submodule.mem_map_of_mem h68
    rw [Submodule.map_span] at hmap
    refine Submodule.span_le.mpr ?_ hmap
    rintro _ ⟨p, ⟨R, hR, hRcard, q, hq, rfl⟩, rfl⟩
    change zeroOut K Y ((∏ j ∈ IZ \ R, (T.factors j).polynomial) * q) ∈ _
    obtain ⟨c, hc⟩ := exists_C_zeroOut_of_supported hq
    rw [map_mul, map_prod, hc, mul_comm, ← smul_eq_C_mul]
    refine Submodule.smul_mem _ c (Submodule.subset_span ⟨R, ?_, rfl⟩)
    simp only [omitSets, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    exact ⟨R.card, Nat.lt_succ_of_le hRcard, Finset.mem_powerset.mp hR, rfl⟩
  have hfin : Module.Finite K (Submodule.span K
      (Set.image (fun R ↦ ∏ j ∈ IZ \ R, zeroOut K Y (T.factors j).polynomial)
        (omitSets : Set (Finset (Fin T.fanIn))))) :=
    Module.Finite.span_of_finite K ((Finset.finite_toSet omitSets).image _)
  have hcard_omit : omitSets.card ≤ ∑ i ∈ Finset.range (k + 1), IZ.card.choose i := by
    calc
      omitSets.card ≤ ∑ i ∈ Finset.range (k + 1), (IZ.powersetCard i).card := Finset.card_biUnion_le
      _ = ∑ i ∈ Finset.range (k + 1), IZ.card.choose i := by
        simp only [Finset.card_powersetCard]
  have hfinrank : skpComplexity K Y k T.polynomial ≤ omitSets.card := by
    rw [skpComplexity]
    calc
      Module.finrank K (skpSpace K Y k T.polynomial)
          ≤ Module.finrank K (Submodule.span K
              ((omitSets.image fun R ↦
                ∏ j ∈ IZ \ R, zeroOut K Y (T.factors j).polynomial) : Set (MvPolynomial σ K))) := by
            rw [Finset.coe_image]
            exact Submodule.finrank_mono hspan
      _ ≤ (omitSets.image fun R ↦
            ∏ j ∈ IZ \ R, zeroOut K Y (T.factors j).polynomial).card :=
            (finrank_span_le_card
              ((omitSets.image fun R ↦
                ∏ j ∈ IZ \ R, zeroOut K Y (T.factors j).polynomial) :
                  Set (MvPolynomial σ K))).trans_eq (by simp)
      _ ≤ omitSets.card := Finset.card_image_le
  exact hfinrank.trans (hcard_omit.trans
    (Finset.sum_le_sum fun i _ ↦ Nat.choose_le_choose i hIZ_card))

/-- **Lemma 6.2**: upper bound on the skewed partials complexity of any multi-`r`-ic `ΣΠΣ`
circuit. -/
theorem skpComplexity_depthThree_le [Field K] [Fintype σ] {Y : Set σ} {Z : Finset σ}
    (hpart : ∀ v, v ∈ Y ↔ v ∉ Z) {r k : ℕ} (C : DepthThreeCircuit K σ) (hC : C.IsMultiR r) :
    skpComplexity K Y k C.polynomial ≤
      C.topFanIn * ∑ i ∈ Finset.range (k + 1), (Z.card * r).choose i := by
  rw [DepthThreeCircuit.polynomial_eq]
  calc
    skpComplexity K Y k
        (∑ j : Fin C.topFanIn, MvPolynomial.C (C.outCoeff j) * (C.terms j).polynomial)
        ≤ ∑ j : Fin C.topFanIn,
            skpComplexity K Y k (MvPolynomial.C (C.outCoeff j) * (C.terms j).polynomial) :=
          skpComplexity_sum_le Y k Finset.univ _
    _ ≤ ∑ j : Fin C.topFanIn, skpComplexity K Y k (C.terms j).polynomial := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have : Module.Finite K (skpSpace K Y k (C.terms j).polynomial) :=
            skpSpace_finite Y k _
          exact Submodule.finrank_mono (skpSpace_C_mul_le Y k _ _)
    _ ≤ ∑ _j : Fin C.topFanIn, ∑ i ∈ Finset.range (k + 1), (Z.card * r).choose i := by
          refine Finset.sum_le_sum fun j _ ↦ skpComplexity_depthThreeTerm_le hpart (C.terms j) ?_
          intro z _
          exact (Finset.le_sup (f := fun i ↦ (C.terms i).formalDeg z) (Finset.mem_univ j)).trans
            (hC z)
    _ = C.topFanIn * ∑ i ∈ Finset.range (k + 1), (Z.card * r).choose i := by simp

end Lemma62

/-! ### Section 6.3: Explicit Multilinear Polynomial `f_{n, k}` (Lemma 6.3) -/

section Lemma63

variable {K : Type*}

/-- Variable set for the explicit polynomial `f_{n, k}` of Lemma 6.3:
`Sum.inl (i, a, b)` are the `y`-variables (`n^2 * k`) and `Sum.inr (i, a, t)` are the `z`-variables
(`2 * n * k`). -/
abbrev DepthThreeVar (n k : ℕ) : Type :=
  (Fin k × Fin n × Fin n) ⊕ (Fin k × Fin n × Fin 2)

/-- The `y`-variable set for `f_{n, k}`. -/
@[expose] def depthThreeY (n k : ℕ) : Set (DepthThreeVar n k) :=
  { v | v.isLeft }

/-- The `z`-variable finset for `f_{n, k}`. -/
@[expose] def depthThreeZ (n k : ℕ) : Finset (DepthThreeVar n k) :=
  Finset.univ.filter fun v ↦ v.isRight

/-- `depthThreeY` and `depthThreeZ` partition `DepthThreeVar n k`. -/
theorem depthThreeY_iff_notMem_Z (n k : ℕ) (v : DepthThreeVar n k) :
    v ∈ depthThreeY n k ↔ v ∉ depthThreeZ n k := by
  cases v <;> simp [depthThreeY, depthThreeZ]

/-- Total variable count `N = n^2 * k + 2 * n * k`. -/
theorem card_depthThreeVar (n k : ℕ) :
    Fintype.card (DepthThreeVar n k) = n ^ 2 * k + 2 * n * k := by
  simp only [DepthThreeVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Cardinality of the `z`-variable set is `2 * n * k`. -/
theorem card_depthThreeZ (n k : ℕ) :
    (depthThreeZ n k).card = 2 * n * k := by
  have h : depthThreeZ n k =
      Finset.univ.image (Sum.inr : Fin k × Fin n × Fin 2 → DepthThreeVar n k) := by
    ext v
    cases v <;> simp [depthThreeZ]
  rw [h, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

/-- The `i`-th cubic factor `g_i(y_i, z_i) = ∑_{a, b} y_{i, a, b} z_{i, a, 0} z_{i, b, 1}`
(Eq. (6.14)). -/
@[expose] noncomputable def depthThreeHardFactor (K : Type*) [CommSemiring K] (n k : ℕ)
    (i : Fin k) : MvPolynomial (DepthThreeVar n k) K :=
  ∑ a : Fin n, ∑ b : Fin n,
    X (Sum.inl (i, a, b)) * X (Sum.inr (i, a, 0)) * X (Sum.inr (i, b, 1))

/-- The explicit multilinear polynomial `f_{n, k} = ∏ i, g_i(y_i, z_i)` of Lemma 6.3
(Eq. (6.13)). -/
@[expose] noncomputable def depthThreeHardPoly (K : Type*) [CommSemiring K] (n k : ℕ) :
    MvPolynomial (DepthThreeVar n k) K :=
  ∏ i : Fin k, depthThreeHardFactor K n k i

/-- `f_{n, k}` is homogeneous of degree `3 * k`. -/
theorem isHomogeneous_depthThreeHardPoly [CommSemiring K] (n k : ℕ) :
    (depthThreeHardPoly K n k).IsHomogeneous (3 * k) := by
  rw [depthThreeHardPoly]
  have hprod : (∏ i : Fin k, depthThreeHardFactor K n k i).IsHomogeneous (∑ _i : Fin k, 3) := by
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ ↦
      MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ ↦ ?_
    have h1 := (MvPolynomial.isHomogeneous_X K (Sum.inl (i, a, b) : DepthThreeVar n k)).mul
      (MvPolynomial.isHomogeneous_X K (Sum.inr (i, a, 0) : DepthThreeVar n k))
    simpa using h1.mul (MvPolynomial.isHomogeneous_X K (Sum.inr (i, b, 1) : DepthThreeVar n k))
  simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hprod

/-- `f_{n, k}` is multilinear (individual degree at most `1` in every variable). -/
theorem isMultiScalarPoly_depthThreeHardPoly [CommSemiring K] (n k : ℕ) :
    ∀ v : DepthThreeVar n k, (depthThreeHardPoly K n k).degreeOf v ≤ 1 := by
  classical
  have hdegX : ∀ u w : DepthThreeVar n k,
      (X u : MvPolynomial (DepthThreeVar n k) K).degreeOf w ≤ if u = w then 1 else 0 := by
    intro u w
    rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
    intro e he
    rw [MvPolynomial.X] at he
    have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
    subst heq
    simp [Finsupp.single_apply]
  intro v
  rw [depthThreeHardPoly]
  refine (MvPolynomial.degreeOf_prod_le v _ _).trans ?_
  let i₀ : Fin k := match v with | Sum.inl (i, _, _) => i | Sum.inr (i, _, _) => i
  have hzero : ∀ i : Fin k, i ≠ i₀ → (depthThreeHardFactor K n k i).degreeOf v = 0 := by
    intro i hi
    apply Nat.eq_zero_of_le_zero
    refine (MvPolynomial.degreeOf_sum_le v _ _).trans (Finset.sup_le fun a _ ↦ ?_)
    refine (MvPolynomial.degreeOf_sum_le v _ _).trans (Finset.sup_le fun b _ ↦ ?_)
    refine (MvPolynomial.degreeOf_mul_le v _ _).trans ?_
    refine (Nat.add_le_add_right (MvPolynomial.degreeOf_mul_le v _ _) _).trans ?_
    have hne1 : (Sum.inl (i, a, b) : DepthThreeVar n k) ≠ v := by
      cases v with
      | inl p => intro h; exact hi (congrArg Prod.fst (Sum.inl.inj h))
      | inr _ => simp
    have hne2 : (Sum.inr (i, a, 0) : DepthThreeVar n k) ≠ v := by
      cases v with
      | inl _ => simp
      | inr p => intro h; exact hi (congrArg Prod.fst (Sum.inr.inj h))
    have hne3 : (Sum.inr (i, b, 1) : DepthThreeVar n k) ≠ v := by
      cases v with
      | inl _ => simp
      | inr p => intro h; exact hi (congrArg Prod.fst (Sum.inr.inj h))
    have h1 := hdegX (Sum.inl (i, a, b)) v
    have h2 := hdegX (Sum.inr (i, a, 0)) v
    have h3 := hdegX (Sum.inr (i, b, 1)) v
    simp only [hne1, hne2, hne3, ↓reduceIte] at h1 h2 h3
    omega
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ hzero i hi) (fun h ↦ absurd (Finset.mem_univ _) h)]
  refine (MvPolynomial.degreeOf_sum_le v _ _).trans (Finset.sup_le fun a _ ↦ ?_)
  refine (MvPolynomial.degreeOf_sum_le v _ _).trans (Finset.sup_le fun b _ ↦ ?_)
  refine (MvPolynomial.degreeOf_mul_le v _ _).trans ?_
  refine (Nat.add_le_add_right (MvPolynomial.degreeOf_mul_le v _ _) _).trans ?_
  have h1 := hdegX (Sum.inl (i₀, a, b)) v
  have h2 := hdegX (Sum.inr (i₀, a, 0)) v
  have h3 := hdegX (Sum.inr (i₀, b, 1)) v
  cases v with
  | inl p =>
    rcases p with ⟨i, a', b'⟩
    have h2' : (Sum.inr (i₀, a, 0) : DepthThreeVar n k) ≠ Sum.inl (i, a', b') := by simp
    have h3' : (Sum.inr (i₀, b, 1) : DepthThreeVar n k) ≠ Sum.inl (i, a', b') := by simp
    simp only [h2', h3', ↓reduceIte] at h2 h3
    split_ifs at h1 <;> omega
  | inr p =>
    rcases p with ⟨i, c, t⟩
    have h1' : (Sum.inl (i₀, a, b) : DepthThreeVar n k) ≠ Sum.inr (i, c, t) := by simp
    simp only [h1', ↓reduceIte] at h1
    by_cases ht : t = 0
    · subst ht
      have h3' : (Sum.inr (i₀, b, 1) : DepthThreeVar n k) ≠ Sum.inr (i, c, 0) := by simp
      simp only [h3', ↓reduceIte] at h3
      split_ifs at h2 <;> omega
    · have ht1 : t = 1 := Fin.ext (by
        have hlt := t.isLt
        have hne : t.val ≠ 0 := fun h ↦ ht (Fin.ext h)
        omega)
      subst ht1
      have h2' : (Sum.inr (i₀, a, 0) : DepthThreeVar n k) ≠ Sum.inr (i, c, 1) := by simp
      simp only [h2', ↓reduceIte] at h2
      split_ifs at h3 <;> omega

/-- `f_{n, k}` is computed by a multilinear `Π^{[k]} Σ^{[n^2]} Π^{[3]}` circuit of size
`1 + k + k * (4 * n^2)`. -/
theorem depthThreeHardPoly_piSigmaPi [CommSemiring K] (n k : ℕ) :
    ∃ C : PiSigmaPiCircuit K (DepthThreeVar n k),
      C.polynomial = depthThreeHardPoly K n k ∧
      C.IsMultiR 1 ∧
      C.topFanIn = k ∧
      (∀ i, C.middleFanIn i = n * n) ∧
      C.SupportAtMost 3 ∧
      C.size = 1 + k + k * (4 * (n * n)) := by
  classical
  let e := (finProdFinEquiv (m := n) (n := n)).symm
  let C : PiSigmaPiCircuit K (DepthThreeVar n k) :=
    { topFanIn := k
      middleFanIn := fun _ ↦ n * n
      coeff := fun _ _ ↦ 1
      exp := fun i j ↦
        let ⟨a, b⟩ := e j
        Finsupp.single (Sum.inl (i, a, b)) 1 +
        Finsupp.single (Sum.inr (i, a, 0)) 1 +
        Finsupp.single (Sum.inr (i, b, 1)) 1 }
  refine ⟨C, ?_, ?_, rfl, fun _ ↦ rfl, ?_, ?_⟩
  · -- Polynomial equality
    rw [PiSigmaPiCircuit.polynomial_eq, depthThreeHardPoly]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [depthThreeHardFactor, ← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [C, Equiv.apply_symm_apply]
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
  · -- Multilinearity (`IsMultiR 1`)
    intro v
    rw [PiSigmaPiCircuit.formalDeg_eq]
    let i₀ : Fin k := match v with | Sum.inl (i, _, _) => i | Sum.inr (i, _, _) => i
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sup_le_iff]
      intro j _
      simp only [C, Finsupp.add_apply]
      cases v with
      | inl p =>
        rcases p with ⟨i, a', b'⟩
        simp only [Finsupp.single_apply, reduceCtorEq, ↓reduceIte, add_zero]
        split_ifs <;> omega
      | inr p =>
        rcases p with ⟨i, c, t⟩
        simp only [Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add]
        fin_cases t <;> simp <;> split_ifs <;> omega
    · intro i _ hi
      apply Nat.eq_zero_of_le_zero
      rw [Finset.sup_le_iff]
      intro j _
      simp only [C, Finsupp.add_apply, Finsupp.single_apply]
      cases v with
      | inl p =>
        rcases p with ⟨i', a', b'⟩
        have hne : i ≠ i' := hi
        simp [hne]
      | inr p =>
        rcases p with ⟨i', c, t⟩
        have hne : i ≠ i' := hi
        simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- Support at most 3
    intro i j
    simp only [C]
    set s1 : DepthThreeVar n k →₀ ℕ := Finsupp.single (Sum.inl (i, (e j).1, (e j).2)) 1
    set s2 : DepthThreeVar n k →₀ ℕ := Finsupp.single (Sum.inr (i, (e j).1, 0)) 1
    set s3 : DepthThreeVar n k →₀ ℕ := Finsupp.single (Sum.inr (i, (e j).2, 1)) 1
    have h123 : (s1 + s2 + s3).support.card ≤ (s1 + s2).support.card + s3.support.card :=
      (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)
    have h12 : (s1 + s2).support.card ≤ s1.support.card + s2.support.card :=
      (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)
    have hc1 : s1.support.card ≤ 1 := by simp [s1]
    have hc2 : s2.support.card ≤ 1 := by simp [s2]
    have hc3 : s3.support.card ≤ 1 := by simp [s3]
    omega
  · -- Size calculation
    rw [PiSigmaPiCircuit.size_eq]
    have hexp_sum : ∀ (i : Fin k) (j : Fin (n * n)), (C.exp i j).sum (fun _ m ↦ m) = 3 := by
      intro i j
      simp only [C]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    simp only [C, hexp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring

/-- **Lemma 6.3 (complexity)**: `skpComplexity K (depthThreeY n k) k (depthThreeHardPoly K n k) =
n ^ (2 * k)` over any field `K`. -/
theorem skpComplexity_depthThreeHardPoly [Field K] (n k : ℕ) :
    skpComplexity K (depthThreeY n k) k (depthThreeHardPoly K n k) = n ^ (2 * k) := by
  classical
  -- Exponent vector of `∏ i, z_{i, a i, 0} * z_{i, b i, 1}`.
  let zExp : (Fin k → Fin n) × (Fin k → Fin n) → (DepthThreeVar n k →₀ ℕ) :=
    fun p ↦ ∑ i : Fin k,
      (Finsupp.single (Sum.inr (i, p.1 i, 0)) 1 + Finsupp.single (Sum.inr (i, p.2 i, 1)) 1)
  have hzExp_apply : ∀ (p : (Fin k → Fin n) × (Fin k → Fin n)) (i : Fin k) (c : Fin n),
      zExp p (Sum.inr (i, c, 0)) = (if c = p.1 i then 1 else 0) ∧
      zExp p (Sum.inr (i, c, 1)) = (if c = p.2 i then 1 else 0) := by
    intro p i c
    constructor <;> {
      change Finsupp.applyAddHom _ (∑ j : Fin k, _) = _
      rw [map_sum]
      rw [Finset.sum_eq_single i]
      · simp [Finsupp.single_apply, eq_comm]
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    }
  have hzExp_inj : Function.Injective zExp := by
    intro p₁ p₂ h
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · have hi := congrArg (fun f : DepthThreeVar n k →₀ ℕ ↦ f (Sum.inr (i, p₁.1 i, 0))) h
      rw [(hzExp_apply p₁ i (p₁.1 i)).1, (hzExp_apply p₂ i (p₁.1 i)).1] at hi
      simp only [↓reduceIte] at hi
      split_ifs at hi with heq
      exact heq
    · have hi := congrArg (fun f : DepthThreeVar n k →₀ ℕ ↦ f (Sum.inr (i, p₁.2 i, 1))) h
      rw [(hzExp_apply p₁ i (p₁.2 i)).2, (hzExp_apply p₂ i (p₁.2 i)).2] at hi
      simp only [↓reduceIte] at hi
      split_ifs at hi with heq
      exact heq
  have hprod_eq_mono : ∀ p : (Fin k → Fin n) × (Fin k → Fin n),
      (∏ i : Fin k, (X (Sum.inr (i, p.1 i, 0)) * X (Sum.inr (i, p.2 i, 1)) :
        MvPolynomial (DepthThreeVar n k) K)) = monomial (zExp p) 1 := by
    intro p
    have haux : ∀ s : Finset (Fin k),
        (∏ i ∈ s, (X (Sum.inr (i, p.1 i, 0)) * X (Sum.inr (i, p.2 i, 1)) :
          MvPolynomial (DepthThreeVar n k) K)) =
        monomial (∑ i ∈ s, (Finsupp.single (Sum.inr (i, p.1 i, 0)) 1 +
          Finsupp.single (Sum.inr (i, p.2 i, 1)) 1)) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
          one_mul, one_mul]
    exact haux Finset.univ
  have hpderiv_factor : ∀ (i j : Fin k) (a b : Fin n),
      pderiv (Sum.inl (i, a, b) : DepthThreeVar n k) (depthThreeHardFactor K n k j) =
        if j = i then X (Sum.inr (i, a, 0)) * X (Sum.inr (i, b, 1)) else 0 := by
    intro i j a b
    rw [depthThreeHardFactor, map_sum]
    simp_rw [map_sum]
    have hterm : ∀ a' b' : Fin n,
        pderiv (Sum.inl (i, a, b) : DepthThreeVar n k)
          (X (Sum.inl (j, a', b')) * X (Sum.inr (j, a', 0)) * X (Sum.inr (j, b', 1)) :
            MvPolynomial (DepthThreeVar n k) K) =
        if j = i ∧ a' = a ∧ b' = b then X (Sum.inr (i, a, 0)) * X (Sum.inr (i, b, 1)) else 0 := by
      intro a' b'
      rw [mul_assoc, Derivation.leibniz, Derivation.leibniz, pderiv_X, pderiv_X, pderiv_X]
      simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_zero,
        add_zero, Sum.inl.injEq, Prod.mk.injEq]
      split_ifs with h
      · rcases h with ⟨rfl, rfl, rfl⟩; simp
      · simp
    simp_rw [hterm]
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left rfl, Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ ↦ by simp [ha']
      · intro h; exact absurd (Finset.mem_univ a) h
    · rw [ite_eq_right hji]
      exact Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun b' _ ↦ by simp [hji]
  -- Exact evaluation on block-aligned tuples `α_p i = inl (i, p.1 i, p.2 i)`.
  have hderiv_aligned : ∀ p : (Fin k → Fin n) × (Fin k → Fin n),
      zeroOut K (depthThreeY n k)
        (iteratedPDeriv (fun i : Fin k ↦ (Sum.inl (i, p.1 i, p.2 i) : DepthThreeVar n k))
          (depthThreeHardPoly K n k)) = monomial (zExp p) 1 := by
    intro p
    rw [depthThreeHardPoly, iteratedPDeriv_prod_disjoint]
    · have hprod : (∏ i : Fin k, pderiv (Sum.inl (i, p.1 i, p.2 i))
          (depthThreeHardFactor K n k i)) =
          ∏ i : Fin k, (X (Sum.inr (i, p.1 i, 0)) * X (Sum.inr (i, p.2 i, 1)) :
            MvPolynomial (DepthThreeVar n k) K) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [hpderiv_factor, ite_eq_left rfl]
      rw [hprod, hprod_eq_mono, zeroOut_monomial_of_disjoint]
      intro v hv
      have hne0 : zExp p v ≠ 0 := Finsupp.mem_support_iff.mp hv
      cases v with
      | inl q =>
        exfalso
        apply hne0
        change Finsupp.applyAddHom (Sum.inl q) (∑ i : Fin k, _) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by simp
      | inr q => simp [depthThreeY]
    · intro i j hij
      rw [hpderiv_factor, ite_eq_right hij]
  -- Every generator in `skpSpace` is either `0` or one of the `monomial (zExp p) 1`.
  have hspace_eq : skpSpace K (depthThreeY n k) k (depthThreeHardPoly K n k) =
      Submodule.span K (Set.range fun p : (Fin k → Fin n) × (Fin k → Fin n) ↦
        (monomial (zExp p) 1 : MvPolynomial (DepthThreeVar n k) K)) := by
    apply le_antisymm
    · rw [skpSpace, Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      dsimp only
      -- Extract the `y`-coordinates `(block t, row t, col t)` of `α t`.
      have hleft : ∀ t : Fin k, ∃ i a b, (α t).1 = Sum.inl (i, a, b) := fun t ↦ by
        rcases h : (α t).1 with ⟨i, a, b⟩ | q
        · exact ⟨i, a, b, rfl⟩
        · have hm := (α t).2
          simp [depthThreeY, h] at hm
      let blk : Fin k → Fin k := fun t ↦ (hleft t).choose
      let row : Fin k → Fin n := fun t ↦ (hleft t).choose_spec.choose
      let col : Fin k → Fin n := fun t ↦ (hleft t).choose_spec.choose_spec.choose
      have hα_eq : ∀ t : Fin k, (α t).1 = Sum.inl (blk t, row t, col t) := fun t ↦
        (hleft t).choose_spec.choose_spec.choose_spec
      by_cases hinj : Function.Injective blk
      · -- `blk` is a permutation of `Fin k`; reorder `α` via `e = blk⁻¹`.
        let e : Equiv.Perm (Fin k) :=
          (Equiv.ofBijective blk (Finite.injective_iff_bijective.mp hinj)).symm
        have hcomp : (fun t ↦ (α t).1) ∘ e =
            fun i : Fin k ↦ Sum.inl (i, row (e i), col (e i)) := by
          ext i
          simp only [Function.comp_apply, hα_eq (e i)]
          have hblk : blk (e i) = i :=
            (Equiv.ofBijective blk (Finite.injective_iff_bijective.mp hinj)).apply_symm_apply i
          rw [hblk]
        rw [← iteratedPDeriv_comp_equiv e (fun t ↦ (α t).1), hcomp,
          hderiv_aligned (fun i ↦ row (e i), fun i ↦ col (e i))]
        exact Submodule.subset_span ⟨(fun i ↦ row (e i), fun i ↦ col (e i)), rfl⟩
      · -- Two indices hit the same block `i₀`: the derivative vanishes!
        rw [Function.Injective] at hinj
        push Not at hinj
        obtain ⟨t₁, t₂, hblk_eq, hne⟩ := hinj
        set i₀ : Fin k := blk t₁
        let Bi : Finset (DepthThreeVar n k) :=
          (Finset.univ : Finset (Fin n × Fin n)).image fun p ↦ Sum.inl (i₀, p.1, p.2)
        have hmemBi : ∀ a b, (Sum.inl (i₀, a, b) : DepthThreeVar n k) ∈ Bi := fun a b ↦
          Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
        have hfac_deg : ∀ (j : Fin k) (e : DepthThreeVar n k →₀ ℕ),
            e ∈ (depthThreeHardFactor K n k j).support →
            (∑ v ∈ Bi, e v) ≤ if j = i₀ then 1 else 0 := by
          intro j e he
          rw [depthThreeHardFactor] at he
          obtain ⟨a, _, hea⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
          obtain ⟨b, _, heb⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hea)
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
            mul_one, mul_one] at heb
          have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset heb)
          subst heq
          simp only [Finsupp.add_apply, Finset.sum_add_distrib]
          have h0_1 : ∑ v ∈ Bi, (Finsupp.single (Sum.inr (j, a, 0) : DepthThreeVar n k) 1) v = 0 :=
            Finset.sum_eq_zero fun v hv ↦ by
              obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
              simp
          have h0_2 : ∑ v ∈ Bi, (Finsupp.single (Sum.inr (j, b, 1) : DepthThreeVar n k) 1) v = 0 :=
            Finset.sum_eq_zero fun v hv ↦ by
              obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
              simp
          rw [h0_1, h0_2, add_zero, add_zero]
          by_cases hji : j = i₀
          · subst hji
            simp only [↓reduceIte, Finsupp.single_apply, Finset.sum_ite_eq, hmemBi a b]
            exact le_rfl
          · simp only [hji, ↓reduceIte]
            have hnot : (Sum.inl (j, a, b) : DepthThreeVar n k) ∉ Bi := by
              intro hmem
              obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem
              simp only [Sum.inl.injEq, Prod.mk.injEq] at hp
              exact hji hp.1.symm
            simp [Finsupp.single_apply, Finset.sum_ite_eq, hnot]
        have hzdeg_aux : ∀ (s : Finset (Fin k)) (e : DepthThreeVar n k →₀ ℕ),
            e ∈ (∏ j ∈ s, depthThreeHardFactor K n k j).support →
            (∑ v ∈ Bi, e v) ≤ if i₀ ∈ s then 1 else 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro e he
            rw [Finset.prod_empty, show (1 : MvPolynomial (DepthThreeVar n k) K) =
              monomial 0 1 from rfl] at he
            have he0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
            subst he0
            simp
          | insert j s hjs ihs =>
            intro e he
            rw [Finset.prod_insert hjs] at he
            obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ he)
            simp only [Finsupp.add_apply, Finset.sum_add_distrib]
            have h1 := hfac_deg j e₁ he₁
            have h2 := ihs e₂ he₂
            by_cases hji : j = i₀
            · subst hji
              simp only [↓reduceIte, Finset.mem_insert_self, hjs] at h1 h2 ⊢
              omega
            · simp only [hji, Ne.symm hji, ↓reduceIte, Finset.mem_insert, false_or] at h1 h2 ⊢
              omega
        have hzdeg : ∀ e ∈ (depthThreeHardPoly K n k).support, (∑ v ∈ Bi, e v) ≤ 1 := fun e he ↦ by
          have h := hzdeg_aux Finset.univ e he
          simpa using h
        -- Pull `t₁` and `t₂` to the front of `iteratedPDeriv`.
        cases k with
        | zero => exact t₁.elim0
        | succ k' =>
          cases k' with
          | zero =>
            fin_cases t₁; fin_cases t₂; exact absurd rfl hne
          | succ k'' =>
            rw [iteratedPDeriv_succAbove t₁]
            obtain ⟨t₂', ht₂'⟩ := Fin.exists_succAbove_eq hne.symm
            rw [iteratedPDeriv_succAbove t₂']
            simp only [Function.comp_apply, ht₂']
            have h1Bi : (α t₁).1 ∈ Bi := by rw [hα_eq t₁]; exact hmemBi (row t₁) (col t₁)
            have h2Bi : (α t₂).1 ∈ Bi := by
              rw [hα_eq t₂, ← hblk_eq]; exact hmemBi (row t₂) (col t₂)
            rw [pderiv_iteratedPDeriv_comm, pderiv_iteratedPDeriv_comm,
              pderiv_pderiv_eq_zero_of_finset_zDeg_le_one hzdeg h1Bi h2Bi,
              map_zero, map_zero]
            exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [← hderiv_aligned p]
      exact Submodule.subset_span
        ⟨fun i ↦ ⟨Sum.inl (i, p.1 i, p.2 i), by simp [depthThreeY]⟩, rfl⟩
  rw [skpComplexity, hspace_eq,
    finrank_span_eq_card (linearIndependent_monomial_one zExp hzExp_inj)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

/-- **Lemma 6.3 (moreover)**: `f_{n, k}` is a variable-injective `0`/`1`-restriction of
`IMM_{n, 5 * k}`. -/
theorem depthThreeHardPoly_imm_restriction [CommSemiring K] {n : ℕ} [NeZero n] (k : ℕ) :
    ∃ ρ : (Fin (5 * k) × Fin n × Fin n) → DepthThreeVar n k ⊕ Bool,
      (∀ u₁ u₂ v, ρ u₁ = Sum.inl v → ρ u₂ = Sum.inl v → u₁ = u₂) ∧
      projection (DepthFourCircuit.boolToConst K ρ) (imm K n (5 * k)) =
        depthThreeHardPoly K n k := by
  classical
  let ρ : (Fin (5 * k) × Fin n × Fin n) → DepthThreeVar n k ⊕ Bool := fun ⟨l, a, b⟩ ↦
    let i : Fin k := ⟨l.val / 5, by have := l.isLt; omega⟩
    match l.val % 5 with
    | 0 => Sum.inr (decide (a = 0))
    | 1 => if a = b then Sum.inl (Sum.inr (i, a, 0)) else Sum.inr false
    | 2 => Sum.inl (Sum.inl (i, a, b))
    | 3 => if a = b then Sum.inl (Sum.inr (i, a, 1)) else Sum.inr false
    | _ => Sum.inr (decide (b = 0))
  refine ⟨ρ, ?_, ?_⟩
  · -- Injectivity on surviving variables
    intro ⟨l₁, a₁, b₁⟩ ⟨l₂, a₂, b₂⟩ v h1 h2
    have hcase : ∀ (l : Fin (5 * k)) (a b : Fin n),
        ρ (l, a, b) = Sum.inl v →
        (l.val % 5 = 1 ∧ a = b ∧ v = Sum.inr (⟨l.val / 5, by omega⟩, a, 0)) ∨
        (l.val % 5 = 2 ∧ v = Sum.inl (⟨l.val / 5, by omega⟩, a, b)) ∨
        (l.val % 5 = 3 ∧ a = b ∧ v = Sum.inr (⟨l.val / 5, by omega⟩, a, 1)) := by
      intro l a b h
      simp only [ρ] at h
      have hmod : l.val % 5 < 5 := Nat.mod_lt _ (by omega)
      match hm : l.val % 5 with
      | 0 => rw [hm] at h; exact absurd h (by simp)
      | 1 =>
        rw [hm] at h
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte] at h
          left; exact ⟨rfl, rfl, (Sum.inl.inj h).symm⟩
        · simp only [hab, ↓reduceIte] at h
          exact absurd h (by simp)
      | 2 =>
        rw [hm] at h
        right; left; exact ⟨rfl, (Sum.inl.inj h).symm⟩
      | 3 =>
        rw [hm] at h
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte] at h
          right; right; exact ⟨rfl, rfl, (Sum.inl.inj h).symm⟩
        · simp only [hab, ↓reduceIte] at h
          exact absurd h (by simp)
      | 4 => rw [hm] at h; exact absurd h (by simp)
      | m + 5 => omega
    rcases hcase l₁ a₁ b₁ h1 with ⟨hm1, hab1, hv1⟩ | ⟨hm1, hv1⟩ | ⟨hm1, hab1, hv1⟩ <;>
      rcases hcase l₂ a₂ b₂ h2 with ⟨hm2, hab2, hv2⟩ | ⟨hm2, hv2⟩ | ⟨hm2, hab2, hv2⟩ <;>
      rw [hv1] at hv2 <;> simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq,
        reduceCtorEq] at hv2
    · rcases hv2 with ⟨hdiv, rfl, _⟩
      have hl : l₁ = l₂ := Fin.ext (by omega)
      subst hl; subst hab1; subst hab2; rfl
    · rcases hv2 with ⟨_, _, h01⟩; exact absurd h01 (by decide)
    · rcases hv2 with ⟨hdiv, rfl, rfl⟩
      have hl : l₁ = l₂ := Fin.ext (by omega)
      subst hl; rfl
    · rcases hv2 with ⟨_, _, h10⟩; exact absurd h10 (by decide)
    · rcases hv2 with ⟨hdiv, rfl, _⟩
      have hl : l₁ = l₂ := Fin.ext (by omega)
      subst hl; subst hab1; subst hab2; rfl
  · -- Matrix product evaluation by block factorization
    let φ := projection (DepthFourCircuit.boolToConst K ρ)
    let M : Fin (5 * k) → Matrix (Fin n) (Fin n) (MvPolynomial (DepthThreeVar n k) K) :=
      fun l ↦ φ.mapMatrix (immMatrix K n (5 * k) l)
    let B : Fin k → Matrix (Fin n) (Fin n) (MvPolynomial (DepthThreeVar n k) K) :=
      fun i ↦
        M ⟨5 * i.val, by omega⟩ * M ⟨5 * i.val + 1, by omega⟩ *
        M ⟨5 * i.val + 2, by omega⟩ * M ⟨5 * i.val + 3, by omega⟩ *
        M ⟨5 * i.val + 4, by omega⟩
    have hB_entry : ∀ (i : Fin k) (u v : Fin n),
        B i u v = if u = 0 ∧ v = 0 then depthThreeHardFactor K n k i else 0 := by
      intro i u v
      have hM0 : ∀ r c : Fin n, M ⟨5 * i.val, by omega⟩ r c = if r = 0 then 1 else 0 := by
        intro r c
        have hmod : (5 * i.val) % 5 = 0 := by omega
        simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, immMatrix, Matrix.of_apply,
          φ, projection_X, DepthFourCircuit.boolToConst_apply, ρ, hmod]
        by_cases hr0 : r = 0 <;> simp [hr0]
      have hM1 : ∀ r c : Fin n, M ⟨5 * i.val + 1, by omega⟩ r c =
          if r = c then X (Sum.inr (i, r, 0)) else 0 := by
        intro r c
        have hmod : (5 * i.val + 1) % 5 = 1 := by omega
        have hdiv : (5 * i.val + 1) / 5 = i.val := by omega
        simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, immMatrix, Matrix.of_apply,
          φ, projection_X, DepthFourCircuit.boolToConst_apply, ρ, hmod]
        split_ifs with hrc
        · simp [hdiv]
        · simp
      have hM2 : ∀ r c : Fin n, M ⟨5 * i.val + 2, by omega⟩ r c = X (Sum.inl (i, r, c)) := by
        intro r c
        have hmod : (5 * i.val + 2) % 5 = 2 := by omega
        have hdiv : (5 * i.val + 2) / 5 = i.val := by omega
        simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, immMatrix, Matrix.of_apply,
          φ, projection_X, DepthFourCircuit.boolToConst_apply, ρ, hmod]
        simp [hdiv]
      have hM3 : ∀ r c : Fin n, M ⟨5 * i.val + 3, by omega⟩ r c =
          if r = c then X (Sum.inr (i, r, 1)) else 0 := by
        intro r c
        have hmod : (5 * i.val + 3) % 5 = 3 := by omega
        have hdiv : (5 * i.val + 3) / 5 = i.val := by omega
        simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, immMatrix, Matrix.of_apply,
          φ, projection_X, DepthFourCircuit.boolToConst_apply, ρ, hmod]
        split_ifs with hrc
        · simp [hdiv]
        · simp
      have hM4 : ∀ r c : Fin n, M ⟨5 * i.val + 4, by omega⟩ r c = if c = 0 then 1 else 0 := by
        intro r c
        have hmod : (5 * i.val + 4) % 5 = 4 := by omega
        simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, immMatrix, Matrix.of_apply,
          φ, projection_X, DepthFourCircuit.boolToConst_apply, ρ, hmod]
        by_cases hc0 : c = 0 <;> simp [hc0]
      simp only [B, Matrix.mul_apply, hM0, hM1, hM2, hM3, hM4]
      by_cases huv : u = 0 ∧ v = 0
      · rcases huv with ⟨rfl, rfl⟩
        simp only [↓reduceIte, depthThreeHardFactor, one_mul, mul_one, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      · rw [ite_eq_right huv]
        rcases not_and_or.mp huv with hu | hv
        · simp [hu]
        · simp [hv]
    -- Show `(List.ofFn M).prod = (List.ofFn B).prod` by grouping into blocks of 5.
    have hprod_blocks : ∀ m (hm : m ≤ k),
        (List.ofFn fun l : Fin (5 * m) ↦ M ⟨l.val, by omega⟩).prod =
          (List.ofFn fun i : Fin m ↦ B ⟨i.val, by omega⟩).prod := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hlist : (List.ofFn fun l : Fin (5 * (m + 1)) ↦ M ⟨l.val, by omega⟩) =
            (List.ofFn fun l : Fin (5 * m) ↦ M ⟨l.val, by omega⟩) ++
              [M ⟨5 * m, by omega⟩, M ⟨5 * m + 1, by omega⟩, M ⟨5 * m + 2, by omega⟩,
               M ⟨5 * m + 3, by omega⟩, M ⟨5 * m + 4, by omega⟩] := by
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            rw [List.getElem_ofFn]
            by_cases hjm : j < 5 * m
            · rw [List.getElem_append_left (by simp [hjm]), List.getElem_ofFn]
            · rw [List.getElem_append_right (by simp; omega)]
              have hj_lt : j < 5 * (m + 1) := by rw [List.length_ofFn] at hj1; exact hj1
              have hcases : j = 5 * m ∨ j = 5 * m + 1 ∨ j = 5 * m + 2 ∨
                  j = 5 * m + 3 ∨ j = 5 * m + 4 := by omega
              rcases hcases with rfl | rfl | rfl | rfl | rfl <;> simp
        rw [hlist, List.prod_append, ih (Nat.le_of_succ_le hm), List.ofFn_succ', List.prod_concat]
        simp only [B, List.prod_cons, List.prod_nil, mul_one, mul_assoc, Fin.val_castSucc,
          Fin.val_last]
    -- Show `((List.ofFn B).prod) 0 0 = ∏ i, depthThreeHardFactor K n k i`.
    have hprod_B : ∀ m (hm : m ≤ k),
        ((List.ofFn fun i : Fin m ↦ B ⟨i.val, by omega⟩).prod) 0 0 =
          ∏ i : Fin m, depthThreeHardFactor K n k ⟨i.val, by omega⟩ := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [List.ofFn_succ', List.prod_concat, Matrix.mul_apply, Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [Finset.sum_eq_single (0 : Fin n)]
        · rw [ih (Nat.le_of_succ_le hm), hB_entry ⟨m, hm⟩ 0 0]
          simp
        · intro c _ hc
          rw [hB_entry ⟨m, hm⟩ c 0]
          simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
    change (φ.mapMatrix (List.ofFn (immMatrix K n (5 * k))).prod) 0 0 = depthThreeHardPoly K n k
    rw [map_list_prod, List.map_ofFn]
    have hM_eq : (List.ofFn (φ.mapMatrix ∘ immMatrix K n (5 * k))) =
        (List.ofFn fun l : Fin (5 * k) ↦ M ⟨l.val, l.isLt⟩) := rfl
    rw [hM_eq, hprod_blocks k le_rfl, hprod_B k le_rfl, depthThreeHardPoly]

/-- **Lemma 6.3** (combined statement): `f_{n, k}` is multilinear of degree `3 * k` on
`n^2 * k + 2 * n * k` variables, has `SkP_Y` complexity `n^(2 * k)`, is computed by a small
multilinear `ΠΣΠ` circuit, and is a variable-injective `0`/`1`-restriction of `IMM_{n, 5k}`. -/
theorem lemma_6_3 [Field K] {n : ℕ} [NeZero n] (k : ℕ) :
    Fintype.card (DepthThreeVar n k) = n ^ 2 * k + 2 * n * k ∧
    (depthThreeZ n k).card = 2 * n * k ∧
    (depthThreeHardPoly K n k).IsHomogeneous (3 * k) ∧
    (∀ v : DepthThreeVar n k, (depthThreeHardPoly K n k).degreeOf v ≤ 1) ∧
    skpComplexity K (depthThreeY n k) k (depthThreeHardPoly K n k) = n ^ (2 * k) ∧
    (∃ C : PiSigmaPiCircuit K (DepthThreeVar n k),
      C.polynomial = depthThreeHardPoly K n k ∧ C.IsMultiR 1 ∧
      C.topFanIn = k ∧ C.SupportAtMost 3 ∧ C.size = 1 + k + k * (4 * (n * n))) ∧
    (∃ ρ : (Fin (5 * k) × Fin n × Fin n) → DepthThreeVar n k ⊕ Bool,
      (∀ u₁ u₂ v, ρ u₁ = Sum.inl v → ρ u₂ = Sum.inl v → u₁ = u₂) ∧
      projection (DepthFourCircuit.boolToConst K ρ) (imm K n (5 * k)) =
        depthThreeHardPoly K n k) := by
  obtain ⟨C, hpoly, hmr, htop, _, hsupp, hsize⟩ := depthThreeHardPoly_piSigmaPi (K := K) n k
  exact ⟨card_depthThreeVar n k, card_depthThreeZ n k,
    isHomogeneous_depthThreeHardPoly n k, isMultiScalarPoly_depthThreeHardPoly n k,
    skpComplexity_depthThreeHardPoly n k, ⟨C, hpoly, hmr, htop, hsupp, hsize⟩,
    depthThreeHardPoly_imm_restriction k⟩

end Lemma63

/-! ### Section 6.4: Depth-Three Multi-r-ic Lower Bound (Theorem 6.4) -/

section Theorem64

variable {K : Type*}

/-- Binomial tail sum bound: for `1 ≤ k ≤ m`,
`∑_{i=0}^k choose m i ≤ (m * e / k)^k`. -/
theorem sum_choose_le_mul_exp_pow {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (∑ i ∈ Finset.range (k + 1), (m.choose i : ℝ)) ≤
      ((m : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hm_ge : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (m.choose i : ℝ) ≤ ((m : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ i / (i.factorial : ℝ)) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : (m.choose i : ℝ) * (i.factorial : ℝ) ≤ (m : ℝ) ^ i := by
      have hnat : m.choose i * i.factorial ≤ m ^ i := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow m i
      exact_mod_cast hnat
    have hdiv : (m.choose i : ℝ) ≤ (m : ℝ) ^ i / (i.factorial : ℝ) :=
      (le_div_iff₀ (by positivity)).mpr hch
    have hpow : (m : ℝ) ^ i ≤ ((m : ℝ) / (k : ℝ)) ^ k * (k : ℝ) ^ i := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) / (k : ℝ) := (one_le_div hk_pos).mpr hm_ge
      have h2 : ((m : ℝ) / (k : ℝ)) ^ i ≤ ((m : ℝ) / (k : ℝ)) ^ k :=
        pow_le_pow_right₀ h1 hik
      have h3 : (m : ℝ) ^ i = ((m : ℝ) / (k : ℝ)) ^ i * (k : ℝ) ^ i := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero i hk_pos.ne')]
      rw [h3]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    calc
      (m.choose i : ℝ) ≤ (m : ℝ) ^ i / (i.factorial : ℝ) := hdiv
      _ ≤ (((m : ℝ) / (k : ℝ)) ^ k * (k : ℝ) ^ i) / (i.factorial : ℝ) :=
        div_le_div_of_nonneg_right hpow (by positivity)
      _ = ((m : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ i / (i.factorial : ℝ)) := by ring
  calc
    (∑ i ∈ Finset.range (k + 1), (m.choose i : ℝ))
        ≤ ∑ i ∈ Finset.range (k + 1),
            ((m : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ i / (i.factorial : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = ((m : ℝ) / (k : ℝ)) ^ k * ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) := by
          rw [← Finset.mul_sum]
    _ ≤ ((m : ℝ) / (k : ℝ)) ^ k * Real.exp (k : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)
    _ = ((m : ℝ) / (k : ℝ)) ^ k * (Real.exp 1) ^ k := by
          rw [← Real.exp_nat_mul, mul_one]
    _ = ((m : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
          rw [← mul_pow]; congr 1; ring

/-- Strengthened **Theorem 6.4**: any multi-`r`-ic `ΣΠΣ` circuit computing `f_{n, k}` has top
fan-in at least `(n / (2 * e * r))^k` (and in particular at least `(1 / k) * (n / (2 * e * r))^k`
as stated in Eq. (6.17)). -/
theorem theorem_6_4_strong [Field K] {n k r : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (C : DepthThreeCircuit K (DepthThreeVar n k)) (hC : C.IsMultiR r)
    (hpoly : C.polynomial = depthThreeHardPoly K n k) :
    ((n : ℝ) / (2 * Real.exp 1 * (r : ℝ))) ^ k ≤ (C.topFanIn : ℝ) := by
  have hskp := skpComplexity_depthThree_le (depthThreeY_iff_notMem_Z n k) (r := r) (k := k) C hC
  rw [hpoly, skpComplexity_depthThreeHardPoly, card_depthThreeZ] at hskp
  have hreal : ((n : ℝ) ^ (2 * k)) ≤
      (C.topFanIn : ℝ) * ∑ i ∈ Finset.range (k + 1), ((2 * n * k * r).choose i : ℝ) := by
    exact_mod_cast hskp
  have hkm : k ≤ 2 * n * k * r := by
    have h1 : 1 ≤ 2 * n * r := by nlinarith
    calc k = k * 1 := (mul_one k).symm
      _ ≤ k * (2 * n * r) := Nat.mul_le_mul_left k h1
      _ = 2 * n * k * r := by ring
  have htail := sum_choose_le_mul_exp_pow hk hkm
  have hsimp : ((2 * n * k * r : ℕ) : ℝ) * Real.exp 1 / (k : ℝ) =
      2 * Real.exp 1 * (r : ℝ) * (n : ℝ) := by
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hk0]
  rw [hsimp] at htail
  have hbound : (n : ℝ) ^ (2 * k) ≤ (C.topFanIn : ℝ) * (2 * Real.exp 1 * (r : ℝ) * (n : ℝ)) ^ k :=
    hreal.trans (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _))
  have hden_pos : (0 : ℝ) < (2 * Real.exp 1 * (r : ℝ) * (n : ℝ)) ^ k := by positivity
  rw [show (n : ℝ) / (2 * Real.exp 1 * (r : ℝ)) =
      (n : ℝ) ^ 2 / (2 * Real.exp 1 * (r : ℝ) * (n : ℝ)) by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0]]
  rw [div_pow, ← pow_mul, div_le_iff₀ hden_pos]
  simpa [mul_comm] using hbound

/-- **Theorem 6.4** (verbatim Eq. (6.17)): any multi-`r`-ic `ΣΠΣ` circuit computing `f_{n, k}`
(of degree `d = 3 * k`) has top fan-in at least `(3 / d) * (n / (2 * e * r))^(d / 3)`. -/
theorem theorem_6_4 [Field K] {n k r : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (C : DepthThreeCircuit K (DepthThreeVar n k)) (hC : C.IsMultiR r)
    (hpoly : C.polynomial = depthThreeHardPoly K n k) :
    (3 / ((3 * k : ℕ) : ℝ)) * ((n : ℝ) / (2 * Real.exp 1 * (r : ℝ))) ^ k ≤ (C.topFanIn : ℝ) := by
  have hstrong := theorem_6_4_strong hn hk hr C hC hpoly
  have hcoeff : 3 / ((3 * k : ℕ) : ℝ) ≤ 1 := by
    push_cast
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [div_le_one (by positivity)]
    linarith
  calc
    (3 / ((3 * k : ℕ) : ℝ)) * ((n : ℝ) / (2 * Real.exp 1 * (r : ℝ))) ^ k
        ≤ 1 * ((n : ℝ) / (2 * Real.exp 1 * (r : ℝ))) ^ k :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = ((n : ℝ) / (2 * Real.exp 1 * (r : ℝ))) ^ k := one_mul _
    _ ≤ (C.topFanIn : ℝ) := hstrong

end Theorem64

/-! ### Theorem 1.7 and Corollary 1.8 -/

section Theorem17Cor18

variable {K : Type*}

/-- **Theorem 1.7**: any multi-`r`-ic depth-three (`ΣΠΣ`) circuit computing `IMM_{n, d}`
(with `1 ≤ n`, `5 ≤ d`, `1 ≤ r`) has top fan-in (and hence size) at least
`(n / (2 * e * r))^(d / 5)`. -/
theorem theorem_1_7 [Field K] {n d r : ℕ} [NeZero n] (hd : 5 ≤ d) (hr : 1 ≤ r)
    (C : DepthThreeCircuit K (Fin d × Fin n × Fin n)) (hC : C.IsMultiR r)
    (hpoly : C.polynomial = imm K n d) :
    ((n : ℝ) / (2 * Real.exp 1 * (r : ℝ))) ^ (d / 5) ≤ (C.topFanIn : ℝ) := by
  classical
  set k : ℕ := d / 5
  have hk : 1 ≤ k := by omega
  have h5k : 5 * k ≤ d := by omega
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨ρ₁, hinj₁, himm₁⟩ := imm_restrict_le (K := K) (n := n) h5k
  obtain ⟨ρ₂, hinj₂, himm₂⟩ := depthThreeHardPoly_imm_restriction (K := K) (n := n) k
  have hbool : ∀ {α β : Type} {ρ : α → β ⊕ Bool},
      (∀ u₁ u₂ v, ρ u₁ = Sum.inl v → ρ u₂ = Sum.inl v → u₁ = u₂) →
      ∀ u₁ u₂ v,
        DepthFourCircuit.boolToConst K ρ u₁ = Sum.inl v →
        DepthFourCircuit.boolToConst K ρ u₂ = Sum.inl v → u₁ = u₂ := by
    intro α β ρ hinj u₁ u₂ v h1 h2
    rw [DepthFourCircuit.boolToConst_eq_inl_iff] at h1 h2
    exact hinj u₁ u₂ v h1 h2
  let C₁ := C.restrict (DepthFourCircuit.boolToConst K ρ₁)
  have hC₁_mr : C₁.IsMultiR r := hC.restrict (hbool hinj₁)
  have hC₁_poly : C₁.polynomial = imm K n (5 * k) := by
    rw [DepthThreeCircuit.polynomial_restrict, hpoly, himm₁]
  let C₂ := C₁.restrict (DepthFourCircuit.boolToConst K ρ₂)
  have hC₂_mr : C₂.IsMultiR r := hC₁_mr.restrict (hbool hinj₂)
  have hC₂_poly : C₂.polynomial = depthThreeHardPoly K n k := by
    rw [DepthThreeCircuit.polynomial_restrict, hC₁_poly, himm₂]
  have hlb := theorem_6_4_strong hn hk hr C₂ hC₂_mr hC₂_poly
  simpa [C₂, C₁, DepthThreeCircuit.topFanIn_restrict] using hlb

/-- **Corollary 1.8**: any multi-`r`-ic depth-three (`ΣΠΣ`) circuit computing the `n × n`
determinant `Det_n` (for any `1 ≤ n`, `1 ≤ r`) has top fan-in (and hence size) at least
`2 ^ (n / (55 * r)) = 2 ^ Ω(n / r)`. -/
theorem corollary_1_8 [Field K] {n r : ℕ} (_hn : 1 ≤ n) (hr : 1 ≤ r)
    (C : DepthThreeCircuit K (Fin (n * n))) (hC : C.IsMultiR r)
    (hpoly : C.polynomial = (genericMatrix K n).det) :
    (2 : ℝ) ^ (n / (55 * r)) ≤ (C.topFanIn : ℝ) := by
  classical
  by_cases hbig : 55 * r ≤ n
  · set m : ℕ := 11 * r
    set d : ℕ := n / m
    have hm_pos : 0 < m := by omega
    have : NeZero m := ⟨by omega⟩
    have hd5 : 5 ≤ d := by
      have : 5 * m ≤ n := by omega
      exact (Nat.le_div_iff_mul_le hm_pos).mpr this
    have hM : (d - 1) * m + 1 ≤ n := by
      have hdm : d * m ≤ n := Nat.div_mul_le_self n m
      have h1 : (d - 1) * m + m = d * m := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
    obtain ⟨ρ, hinj, hdet_imm⟩ := imm_is_injective_projection_det (K := K) (n := m) (d := d)
      (M := n) (by omega) hM
    let C' := C.restrict ρ
    have hC'_mr : C'.IsMultiR r := hC.restrict hinj
    have hC'_poly : C'.polynomial = imm K m d := by
      rw [DepthThreeCircuit.polynomial_restrict, hpoly, hdet_imm]
    have hlb := theorem_1_7 hd5 hr C' hC'_mr hC'_poly
    have hbase : (2 : ℝ) ≤ (m : ℝ) / (2 * Real.exp 1 * (r : ℝ)) := by
      have he : Real.exp 1 < 2.72 := by
        have := Real.exp_one_lt_d9
        linarith
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      rw [le_div_iff₀ (by positivity)]
      have hm_cast : (m : ℝ) = 11 * (r : ℝ) := by simp [m]
      rw [hm_cast]
      nlinarith
    have hdiv_eq : d / 5 = n / (55 * r) := by
      rw [Nat.div_div_eq_div_mul]
      congr 1; simp [m]; ring
    calc
      (2 : ℝ) ^ (n / (55 * r)) = (2 : ℝ) ^ (d / 5) := by rw [hdiv_eq]
      _ ≤ ((m : ℝ) / (2 * Real.exp 1 * (r : ℝ))) ^ (d / 5) :=
        pow_le_pow_left₀ (by positivity) hbase (d / 5)
      _ ≤ (C'.topFanIn : ℝ) := hlb
      _ = (C.topFanIn : ℝ) := rfl
  · have hq0 : n / (55 * r) = 0 := Nat.div_eq_of_lt (by omega)
    rw [hq0, pow_zero]
    have hne : C.topFanIn ≠ 0 := by
      intro h0
      have hp0 : C.polynomial = 0 := by
        rw [DepthThreeCircuit.polynomial_eq]
        have : IsEmpty (Fin C.topFanIn) := by rw [h0]; infer_instance
        exact Fintype.sum_empty _
      exact det_genericMatrix_ne_zero (K := K) n (hpoly.symm.trans hp0)
    have h1 : 1 ≤ C.topFanIn := Nat.pos_of_ne_zero hne
    exact_mod_cast h1

end Theorem17Cor18

end Papers.toc_v014a016
