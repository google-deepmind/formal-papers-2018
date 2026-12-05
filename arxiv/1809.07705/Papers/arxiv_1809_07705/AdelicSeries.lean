/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Mabud Ali Sarkar, "On
   convergence and rational summation of power series in p-adic field", arXiv:1809.07705 (v9),
   https://arxiv.org/abs/1809.07705. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
public import Papers.arxiv_1809_07705.Basic

/-!
# Adelic Power Series, Binomial & Hypergeometric Adeles/Ideles (`arXiv:1809.07705`, Subsection 4.1)

This module formalizes Subsection 4.1 (*Adelic Aspect*) of Absos Ali Shaikh and Mabud Ali Sarkar,
*On convergence and rational summation of power series in p-adic field* (`arXiv:1809.07705v9`):

- **Definition 4.1 (`adeleRealPart`, `adelePadicPart`, `mkAdele`, `integralAdeleSubring`,
  `tendsto_adele_iff`)**: Canonical model of the adele ring $\mathfrak{A} = \mathbb{A}[\mathbb{Z},
  \mathbb{Q}]$ (`NumberField.AdeleRing ℤ ℚ`) and idele group $\mathfrak{A}^* =
  \mathbb{A}[\mathbb{Z}, \mathbb{Q}]^\times$ (`NumberField.IdeleGroup ℤ ℚ`), the open subring of
  integral adeles $\mathfrak{A}^\circ$, and the characterization of sequential convergence in
  $\mathbb{A}[\mathbb{Z}, \mathbb{Q}]$.
- **Equation (16) erratum (`erratum_eq_16_idele_strict_subset_adele`)**: Formalization of the strict
  inclusion $\mathfrak{A}^* \subsetneq \mathfrak{A}$ (correcting the reversed symbol
  $\mathfrak{A} \subsetneq \mathfrak{A}^*$ printed in Equation (16)).
- **Lemma 4.10 (`lemma_4_10_norm_add_eq_max_of_norm_ne`)**: Ultrametric equality
  $\|a + b\| = \max(\|a\|, \|b\|)$ in $\mathbb{Q}_p$ whenever $\|a\| \neq \|b\|$.
- **Theorem 4.11 (`thm_4_11_adele_of_binomialTail`)**: Adelic image
  $\mathcal{F}(x) = (F(x_\infty), (F(x_p))_p) \in \mathbb{A}[\mathbb{Z}, \mathbb{Q}]$ of the
  binomial tail series $F(z) = \sum_{n=1}^\infty \binom{a}{n} z^n$ for $|x_v| < 1$ at every place
  $v$ and $a_p \in \mathbb{Z}_p$.
- **Theorem 4.12 (`thm_4_12_idele_of_hypergeom`)**: Idelic image
  $\mathcal{G}(x) \in \mathbb{A}[\mathbb{Z}, \mathbb{Q}]^\times$ of the Gaussian hypergeometric
  series ${}_2F_1(a, b; c; z)$ at $b = c$ for $|x_v| < 1$ and $a_p \in \mathbb{Z}_p^\times$.
- **Theorem 4.13 & erratum (`erratum_thm_4_13_counterexample`, `thm_4_13_adele_of_powerSeries`)**:
  Counterexample at $x = 1 \in \mathbb{A}[\mathbb{Z}, \mathbb{Q}]$ showing that $f \in
  \mathbb{Z}_p[[X]]$ need not converge at an arbitrary adele $x$, followed by the sharp repaired
  statement requiring convergence at $\infty$ and $\|x_p\| < 1$ at every prime $p$.
-/

@[expose] public section

namespace Papers.arxiv_1809_07705

open Filter Topology NumberField IsDedekindDomain
open scoped RestrictedProduct

/-! ### Definition 4.1: Adele ring, idele group, integral adeles, and convergence -/

/-- The real component $a_\infty \in \mathbb{R}$ of a rational adele
$a \in \mathbb{A}[\mathbb{Z}, \mathbb{Q}]$. -/
noncomputable def adeleRealPart (a : NumberField.AdeleRing ℤ ℚ) : ℝ :=
  InfinitePlace.Completion.ringEquivRealOfIsReal
    Rat.isReal_infinitePlace (a.1 Rat.infinitePlace)

/-- Equivalence sending a rational prime $p$ to the corresponding height-one prime ideal of
$\mathbb{Z}$. -/
noncomputable def primeToSpectrum (p : ℕ) [hp : Fact p.Prime] : HeightOneSpectrum ℤ :=
  (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, hp.out⟩

/-- The $p$-adic component $a_p \in \mathbb{Q}_p$ of a rational adele
$a \in \mathbb{A}[\mathbb{Z}, \mathbb{Q}]$. -/
noncomputable def adelePadicPart (a : NumberField.AdeleRing ℤ ℚ) (p : ℕ) [hp : Fact p.Prime] :
    ℚ_[p] :=
  (Padic.adicCompletionEquiv ℤ ⟨p, hp.out⟩).symm (a.2 (primeToSpectrum p))

private lemma adeleRealPart_sub (x y : NumberField.AdeleRing ℤ ℚ) :
    adeleRealPart (x - y) = adeleRealPart x - adeleRealPart y :=
  map_sub (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace) _ _

private lemma adelePadicPart_sub (x y : NumberField.AdeleRing ℤ ℚ) (p : ℕ) [hp : Fact p.Prime] :
    adelePadicPart (x - y) p = adelePadicPart x p - adelePadicPart y p :=
  map_sub (Padic.adicCompletionEquiv ℤ ⟨p, hp.out⟩).symm _ _

@[simp]
theorem adeleRealPart_algebraMap (q : ℚ) :
    adeleRealPart (algebraMap ℚ (NumberField.AdeleRing ℤ ℚ) q) = algebraMap ℚ ℝ q :=
  RingHom.congr_fun
    (Subsingleton.elim
      ((InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).toRingHom.comp
        (algebraMap ℚ Rat.infinitePlace.Completion))
      (algebraMap ℚ ℝ))
    q

@[simp]
theorem adelePadicPart_algebraMap (q : ℚ) (p : ℕ) [hp : Fact p.Prime] :
    adelePadicPart (algebraMap ℚ (NumberField.AdeleRing ℤ ℚ) q) p = algebraMap ℚ ℚ_[p] q := by
  dsimp [adelePadicPart]
  exact AlgEquiv.commutes (Padic.adicCompletionEquiv ℤ ⟨p, hp.out⟩).symm.toAlgEquiv q

private lemma norm_continuousAlgEquiv_cast_symm {r q : Nat.Primes} (h : r = q)
    (z : @Padic q.1 ⟨q.2⟩) :
    ‖(ContinuousAlgEquiv.cast (R := ℚ) (A := fun s : Nat.Primes ↦ @Padic s.1 ⟨s.2⟩) h).symm z‖ =
      ‖z‖ := by
  cases h
  rfl

private lemma continuousAlgEquiv_cast_symm_apply {r q : Nat.Primes} (h : r = q)
    (f : ∀ (p : ℕ) [Fact p.Prime], ℚ_[p]) :
    (ContinuousAlgEquiv.cast (R := ℚ) (A := fun s : Nat.Primes ↦ @Padic s.1 ⟨s.2⟩) h).symm
      (@f q.1 ⟨q.2⟩) = @f r.1 ⟨r.2⟩ := by
  cases h
  rfl

private lemma norm_padicEquiv_primeToSpectrum (a : NumberField.AdeleRing ℤ ℚ)
    (p : ℕ) [hp : Fact p.Prime] :
    ‖Rat.HeightOneSpectrum.adicCompletion.padicEquiv (R := ℤ) (primeToSpectrum p)
      (a.2 (primeToSpectrum p))‖ = ‖adelePadicPart a p‖ := by
  dsimp [adelePadicPart, primeToSpectrum, Padic.adicCompletionEquiv]
  refine (norm_continuousAlgEquiv_cast_symm _ _).symm

private lemma mem_adicCompletionIntegers_iff_norm_le_one (a : NumberField.AdeleRing ℤ ℚ)
    (p : ℕ) [hp : Fact p.Prime] :
    a.2 (primeToSpectrum p) ∈ (primeToSpectrum p).adicCompletionIntegers ℚ ↔
      ‖adelePadicPart a p‖ ≤ 1 := by
  have hbij := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn (R := ℤ) (primeToSpectrum p)
  rw [← norm_padicEquiv_primeToSpectrum a p]
  constructor
  · intro hmem
    exact hbij.1 hmem
  · intro hnorm
    obtain ⟨y, hy_mem, hy_eq⟩ := hbij.2.2 hnorm
    have hxy : y = a.2 (primeToSpectrum p) :=
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv (primeToSpectrum p)).injective hy_eq
    rwa [← hxy]

/-- Every rational adele $a \in \mathbb{A}[\mathbb{Z}, \mathbb{Q}]$ satisfies $\|a_p\| \le 1$ for
all but finitely many primes $p$. -/
theorem adelePadicPart_eventually_norm_le_one (a : NumberField.AdeleRing ℤ ℚ) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, ‖@adelePadicPart a p.1 ⟨p.2⟩‖ ≤ 1 := by
  have hev :=
    (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm.injective.tendsto_cofinite.eventually a.2.2
  filter_upwards [hev] with p hp
  exact (@mem_adicCompletionIntegers_iff_norm_le_one a p.1 ⟨p.2⟩).mp hp

/-- Construct a rational adele in $\mathbb{A}[\mathbb{Z}, \mathbb{Q}]$ from a real component
$x_\infty \in \mathbb{R}$ and $p$-adic components $x_p \in \mathbb{Q}_p$ satisfying
$\|x_p\| \le 1$ for all but finitely many primes $p$ (Definition 4.1, Equation (15)). -/
noncomputable def mkAdele (x_inf : ℝ) (x_p : ∀ (p : ℕ) [Fact p.Prime], ℚ_[p])
    (hx_p : ∀ᶠ p : Nat.Primes in Filter.cofinite, ‖@x_p p.1 ⟨p.2⟩‖ ≤ 1) :
    NumberField.AdeleRing ℤ ℚ :=
  ⟨fun v ↦
      (InfinitePlace.Completion.ringEquivRealOfIsReal
        (Subsingleton.elim v Rat.infinitePlace ▸ Rat.isReal_infinitePlace)).symm x_inf,
   ⟨fun v ↦
      let q := Rat.HeightOneSpectrum.primesEquiv (R := ℤ) v
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm (@x_p q.1 ⟨q.2⟩),
    by
      have hev :=
        (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).injective.tendsto_cofinite.eventually hx_p
      filter_upwards [hev] with v hv
      have hbij := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn (R := ℤ) v
      obtain ⟨y, hy_mem, hy_eq⟩ := hbij.2.2 hv
      have hy_symm : (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm
          (@x_p (Rat.HeightOneSpectrum.primesEquiv v).1
            ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩) = y :=
        (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm_apply_eq.mpr hy_eq.symm
      rw [hy_symm]
      exact hy_mem⟩⟩

@[simp]
theorem adeleRealPart_mkAdele (x_inf : ℝ) (x_p : ∀ (p : ℕ) [Fact p.Prime], ℚ_[p])
    (hx_p : ∀ᶠ p : Nat.Primes in Filter.cofinite, ‖@x_p p.1 ⟨p.2⟩‖ ≤ 1) :
    adeleRealPart (mkAdele x_inf x_p hx_p) = x_inf := by
  dsimp [adeleRealPart, mkAdele]
  exact RingEquiv.apply_symm_apply
    (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace) x_inf

@[simp]
theorem adelePadicPart_mkAdele (x_inf : ℝ) (x_p : ∀ (p : ℕ) [Fact p.Prime], ℚ_[p])
    (hx_p : ∀ᶠ p : Nat.Primes in Filter.cofinite, ‖@x_p p.1 ⟨p.2⟩‖ ≤ 1)
    (p : ℕ) [hp : Fact p.Prime] :
    adelePadicPart (mkAdele x_inf x_p hx_p) p = x_p p := by
  dsimp [adelePadicPart, primeToSpectrum, Padic.adicCompletionEquiv, mkAdele]
  change (ContinuousAlgEquiv.cast (R := ℚ) (A := fun s : Nat.Primes ↦ @Padic s.1 ⟨s.2⟩)
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).apply_symm_apply ⟨p, hp.out⟩).symm).symm
    ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv (R := ℤ)
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, hp.out⟩))
      ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv (R := ℤ)
        ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, hp.out⟩)).symm _)) = x_p p
  rw [ContinuousAlgEquiv.apply_symm_apply]
  exact continuousAlgEquiv_cast_symm_apply
    ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).apply_symm_apply ⟨p, hp.out⟩).symm x_p

private lemma adele_ext {x y : NumberField.AdeleRing ℤ ℚ}
    (hinf : adeleRealPart x = adeleRealPart y)
    (hfin : ∀ (p : ℕ) [Fact p.Prime], adelePadicPart x p = adelePadicPart y p) : x = y := by
  refine Prod.ext (funext fun v ↦ ?_) (Subtype.ext (funext fun v ↦ ?_))
  · have hv : v = Rat.infinitePlace := Subsingleton.elim v Rat.infinitePlace
    subst hv
    exact (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).injective hinf
  · set p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv (R := ℤ) v
    have hp : @adelePadicPart x p.1 ⟨p.2⟩ = @adelePadicPart y p.1 ⟨p.2⟩ := @hfin p.1 ⟨p.2⟩
    have hv : (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm p = v :=
      Equiv.symm_apply_apply _ v
    have h1 := congrArg (Padic.adicCompletionEquiv ℤ p) hp
    dsimp [adelePadicPart, primeToSpectrum] at h1
    change (Padic.adicCompletionEquiv ℤ p)
        ((Padic.adicCompletionEquiv ℤ p).symm
          (x.2 ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm p))) =
      (Padic.adicCompletionEquiv ℤ p)
        ((Padic.adicCompletionEquiv ℤ p).symm
          (y.2 ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm p))) at h1
    rw [ContinuousAlgEquiv.apply_symm_apply, ContinuousAlgEquiv.apply_symm_apply, hv] at h1
    exact h1

/-- Construct a rational idele in $\mathbb{A}[\mathbb{Z}, \mathbb{Q}]^\times$ from an adele whose
real component is nonzero and whose $p$-adic components all have norm $1$. -/
noncomputable def mkIdeleOfNormOne (a : NumberField.AdeleRing ℤ ℚ)
    (hinf : adeleRealPart a ≠ 0) (hfin : ∀ (p : ℕ) [Fact p.Prime], ‖adelePadicPart a p‖ = 1) :
    NumberField.IdeleGroup ℤ ℚ :=
  let invAdele := mkAdele (adeleRealPart a)⁻¹
    (fun p _ ↦ (adelePadicPart a p)⁻¹)
    (Eventually.of_forall fun p ↦ by rw [norm_inv, @hfin p.1 ⟨p.2⟩, inv_one])
  have hmul_inv : a * invAdele = 1 := by
    refine adele_ext ?_ fun p _ ↦ ?_
    · change (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)
        (a.1 Rat.infinitePlace * invAdele.1 Rat.infinitePlace) =
        (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace) 1
      rw [map_mul, map_one]
      change adeleRealPart a * adeleRealPart invAdele = 1
      rw [adeleRealPart_mkAdele]
      exact mul_inv_cancel₀ hinf
    · let p' : Nat.Primes := ⟨p, ‹Fact p.Prime›.out⟩
      have hmul_p : (Padic.adicCompletionEquiv ℤ p').symm
          (a.2 (primeToSpectrum p) * invAdele.2 (primeToSpectrum p)) =
        (Padic.adicCompletionEquiv ℤ p').symm (a.2 (primeToSpectrum p)) *
        (Padic.adicCompletionEquiv ℤ p').symm (invAdele.2 (primeToSpectrum p)) :=
        map_mul (Padic.adicCompletionEquiv ℤ p').symm _ _
      have hone_p : (Padic.adicCompletionEquiv ℤ p').symm 1 = (1 : ℚ_[p]) :=
        map_one (Padic.adicCompletionEquiv ℤ p').symm
      change (Padic.adicCompletionEquiv ℤ p').symm
          (a.2 (primeToSpectrum p) * invAdele.2 (primeToSpectrum p)) =
        (Padic.adicCompletionEquiv ℤ p').symm 1
      rw [hmul_p, hone_p]
      change adelePadicPart a p * adelePadicPart invAdele p = 1
      rw [adelePadicPart_mkAdele]
      have hp_ne : adelePadicPart a p ≠ 0 := by
        rw [← norm_ne_zero_iff, hfin p]
        exact one_ne_zero
      exact mul_inv_cancel₀ hp_ne
  { val := a
    inv := invAdele
    val_inv := hmul_inv
    inv_val := (mul_comm invAdele a).trans hmul_inv }

/-- **Erratum in Equation (16) of `arXiv:1809.07705` (Definition 4.1)**:
The paper states that every idele is an adele and not conversely, but writes the reversed symbol
$\mathfrak{A} \subsetneq \mathfrak{A}^*$. In fact the canonical inclusion
$\mathfrak{A}^* \hookrightarrow \mathfrak{A}$ (`Units.val`) is injective and strictly contained in
$\mathfrak{A}$, since $0 \in \mathfrak{A} \setminus \mathfrak{A}^*$. -/
theorem erratum_eq_16_idele_strict_subset_adele :
    Function.Injective (Units.val : NumberField.IdeleGroup ℤ ℚ → NumberField.AdeleRing ℤ ℚ) ∧
      Set.range (Units.val : NumberField.IdeleGroup ℤ ℚ → NumberField.AdeleRing ℤ ℚ) ⊂
        Set.univ := by
  let _ : Nontrivial (NumberField.AdeleRing ℤ ℚ) :=
    inferInstanceAs (Nontrivial (InfiniteAdeleRing ℚ × FiniteAdeleRing ℤ ℚ))
  refine ⟨fun _ _ h ↦ Units.ext h, ⟨Set.subset_univ _, fun huniv ↦ ?_⟩⟩
  obtain ⟨u, hu⟩ := huniv (Set.mem_univ (0 : NumberField.AdeleRing ℤ ℚ))
  exact u.ne_zero hu

/-- The open subring $\mathfrak{A}^\circ = \mathbb{R} \times \prod_p \mathbb{Z}_p$ of integral
adeles in Definition 4.1 (Equation (17)) of `arXiv:1809.07705`. -/
noncomputable def integralAdeleSubring : Subring (NumberField.AdeleRing ℤ ℚ) :=
  Subring.prod ⊤ (FiniteAdeleRing.integralAdeles ℤ ℚ).toSubring

@[simp]
theorem mem_integralAdeleSubring_iff {a : NumberField.AdeleRing ℤ ℚ} :
    a ∈ integralAdeleSubring ↔ ∀ (p : ℕ) [Fact p.Prime], ‖adelePadicPart a p‖ ≤ 1 := by
  change a.1 ∈ (⊤ : Subring _) ∧ a.2 ∈ FiniteAdeleRing.integralAdeles ℤ ℚ ↔ _
  simp only [Subring.mem_top, true_and, FiniteAdeleRing.mem_integralAdeles]
  constructor
  · intro hv p hp
    exact (mem_adicCompletionIntegers_iff_norm_le_one a p).mp (hv (primeToSpectrum p))
  · intro hp v
    let q := Rat.HeightOneSpectrum.primesEquiv (R := ℤ) v
    have hq_eq : @primeToSpectrum q.1 ⟨q.2⟩ = v := Equiv.symm_apply_apply _ v
    rw [← hq_eq]
    exact (@mem_adicCompletionIntegers_iff_norm_le_one a q.1 ⟨q.2⟩).mpr (@hp q.1 ⟨q.2⟩)

/-- $\mathfrak{A}^\circ$ is an open subring (hence an open additive subgroup) of
$\mathbb{A}[\mathbb{Z}, \mathbb{Q}]$ (Definition 4.1). -/
theorem isOpen_integralAdeleSubring :
    IsOpen (integralAdeleSubring : Set (NumberField.AdeleRing ℤ ℚ)) :=
  isOpen_univ.prod (FiniteAdeleRing.isOpen_integralAdeles ℤ ℚ)

private lemma tendsto_infiniteAdeleRing_of_real (a : ℕ → NumberField.AdeleRing ℤ ℚ)
    (L : NumberField.AdeleRing ℤ ℚ)
    (hreal : Tendsto (fun n ↦ adeleRealPart (a n)) atTop (𝓝 (adeleRealPart L))) :
    Tendsto (fun n ↦ (a n).1 - L.1) atTop (𝓝 0) := by
  let hiso_real := InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace
  rw [tendsto_pi_nhds]
  intro v
  have hv : v = Rat.infinitePlace := Subsingleton.elim v Rat.infinitePlace
  subst hv
  have hreal_sub : Tendsto (fun n ↦ adeleRealPart (a n - L)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ adeleRealPart (a n) - adeleRealPart L) atTop (𝓝 0) :=
      sub_self (adeleRealPart L) ▸ hreal.sub tendsto_const_nhds
    simpa [adeleRealPart_sub] using h1
  have hcomp := (hiso_real.symm.continuous.tendsto 0).comp hreal_sub
  have hzero : hiso_real.symm 0 = (0 : Rat.infinitePlace.Completion) :=
    map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).symm
  rw [hzero] at hcomp
  refine hcomp.congr fun n ↦ ?_
  exact IsometryEquiv.symm_apply_apply hiso_real ((a n - L).1 Rat.infinitePlace)

private lemma mem_adicCompletionIntegers_of_norm_adelePadicPart_le_one
    (f : NumberField.AdeleRing ℤ ℚ) (v : HeightOneSpectrum ℤ)
    (h : ∀ (p : ℕ) [Fact p.Prime], ‖adelePadicPart f p‖ ≤ 1) :
    f.2 v ∈ v.adicCompletionIntegers ℚ := by
  let q := Rat.HeightOneSpectrum.primesEquiv (R := ℤ) v
  have hv : (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm q = v :=
    Equiv.symm_apply_apply _ v
  rw [← hv]
  exact (@mem_adicCompletionIntegers_iff_norm_le_one f q.1 ⟨q.2⟩).mpr (@h q.1 ⟨q.2⟩)

private lemma tendsto_adicCompletion_of_adelePadicPart
    (f : ℕ → NumberField.AdeleRing ℤ ℚ) (v : HeightOneSpectrum ℤ)
    (ht : ∀ (p : ℕ) [Fact p.Prime], Tendsto (fun n ↦ adelePadicPart (f n) p) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (f n).2 v) atTop (𝓝 0) := by
  let q := Rat.HeightOneSpectrum.primesEquiv (R := ℤ) v
  have hv : (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm q = v :=
    Equiv.symm_apply_apply _ v
  have hq : Tendsto (fun n ↦ @adelePadicPart (f n) q.1 ⟨q.2⟩) atTop (𝓝 0) :=
    @ht q.1 ⟨q.2⟩
  have heq : (fun n ↦ (f n).2 ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm q)) =
      fun n ↦ (Padic.adicCompletionEquiv ℤ q) (@adelePadicPart (f n) q.1 ⟨q.2⟩) := by
    funext n
    dsimp [adelePadicPart, primeToSpectrum]
    exact (ContinuousAlgEquiv.apply_symm_apply (Padic.adicCompletionEquiv ℤ q) _).symm
  have hcont := ((Padic.adicCompletionEquiv ℤ q).continuous.tendsto 0).comp hq
  have h0 : (Padic.adicCompletionEquiv ℤ q) 0 = 0 := map_zero _
  rw [h0] at hcont
  have hsymm : Tendsto (fun n ↦ (f n).2 ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm q))
      atTop (𝓝 0) := by
    rw [heq]
    exact hcont
  rwa [hv] at hsymm

private lemma tendsto_finiteAdeleRing_of_padic (a : ℕ → NumberField.AdeleRing ℤ ℚ)
    (L : NumberField.AdeleRing ℤ ℚ)
    (hpadic : ∀ (p : ℕ) [Fact p.Prime],
      Tendsto (fun n ↦ adelePadicPart (a n) p) atTop (𝓝 (adelePadicPart L p)))
    (M : ℕ) (hM : ∀ n ≥ M, ∀ (p : ℕ) [Fact p.Prime],
      ‖adelePadicPart L p - adelePadicPart (a n) p‖ ≤ 1) :
    Tendsto (fun n ↦ (a n).2 - L.2) atTop (𝓝 0) := by
  have hf_mem : ∀ n ≥ M, ∀ v : HeightOneSpectrum ℤ,
      ((a n - L).2 v) ∈ v.adicCompletionIntegers ℚ := by
    intro n hn v
    refine mem_adicCompletionIntegers_of_norm_adelePadicPart_le_one (a n - L) v fun p _ ↦ ?_
    rw [adelePadicPart_sub, ← neg_sub, norm_neg]
    exact hM n hn p
  let g : ℕ → ∀ v : HeightOneSpectrum ℤ, v.adicCompletionIntegers ℚ := fun n v ↦
    if hn : n ≥ M then ⟨(a n - L).2 v, hf_mem n hn v⟩ else 0
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro v
    rw [tendsto_subtype_rng]
    have hcomp : Tendsto (fun n ↦ (a n - L).2 v) atTop (𝓝 0) := by
      refine tendsto_adicCompletion_of_adelePadicPart (fun n ↦ a n - L) v fun p _ ↦ ?_
      have h1 : Tendsto (fun n ↦ adelePadicPart (a n) p - adelePadicPart L p) atTop (𝓝 0) :=
        sub_self (adelePadicPart L p) ▸ (hpadic p).sub tendsto_const_nhds
      simpa [adelePadicPart_sub] using h1
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop M] with n hn
    dsimp [g]
    rw [dite_eq_left hn]
  have hcoe_tendsto :
      Tendsto (fun n ↦ FiniteAdeleRing.integralEmbedding (R := ℤ) (K := ℚ) (g n))
        atTop (𝓝 0) := by
    have h0 : FiniteAdeleRing.integralEmbedding (R := ℤ) (K := ℚ) 0 = 0 := map_zero _
    rw [← h0]
    exact (FiniteAdeleRing.continuous_integralEmbedding.tendsto 0).comp hg_tendsto
  refine hcoe_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop M] with n hn
  ext v
  rw [FiniteAdeleRing.integralEmbedding_apply]
  dsimp [g]
  rw [dite_eq_left hn]
  rfl

/-- Sequential convergence in $\mathbb{A}[\mathbb{Z}, \mathbb{Q}]$ (Definition 4.1):
$a^{(n)} \to a$ in $\mathbb{A}[\mathbb{Z}, \mathbb{Q}]$ if and only if $a^{(n)}$ converges to $a$
at every place ($v = \infty$ and every prime $p$) and there exists $M \in \mathbb{N}$ such that
$a_p - a_p^{(n)} \in \mathbb{Z}_p$ for all $n \ge M$ and all primes $p$. -/
theorem tendsto_adele_iff (a : ℕ → NumberField.AdeleRing ℤ ℚ) (L : NumberField.AdeleRing ℤ ℚ) :
    Tendsto a atTop (𝓝 L) ↔
      Tendsto (fun n ↦ adeleRealPart (a n)) atTop (𝓝 (adeleRealPart L)) ∧
      (∀ (p : ℕ) [Fact p.Prime],
        Tendsto (fun n ↦ adelePadicPart (a n) p) atTop (𝓝 (adelePadicPart L p))) ∧
      ∃ M : ℕ, ∀ n ≥ M, ∀ (p : ℕ) [Fact p.Prime],
        ‖adelePadicPart L p - adelePadicPart (a n) p‖ ≤ 1 := by
  let hiso_real := InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace
  have hcont_real : Continuous adeleRealPart :=
    hiso_real.continuous.comp ((continuous_apply Rat.infinitePlace).comp continuous_fst)
  have hcont_padic : ∀ (p : ℕ) [Fact p.Prime], Continuous (fun x ↦ adelePadicPart x p) := by
    intro p hp
    exact (Padic.adicCompletionEquiv ℤ ⟨p, hp.out⟩).symm.continuous.comp
      ((RestrictedProduct.continuous_eval (primeToSpectrum p)).comp continuous_snd)
  constructor
  · intro ha
    refine ⟨(hcont_real.tendsto L).comp ha, fun p _ ↦ ((hcont_padic p).tendsto L).comp ha, ?_⟩
    have hsub_tendsto : Tendsto (fun n ↦ L - a n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := L)).sub ha
    have hev_mem : ∀ᶠ n in atTop, L - a n ∈ integralAdeleSubring :=
      hsub_tendsto (isOpen_integralAdeleSubring.mem_nhds (zero_mem integralAdeleSubring))
    rw [eventually_atTop] at hev_mem
    obtain ⟨M, hM⟩ := hev_mem
    refine ⟨M, fun n hn p _ ↦ ?_⟩
    have hp_mem := mem_integralAdeleSubring_iff.mp (hM n hn) p
    rwa [adelePadicPart_sub] at hp_mem
  · rintro ⟨hreal, hpadic, M, hM⟩
    rw [← tendsto_sub_nhds_zero_iff, Prod.tendsto_iff]
    exact ⟨tendsto_infiniteAdeleRing_of_real a L hreal,
      tendsto_finiteAdeleRing_of_padic a L hpadic M hM⟩

/-! ### Lemma 4.10: Strict ultrametric triangle equality -/

/-- **Lemma 4.10 (`arXiv:1809.07705`, Subsection 4.1)**: if $a, b \in \mathbb{Q}_p$ satisfy
$\|a\| \neq \|b\|$, then $\|a + b\| = \max(\|a\|, \|b\|)$. -/
theorem lemma_4_10_norm_add_eq_max_of_norm_ne {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]}
    (hne : ‖a‖ ≠ ‖b‖) :
    ‖a + b‖ = max ‖a‖ ‖b‖ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [max_eq_right hlt.le]
    refine le_antisymm ((IsUltrametricDist.norm_add_le_max a b).trans_eq (max_eq_right hlt.le)) ?_
    have hb := IsUltrametricDist.norm_add_le_max (a + b) (-a)
    rw [add_neg_cancel_comm, norm_neg] at hb
    exact (le_max_iff.mp hb).resolve_right (not_le_of_gt hlt)
  · rw [max_eq_left hgt.le]
    refine le_antisymm ((IsUltrametricDist.norm_add_le_max a b).trans_eq (max_eq_left hgt.le)) ?_
    have ha := IsUltrametricDist.norm_add_le_max (a + b) (-b)
    rw [add_neg_cancel_right, norm_neg] at ha
    exact (le_max_iff.mp ha).resolve_right (not_le_of_gt hgt)

/-! ### Theorem 4.11: Adelic evaluation of the binomial tail series -/

/-- The binomial tail series $F(z) = \sum_{n=1}^\infty \binom{a}{n} z^n$ from Theorem 4.11
(Equation (19)) of `arXiv:1809.07705`. -/
noncomputable def binomialTailEval (K : Type*) [Field K] [CharZero K] [TopologicalSpace K]
    (a z : K) : K :=
  ∑' n : ℕ, Ring.choose a (n + 1) * z ^ (n + 1)

private lemma summable_binomialTail_real (a z : ℝ) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ Ring.choose a (n + 1) * z ^ (n + 1)) := by
  have hball : z ∈ Metric.eball (0 : ℝ) 1 := by simpa [edist_dist, dist_zero_right] using hz
  have hfull := ((Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hball).summable
  have hshift := hfull.comp_injective (add_left_injective 1)
  refine hshift.congr fun n ↦ ?_
  dsimp [Function.comp_def]
  rw [_root_.binomialSeries_apply, smul_eq_mul, mul_comm]
  simp
  ring

private lemma summable_binomialTail_padic {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) {z : ℚ_[p]}
    (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ Ring.choose (a : ℚ_[p]) (n + 1) * z ^ (n + 1)) := by
  have hfull := lemma_4_1_summable_of_padicInt_powerSeries p (padicIntBinomialSeries p a) hz
  have hshift := hfull.comp_injective (add_left_injective 1)
  refine hshift.congr fun n ↦ ?_
  exact congrArg (· * z ^ (n + 1)) (coe_coeff_padicIntBinomialSeries p a (n + 1))

private lemma norm_binomialTailEval_padic_lt_one {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) {z : ℚ_[p]}
    (hz : ‖z‖ < 1) :
    ‖binomialTailEval ℚ_[p] (a : ℚ_[p]) z‖ < 1 := by
  have hsum := summable_binomialTail_padic a hz
  have hpartial : ∀ N : ℕ,
      ‖∑ n ∈ Finset.range N, Ring.choose (a : ℚ_[p]) (n + 1) * z ^ (n + 1)‖ ≤ ‖z‖ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hterm : ‖Ring.choose (a : ℚ_[p]) (N + 1) * z ^ (N + 1)‖ ≤ ‖z‖ := by
        rw [norm_mul, norm_pow]
        have hch : ‖Ring.choose (a : ℚ_[p]) (N + 1)‖ ≤ 1 := by
          obtain ⟨c, hc⟩ := lemma_4_2_choose_mem_padicInt p a (N + 1)
          rw [← hc]
          exact PadicInt.norm_le_one c
        calc
          ‖Ring.choose (a : ℚ_[p]) (N + 1)‖ * ‖z‖ ^ (N + 1)
              ≤ 1 * ‖z‖ ^ 1 := mul_le_mul hch
                (pow_le_pow_of_le_one (norm_nonneg _) hz.le (by omega))
                (by positivity) zero_le_one
          _ = ‖z‖ := by ring
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih hterm)
  have hlim : Tendsto
      (fun N ↦ ‖∑ n ∈ Finset.range N, Ring.choose (a : ℚ_[p]) (n + 1) * z ^ (n + 1)‖)
      atTop (𝓝 ‖binomialTailEval ℚ_[p] (a : ℚ_[p]) z‖) :=
    continuous_norm.continuousAt.tendsto.comp hsum.hasSum.tendsto_sum_nat
  exact (le_of_tendsto' hlim hpartial).trans_lt hz

/-- **Theorem 4.11 (`arXiv:1809.07705`, Subsection 4.1)**: if $x = (x_\infty, x_2, \dots, x_p,
\dots) \in \mathbb{A}[\mathbb{Z}, \mathbb{Q}]$ satisfies $|x_v| < 1$ at every place $v$ and
$a_\infty \in \mathbb{R}$, $a_p \in \mathbb{Z}_p$ for every prime $p$, then the componentwise
binomial tail sequence $\mathcal{F}(x) = (F(x_\infty), F(x_2), \dots, F(x_p), \dots)$ with
$F(z) = \sum_{n=1}^\infty \binom{a_v}{n} z^n$ converges at every place and defines an adele in
$\mathbb{A}[\mathbb{Z}, \mathbb{Q}]$ (with $\|F(x_p)\| < 1$ at every prime $p$). -/
theorem thm_4_11_adele_of_binomialTail (a_inf : ℝ) (a_p : ∀ (p : ℕ) [Fact p.Prime], ℤ_[p])
    (x : NumberField.AdeleRing ℤ ℚ)
    (hx_inf : ‖adeleRealPart x‖ < 1)
    (hx_padic : ∀ (p : ℕ) [Fact p.Prime], ‖adelePadicPart x p‖ < 1) :
    (Summable fun n ↦ Ring.choose a_inf (n + 1) * (adeleRealPart x) ^ (n + 1)) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      Summable fun n ↦ Ring.choose ((a_p p : ℤ_[p]) : ℚ_[p]) (n + 1) *
        (adelePadicPart x p) ^ (n + 1)) ∧
    ∃ F_x : NumberField.AdeleRing ℤ ℚ,
      adeleRealPart F_x = binomialTailEval ℝ a_inf (adeleRealPart x) ∧
      ∀ (p : ℕ) [Fact p.Prime],
        adelePadicPart F_x p =
          binomialTailEval ℚ_[p] ((a_p p : ℤ_[p]) : ℚ_[p]) (adelePadicPart x p) ∧
        ‖adelePadicPart F_x p‖ < 1 := by
  refine ⟨summable_binomialTail_real a_inf (adeleRealPart x) hx_inf,
    fun p _ ↦ summable_binomialTail_padic (a_p p) (hx_padic p), ?_⟩
  have hnorm_lt : ∀ (p : ℕ) [Fact p.Prime],
      ‖binomialTailEval ℚ_[p] ((a_p p : ℤ_[p]) : ℚ_[p]) (adelePadicPart x p)‖ < 1 := fun p _ ↦
    norm_binomialTailEval_padic_lt_one (a_p p) (hx_padic p)
  refine ⟨mkAdele (binomialTailEval ℝ a_inf (adeleRealPart x))
    (fun p _ ↦ binomialTailEval ℚ_[p] ((a_p p : ℤ_[p]) : ℚ_[p]) (adelePadicPart x p))
    (Eventually.of_forall fun p ↦ (@hnorm_lt p.1 ⟨p.2⟩).le),
    adeleRealPart_mkAdele _ _ _, fun p _ ↦ ?_⟩
  rw [adelePadicPart_mkAdele]
  exact ⟨rfl, hnorm_lt p⟩

/-! ### Theorem 4.12: Idelic evaluation of the Gaussian hypergeometric series at $b = c$ -/

/-- Evaluation of the Gaussian hypergeometric series
${}_2F_1(a, b; c; z) = \sum_{n=0}^\infty \frac{(a)_n (b)_n}{(c)_n n!} z^n$ over a topological
field $K$. -/
noncomputable def gaussHypergeomEval (K : Type*) [Field K] [TopologicalSpace K]
    (a b c z : K) : K :=
  ∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n * z ^ n

private lemma ascPochhammer_eval_eq_neg_one_pow_mul_descPochhammer {K : Type*} [CommRing K]
    (n : ℕ) (a : K) :
    (ascPochhammer K n).eval a = (-1 : K) ^ n * (descPochhammer K n).eval (-a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, descPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_mul, ih]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
    rw [pow_succ]
    ring

private lemma ordinaryHypergeometricCoefficient_eq_choose_neg {K : Type*} [Field K] [CharZero K]
    (a b : K) (hb : ∀ n : ℕ, (ascPochhammer K n).eval b ≠ 0) (z : K) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b b n * z ^ n = Ring.choose (-a) n * (-z) ^ n := by
  dsimp [ordinaryHypergeometricCoefficient]
  rw [mul_assoc _ ((ascPochhammer K n).eval b), mul_inv_cancel₀ (hb n), mul_one,
    ascPochhammer_eval_eq_neg_one_pow_mul_descPochhammer]
  have hchoose :
      Ring.choose (-a) n =
        ((Nat.factorial n : K))⁻¹ * (descPochhammer K n).eval (-a) := by
    have h := coeff_genBinomialSeries K (-a) n
    rw [genBinomialSeries_def, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
      ← descPochhammer_eval_eq_prod_range, div_eq_inv_mul] at h
    exact h
  rw [hchoose, neg_eq_neg_one_mul z, mul_pow]
  ring

private lemma gaussHypergeomEval_real_ne_zero (a b z : ℝ)
    (hb : ∀ n : ℕ, (ascPochhammer ℝ n).eval b ≠ 0) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b b n * z ^ n) ∧
      gaussHypergeomEval ℝ a b b z ≠ 0 := by
  have hcongr : (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b b n * z ^ n) =
      fun n : ℕ ↦ Ring.choose (-a) n * (-z) ^ n :=
    funext (ordinaryHypergeometricCoefficient_eq_choose_neg a b hb z)
  have hball : -z ∈ Metric.eball (0 : ℝ) 1 := by simpa [edist_dist, dist_zero_right] using hz
  have hhasSum : HasSum (fun n : ℕ ↦ Ring.choose (-a) n * (-z) ^ n) ((1 + (-z)) ^ (-a)) := by
    have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -a)).hasSum hball
    rw [zero_add] at h
    refine h.congr_fun fun n ↦ ?_
    rw [_root_.binomialSeries_apply, smul_eq_mul, mul_comm]
    simp
    ring
  have h1z_pos : 0 < 1 + (-z) := by
    rw [Real.norm_eq_abs, abs_lt] at hz
    linarith
  rw [gaussHypergeomEval, hcongr]
  exact ⟨hhasSum.summable, hhasSum.tsum_eq.symm ▸ (Real.rpow_pos_of_pos h1z_pos (-a)).ne'⟩

private lemma gaussHypergeomEval_padic_norm_eq_one {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) (b : ℚ_[p])
    (hb : ∀ n : ℕ, (ascPochhammer ℚ_[p] n).eval b ≠ 0) {z : ℚ_[p]} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (a : ℚ_[p]) b b n * z ^ n) ∧
      ‖gaussHypergeomEval ℚ_[p] (a : ℚ_[p]) b b z‖ = 1 := by
  have hcongr : (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (a : ℚ_[p]) b b n * z ^ n) =
      fun n : ℕ ↦ Ring.choose (-(a : ℚ_[p])) n * (-z) ^ n :=
    funext (ordinaryHypergeometricCoefficient_eq_choose_neg (a : ℚ_[p]) b hb z)
  have hhz : ‖-z‖ < 1 := by simpa using hz
  have hsum_full : Summable (fun n ↦ Ring.choose (((-a : ℤ_[p]) : ℚ_[p])) n * (-z) ^ n) := by
    refine (lemma_4_1_summable_of_padicInt_powerSeries p (padicIntBinomialSeries p (-a)) hhz).congr
      fun n ↦ ?_
    exact congrArg (· * (-z) ^ n) (coe_coeff_padicIntBinomialSeries p (-a) n)
  rw [gaussHypergeomEval, hcongr]
  have hsum_eq : (fun n : ℕ ↦ Ring.choose (-(a : ℚ_[p])) n * (-z) ^ n) =
      fun n : ℕ ↦ Ring.choose (((-a : ℤ_[p]) : ℚ_[p])) n * (-z) ^ n := by
    ext n
    rw [PadicInt.coe_neg]
  rw [hsum_eq]
  refine ⟨hsum_full, ?_⟩
  rw [hsum_full.tsum_eq_zero_add]
  simp only [pow_zero, mul_one, Ring.choose_zero_right]
  have htail_norm :
      ‖∑' n : ℕ, Ring.choose (((-a : ℤ_[p]) : ℚ_[p])) (n + 1) * (-z) ^ (n + 1)‖ < 1 :=
    norm_binomialTailEval_padic_lt_one (-a) hhz
  rw [lemma_4_10_norm_add_eq_max_of_norm_ne (by rw [norm_one]; exact htail_norm.ne'), norm_one]
  exact max_eq_left htail_norm.le

/-- **Theorem 4.12 (`arXiv:1809.07705`, Subsection 4.1)**: if $x = (x_\infty, x_2, \dots, x_p,
\dots) \in \mathbb{A}[\mathbb{Z}, \mathbb{Q}]$ satisfies $|x_v| < 1$ at every place $v$,
$a_p \in \mathbb{Z}_p^\times$ for every prime $p$ (with $a_\infty \in \mathbb{R}$), and $b_v = c_v$
is not a pole ($(c_v)_n \neq 0$ for all $n \ge 0$), then the componentwise Gaussian hypergeometric
series $\mathcal{G}(x) = ({}_2F_1(a_v, b_v; b_v; x_v))_v$ defines an idele in
$\mathbb{A}[\mathbb{Z}, \mathbb{Q}]^\times$ (and hence an adele in
$\mathbb{A}[\mathbb{Z}, \mathbb{Q}]$). -/
theorem thm_4_12_idele_of_hypergeom (a_inf b_inf : ℝ)
    (hb_inf : ∀ n : ℕ, (ascPochhammer ℝ n).eval b_inf ≠ 0)
    (a_p : ∀ (p : ℕ) [Fact p.Prime], (ℤ_[p])ˣ)
    (b_p : ∀ (p : ℕ) [Fact p.Prime], ℚ_[p])
    (hb_p : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), (ascPochhammer ℚ_[p] n).eval (b_p p) ≠ 0)
    (x : NumberField.AdeleRing ℤ ℚ)
    (hx_inf : ‖adeleRealPart x‖ < 1)
    (hx_padic : ∀ (p : ℕ) [Fact p.Prime], ‖adelePadicPart x p‖ < 1) :
    (Summable fun n : ℕ ↦
      ordinaryHypergeometricCoefficient a_inf b_inf b_inf n * (adeleRealPart x) ^ n) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      Summable fun n : ℕ ↦
        ordinaryHypergeometricCoefficient ((a_p p : ℤ_[p]) : ℚ_[p])
          (b_p p) (b_p p) n * (adelePadicPart x p) ^ n) ∧
    ∃ G_x : NumberField.IdeleGroup ℤ ℚ,
      adeleRealPart (G_x : NumberField.AdeleRing ℤ ℚ) =
        gaussHypergeomEval ℝ a_inf b_inf b_inf (adeleRealPart x) ∧
      ∀ (p : ℕ) [Fact p.Prime],
        adelePadicPart (G_x : NumberField.AdeleRing ℤ ℚ) p =
          gaussHypergeomEval ℚ_[p] ((a_p p : ℤ_[p]) : ℚ_[p])
            (b_p p) (b_p p) (adelePadicPart x p) := by
  have hinf := gaussHypergeomEval_real_ne_zero a_inf b_inf (adeleRealPart x) hb_inf hx_inf
  have hpad : ∀ (p : ℕ) [Fact p.Prime],
      Summable (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient ((a_p p : ℤ_[p]) : ℚ_[p]) (b_p p) (b_p p) n *
          (adelePadicPart x p) ^ n) ∧
      ‖gaussHypergeomEval ℚ_[p] ((a_p p : ℤ_[p]) : ℚ_[p]) (b_p p) (b_p p)
        (adelePadicPart x p)‖ = 1 := fun p _ ↦
    gaussHypergeomEval_padic_norm_eq_one (a_p p : ℤ_[p]) (b_p p) (hb_p p) (hx_padic p)
  have hG_real : adeleRealPart (mkAdele (gaussHypergeomEval ℝ a_inf b_inf b_inf (adeleRealPart x))
      (fun p _ ↦ gaussHypergeomEval ℚ_[p] ((a_p p : ℤ_[p]) : ℚ_[p]) (b_p p) (b_p p)
        (adelePadicPart x p))
      (Eventually.of_forall fun p ↦ (@hpad p.1 ⟨p.2⟩).2.le)) =
      gaussHypergeomEval ℝ a_inf b_inf b_inf (adeleRealPart x) :=
    adeleRealPart_mkAdele _ _ _
  have hG_padic : ∀ (p : ℕ) [Fact p.Prime],
      adelePadicPart (mkAdele (gaussHypergeomEval ℝ a_inf b_inf b_inf (adeleRealPart x))
        (fun p _ ↦ gaussHypergeomEval ℚ_[p] ((a_p p : ℤ_[p]) : ℚ_[p]) (b_p p) (b_p p)
          (adelePadicPart x p))
        (Eventually.of_forall fun p ↦ (@hpad p.1 ⟨p.2⟩).2.le)) p =
        gaussHypergeomEval ℚ_[p] ((a_p p : ℤ_[p]) : ℚ_[p])
          (b_p p) (b_p p) (adelePadicPart x p) := fun p _ ↦
    adelePadicPart_mkAdele _ _ _ p
  have hG_inf : adeleRealPart (mkAdele (gaussHypergeomEval ℝ a_inf b_inf b_inf (adeleRealPart x))
      (fun p _ ↦ gaussHypergeomEval ℚ_[p] ((a_p p : ℤ_[p]) : ℚ_[p]) (b_p p) (b_p p)
        (adelePadicPart x p))
      (Eventually.of_forall fun p ↦ (@hpad p.1 ⟨p.2⟩).2.le)) ≠ 0 := by
    rw [hG_real]
    exact hinf.2
  have hG_fin : ∀ (p : ℕ) [Fact p.Prime],
      ‖adelePadicPart (mkAdele (gaussHypergeomEval ℝ a_inf b_inf b_inf (adeleRealPart x))
        (fun p _ ↦ gaussHypergeomEval ℚ_[p] ((a_p p : ℤ_[p]) : ℚ_[p]) (b_p p) (b_p p)
          (adelePadicPart x p))
        (Eventually.of_forall fun p ↦ (@hpad p.1 ⟨p.2⟩).2.le)) p‖ = 1 := by
    intro p _
    rw [hG_padic p]
    exact (hpad p).2
  exact ⟨hinf.1, fun p _ ↦ (hpad p).1,
    mkIdeleOfNormOne _ hG_inf hG_fin, hG_real, hG_padic⟩

/-! ### Theorem 4.13: Counterexample and sharp repaired statement -/

/-- **Erratum in Theorem 4.13 of `arXiv:1809.07705` (Subsection 4.1)**:
Theorem 4.13 asserts that for any $f(X) \in \mathbb{Z}_p[[X]]$ and any adele $x \in \mathfrak{A}$,
the sequence $(f(x_\infty), f(x_2), \dots, f(x_p), \dots)$ is an adele. However,
$x \in \mathfrak{A}$ only guarantees $|x_p|_p \le 1$ for all but finitely many primes $p$,
whereas Lemma 4.1 requires $|x_p|_p < 1$ at every prime $p$ (and convergence at $\infty$). For the
geometric series $f(X) = \sum_{n=0}^\infty X^n \in \mathbb{Z}[[X]]$ and the principal adele
$x = \mathrm{algebraMap}\ \mathbb{Q}\ \mathbb{A}[\mathbb{Z}, \mathbb{Q}]\ 1 =
(1, 1, 1, \dots)$, the series diverges both in $\mathbb{R}$ and in $\mathbb{Q}_p$ for every
prime $p$. -/
theorem erratum_thm_4_13_counterexample :
    let f : PowerSeries ℤ := PowerSeries.mk fun _ ↦ 1
    let x : NumberField.AdeleRing ℤ ℚ := algebraMap ℚ (NumberField.AdeleRing ℤ ℚ) 1
    (¬ Summable fun n : ℕ ↦ ((f.coeff n : ℤ) : ℝ) * (adeleRealPart x) ^ n) ∧
    ∀ (p : ℕ) [Fact p.Prime],
      ¬ Summable fun n : ℕ ↦ ((f.coeff n : ℤ) : ℚ_[p]) * (adelePadicPart x p) ^ n := by
  intro f x
  refine ⟨?_, fun p _ ↦ ?_⟩
  · have hterm : (fun n : ℕ ↦ ((f.coeff n : ℤ) : ℝ) * (adeleRealPart x) ^ n) = fun _ ↦ (1 : ℝ) := by
      ext n
      dsimp [f, x]
      rw [PowerSeries.coeff_mk, Int.cast_one, one_mul, adeleRealPart_algebraMap, map_one, one_pow]
    rw [hterm, summable_const_iff]
    exact one_ne_zero
  · have hterm : (fun n : ℕ ↦ ((f.coeff n : ℤ) : ℚ_[p]) * (adelePadicPart x p) ^ n) =
        fun _ ↦ (1 : ℚ_[p]) := by
      ext n
      dsimp [f, x]
      rw [PowerSeries.coeff_mk, Int.cast_one, one_mul, adelePadicPart_algebraMap, map_one, one_pow]
    rw [hterm, summable_const_iff]
    exact one_ne_zero

/-- **Sharp repaired Theorem 4.13 (`arXiv:1809.07705`, Subsection 4.1)**: if
$f_\infty \in \mathbb{R}[[X]]$ and $f_p \in \mathbb{Z}_p[[X]]$ for every prime $p$, and if an adele
$x \in \mathbb{A}[\mathbb{Z}, \mathbb{Q}]$ lies in the convergence domain of $f_\infty$ at $\infty$
and satisfies $\|x_p\| < 1$ at every prime $p$, then $f_\infty(x_\infty)$ converges in $\mathbb{R}$,
$f_p(x_p)$ converges in $\mathbb{Q}_p$ with $\|f_p(x_p)\| \le 1$ for every prime $p$, and
$(f_\infty(x_\infty), (f_p(x_p))_p)$ defines an adele in $\mathbb{A}[\mathbb{Z}, \mathbb{Q}]$. -/
theorem thm_4_13_adele_of_powerSeries (f_inf : PowerSeries ℝ)
    (f_p : ∀ (p : ℕ) [Fact p.Prime], PowerSeries ℤ_[p])
    (x : NumberField.AdeleRing ℤ ℚ)
    (hx_inf : Summable fun n : ℕ ↦ f_inf.coeff n * (adeleRealPart x) ^ n)
    (hx_padic : ∀ (p : ℕ) [Fact p.Prime], ‖adelePadicPart x p‖ < 1) :
    (Summable fun n : ℕ ↦ f_inf.coeff n * (adeleRealPart x) ^ n) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      Summable fun n : ℕ ↦ ((f_p p).coeff n : ℚ_[p]) * (adelePadicPart x p) ^ n) ∧
    ∃ F_x : NumberField.AdeleRing ℤ ℚ,
      adeleRealPart F_x = ∑' n : ℕ, f_inf.coeff n * (adeleRealPart x) ^ n ∧
      ∀ (p : ℕ) [Fact p.Prime],
        adelePadicPart F_x p =
          ∑' n : ℕ, ((f_p p).coeff n : ℚ_[p]) * (adelePadicPart x p) ^ n ∧
        ‖adelePadicPart F_x p‖ ≤ 1 := by
  have hsum_p : ∀ (p : ℕ) [Fact p.Prime],
      Summable fun n : ℕ ↦ ((f_p p).coeff n : ℚ_[p]) * (adelePadicPart x p) ^ n :=
    fun p _ ↦ lemma_4_1_summable_of_padicInt_powerSeries p (f_p p) (hx_padic p)
  have hnorm_p : ∀ (p : ℕ) [Fact p.Prime],
      ‖∑' n : ℕ, ((f_p p).coeff n : ℚ_[p]) * (adelePadicPart x p) ^ n‖ ≤ 1 := by
    intro p _
    have hsum := hsum_p p
    have hpartial : ∀ N : ℕ,
        ‖∑ n ∈ Finset.range N, ((f_p p).coeff n : ℚ_[p]) * (adelePadicPart x p) ^ n‖ ≤ 1 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have hterm : ‖((f_p p).coeff N : ℚ_[p]) * (adelePadicPart x p) ^ N‖ ≤ 1 := by
          rw [norm_mul, norm_pow]
          have hc : ‖((f_p p).coeff N : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
          have hzN : ‖adelePadicPart x p‖ ^ N ≤ 1 :=
            pow_le_one₀ (norm_nonneg _) (hx_padic p).le
          exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (by simpa using hzN)
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih hterm)
    have hlim : Tendsto
        (fun N ↦ ‖∑ n ∈ Finset.range N,
          ((f_p p).coeff n : ℚ_[p]) * (adelePadicPart x p) ^ n‖)
        atTop (𝓝 ‖∑' n : ℕ, ((f_p p).coeff n : ℚ_[p]) * (adelePadicPart x p) ^ n‖) :=
      continuous_norm.continuousAt.tendsto.comp hsum.hasSum.tendsto_sum_nat
    exact le_of_tendsto' hlim hpartial
  refine ⟨hx_inf, hsum_p, mkAdele (∑' n : ℕ, f_inf.coeff n * (adeleRealPart x) ^ n)
    (fun p _ ↦ ∑' n : ℕ, ((f_p p).coeff n : ℚ_[p]) * (adelePadicPart x p) ^ n)
    (Eventually.of_forall fun p ↦ @hnorm_p p.1 ⟨p.2⟩), adeleRealPart_mkAdele _ _ _, fun p _ ↦ ?_⟩
  rw [adelePadicPart_mkAdele]
  exact ⟨rfl, hnorm_p p⟩

end Papers.arxiv_1809_07705
