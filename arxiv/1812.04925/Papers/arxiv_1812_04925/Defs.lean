module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingo Schoolmann, "On Bohr's theorem for
   general Dirichlet series", arXiv:1812.04925, https://arxiv.org/abs/1812.04925. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# General Dirichlet Series, Abscissas, Riesz Means, and Frequency Classes

Foundational definitions and basic API for Ingo Schoolmann, *On Bohr's theorem for general
Dirichlet series* (`arXiv:1812.04925`, Sections 1–4):

* **Right half-planes and frequencies**: `rightHalfPlane`, `shiftedRightHalfPlane`, `verticalLine`,
  and `IsFrequency` for strictly increasing nonnegative real sequences $\lambda = (\lambda_n)$
  tending to $+\infty$ (using 0-based `ℕ` indexing, where $n = 0$ corresponds to the first term).
* **General Dirichlet series, partial sums, and typical Riesz means**: `dirichletTerm`,
  `partialSum`, `rieszMean`, and `rieszSum` ($A^k(x) = \sum_{\lambda_n < x} a_n (x - \lambda_n)^k$).
* **Convergence predicates and abscissas**: `ConvergesAt`, `ConvergesOnRightHalfPlane`,
  `AbsConvergesOnRightHalfPlane`, `UniformlyConvergesOnRightHalfPlane`,
  `BoundedOnRightHalfPlane`, `HasBoundedHolomorphicExtOn`, and the extended-real abscissas
  `abscissaConv` ($\sigma_c$), `abscissaAbsConv` ($\sigma_a$), `abscissaUnifConv` ($\sigma_u$),
  `abscissaBounded` ($\sigma_b$), `abscissaBoundedExt` ($\sigma_b^{ext}$), `abscissaRieszUnif`
  ($\sigma_u^k$), and `bohrExponent` ($L(\lambda)$).
* **Spaces $\mathcal{D}_\infty^{ext}(\lambda)$ and $\mathcal{D}_\infty(\lambda)$**:
  `DInftyExt`, `DInfty`, unique holomorphic extension `DInftyExt.extFun`, supremum seminorm
  `DInftyExt.norm`, partial-sum operator `partialSumOp`, and `HasBohrProperty`.
* **Frequency regularity conditions and almost periodicity**: `SatisfiesBohrCondition` (`(BC)`),
  `SatisfiesLandauCondition` (`(LC)`), `SatisfiesPolyGapCondition`, and
  `IsUniformlyAlmostPeriodic`.

## Main declarations

- `rightHalfPlane`, `shiftedRightHalfPlane`, `verticalLine`, `IsFrequency`
- `IsBoundedHolomorphicOn`, `supNormOn`
- `dirichletTerm`, `partialSum`, `rieszIndexBound`, `rieszMean`, `rieszSum`
- `ConvergesAt`, `abscissaConv`, `abscissaAbsConv`, `abscissaUnifConv`, `abscissaBounded`,
  `abscissaBoundedExt`, `abscissaRieszUnif`, `bohrExponent`
- `DInftyExt`, `DInfty`, `DInftyExt.extFun`, `DInftyExt.norm`, `partialSumOp`,
  `HasBohrProperty`
- `SatisfiesBohrCondition`, `SatisfiesLandauCondition`, `SatisfiesPolyGapCondition`,
  `IsUniformlyAlmostPeriodic`

## Source correspondence

- `main.tex` (`arXiv:1812.04925v1`), Section 1 (Eqs. (2)–(4)), Section 2 (Definitions 2.1–2.3),
  Section 3, and Section 4 (Eqs. (25)–(26)).

## Formalization notes

None in this definitions module.
-/

@[expose] public section

namespace Papers.arxiv_1812_04925

open Filter MeasureTheory Complex Set
open scoped Topology

/-! ### Half-planes and frequencies -/

/-- The open right half-plane $[\mathrm{Re} > 0] = \{s \in \mathbb{C} : 0 < \mathrm{Re}(s)\}$. -/
def rightHalfPlane : Set ℂ := {s : ℂ | 0 < s.re}

/-- The shifted open right half-plane $[\mathrm{Re} > \sigma] = \{s \in \mathbb{C} : \sigma <
\mathrm{Re}(s)\}$. -/
def shiftedRightHalfPlane (σ : ℝ) : Set ℂ := {s : ℂ | σ < s.re}

/-- The vertical line $[\mathrm{Re} = \sigma] = \{s \in \mathbb{C} : \mathrm{Re}(s) = \sigma\}$. -/
def verticalLine (σ : ℝ) : Set ℂ := {s : ℂ | s.re = σ}

@[simp, grind =]
lemma mem_rightHalfPlane {s : ℂ} : s ∈ rightHalfPlane ↔ 0 < s.re := Iff.rfl

@[simp, grind =]
lemma mem_shiftedRightHalfPlane {σ : ℝ} {s : ℂ} : s ∈ shiftedRightHalfPlane σ ↔ σ < s.re := Iff.rfl

@[simp, grind =]
lemma mem_verticalLine {σ : ℝ} {s : ℂ} : s ∈ verticalLine σ ↔ s.re = σ := Iff.rfl

lemma shiftedRightHalfPlane_zero : shiftedRightHalfPlane 0 = rightHalfPlane := rfl

lemma isOpen_shiftedRightHalfPlane (σ : ℝ) : IsOpen (shiftedRightHalfPlane σ) :=
  isOpen_lt continuous_const Complex.continuous_re

lemma isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_shiftedRightHalfPlane 0

lemma convex_shiftedRightHalfPlane (σ : ℝ) : Convex ℝ (shiftedRightHalfPlane σ) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_shiftedRightHalfPlane, smul_re, add_re, smul_eq_mul] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · have ha' : a * σ < a * x.re := mul_lt_mul_of_pos_left hx ha_pos
    have hb' : b * σ ≤ b * y.re := mul_le_mul_of_nonneg_left hy.le hb
    have habσ : a * σ + b * σ = σ := by linear_combination hab * σ
    linarith

lemma isPreconnected_shiftedRightHalfPlane (σ : ℝ) : IsPreconnected (shiftedRightHalfPlane σ) :=
  (convex_shiftedRightHalfPlane σ).isPreconnected

lemma isPreconnected_rightHalfPlane : IsPreconnected rightHalfPlane :=
  isPreconnected_shiftedRightHalfPlane 0

/-- A frequency $\lambda = (\lambda_n)_{n \in \mathbb{N}}$ is a strictly increasing nonnegative real
sequence tending to $+\infty$. -/
def IsFrequency (lam : ℕ → ℝ) : Prop :=
  StrictMono lam ∧ 0 ≤ lam 0 ∧ Tendsto lam atTop atTop

lemma isFrequency_def (lam : ℕ → ℝ) :
    IsFrequency lam ↔ StrictMono lam ∧ 0 ≤ lam 0 ∧ Tendsto lam atTop atTop := Iff.rfl

namespace IsFrequency

variable {lam : ℕ → ℝ}

lemma strictMono (h : IsFrequency lam) : StrictMono lam := h.1

lemma zero_nonneg (h : IsFrequency lam) : 0 ≤ lam 0 := h.2.1

lemma tendsto_atTop (h : IsFrequency lam) : Tendsto lam atTop atTop := h.2.2

lemma nonneg (h : IsFrequency lam) (n : ℕ) : 0 ≤ lam n :=
  h.zero_nonneg.trans (h.strictMono.monotone (Nat.zero_le n))

lemma pos_of_pos (h : IsFrequency lam) {n : ℕ} (hn : 0 < n) : 0 < lam n :=
  h.zero_nonneg.trans_lt (h.strictMono hn)

lemma sub_pos (h : IsFrequency lam) {m n : ℕ} (hmn : m < n) : 0 < lam n - lam m :=
  _root_.sub_pos.mpr (h.strictMono hmn)

lemma succ_sub_pos (h : IsFrequency lam) (n : ℕ) : 0 < lam (n + 1) - lam n :=
  h.sub_pos (Nat.lt_succ_self n)

lemma succ_pos (h : IsFrequency lam) (n : ℕ) : 0 < lam (n + 1) :=
  h.pos_of_pos (Nat.succ_pos n)

end IsFrequency

/-! ### General Dirichlet series, partial sums, and Riesz typical means -/

/-- The $n$-th term $a_n e^{-\lambda_n s}$ of a $\lambda$-Dirichlet series at $s \in \mathbb{C}$. -/
noncomputable def dirichletTerm (lam : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  a n * Complex.exp (-(lam n : ℂ) * s)

lemma dirichletTerm_def (lam : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) (s : ℂ) :
    dirichletTerm lam a n s = a n * Complex.exp (-(lam n : ℂ) * s) := rfl

@[simp]
lemma norm_dirichletTerm (lam : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) (s : ℂ) :
    ‖dirichletTerm lam a n s‖ = ‖a n‖ * Real.exp (-lam n * s.re) := by
  simp [dirichletTerm_def, Complex.norm_exp]

/-- The partial sum $\sum_{n=0}^{N} a_n e^{-\lambda_n s}$ of length $N + 1$ (corresponding to
1-based $S_{N+1}$). -/
noncomputable def partialSum (lam : ℕ → ℝ) (a : ℕ → ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), dirichletTerm lam a n s

lemma partialSum_def (lam : ℕ → ℝ) (a : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    partialSum lam a N s = ∑ n ∈ Finset.range (N + 1), a n * Complex.exp (-(lam n : ℂ) * s) := rfl

/-- An index bound $M(x)$ such that every $n$ with $\lambda_n < x$ satisfies $n < M(x)$. -/
noncomputable def rieszIndexBound (lam : ℕ → ℝ) (x : ℝ) : ℕ :=
  sInf {M : ℕ | ∀ n : ℕ, M ≤ n → x ≤ lam n}

lemma rieszIndexBound_spec {lam : ℕ → ℝ} (hlam : IsFrequency lam) (x : ℝ) {n : ℕ}
    (hn : lam n < x) : n < rieszIndexBound lam x := by
  have hne : {M : ℕ | ∀ m : ℕ, M ≤ m → x ≤ lam m}.Nonempty := by
    obtain ⟨M, hM⟩ := (tendsto_atTop.mp hlam.tendsto_atTop x).exists_forall_of_atTop
    exact ⟨M, hM⟩
  by_contra hle
  push Not at hle
  have hmem : ∀ m, rieszIndexBound lam x ≤ m → x ≤ lam m := Nat.sInf_mem hne
  exact not_lt_of_ge (hmem n hle) hn

lemma sum_filter_lt_eq_of_le {lam : ℕ → ℝ} (hlam : IsFrequency lam) {x : ℝ} {M : ℕ}
    (hM : ∀ n, M ≤ n → x ≤ lam n) (g : ℕ → ℂ) :
    ∑ n ∈ (Finset.range (rieszIndexBound lam x)).filter (fun n ↦ lam n < x), g n =
      ∑ n ∈ (Finset.range M).filter (fun n ↦ lam n < x), g n := by
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ ↦ rfl)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    refine ⟨?_, hn.2⟩
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (hM n hle) hn.2
  · intro n hn
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, not_and] at hn
    exact absurd hn.1.2 (hn.2 (rieszIndexBound_spec hlam x hn.1.2))

/-- The typical Riesz mean of order $k > 0$ at $x \in \mathbb{R}$:
$R_x^k(D)(s) = \sum_{\lambda_n < x} a_n (1 - \lambda_n / x)^k e^{-\lambda_n s}$ for $x > 0$,
and $0$ for $x \le 0$. -/
noncomputable def rieszMean (lam : ℕ → ℝ) (a : ℕ → ℂ) (k x : ℝ) (s : ℂ) : ℂ :=
  if x ≤ 0 then 0 else
    ∑ n ∈ (Finset.range (rieszIndexBound lam x)).filter (fun n ↦ lam n < x),
      (((1 - lam n / x) ^ k : ℝ) : ℂ) * dirichletTerm lam a n s

lemma rieszMean_def (lam : ℕ → ℝ) (a : ℕ → ℂ) (k x : ℝ) (s : ℂ) :
    rieszMean lam a k x s =
      if x ≤ 0 then 0 else
        ∑ n ∈ (Finset.range (rieszIndexBound lam x)).filter (fun n ↦ lam n < x),
          (((1 - lam n / x) ^ k : ℝ) : ℂ) * dirichletTerm lam a n s := rfl

@[simp]
lemma rieszMean_of_nonpos (lam : ℕ → ℝ) (a : ℕ → ℂ) (k : ℝ) {x : ℝ} (hx : x ≤ 0) (s : ℂ) :
    rieszMean lam a k x s = 0 := by
  simp [rieszMean_def, hx]

lemma rieszMean_of_pos (lam : ℕ → ℝ) (a : ℕ → ℂ) (k : ℝ) {x : ℝ} (hx : 0 < x) (s : ℂ) :
    rieszMean lam a k x s =
      ∑ n ∈ (Finset.range (rieszIndexBound lam x)).filter (fun n ↦ lam n < x),
        (((1 - lam n / x) ^ k : ℝ) : ℂ) * dirichletTerm lam a n s := by
  simp [rieszMean_def, not_le.mpr hx]

/-- The Riesz summatory function $A^k(x) = \sum_{\lambda_n < x} a_n (x - \lambda_n)^k$
(with $0^0 = 1$ when $k = 0$). -/
noncomputable def rieszSum (lam : ℕ → ℝ) (a : ℕ → ℂ) (k x : ℝ) : ℂ :=
  ∑ n ∈ (Finset.range (rieszIndexBound lam x)).filter (fun n ↦ lam n < x),
    a n * (((x - lam n) ^ k : ℝ) : ℂ)

lemma rieszSum_def (lam : ℕ → ℝ) (a : ℕ → ℂ) (k x : ℝ) :
    rieszSum lam a k x =
      ∑ n ∈ (Finset.range (rieszIndexBound lam x)).filter (fun n ↦ lam n < x),
        a n * (((x - lam n) ^ k : ℝ) : ℂ) := rfl

lemma rieszSum_of_nonpos {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ) (k : ℝ)
    {x : ℝ} (hx : x ≤ 0) : rieszSum lam a k x = 0 := by
  rw [rieszSum_def]
  apply Finset.sum_eq_zero
  intro n hn
  have hlt : lam n < x := (Finset.mem_filter.mp hn).2
  linarith [hlam.nonneg n]

lemma rieszMean_eq_div_rpow {lam : ℕ → ℝ} (a : ℕ → ℂ) (k : ℝ) {x : ℝ} (hx : 0 < x) (s : ℂ) :
    rieszMean lam a k x s =
      ((x ^ (-k) : ℝ) : ℂ) * rieszSum lam (fun n ↦ dirichletTerm lam a n s) k x := by
  rw [rieszMean_of_pos _ _ _ hx, rieszSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hlt : lam n < x := (Finset.mem_filter.mp hn).2
  have hsub : 0 ≤ x - lam n := sub_nonneg.mpr hlt.le
  have h1 : 1 - lam n / x = (x - lam n) * x⁻¹ := by field_simp [hx.ne']
  rw [h1, Real.mul_rpow hsub (inv_nonneg.mpr hx.le), Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
  push_cast
  ring

/-! ### Convergence predicates and abscissas -/

/-- Ordinary convergence of $\sum_{n=0}^\infty a_n e^{-\lambda_n s}$ at $s \in \mathbb{C}$, defined
as convergence of the sequence of partial sums $\sum_{n=0}^N a_n e^{-\lambda_n s}$ as
$N \to \infty$. -/
def ConvergesAt (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) : Prop :=
  ∃ L : ℂ, Tendsto (fun N ↦ partialSum lam a N s) atTop (𝓝 L)

lemma convergesAt_def (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) :
    ConvergesAt lam a s ↔ ∃ L : ℂ, Tendsto (fun N ↦ partialSum lam a N s) atTop (𝓝 L) := Iff.rfl

/-- The ordinary sum $\sum_{n=0}^\infty a_n e^{-\lambda_n s} = \lim_{N \to \infty} \sum_{n=0}^N
a_n e^{-\lambda_n s}$ (equal to `0` when the partial sums do not converge). -/
noncomputable def seriesSum (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  limUnder atTop (fun N ↦ partialSum lam a N s)

lemma seriesSum_def (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) :
    seriesSum lam a s = limUnder atTop (fun N ↦ partialSum lam a N s) := rfl

lemma ConvergesAt.tendsto_partialSum {lam : ℕ → ℝ} {a : ℕ → ℂ} {s : ℂ}
    (h : ConvergesAt lam a s) :
    Tendsto (fun N ↦ partialSum lam a N s) atTop (𝓝 (seriesSum lam a s)) :=
  tendsto_nhds_limUnder h

lemma ConvergesAt.seriesSum_eq {lam : ℕ → ℝ} {a : ℕ → ℂ} {s L : ℂ}
    (h : Tendsto (fun N ↦ partialSum lam a N s) atTop (𝓝 L)) :
    seriesSum lam a s = L :=
  h.limUnder_eq

lemma convergesAt_of_summable {lam : ℕ → ℝ} {a : ℕ → ℂ} {s : ℂ}
    (h : Summable (fun n ↦ dirichletTerm lam a n s)) :
    ConvergesAt lam a s :=
  ⟨∑' n, dirichletTerm lam a n s,
    h.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)⟩

lemma seriesSum_eq_tsum_of_summable {lam : ℕ → ℝ} {a : ℕ → ℂ} {s : ℂ}
    (h : Summable (fun n ↦ dirichletTerm lam a n s)) :
    seriesSum lam a s = ∑' n, dirichletTerm lam a n s :=
  ConvergesAt.seriesSum_eq (h.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

/-- Ordinary convergence on the half-plane $[\mathrm{Re} > \sigma]$. -/
def ConvergesOnRightHalfPlane (lam : ℕ → ℝ) (a : ℕ → ℂ) (σ : ℝ) : Prop :=
  ∀ s ∈ shiftedRightHalfPlane σ, ConvergesAt lam a s

/-- Absolute convergence on the half-plane $[\mathrm{Re} > \sigma]$. -/
def AbsConvergesOnRightHalfPlane (lam : ℕ → ℝ) (a : ℕ → ℂ) (σ : ℝ) : Prop :=
  ∀ s ∈ shiftedRightHalfPlane σ, Summable (fun n ↦ ‖dirichletTerm lam a n s‖)

/-- Uniform convergence of partial sums on $[\mathrm{Re} > \sigma]$. -/
def UniformlyConvergesOnRightHalfPlane (lam : ℕ → ℝ) (a : ℕ → ℂ) (σ : ℝ) : Prop :=
  ∃ g : ℂ → ℂ, TendstoUniformlyOn (fun N s ↦ partialSum lam a N s) g atTop
    (shiftedRightHalfPlane σ)

/-- Convergence and boundedness of the limit function on $[\mathrm{Re} > \sigma]$. -/
def BoundedOnRightHalfPlane (lam : ℕ → ℝ) (a : ℕ → ℂ) (σ : ℝ) : Prop :=
  ConvergesOnRightHalfPlane lam a σ ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ shiftedRightHalfPlane σ, ‖seriesSum lam a s‖ ≤ M

/-- A function $f : \mathbb{C} \to \mathbb{C}$ is bounded holomorphic on $\Omega \subseteq
\mathbb{C}$ if it is complex-differentiable and uniformly bounded in modulus on $\Omega$. -/
def IsBoundedHolomorphicOn (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Ω, ‖f z‖ ≤ M

/-- Supremum seminorm $\sup_{z \in \Omega} \|f(z)\|$ on a subset $\Omega \subseteq \mathbb{C}$
(equal to `0` when $\Omega = \emptyset$). -/
noncomputable def supNormOn (Ω : Set ℂ) (f : ℂ → ℂ) : ℝ :=
  ⨆ z : Ω, ‖f z.1‖

lemma supNormOn_def (Ω : Set ℂ) (f : ℂ → ℂ) :
    supNormOn Ω f = ⨆ z : Ω, ‖f z.1‖ := rfl

lemma supNormOn_nonneg (Ω : Set ℂ) (f : ℂ → ℂ) : 0 ≤ supNormOn Ω f :=
  Real.iSup_nonneg fun z : Ω ↦ norm_nonneg (f z.1)

lemma norm_apply_le_supNormOn {Ω : Set ℂ} {f : ℂ → ℂ} (hf : IsBoundedHolomorphicOn Ω f)
    {z : ℂ} (hz : z ∈ Ω) : ‖f z‖ ≤ supNormOn Ω f := by
  rcases hf.2 with ⟨M, _, hM⟩
  exact le_ciSup (f := fun w : Ω ↦ ‖f w.1‖) ⟨M, by rintro _ ⟨w, rfl⟩; exact hM w.1 w.2⟩ ⟨z, hz⟩

lemma supNormOn_le_of_forall_norm_le {Ω : Set ℂ} {f : ℂ → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ Ω, ‖f z‖ ≤ M) : supNormOn Ω f ≤ M := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · simpa [supNormOn_def] using hM0
  · have : Nonempty Ω := hne.to_subtype
    exact ciSup_le fun z ↦ hM z.1 z.2

/-- Existence of a bounded holomorphic extension $f$ of $\sum a_n e^{-\lambda_n s}$ to
$[\mathrm{Re} > \sigma]$ agreeing with the series on some $[\mathrm{Re} > \sigma_0]$ ($\sigma_0 \ge
\sigma$). -/
def HasBoundedHolomorphicExtOn (lam : ℕ → ℝ) (a : ℕ → ℂ) (σ : ℝ) (f : ℂ → ℂ) : Prop :=
  IsBoundedHolomorphicOn (shiftedRightHalfPlane σ) f ∧
    ∃ σ₀ : ℝ, σ ≤ σ₀ ∧ ∀ s ∈ shiftedRightHalfPlane σ₀,
      Tendsto (fun N ↦ partialSum lam a N s) atTop (𝓝 (f s))

/-- Abscissa of ordinary convergence $\sigma_c(D) \in [-\infty, +\infty]$. -/
noncomputable def abscissaConv (lam : ℕ → ℝ) (a : ℕ → ℂ) : EReal :=
  sInf {x : EReal | ∃ σ : ℝ, x = (σ : EReal) ∧ ConvergesOnRightHalfPlane lam a σ}

/-- Abscissa of absolute convergence $\sigma_a(D) \in [-\infty, +\infty]$. -/
noncomputable def abscissaAbsConv (lam : ℕ → ℝ) (a : ℕ → ℂ) : EReal :=
  sInf {x : EReal | ∃ σ : ℝ, x = (σ : EReal) ∧ AbsConvergesOnRightHalfPlane lam a σ}

/-- Abscissa of uniform convergence $\sigma_u(D) \in [-\infty, +\infty]$. -/
noncomputable def abscissaUnifConv (lam : ℕ → ℝ) (a : ℕ → ℂ) : EReal :=
  sInf {x : EReal | ∃ σ : ℝ, x = (σ : EReal) ∧ UniformlyConvergesOnRightHalfPlane lam a σ}

/-- Abscissa of boundedness $\sigma_b(D) \in [-\infty, +\infty]$. -/
noncomputable def abscissaBounded (lam : ℕ → ℝ) (a : ℕ → ℂ) : EReal :=
  sInf {x : EReal | ∃ σ : ℝ, x = (σ : EReal) ∧ BoundedOnRightHalfPlane lam a σ}

/-- Abscissa of bounded holomorphic extension $\sigma_b^{ext}(D) \in [-\infty, +\infty]$. -/
noncomputable def abscissaBoundedExt (lam : ℕ → ℝ) (a : ℕ → ℂ) : EReal :=
  sInf {x : EReal | ∃ σ : ℝ, x = (σ : EReal) ∧ ∃ f : ℂ → ℂ, HasBoundedHolomorphicExtOn lam a σ f}

/-- Abscissa of uniform Riesz summability of order $k > 0$:
$\sigma_u^k(D) = \inf \{\sigma \in \mathbb{R} \mid (R_x^k(D)) \text{ converges uniformly on }
[\mathrm{Re} > \sigma] \text{ as } x \to \infty\}$. -/
noncomputable def abscissaRieszUnif (lam : ℕ → ℝ) (a : ℕ → ℂ) (k : ℝ) : EReal :=
  sInf {x : EReal | ∃ σ : ℝ, x = (σ : EReal) ∧
    ∃ g : ℂ → ℂ, TendstoUniformlyOn (fun y s ↦ rieszMean lam a k y s) g atTop
      (shiftedRightHalfPlane σ)}

lemma abscissaRieszUnif_def (lam : ℕ → ℝ) (a : ℕ → ℂ) (k : ℝ) :
    abscissaRieszUnif lam a k =
      sInf {x : EReal | ∃ σ : ℝ, x = (σ : EReal) ∧
        ∃ g : ℂ → ℂ, TendstoUniformlyOn (fun y s ↦ rieszMean lam a k y s) g atTop
          (shiftedRightHalfPlane σ)} := rfl

/-- Guarded logarithmic term $\frac{\log (N + 1)}{\lambda_N} \in [-\infty, +\infty]$ (taking value
$\bot$ when $\lambda_N \le 0$). -/
noncomputable def bohrExponentTerm (lam : ℕ → ℝ) (N : ℕ) : EReal :=
  if lam N ≤ 0 then ⊥ else ((Real.log ((N : ℝ) + 1) / lam N : ℝ) : EReal)

lemma bohrExponentTerm_def (lam : ℕ → ℝ) (N : ℕ) :
    bohrExponentTerm lam N =
      if lam N ≤ 0 then ⊥ else ((Real.log ((N : ℝ) + 1) / lam N : ℝ) : EReal) := rfl

/-- Bohr's frequency exponent $L(\lambda) = \limsup_{N \to \infty} \frac{\log (N + 1)}{\lambda_N}
\in [-\infty, +\infty]$. -/
noncomputable def bohrExponent (lam : ℕ → ℝ) : EReal :=
  limsup (bohrExponentTerm lam) atTop

lemma abscissaConv_le_abscissaBounded (lam : ℕ → ℝ) (a : ℕ → ℂ) :
    abscissaConv lam a ≤ abscissaBounded lam a := by
  refine sInf_le_sInf ?_
  rintro x ⟨σ, rfl, hconv, _⟩
  exact ⟨σ, rfl, hconv⟩

lemma norm_partialSum_le_on_shiftedRightHalfPlane {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) (N : ℕ) {σ : ℝ} {s : ℂ} (hs : s ∈ shiftedRightHalfPlane σ) :
    ‖partialSum lam a N s‖ ≤ ∑ n ∈ Finset.range (N + 1), ‖a n‖ * Real.exp (-lam n * σ) := by
  rw [partialSum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_dirichletTerm]
  have hle : -lam n * s.re ≤ -lam n * σ := by
    nlinarith [hlam.nonneg n, show σ < s.re from hs]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (norm_nonneg _)

lemma abscissaBounded_le_abscissaUnifConv {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) : abscissaBounded lam a ≤ abscissaUnifConv lam a := by
  refine sInf_le_sInf ?_
  rintro x ⟨σ, rfl, g, hunif⟩
  refine ⟨σ, rfl, fun s hs ↦ ⟨g s, hunif.tendsto_at hs⟩, ?_⟩
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif 1 zero_lt_one).exists
  let B := ∑ n ∈ Finset.range (N + 1), ‖a n‖ * Real.exp (-lam n * σ)
  refine ⟨B + 1, by positivity, fun s hs ↦ ?_⟩
  have hgs : seriesSum lam a s = g s := ConvergesAt.seriesSum_eq (hunif.tendsto_at hs)
  rw [hgs]
  have hdist : dist (g s) (partialSum lam a N s) < 1 := hN s hs
  rw [dist_eq_norm] at hdist
  have htri : ‖g s‖ ≤ ‖g s - partialSum lam a N s‖ + ‖partialSum lam a N s‖ := by
    simpa using norm_add_le (g s - partialSum lam a N s) (partialSum lam a N s)
  linarith [norm_partialSum_le_on_shiftedRightHalfPlane hlam a N hs]

lemma abscissaUnifConv_le_abscissaAbsConv {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) : abscissaUnifConv lam a ≤ abscissaAbsConv lam a := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨r, hr, hrc⟩ := EReal.exists_between_coe_real hc
  obtain ⟨x, ⟨σ, rfl, habs⟩, hxr⟩ := sInf_lt_iff.mp hr
  have hσr : σ < r := EReal.coe_lt_coe_iff.mp hxr
  let s₀ : ℂ := (r : ℂ)
  have hs₀ : s₀ ∈ shiftedRightHalfPlane σ := by simp [s₀, hσr]
  have hsum : Summable (fun n ↦ ‖a n‖ * Real.exp (-lam n * r)) := by
    simpa [s₀, norm_dirichletTerm] using habs s₀ hs₀
  have hunif : UniformlyConvergesOnRightHalfPlane lam a r := by
    refine ⟨fun s ↦ ∑' n, dirichletTerm lam a n s, ?_⟩
    have hu := tendstoUniformlyOn_tsum_nat (s := shiftedRightHalfPlane r) hsum
      (fun n (s : ℂ) hs ↦ by
        rw [norm_dirichletTerm]
        have hle : -lam n * s.re ≤ -lam n * r := by
          nlinarith [hlam.nonneg n, show r < s.re from hs]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (norm_nonneg _))
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (hu ε hε)] with N hN s hs
    exact hN s hs
  exact (sInf_le (s := {x : EReal | ∃ σ : ℝ, x = (σ : EReal) ∧
    UniformlyConvergesOnRightHalfPlane lam a σ}) ⟨r, rfl, hunif⟩).trans hrc.le

/-! ### Spaces $\mathcal{D}_\infty^{ext}(\lambda)$ and $\mathcal{D}_\infty(\lambda)$ -/

/-- Membership predicate for $\mathcal{D}_\infty^{ext}(\lambda)$: $D = \sum a_n e^{-\lambda_n s}$
converges somewhere and extends to a bounded holomorphic function on $[\mathrm{Re} > 0]$. -/
def InDInftyExt (lam : ℕ → ℝ) (a : ℕ → ℂ) : Prop :=
  (∃ s₀ : ℂ, ConvergesAt lam a s₀) ∧ ∃ f : ℂ → ℂ, HasBoundedHolomorphicExtOn lam a 0 f

/-- Membership predicate for $\mathcal{D}_\infty(\lambda)$: $D = \sum a_n e^{-\lambda_n s}$
converges on $[\mathrm{Re} > 0]$ and defines a bounded function there. -/
def InDInfty (lam : ℕ → ℝ) (a : ℕ → ℂ) : Prop :=
  BoundedOnRightHalfPlane lam a 0

/-- The vector space $\mathcal{D}_\infty^{ext}(\lambda)$ of somewhere convergent
$\lambda$-Dirichlet series admitting a bounded holomorphic extension to $[\mathrm{Re} > 0]$. -/
def DInftyExt (lam : ℕ → ℝ) : Type :=
  {a : ℕ → ℂ // InDInftyExt lam a}

/-- The subspace $\mathcal{D}_\infty(\lambda) \subseteq \mathcal{D}_\infty^{ext}(\lambda)$ of
$\lambda$-Dirichlet series converging and bounded on $[\mathrm{Re} > 0]$. -/
def DInfty (lam : ℕ → ℝ) : Type :=
  {a : ℕ → ℂ // InDInfty lam a}

/-- Uniqueness of bounded holomorphic extension on $[\mathrm{Re} > 0]$ for any
$D \in \mathcal{D}_\infty^{ext}(\lambda)$. -/
theorem eqOn_rightHalfPlane_of_hasBoundedHolomorphicExtOn {lam : ℕ → ℝ} {a : ℕ → ℂ}
    {f₁ f₂ : ℂ → ℂ} (hf₁ : HasBoundedHolomorphicExtOn lam a 0 f₁)
    (hf₂ : HasBoundedHolomorphicExtOn lam a 0 f₂) :
    EqOn f₁ f₂ rightHalfPlane := by
  obtain ⟨⟨hd₁, _⟩, σ₁, hσ₁0, hsum₁⟩ := hf₁
  obtain ⟨⟨hd₂, _⟩, σ₂, hσ₂0, hsum₂⟩ := hf₂
  let σ := max σ₁ σ₂
  have hσ0 : 0 ≤ σ := hσ₁0.trans (le_max_left σ₁ σ₂)
  have hsub : shiftedRightHalfPlane σ ⊆ rightHalfPlane := fun z hz ↦
    lt_of_le_of_lt hσ0 hz
  have heq_sub : EqOn f₁ f₂ (shiftedRightHalfPlane σ) := by
    intro z hz
    have hz₁ : z ∈ shiftedRightHalfPlane σ₁ := lt_of_le_of_lt (le_max_left σ₁ σ₂) hz
    have hz₂ : z ∈ shiftedRightHalfPlane σ₂ := lt_of_le_of_lt (le_max_right σ₁ σ₂) hz
    exact tendsto_nhds_unique (hsum₁ z hz₁) (hsum₂ z hz₂)
  have hne : (shiftedRightHalfPlane σ).Nonempty := ⟨((σ + 1 : ℝ) : ℂ), by simp⟩
  obtain ⟨z₀, hz₀⟩ := hne
  have hnhds : shiftedRightHalfPlane σ ∈ 𝓝 z₀ :=
    (isOpen_shiftedRightHalfPlane σ).mem_nhds hz₀
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f₁ z = f₂ z := by
    have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ shiftedRightHalfPlane σ := hnhds
    exact (h1.filter_mono nhdsWithin_le_nhds).frequently.mono fun z hz ↦ heq_sub hz
  exact (hd₁.analyticOnNhd isOpen_rightHalfPlane).eqOn_of_preconnected_of_frequently_eq
    (hd₂.analyticOnNhd isOpen_rightHalfPlane) isPreconnected_rightHalfPlane
    (hsub hz₀) hfreq

/-- The unique bounded holomorphic extension $f : \mathbb{C} \to \mathbb{C}$ on $[\mathrm{Re} > 0]$
attached to $D \in \mathcal{D}_\infty^{ext}(\lambda)$. -/
noncomputable def DInftyExt.extFun {lam : ℕ → ℝ} (D : DInftyExt lam) : ℂ → ℂ :=
  Classical.choose D.2.2

theorem DInftyExt.hasBoundedHolomorphicExtOn_extFun {lam : ℕ → ℝ} (D : DInftyExt lam) :
    HasBoundedHolomorphicExtOn lam D.1 0 (D.extFun) :=
  Classical.choose_spec D.2.2

theorem DInftyExt.isBoundedHolomorphicOn_extFun {lam : ℕ → ℝ} (D : DInftyExt lam) :
    IsBoundedHolomorphicOn rightHalfPlane (D.extFun) :=
  (D.hasBoundedHolomorphicExtOn_extFun).1

theorem DInftyExt.eqOn_extFun {lam : ℕ → ℝ} (D : DInftyExt lam) {f : ℂ → ℂ}
    (hf : HasBoundedHolomorphicExtOn lam D.1 0 f) :
    EqOn f D.extFun rightHalfPlane :=
  eqOn_rightHalfPlane_of_hasBoundedHolomorphicExtOn hf D.hasBoundedHolomorphicExtOn_extFun

/-- The supremum seminorm $\|D\|_\infty = \sup_{\mathrm{Re}(s) > 0} |f(s)|$ on
$\mathcal{D}_\infty^{ext}(\lambda)$ (proved to be a genuine norm in `DInftySpace`). -/
noncomputable def DInftyExt.norm {lam : ℕ → ℝ} (D : DInftyExt lam) : ℝ :=
  supNormOn rightHalfPlane D.extFun

lemma DInftyExt.norm_def {lam : ℕ → ℝ} (D : DInftyExt lam) :
    D.norm = supNormOn rightHalfPlane D.extFun := rfl

lemma DInftyExt.norm_nonneg {lam : ℕ → ℝ} (D : DInftyExt lam) : 0 ≤ D.norm :=
  supNormOn_nonneg rightHalfPlane D.extFun

lemma DInftyExt.norm_extFun_apply_le {lam : ℕ → ℝ} (D : DInftyExt lam) {s : ℂ}
    (hs : s ∈ rightHalfPlane) : ‖D.extFun s‖ ≤ D.norm :=
  norm_apply_le_supNormOn D.isBoundedHolomorphicOn_extFun hs

lemma DInftyExt.norm_le_of_forall_norm_le {lam : ℕ → ℝ} (D : DInftyExt lam) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ s ∈ rightHalfPlane, ‖D.extFun s‖ ≤ M) : D.norm ≤ M :=
  supNormOn_le_of_forall_norm_le hM0 hM

lemma differentiableOn_partialSum (lam : ℕ → ℝ) (b : ℕ → ℂ) (N : ℕ) (Ω : Set ℂ) :
    DifferentiableOn ℂ (partialSum lam b N) Ω := by
  have h : partialSum lam b N = fun s ↦ ∑ n ∈ Finset.range (N + 1),
      b n * Complex.exp (-(lam n : ℂ) * s) := rfl
  rw [h]
  exact (Differentiable.differentiableOn (𝕜 := ℂ) (by fun_prop))

/-- A finite Dirichlet polynomial $\sum_{n=0}^N b_n e^{-\lambda_n s}$ belongs to
$\mathcal{D}_\infty^{ext}(\lambda)$ with extension $s \mapsto \sum_{n=0}^N b_n e^{-\lambda_n s}$. -/
theorem inDInftyExt_finset_trunc {lam : ℕ → ℝ} (hlam : IsFrequency lam) (b : ℕ → ℂ) (N : ℕ) :
    InDInftyExt lam (fun n ↦ if n ≤ N then b n else 0) := by
  let a' : ℕ → ℂ := fun n ↦ if n ≤ N then b n else 0
  have hev : ∀ M ≥ N, partialSum lam a' M = partialSum lam b N := by
    intro M hM
    ext s
    simp only [partialSum, dirichletTerm, a']
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM))]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      simp [hn']
    · intro n _ hnN
      have hn' : ¬ n ≤ N := fun h ↦ hnN (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
      simp [hn']
  refine ⟨⟨0, partialSum lam b N 0, tendsto_atTop_of_eventually_const fun M hM ↦ by
    rw [hev M hM]⟩, partialSum lam b N, ⟨differentiableOn_partialSum lam b N _, ?_⟩,
    0, le_rfl, fun s _ ↦ tendsto_atTop_of_eventually_const fun M hM ↦ by rw [hev M hM]⟩
  refine ⟨∑ n ∈ Finset.range (N + 1), ‖b n‖, by positivity, fun s hs ↦ ?_⟩
  simpa [Real.exp_zero] using norm_partialSum_le_on_shiftedRightHalfPlane hlam b N hs

/-- The partial-sum operator $S_N : \mathcal{D}_\infty^{ext}(\lambda) \to
\mathcal{D}_\infty^{ext}(\lambda)$ truncating a Dirichlet series to its first $N + 1$ terms. -/
noncomputable def partialSumOp {lam : ℕ → ℝ} (hlam : IsFrequency lam) (N : ℕ)
    (D : DInftyExt lam) : DInftyExt lam :=
  ⟨fun n ↦ if n ≤ N then D.1 n else 0, inDInftyExt_finset_trunc hlam D.1 N⟩

lemma partialSumOp_def {lam : ℕ → ℝ} (hlam : IsFrequency lam) (N : ℕ) (D : DInftyExt lam) :
    partialSumOp hlam N D =
      ⟨fun n ↦ if n ≤ N then D.1 n else 0, inDInftyExt_finset_trunc hlam D.1 N⟩ := rfl

theorem partialSumOp_extFun_eqOn {lam : ℕ → ℝ} (hlam : IsFrequency lam) (N : ℕ)
    (D : DInftyExt lam) :
    EqOn (partialSumOp hlam N D).extFun (partialSum lam D.1 N) rightHalfPlane := by
  intro s hs
  let a' : ℕ → ℂ := fun n ↦ if n ≤ N then D.1 n else 0
  have hev : ∀ M ≥ N, partialSum lam a' M = partialSum lam D.1 N := by
    intro M hM
    ext z
    simp only [partialSum, dirichletTerm, a']
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM))]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      simp [hn']
    · intro n _ hnN
      have hn' : ¬ n ≤ N := fun h ↦ hnN (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
      simp [hn']
  have hpoly : HasBoundedHolomorphicExtOn lam a' 0 (partialSum lam D.1 N) := by
    refine ⟨⟨differentiableOn_partialSum lam D.1 N _,
      ∑ n ∈ Finset.range (N + 1), ‖D.1 n‖, by positivity, fun z hz ↦ ?_⟩,
      0, le_rfl, fun z _ ↦ tendsto_atTop_of_eventually_const fun M hM ↦ by rw [hev M hM]⟩
    simpa [Real.exp_zero] using norm_partialSum_le_on_shiftedRightHalfPlane hlam D.1 N hz
  exact ((partialSumOp hlam N D).eqOn_extFun hpoly hs).symm

/-- Bohr's uniform convergence property holds for a frequency $\lambda$ if every
$D \in \mathcal{D}_\infty^{ext}(\lambda)$ converges uniformly on $[\mathrm{Re} > \varepsilon]$ for
all $\varepsilon > 0$. -/
def HasBohrProperty (lam : ℕ → ℝ) : Prop :=
  ∀ a : ℕ → ℂ, InDInftyExt lam a → ∀ ε : ℝ, 0 < ε → UniformlyConvergesOnRightHalfPlane lam a ε

/-! ### Frequency gap conditions and uniform almost periodicity -/

/-- Bohr's gap condition $(BC)$: $\exists l > 0,\ \forall \delta > 0,\ \exists C > 0,\ \forall n,\
\lambda_{n+1} - \lambda_n \ge C e^{-(l + \delta)\lambda_n}$. -/
def SatisfiesBohrCondition (lam : ℕ → ℝ) : Prop :=
  ∃ l : ℝ, 0 < l ∧ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, C * Real.exp (-(l + δ) * lam n) ≤ lam (n + 1) - lam n

/-- Landau's gap condition $(LC)$: $\forall \delta > 0,\ \exists C > 0,\ \forall n,\
\lambda_{n+1} - \lambda_n \ge C e^{-e^{\delta \lambda_n}}$. -/
def SatisfiesLandauCondition (lam : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, C * Real.exp (-Real.exp (δ * lam n)) ≤ lam (n + 1) - lam n

/-- Polynomial-exponent gap condition of order $d > 0$:
$\exists l > 0,\ \forall \delta > 0,\ \exists C > 0,\ \forall n,\
\lambda_{n+1} - \lambda_n \ge C e^{-(l + \delta)\lambda_n^d}$. -/
def SatisfiesPolyGapCondition (lam : ℕ → ℝ) (d : ℝ) : Prop :=
  ∃ l : ℝ, 0 < l ∧ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, C * Real.exp (-(l + δ) * (lam n) ^ d) ≤ lam (n + 1) - lam n

/-- A continuous function $g : \mathbb{R} \to \mathbb{C}$ is uniformly almost periodic (in the
sense of H. Bohr, `main.tex:531`) if for every $\varepsilon > 0$ there is $l > 0$ such that every
interval $[a, a + l]$ contains a translation number $\tau$ with
$\sup_{x \in \mathbb{R}} \|g(x + \tau) - g(x)\| \le \varepsilon$. -/
def IsUniformlyAlmostPeriodic (g : ℝ → ℂ) : Prop :=
  Continuous g ∧ ∀ ε : ℝ, 0 < ε → ∃ l : ℝ, 0 < l ∧ ∀ a : ℝ, ∃ τ ∈ Set.Icc a (a + l),
    ∀ x : ℝ, ‖g (x + τ) - g x‖ ≤ ε

lemma isUniformlyAlmostPeriodic_iff (g : ℝ → ℂ) :
    IsUniformlyAlmostPeriodic g ↔
      Continuous g ∧ ∀ ε : ℝ, 0 < ε → ∃ l : ℝ, 0 < l ∧ ∀ a : ℝ, ∃ τ ∈ Set.Icc a (a + l),
        ∀ x : ℝ, ‖g (x + τ) - g x‖ ≤ ε := Iff.rfl

end Papers.arxiv_1812_04925
