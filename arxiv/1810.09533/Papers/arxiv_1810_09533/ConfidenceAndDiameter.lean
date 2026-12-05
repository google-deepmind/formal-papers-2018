module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
B. J. K. Kleijn, J. van Waaij, "Asymptotic uncertainty quantification for communities in sparse
planted bi-section models", arXiv:1810.09533 (v3), https://arxiv.org/abs/1810.09533. Original paper
copyright (c) 2018 B. J. K. Kleijn, J. van Waaij, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Statistics.Bayesian.CredibleConfidence
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1810_09533.Defs
public import Papers.arxiv_1810_09533.TestingAndRecovery

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Planted Bisection Model: Confidence Sets and Credible-Set Diameters

Formalization of Section 4.1 and Proposition 4.3 of Section 4.2 of Kleijn–van Waaij
(`arXiv:1810.09533v3`, `pbm-jspi2.tex`; remote-contiguity results Lemma 4.4, Theorem 4.5, and
Appendix B Theorem B.3 live in `Papers/arxiv_1810_09533/RemoteContiguity.lean`):
1. **$k_n$-enlargements & minimal credible sets**: `pbmEnlarge` ($k_n$-enlargement under
   pair-exchange balls $B_n(\theta, k_n)$, Eq. (26)), `bisectionDiam_pbmEnlarge_le`,
   `IsMinimalOrderCredibleSet`, `IsMinimalDiamCredibleSet`, and their existence theorems.
2. **Posterior exact recovery to confidence sets (Theorem 4.1)**:
   `tendsto_pbmMeasure_mem_of_exact_recovery` (first sentence: coverage of arbitrary level-$c_n$
   credible sets under $\liminf_n c_n > 0$) and `eventually_unique_minimal_credible_singleton`
   (second sentence: minimal-order and minimal-diameter level-$c_n$ credible sets uniquely equal
   $\{\theta_{0,n}\}$ with high probability, with the upper bound $c_n \le 1 - \delta$).
3. **Almost-exact recovery to enlarged confidence sets and diameters (Theorem 4.2)**:
   `tendsto_pbmMeasure_mem_pbmEnlarge_of_almost_exact_recovery` (coverage of $k_n$-enlargements of
   arbitrary level-$c_n$ credible sets under $\liminf_n c_n > 0$),
   `tendsto_pbmMeasure_bisectionDiam_le_of_minimal_diam` (diameter bounds
   $\mathrm{diam}_n(D_n) \le 2 k_n$ and $\mathrm{diam}_n(C_n) \le 4 k_n$ for minimal-diameter
   credible sets with $c_n \le 1 - \delta$), and the level-`1` counterexamples
   `level_one_credible_eq_univ`, `minimal_order_level_one_credible_counterexample`, and
   `minimal_diam_level_one_credible_counterexample`.
4. **Direct credible-to-confidence coverage (Proposition 4.3)**:
   `pbmMeasure_mem_credible_ge_one_sub` and `tendsto_pbmMeasure_mem_credible_of_isLittleO`.
5. **Intended-domain non-vacuity**: `intended_domain_exact_recovery_and_confidence_witness`
   witnessing the sharp threshold-1 Chernoff–Hellinger window $1 < (\sqrt{a} - \sqrt{b})^2 < 2$.

## Main declarations
- Enlargements & minimal credible sets: `Papers.arxiv_1810_09533.pbmEnlarge`,
  `Papers.arxiv_1810_09533.pbmEnlarge_def`, `Papers.arxiv_1810_09533.mem_pbmEnlarge_iff`,
  `Papers.arxiv_1810_09533.isAssociatedUnder_pbmEnlarge`,
  `Papers.arxiv_1810_09533.subset_pbmEnlarge`,
  `Papers.arxiv_1810_09533.bisectionDiam_pbmEnlarge_le`,
  `Papers.arxiv_1810_09533.IsMinimalOrderCredibleSet`,
  `Papers.arxiv_1810_09533.exists_isMinimalOrderCredibleSet`,
  `Papers.arxiv_1810_09533.IsMinimalDiamCredibleSet`,
  `Papers.arxiv_1810_09533.exists_isMinimalDiamCredibleSet`.
- Posterior recovery to confidence sets:
  `Papers.arxiv_1810_09533.tendsto_pbmMeasure_mem_of_exact_recovery`,
  `Papers.arxiv_1810_09533.eventually_unique_minimal_credible_singleton`,
  `Papers.arxiv_1810_09533.tendsto_pbmMeasure_mem_pbmEnlarge_of_almost_exact_recovery`,
  `Papers.arxiv_1810_09533.tendsto_pbmMeasure_bisectionDiam_le_of_minimal_diam`,
  `Papers.arxiv_1810_09533.level_one_credible_eq_univ`,
  `Papers.arxiv_1810_09533.minimal_order_level_one_credible_counterexample`,
  `Papers.arxiv_1810_09533.minimal_diam_level_one_credible_counterexample`.
- Direct credible coverage: `Papers.arxiv_1810_09533.pbmMeasure_mem_credible_ge_one_sub`,
  `Papers.arxiv_1810_09533.tendsto_pbmMeasure_mem_credible_of_isLittleO`.
- Non-vacuity witness:
  `Papers.arxiv_1810_09533.intended_domain_exact_recovery_and_confidence_witness`.

## Source correspondence
`pbm-jspi2.tex` (`arXiv:1810.09533v3`):
- Section 4.1 (Eq. (26), Theorem 4.1, Theorem 4.2): `pbmEnlarge`, `bisectionDiam_pbmEnlarge_le`,
  `IsMinimalOrderCredibleSet`, `IsMinimalDiamCredibleSet`,
  `tendsto_pbmMeasure_mem_of_exact_recovery`, `eventually_unique_minimal_credible_singleton`,
  `tendsto_pbmMeasure_mem_pbmEnlarge_of_almost_exact_recovery`,
  `tendsto_pbmMeasure_bisectionDiam_le_of_minimal_diam`, `level_one_credible_eq_univ`,
  `minimal_order_level_one_credible_counterexample`,
  `minimal_diam_level_one_credible_counterexample`.
- Section 4.2 (Proposition 4.3): `pbmMeasure_mem_credible_ge_one_sub`,
  `tendsto_pbmMeasure_mem_credible_of_isLittleO`.

## Formalization notes
The second sentence of Theorem 4.1 (singleton equality for minimal-order / minimal-diameter
credible sets) and the minimal-diameter bounds of Theorem 4.2 require an upper bound separating
the credible levels `c n` from `1` (`∃ δ > 0, ∀ᶠ n in atTop, c n ≤ 1 - δ`); the coverage
assertions in the first sentences of both theorems hold without this guard. See `README.md`.
-/

@[expose] public section

namespace Papers.arxiv_1810_09533

open Asymptotics Filter MeasureTheory Measure Set ProbabilityTheory
open scoped ENNReal Finset NNReal SimpleGraph Topology

private lemma pbmPriorPredictive_eq_priorPredictive {n : ℕ} (p q : unitInterval) :
    pbmPriorPredictive (n := n) p q = priorPredictive (pbmUniformPrior n) (pbmKernel p q) := rfl

private lemma pbmPosterior_eq_kernel {n : ℕ} (p q : unitInterval)
    (G : SimpleGraph (Fin (2 * n))) :
    pbmPosterior p q G = pbmPosteriorKernel p q G := rfl

private lemma isBayesPosterior_pbm {n : ℕ} (p q : unitInterval) :
    IsBayesPosterior (pbmUniformPrior n) (pbmKernel p q) (pbmPosteriorKernel p q) :=
  isBayesPosterior_of_compProd_eq (map_swap_compProd_pbmKernel (n := n) p q).symm

private lemma measureReal_inter_eq_left_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hae : ∀ᵐ x ∂μ, x ∈ B) : μ.real (A ∩ B) = μ.real A := by
  have hc0 : μ Bᶜ = 0 := ae_iff.mp hae
  have h0 : μ (A \ B) = 0 :=
    nonpos_iff_eq_zero.mp ((measure_mono (fun _ (hx : _ ∈ A \ B) ↦ hx.2)).trans_eq hc0)
  have hdiff0 : μ.real (A \ B) = 0 := by rw [Measure.real, h0, ENNReal.toReal_zero]
  conv_rhs => rw [← Set.inter_union_sdiff A B]
  rw [measureReal_union disjoint_inf_sdiff (hA.diff hB), hdiff0, add_zero]

private lemma tendsto_pbmMeasure_of_ae_mono {p q : ℕ → unitInterval} {θ₀ : ∀ n, BisectionClass n}
    {P Q R : ∀ n, SimpleGraph (Fin (2 * n)) → Prop}
    (hP : Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real {G | P n G}) atTop (nhds 1))
    (hQ : ∀ n, ∀ᵐ G ∂pbmPriorPredictive (p n) (q n), Q n G)
    (himp : ∀ᶠ n in atTop, ∀ G, P n G → Q n G → R n G) :
    Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real {G | R n G}) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hP tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [himp] with n hn
  have hae := (pbmMeasure_ac_pbmPriorPredictive (p n) (q n) (θ₀ n)).ae_le (hQ n)
  calc (pbmMeasure (p n) (q n) (θ₀ n)).real {G | P n G}
      = (pbmMeasure (p n) (q n) (θ₀ n)).real ({G | P n G} ∩ {G | Q n G}) :=
        (measureReal_inter_eq_left_of_ae (Set.toFinite {G | P n G}).measurableSet
          (Set.toFinite {G | Q n G}).measurableSet hae).symm
    _ ≤ (pbmMeasure (p n) (q n) (θ₀ n)).real {G | R n G} :=
        measureReal_mono (fun G ⟨h1, h2⟩ ↦ hn G h1 h2) (measure_ne_top _ _)

/-! ### 1. Enlargements and minimal-order / minimal-diameter credible sets -/

section EnlargementAndMinimalCredible

/-- Minimal $k_0$-enlargement $\{\theta \in \Theta_n : B_n(\theta, k_0) \cap D \ne \emptyset\}$
of a subset $D \subseteq \Theta_n$ under pair-exchange balls (Section 4.1, Eq. (26)). -/
def pbmEnlarge {n : ℕ} (k₀ : ℕ) (D : Set (BisectionClass n)) : Set (BisectionClass n) :=
  enlargeUnder (fun θ ↦ (bisectionBall θ k₀ : Set (BisectionClass n))) D

/-- Definitional unfolding of `pbmEnlarge`. -/
theorem pbmEnlarge_def {n : ℕ} (k₀ : ℕ) (D : Set (BisectionClass n)) :
    pbmEnlarge k₀ D =
      enlargeUnder (fun θ ↦ (bisectionBall θ k₀ : Set (BisectionClass n))) D := rfl

/-- Membership characterization for `pbmEnlarge`: `θ ∈ pbmEnlarge k₀ D` iff `bisectionDist η θ ≤ k₀`
for some `η ∈ D`. -/
@[simp, grind =]
theorem mem_pbmEnlarge_iff {n : ℕ} {k₀ : ℕ} {D : Set (BisectionClass n)}
    {θ : BisectionClass n} :
    θ ∈ pbmEnlarge k₀ D ↔ ∃ η ∈ D, bisectionDist η θ ≤ k₀ := by
  rw [pbmEnlarge_def, mem_enlargeUnder_iff_exists]
  simp only [Finset.mem_coe, mem_bisectionBall_iff]
  exact ⟨fun ⟨η, hdist, hD⟩ ↦ ⟨η, hD, hdist⟩, fun ⟨η, hD, hdist⟩ ↦ ⟨η, hdist, hD⟩⟩

/-- `pbmEnlarge k₀ D` is associated with `D` under pair-exchange balls of radius `k₀`
(Appendix B, Definition B.2). -/
theorem isAssociatedUnder_pbmEnlarge {n : ℕ} (k₀ : ℕ) (D : Set (BisectionClass n)) :
    IsAssociatedUnder (fun θ ↦ (bisectionBall θ k₀ : Set (BisectionClass n))) D
      (pbmEnlarge k₀ D) :=
  isAssociatedUnder_enlargeUnder _ D

/-- Every subset `D` is contained in its enlargement `pbmEnlarge k₀ D`. -/
theorem subset_pbmEnlarge {n : ℕ} (k₀ : ℕ) (D : Set (BisectionClass n)) :
    D ⊆ pbmEnlarge k₀ D :=
  subset_enlargeUnder_of_mem_self
    (fun θ ↦ Finset.mem_coe.mpr (mem_bisectionBall_iff.mpr (by simp))) D

/-- Diameter bound for $k_0$-enlargements:
`bisectionDiam (pbmEnlarge k₀ D) ≤ bisectionDiam D + 2 * k₀`. -/
theorem bisectionDiam_pbmEnlarge_le {n : ℕ} (k₀ : ℕ) (D : Set (BisectionClass n)) :
    bisectionDiam (pbmEnlarge k₀ D) ≤ bisectionDiam D + 2 * k₀ := by
  rw [bisectionDiam_le_iff]
  intro θ₁ hθ₁ θ₂ hθ₂
  obtain ⟨η₁, hη₁, hd₁⟩ := mem_pbmEnlarge_iff.mp hθ₁
  obtain ⟨η₂, hη₂, hd₂⟩ := mem_pbmEnlarge_iff.mp hθ₂
  have h12 : bisectionDist η₁ η₂ ≤ bisectionDiam D := bisectionDist_le_bisectionDiam hη₁ hη₂
  have htri1 : bisectionDist θ₁ θ₂ ≤ bisectionDist θ₁ η₁ + bisectionDist η₁ θ₂ :=
    bisectionDist_triangle θ₁ η₁ θ₂
  have htri2 : bisectionDist η₁ θ₂ ≤ bisectionDist η₁ η₂ + bisectionDist η₂ θ₂ :=
    bisectionDist_triangle η₁ η₂ θ₂
  rw [bisectionDist_comm θ₁ η₁] at htri1
  omega

/-- Predicate expressing that `B` is a Bayesian credible set of posterior mass at least `level`
at graph `G` with minimal cardinality (order) among all subsets of posterior mass `≥ level`. -/
def IsMinimalOrderCredibleSet (n : ℕ) (p q : unitInterval) (level : ℝ)
    (G : SimpleGraph (Fin (2 * n))) (B : Set (BisectionClass n)) : Prop :=
  level ≤ (pbmPosterior p q G).real B ∧
    ∀ S : Set (BisectionClass n), level ≤ (pbmPosterior p q G).real S → B.ncard ≤ S.ncard

/-- Definitional unfolding of `IsMinimalOrderCredibleSet`. -/
theorem isMinimalOrderCredibleSet_def (n : ℕ) (p q : unitInterval) (level : ℝ)
    (G : SimpleGraph (Fin (2 * n))) (B : Set (BisectionClass n)) :
    IsMinimalOrderCredibleSet n p q level G B =
      (level ≤ (pbmPosterior p q G).real B ∧
        ∀ S : Set (BisectionClass n), level ≤ (pbmPosterior p q G).real S →
          B.ncard ≤ S.ncard) := rfl

/-- Characterization of `IsMinimalOrderCredibleSet`. -/
@[simp, grind =]
theorem isMinimalOrderCredibleSet_iff {n : ℕ} {p q : unitInterval} {level : ℝ}
    {G : SimpleGraph (Fin (2 * n))} {B : Set (BisectionClass n)} :
    IsMinimalOrderCredibleSet n p q level G B ↔
      level ≤ (pbmPosterior p q G).real B ∧
        ∀ S : Set (BisectionClass n), level ≤ (pbmPosterior p q G).real S →
          B.ncard ≤ S.ncard := Iff.rfl

/-- Existence of a minimal-order level-`level` credible set whenever `level ≤ 1`. -/
theorem exists_isMinimalOrderCredibleSet (n : ℕ) (p q : unitInterval) {level : ℝ}
    (hlevel : level ≤ 1) (G : SimpleGraph (Fin (2 * n))) :
    ∃ B : Set (BisectionClass n), IsMinimalOrderCredibleSet n p q level G B := by
  classical
  let F : Finset (Finset (BisectionClass n)) :=
    Finset.univ.filter fun S : Finset (BisectionClass n) ↦
      level ≤ (pbmPosterior p q G).real (S : Set (BisectionClass n))
  have hne : F.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simpa [Measure.real, measure_univ] using hlevel⟩⟩
  obtain ⟨S₀, hS₀F, hmin⟩ := Finset.exists_min_image F (fun S ↦ S.card) hne
  refine ⟨(S₀ : Set (BisectionClass n)), (Finset.mem_filter.mp hS₀F).2, fun S hS ↦ ?_⟩
  have hSfin : S.toFinset ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hS⟩
  have hle := hmin S.toFinset hSfin
  rw [Set.ncard_coe_finset, Set.ncard_eq_toFinset_card' S]
  exact hle

/-- Predicate expressing that `B` is a Bayesian credible set of posterior mass at least `level`
at graph `G` with minimal pair-exchange diameter among all subsets of posterior mass `≥ level`. -/
def IsMinimalDiamCredibleSet (n : ℕ) (p q : unitInterval) (level : ℝ)
    (G : SimpleGraph (Fin (2 * n))) (B : Set (BisectionClass n)) : Prop :=
  level ≤ (pbmPosterior p q G).real B ∧
    ∀ S : Set (BisectionClass n), level ≤ (pbmPosterior p q G).real S →
      bisectionDiam B ≤ bisectionDiam S

/-- Definitional unfolding of `IsMinimalDiamCredibleSet`. -/
theorem isMinimalDiamCredibleSet_def (n : ℕ) (p q : unitInterval) (level : ℝ)
    (G : SimpleGraph (Fin (2 * n))) (B : Set (BisectionClass n)) :
    IsMinimalDiamCredibleSet n p q level G B =
      (level ≤ (pbmPosterior p q G).real B ∧
        ∀ S : Set (BisectionClass n), level ≤ (pbmPosterior p q G).real S →
          bisectionDiam B ≤ bisectionDiam S) := rfl

/-- Characterization of `IsMinimalDiamCredibleSet`. -/
@[simp, grind =]
theorem isMinimalDiamCredibleSet_iff {n : ℕ} {p q : unitInterval} {level : ℝ}
    {G : SimpleGraph (Fin (2 * n))} {B : Set (BisectionClass n)} :
    IsMinimalDiamCredibleSet n p q level G B ↔
      level ≤ (pbmPosterior p q G).real B ∧
        ∀ S : Set (BisectionClass n), level ≤ (pbmPosterior p q G).real S →
          bisectionDiam B ≤ bisectionDiam S := Iff.rfl

/-- Existence of a minimal-diameter level-`level` credible set whenever `level ≤ 1`. -/
theorem exists_isMinimalDiamCredibleSet (n : ℕ) (p q : unitInterval) {level : ℝ}
    (hlevel : level ≤ 1) (G : SimpleGraph (Fin (2 * n))) :
    ∃ B : Set (BisectionClass n), IsMinimalDiamCredibleSet n p q level G B := by
  classical
  let F : Finset (Finset (BisectionClass n)) :=
    Finset.univ.filter fun S : Finset (BisectionClass n) ↦
      level ≤ (pbmPosterior p q G).real (S : Set (BisectionClass n))
  have hne : F.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simpa [Measure.real, measure_univ] using hlevel⟩⟩
  obtain ⟨S₀, hS₀F, hmin⟩ :=
    Finset.exists_min_image F (fun S ↦ bisectionDiam (S : Set (BisectionClass n))) hne
  refine ⟨(S₀ : Set (BisectionClass n)), (Finset.mem_filter.mp hS₀F).2, fun S hS ↦ ?_⟩
  have hSfin : S.toFinset ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hS⟩
  simpa using hmin S.toFinset hSfin

end EnlargementAndMinimalCredible

/-! ### 2. Posterior recovery and almost-exact recovery to confidence sets -/

section PosteriorToConfidence

private lemma mem_of_singleton_and_credible_gt_one {n : ℕ} {p q : unitInterval}
    {G : SimpleGraph (Fin (2 * n))} {θ₀ : BisectionClass n} {S : Set (BisectionClass n)}
    {ε c : ℝ} (hεc : ε < c)
    (hpost₀ : 1 - ε < (pbmPosterior p q G).real {θ₀})
    (hpostS : c ≤ (pbmPosterior p q G).real S) : θ₀ ∈ S := by
  by_contra hnot
  have hunion : (pbmPosterior p q G).real ({θ₀} ∪ S) =
      (pbmPosterior p q G).real {θ₀} + (pbmPosterior p q G).real S :=
    measureReal_union (Set.disjoint_singleton_left.mpr hnot) (Set.toFinite S).measurableSet
  linarith [measureReal_le_one (μ := pbmPosterior p q G) (s := {θ₀} ∪ S)]

/-- Credible-to-confidence coverage under posterior exact recovery (Section 4.1, Theorem 4.1,
first sentence): if the posterior recovers `θ₀ n` in `pbmMeasure (p n) (q n) (θ₀ n)`-probability
and `c n > ε > 0` eventually, then any sequence `(D n)` of
`pbmPriorPredictive (p n) (q n)`-almost-sure credible sets of levels `c n` covers `θ₀ n` with
`pbmMeasure (p n) (q n) (θ₀ n)`-probability tending to `1`. -/
theorem tendsto_pbmMeasure_mem_of_exact_recovery {p q : ℕ → unitInterval}
    {θ₀ : ∀ n, BisectionClass n} {c : ℕ → ℝ}
    (hc : ∃ ε > 0, ∀ᶠ n in atTop, ε < c n)
    (hrec : ∀ δ > 0, Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
      {G | 1 - δ < (pbmPosterior (p n) (q n) G).real {θ₀ n}}) atTop (nhds 1))
    {D : ∀ n, SimpleGraph (Fin (2 * n)) → Set (BisectionClass n)}
    (hD : ∀ n, ∀ᵐ G ∂pbmPriorPredictive (p n) (q n),
      c n ≤ (pbmPosterior (p n) (q n) G).real (D n G)) :
    Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real {G | θ₀ n ∈ D n G})
      atTop (nhds 1) := by
  obtain ⟨ε, hε, hce⟩ := hc
  refine tendsto_pbmMeasure_of_ae_mono (hrec ε hε) hD ?_
  filter_upwards [hce] with n hcn G hA hB
  exact mem_of_singleton_and_credible_gt_one hcn hA hB

/-- Uniqueness of minimal-order and minimal-diameter credible sets under exact recovery
(Section 4.1, Theorem 4.1, second sentence, with the required upper bound
`∃ δ > 0, ∀ᶠ n in atTop, c n ≤ 1 - δ`): under posterior exact recovery and `ε < c n ≤ 1 - δ`
eventually, with `pbmMeasure (p n) (q n) (θ₀ n)`-probability tending to `1`, a subset `B` is a
minimal-order (respectively, minimal-diameter) level-`c n` credible set if and only if
`B = {θ₀ n}`. -/
theorem eventually_unique_minimal_credible_singleton {p q : ℕ → unitInterval}
    {θ₀ : ∀ n, BisectionClass n} {c : ℕ → ℝ}
    (hc : ∃ ε > 0, ∀ᶠ n in atTop, ε < c n)
    (hc_upper : ∃ δ > 0, ∀ᶠ n in atTop, c n ≤ 1 - δ)
    (hrec : ∀ δ > 0, Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
      {G | 1 - δ < (pbmPosterior (p n) (q n) G).real {θ₀ n}}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
      {G | (∀ B : Set (BisectionClass n),
          IsMinimalOrderCredibleSet n (p n) (q n) (c n) G B ↔ B = {θ₀ n}) ∧
        (∀ B : Set (BisectionClass n),
          IsMinimalDiamCredibleSet n (p n) (q n) (c n) G B ↔ B = {θ₀ n})})
      atTop (nhds 1) := by
  obtain ⟨ε, hε, hce⟩ := hc
  obtain ⟨δ, hδ, hcδ⟩ := hc_upper
  set η : ℝ := min ε δ
  have hη : 0 < η := lt_min hε hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hrec η hη) tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hce, hcδ] with n hcn_lo hcn_hi
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  rw [Set.mem_ofPred_eq] at hG ⊢
  have hη_lt : η < c n := (min_le_left ε δ).trans_lt hcn_lo
  have hcn_le : c n ≤ 1 - η := hcn_hi.trans (sub_le_sub_left (min_le_right ε δ) 1)
  have hsing_cred : c n ≤ (pbmPosterior (p n) (q n) G).real {θ₀ n} := hcn_le.trans hG.le
  refine ⟨fun B ↦ ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩, fun B ↦ ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩⟩
  · have hmem : θ₀ n ∈ B := mem_of_singleton_and_credible_gt_one hη_lt hG hB.1
    have hcard : B.ncard ≤ 1 := (hB.2 {θ₀ n} hsing_cred).trans_eq (Set.ncard_singleton (θ₀ n))
    exact (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hmem)
      (by simpa using hcard) (Set.toFinite B)).symm
  · subst hB
    refine ⟨hsing_cred, fun S hS ↦ ?_⟩
    have hmem : θ₀ n ∈ S := mem_of_singleton_and_credible_gt_one hη_lt hG hS
    rw [Set.ncard_singleton]
    exact (Set.ncard_pos (Set.toFinite S)).mpr ⟨θ₀ n, hmem⟩
  · have hmem : θ₀ n ∈ B := mem_of_singleton_and_credible_gt_one hη_lt hG hB.1
    have hdiam : bisectionDiam B = 0 :=
      Nat.eq_zero_of_le_zero ((hB.2 {θ₀ n} hsing_cred).trans_eq (bisectionDiam_singleton (θ₀ n)))
    obtain ⟨θ, rfl⟩ := (bisectionDiam_eq_zero_iff ⟨θ₀ n, hmem⟩).mp hdiam
    rw [Set.mem_singleton_iff.mp hmem]
  · subst hB
    exact ⟨hsing_cred, fun _ _ ↦ by rw [bisectionDiam_singleton]; exact Nat.zero_le _⟩

/-- Enlargement coverage under almost-exact posterior recovery (Section 4.1, Theorem 4.2, first
sentence): if the posterior recovers `θ₀ n` at error rate `k n`, `c n > ε > 0` eventually (with no
upper bound required on `c n`), and `(D n)` is any sequence of
`pbmPriorPredictive (p n) (q n)`-almost-sure level-`c n` credible sets, then the `k n`-enlargements
`pbmEnlarge (k n) (D n G)` cover `θ₀ n` with `pbmMeasure (p n) (q n) (θ₀ n)`-probability tending
to `1`. -/
theorem tendsto_pbmMeasure_mem_pbmEnlarge_of_almost_exact_recovery {p q : ℕ → unitInterval}
    {θ₀ : ∀ n, BisectionClass n} {c : ℕ → ℝ} {k : ℕ → ℕ}
    (hc : ∃ ε > 0, ∀ᶠ n in atTop, ε < c n)
    (hdet : ∀ δ > 0, Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
      {G | 1 - δ < (pbmPosterior (p n) (q n) G).real (bisectionBall (θ₀ n) (k n))})
      atTop (nhds 1))
    {D : ∀ n, SimpleGraph (Fin (2 * n)) → Set (BisectionClass n)}
    (hD : ∀ n, ∀ᵐ G ∂pbmPriorPredictive (p n) (q n),
      c n ≤ (pbmPosterior (p n) (q n) G).real (D n G)) :
    Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
      {G | θ₀ n ∈ pbmEnlarge (k n) (D n G)}) atTop (nhds 1) := by
  obtain ⟨ε, hε, hce⟩ := hc
  refine tendsto_pbmMeasure_of_ae_mono (hdet ε hε) hD ?_
  filter_upwards [hce] with n hcn G hball hcred
  by_contra hnot
  have hdisj : Disjoint (bisectionBall (θ₀ n) (k n) : Set (BisectionClass n)) (D n G) :=
    Set.disjoint_left.mpr fun η hη_ball hη_D ↦ hnot (mem_pbmEnlarge_iff.mpr
      ⟨η, hη_D, mem_bisectionBall_iff.mp (Finset.mem_coe.mp hη_ball)⟩)
  have hunion := measureReal_union (μ := pbmPosterior (p n) (q n) G)
    hdisj (Set.toFinite (D n G)).measurableSet
  linarith [measureReal_le_one (μ := pbmPosterior (p n) (q n) G)
    (s := (bisectionBall (θ₀ n) (k n) : Set (BisectionClass n)) ∪ D n G)]

/-- Diameter bounds for minimal-diameter credible sets and their enlargements (Section 4.1,
Theorem 4.2, second sentence, with the required upper bound
`∃ δ > 0, ∀ᶠ n in atTop, c n ≤ 1 - δ`): if the posterior recovers `θ₀ n` at error rate `k n`,
`c n ≤ 1 - δ` eventually for some `δ > 0`, and `(D n)` is a
`pbmPriorPredictive (p n) (q n)`-almost-sure minimal-diameter level-`c n` credible set sequence,
then with `pbmMeasure (p n) (q n) (θ₀ n)`-probability tending to `1`,
`bisectionDiam (D n G) ≤ 2 * k n` and `bisectionDiam (pbmEnlarge (k n) (D n G)) ≤ 4 * k n`. -/
theorem tendsto_pbmMeasure_bisectionDiam_le_of_minimal_diam {p q : ℕ → unitInterval}
    {θ₀ : ∀ n, BisectionClass n} {c : ℕ → ℝ} {k : ℕ → ℕ}
    (hc_upper : ∃ δ > 0, ∀ᶠ n in atTop, c n ≤ 1 - δ)
    (hdet : ∀ δ > 0, Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
      {G | 1 - δ < (pbmPosterior (p n) (q n) G).real (bisectionBall (θ₀ n) (k n))})
      atTop (nhds 1))
    {D : ∀ n, SimpleGraph (Fin (2 * n)) → Set (BisectionClass n)}
    (hD : ∀ n, ∀ᵐ G ∂pbmPriorPredictive (p n) (q n),
      IsMinimalDiamCredibleSet n (p n) (q n) (c n) G (D n G)) :
    Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
      {G | bisectionDiam (D n G) ≤ 2 * k n ∧
        bisectionDiam (pbmEnlarge (k n) (D n G)) ≤ 4 * k n}) atTop (nhds 1) := by
  obtain ⟨δ, hδ, hcδ⟩ := hc_upper
  refine tendsto_pbmMeasure_of_ae_mono (hdet δ hδ) hD ?_
  filter_upwards [hcδ] with n hcn G hball hmin
  have hdiamD : bisectionDiam (D n G) ≤ 2 * k n :=
    (hmin.2 _ (hcn.trans hball.le)).trans (bisectionDiam_bisectionBall_le (θ₀ n) (k n))
  have hdiamC : bisectionDiam (pbmEnlarge (k n) (D n G)) ≤ 4 * k n := by
    have h1 := bisectionDiam_pbmEnlarge_le (k n) (D n G)
    omega
  exact ⟨hdiamD, hdiamC⟩

/-- At credible level `c = 1` with `p, q ∈ (0, 1)`, every parameter has strictly positive posterior
mass, forcing every level-`1` credible set `B` to equal `Set.univ`. -/
theorem level_one_credible_eq_univ {n : ℕ} {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (G : SimpleGraph (Fin (2 * n))) {B : Set (BisectionClass n)}
    (hB : 1 ≤ (pbmPosterior p q G).real B) : B = Set.univ := by
  have hsum_pos : 0 < ∑ θ : BisectionClass n, pbmLikelihood p q θ G :=
    sum_pbmLikelihood_pos hp0 hp1 hq0 hq1 G
  ext θ; simp only [Set.mem_univ, iff_true]
  by_contra hnot
  have hsub : B ⊆ ({θ} : Set (BisectionClass n))ᶜ := Set.subset_compl_singleton_iff.mpr hnot
  have hle : (pbmPosterior p q G).real B ≤ (pbmPosterior p q G).real ({θ} : Set _)ᶜ :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hcomp := probReal_add_probReal_compl (μ := pbmPosterior p q G) (measurableSet_singleton θ)
  have hpos : 0 < (pbmPosterior p q G).real {θ} := by
    rw [pbmPosterior_real_singleton p q hsum_pos.ne' θ]
    exact div_pos (pbmLikelihood_pos hp0 hp1 hq0 hq1 θ G) hsum_pos
  linarith

private lemma four_le_choose_two_mul {n : ℕ} (hn : 2 ≤ n) : 4 ≤ (2 * n).choose n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    have h1 : (2 * m).choose m ≤ (2 * m + 1).choose m := Nat.choose_le_succ (2 * m) m
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ]
    omega

/-- Counterexample for Theorem 4.1 (second sentence) when `c n = 1` is not bounded away from `1`:
for any `n ≥ 2`, `0 < p, q < 1`, `θ₀ : BisectionClass n`, and graph `G`, every level-`1`
minimal-order credible set `B` equals `Set.univ` and differs from `{θ₀}`. -/
theorem minimal_order_level_one_credible_counterexample {n : ℕ} (hn : 2 ≤ n)
    {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (θ₀ : BisectionClass n) (G : SimpleGraph (Fin (2 * n))) {B : Set (BisectionClass n)}
    (hB : IsMinimalOrderCredibleSet n p q 1 G B) :
    B = Set.univ ∧ B ≠ {θ₀} := by
  have huniv : B = Set.univ := level_one_credible_eq_univ hp0 hp1 hq0 hq1 G hB.1
  refine ⟨huniv, fun heq ↦ ?_⟩
  have hcard : 2 ≤ Fintype.card (BisectionClass n) := by
    rw [card_bisectionClass (by omega : 1 ≤ n)]
    have h4 := four_le_choose_two_mul hn
    omega
  have h1 : (Set.univ : Set (BisectionClass n)).ncard = 1 := by
    rw [← huniv, heq, Set.ncard_singleton]
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at h1
  omega

/-- Counterexample for Theorem 4.2 (minimal-diameter bounds) when `c n = 1` is not bounded away
from `1`: for any `n ≥ 6`, `0 < p, q < 1`, and any graph `G`, every level-`1` minimal-diameter
credible set `B` equals `Set.univ` and satisfies `2 * 1 < bisectionDiam B` (and for `n ≥ 10`, its
`1`-enlargement equals `Set.univ` with `4 * 1 < bisectionDiam (pbmEnlarge 1 B)`). -/
theorem minimal_diam_level_one_credible_counterexample {n : ℕ} (hn : 6 ≤ n)
    {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (G : SimpleGraph (Fin (2 * n))) {B : Set (BisectionClass n)}
    (hB : IsMinimalDiamCredibleSet n p q 1 G B) :
    B = Set.univ ∧ 2 * 1 < bisectionDiam B := by
  have huniv : B = Set.univ := level_one_credible_eq_univ hp0 hp1 hq0 hq1 G hB.1
  refine ⟨huniv, ?_⟩
  rw [huniv, bisectionDiam_univ n]
  omega

end PosteriorToConfidence

/-! ### 3. Direct credible-to-confidence coverage (Section 4.2, Proposition 4.3) -/

section DirectCredibleCoverage

/-- Non-asymptotic credible-to-confidence coverage bound (Section 4.2, Proposition 4.3): for any
`pbmPriorPredictive p q`-almost-sure `(1 - a)`-credible set `D` with `0 ≤ a`, the frequentist
coverage of `θ₀` under `pbmMeasure p q θ₀` is at least
`1 - (Fintype.card (BisectionClass n) : ℝ) * a`. -/
theorem pbmMeasure_mem_credible_ge_one_sub {n : ℕ} (p q : unitInterval)
    (θ₀ : BisectionClass n) {a : ℝ} (ha : 0 ≤ a)
    {D : SimpleGraph (Fin (2 * n)) → Set (BisectionClass n)}
    (hD : ∀ᵐ G ∂pbmPriorPredictive p q, 1 - a ≤ (pbmPosterior p q G).real (D G)) :
    1 - (Fintype.card (BisectionClass n) : ℝ) * a ≤
      (pbmMeasure p q θ₀).real {G | θ₀ ∈ D G} := by
  have hb : 0 < (pbmUniformPrior n).real {θ₀} := by
    rw [pbmUniformPrior_real_singleton n θ₀]
    exact inv_pos.mpr (Nat.cast_pos.mpr (card_bisectionClass_pos n))
  have hcompl : ∀ᵐ G ∂priorPredictive (pbmUniformPrior n) (pbmKernel p q),
      (pbmPosteriorKernel p q G).real (D G)ᶜ ≤ a := by
    rw [← pbmPriorPredictive_eq_priorPredictive]
    refine hD.mono fun G hG ↦ ?_
    rw [← pbmPosterior_eq_kernel]
    linarith [probReal_add_probReal_compl (μ := pbmPosterior p q G)
      (Set.toFinite (D G)).measurableSet]
  have hcov := singleton_coverage_ge_one_sub (isBayesPosterior_pbm (n := n) p q) hb
    (fun G ↦ (Set.toFinite (D G)).measurableSet) (Set.toFinite _).measurableSet ha hcompl
  rw [pbmUniformPrior_real_singleton n θ₀, div_inv_eq_mul, mul_comm a] at hcov
  exact hcov

/-- Asymptotic credible-to-confidence consistency (Section 4.2, Proposition 4.3): if
`a =o[atTop] fun n ↦ (Fintype.card (BisectionClass n) : ℝ)⁻¹` with `0 ≤ a n` and `D n` is
`pbmPriorPredictive (p n) (q n)`-almost-surely `(1 - a n)`-credible for all `n ≥ 1`, then
`D n` covers `θ₀ n` with `pbmMeasure (p n) (q n) (θ₀ n)`-probability tending to `1`. -/
theorem tendsto_pbmMeasure_mem_credible_of_isLittleO {p q : ℕ → unitInterval}
    {θ₀ : ∀ n, BisectionClass n} {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {D : ∀ n, SimpleGraph (Fin (2 * n)) → Set (BisectionClass n)}
    (hD : ∀ n, 1 ≤ n → ∀ᵐ G ∂pbmPriorPredictive (p n) (q n),
      1 - a n ≤ (pbmPosterior (p n) (q n) G).real (D n G))
    (hab : a =o[atTop] fun n ↦ (Fintype.card (BisectionClass n) : ℝ)⁻¹) :
    Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real {G | θ₀ n ∈ D n G})
      atTop (nhds 1) := by
  have hdiv : Tendsto (fun n ↦ (Fintype.card (BisectionClass n) : ℝ) * a n) atTop (nhds 0) := by
    have h0 := hab.tendsto_div_nhds_zero
    have heq : (fun n ↦ a n / (Fintype.card (BisectionClass n) : ℝ)⁻¹) =
        fun n ↦ (Fintype.card (BisectionClass n) : ℝ) * a n := by
      ext n; rw [div_inv_eq_mul, mul_comm]
    rwa [heq] at h0
  have hlow : Tendsto (fun n ↦ 1 - (Fintype.card (BisectionClass n) : ℝ) * a n) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  exact pbmMeasure_mem_credible_ge_one_sub (p n) (q n) (θ₀ n) (ha n) (hD n hn1)

end DirectCredibleCoverage

/-! ### 4. Joint intended-domain non-vacuity witness -/

section NonVacuityWitness

private lemma tendsto_log_div_self :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h1

private lemma log_div_self_isBigO_rpow_neg_half :
    (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  rw [Real.norm_of_nonneg (div_nonneg hlog_nn hn_pos.le),
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  have hlog_le : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hrpow_pos
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have hpow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  rw [div_le_iff₀ hn_pos, Real.rpow_neg hn_pos.le, mul_assoc,
    show ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) by
      rw [inv_mul_eq_iff_eq_mul₀ hrpow_pos.ne']; exact hpow.symm]
  exact hlog_le

/-- Joint intended-domain non-vacuity witness inside the sharp threshold-1 Chernoff–Hellinger
window `1 < (√(9/4) - √(1/16))^2 = 25/16 < 2`: on `p_n = min (1/2) ((9/4) log n / n)` and
`q_n = min (1/4) ((1/16) log n / n)`, `p_n ≠ q_n` eventually, `2 ≤ Fintype.card (BisectionClass n)`,
the posterior recovers `{θ₀ n}` exactly by Theorem 3.1, the MAP/ML estimator `pbmMLE` recovers
`θ₀` exactly by Corollary 3.2, every sequence of `1/2`-credible sets achieves asymptotic coverage
`1`, and minimal-order / minimal-diameter `1/2`-credible sets uniquely equal `{θ₀ n}` with high
probability by Theorem 4.1. -/
theorem intended_domain_exact_recovery_and_confidence_witness :
    let θ₀ : ∀ n, BisectionClass n := fun n ↦ ⟦BalancedBisectionVec.canonical n⟧
    let p : ℕ → unitInterval := fun n ↦
      ⟨min (1 / 2) ((9 / 4 : ℝ) * Real.log (n : ℝ) / (n : ℝ)),
        le_min (by norm_num) (by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · exact div_nonneg (mul_nonneg (by norm_num)
              (Real.log_nonneg (Nat.one_le_cast.mpr hn))) (Nat.cast_nonneg n)),
        (min_le_left _ _).trans (by norm_num)⟩
    let q : ℕ → unitInterval := fun n ↦
      ⟨min (1 / 4) ((1 / 16 : ℝ) * Real.log (n : ℝ) / (n : ℝ)),
        le_min (by norm_num) (by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · exact div_nonneg (mul_nonneg (by norm_num)
              (Real.log_nonneg (Nat.one_le_cast.mpr hn))) (Nat.cast_nonneg n)),
        (min_le_left _ _).trans (by norm_num)⟩
    (∀ n ≥ 2, 2 ≤ Fintype.card (BisectionClass n)) ∧
      (∀ᶠ n in atTop, p n ≠ q n) ∧
      (∀ δ > 0, Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
        {G | 1 - δ < (pbmPosterior (p n) (q n) G).real {θ₀ n}}) atTop (nhds 1)) ∧
      RecoversExactly p q θ₀ (fun n G ↦ pbmMLE (p n) (q n) G) ∧
      (∀ D : ∀ n, SimpleGraph (Fin (2 * n)) → Set (BisectionClass n),
        (∀ n, ∀ᵐ G ∂pbmPriorPredictive (p n) (q n),
          1 / 2 ≤ (pbmPosterior (p n) (q n) G).real (D n G)) →
        Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real {G | θ₀ n ∈ D n G})
          atTop (nhds 1)) ∧
      Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
        {G | (∀ B : Set (BisectionClass n),
            IsMinimalOrderCredibleSet n (p n) (q n) (1 / 2) G B ↔ B = {θ₀ n}) ∧
          (∀ B : Set (BisectionClass n),
            IsMinimalDiamCredibleSet n (p n) (q n) (1 / 2) G B ↔ B = {θ₀ n})})
        atTop (nhds 1) := by
  intro θ₀ p q
  have hcard : ∀ n ≥ 2, 2 ≤ Fintype.card (BisectionClass n) := fun n hn ↦ by
    rw [card_bisectionClass (by omega : 1 ≤ n)]
    have h4 := four_le_choose_two_mul hn
    omega
  have hsmall : ∀ᶠ n : ℕ in atTop, (9 / 4 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) < 1 / 4 := by
    have h9 : Tendsto (fun n : ℕ ↦ (9 / 4 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_log_div_self.const_mul (9 / 4 : ℝ)
    exact h9.eventually (Iio_mem_nhds (by norm_num))
  have hp_ev : ∀ᶠ n in atTop, (p n : ℝ) = (9 / 4 : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
    filter_upwards [hsmall] with n hsm
    dsimp only [p]; apply min_eq_right; rw [mul_div_assoc]; linarith
  have hq_ev : ∀ᶠ n in atTop, (q n : ℝ) = (1 / 16 : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
    filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with n hsm hn1
    have hdiv_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) :=
      div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn1)) (Nat.cast_nonneg n)
    dsimp only [q]; apply min_eq_right; rw [mul_div_assoc]; linarith [hdiv_nn]
  have hneq : ∀ᶠ n in atTop, p n ≠ q n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hp_ev, hq_ev] with n hn2 hp_val hq_val
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdiv_pos : 0 < Real.log (n : ℝ) / (n : ℝ) :=
      div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) hn_pos
    intro heq
    have hval := congrArg Subtype.val heq
    change (p n : ℝ) = (q n : ℝ) at hval
    rw [hp_val, hq_val, mul_div_assoc, mul_div_assoc] at hval; linarith
  have hp_bigO : (fun n ↦ (p n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
    (log_div_self_isBigO_rpow_neg_half.const_mul_left (9 / 4 : ℝ)).congr'
      (hp_ev.mono fun n hn ↦ by dsimp only; rw [hn, mul_div_assoc]) EventuallyEq.rfl
  have hq_bigO : (fun n ↦ (q n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
    (log_div_self_isBigO_rpow_neg_half.const_mul_left (1 / 16 : ℝ)).congr'
      (hq_ev.mono fun n hn ↦ by dsimp only; rw [hn, mul_div_assoc]) EventuallyEq.rfl
  have hcrit : Tendsto (fun n : ℕ ↦
      ((9 / 4 : ℝ) + 1 / 16 - 2 * Real.sqrt ((9 / 4 : ℝ) * (1 / 16)) - 1) * Real.log (n : ℝ))
      atTop atTop := by
    have hsqrt : Real.sqrt ((9 / 4 : ℝ) * (1 / 16)) = 3 / 8 := by
      rw [show (9 / 4 : ℝ) * (1 / 16) = (3 / 8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrew : (fun n : ℕ ↦
        ((9 / 4 : ℝ) + 1 / 16 - 2 * Real.sqrt ((9 / 4 : ℝ) * (1 / 16)) - 1) * Real.log (n : ℝ)) =
        fun n : ℕ ↦ (9 / 16 : ℝ) * Real.log (n : ℝ) := by
      ext n; rw [hsqrt]; ring
    rw [hrew]
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 9 / 16)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hrec : ∀ δ > 0, Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
      {G | 1 - δ < (pbmPosterior (p n) (q n) G).real {θ₀ n}}) atTop (nhds 1) :=
    fun δ hδ ↦ tendsto_pbmMeasure_posterior_singleton_gt (θ₀ := θ₀) hp_ev hq_ev hp_bigO hq_bigO
      hcrit hδ
  refine ⟨hcard, hneq, hrec,
    recoversExactly_pbmMLE hp_ev hq_ev hp_bigO hq_bigO hcrit,
    fun D hD ↦ tendsto_pbmMeasure_mem_of_exact_recovery
      ⟨1 / 4, by norm_num, Eventually.of_forall fun _ ↦ by norm_num⟩ hrec hD,
    eventually_unique_minimal_credible_singleton
      ⟨1 / 4, by norm_num, Eventually.of_forall fun _ ↦ by norm_num⟩
      ⟨1 / 4, by norm_num, Eventually.of_forall fun _ ↦ by norm_num⟩ hrec⟩

end NonVacuityWitness

end Papers.arxiv_1810_09533
