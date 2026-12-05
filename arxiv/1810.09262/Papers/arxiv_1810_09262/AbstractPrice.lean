module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven A. Frank, "The Price equation
   program: simple invariances unify population dynamics, thermodynamics, probability,
   information and inference", arXiv:1810.09262 (v3), https://arxiv.org/abs/1810.09262, DOI:
   https://doi.org/10.3390/e20120978. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_09262.Defs

/-!
# The Abstract Price Equation and Classical Evolutionary Forms

This module formalizes the abstract Price equation, its canonical probability-conserving form,
two-step temporal type-reassignment dynamics, Fisher's average excess and variance in fitness,
the regression form of Fisher's fundamental theorem of natural selection, the covariance and
replicator equations, and the multilevel Price equation from Steven A. Frank's *The Price
equation program* (`arXiv:1810.09262v3`, *Entropy* 20:978, 2018) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1810_09262.delta_mul_eq`, `Papers.arxiv_1810_09262.delta_popMean_eq`:
  discrete product rule and abstract Price equation
  $\Delta\bar{z} = \Delta\mathbf{q}\cdot\mathbf{z} + \mathbf{q}'\cdot\Delta\mathbf{z}$.
- `Papers.arxiv_1810_09262.canonical_price_equation`: canonical form
  $\Delta\mathbf{q}\cdot\mathbf{a} + \mathbf{q}'\cdot\Delta\mathbf{a} = 0$ expressing
  conservation of total probability.
- `Papers.arxiv_1810_09262.two_step_price_decomposition`: two-step decomposition of
  $\Delta\bar{z}$ into type-preserving selection and flux-balanced type reassignment.
- `Papers.arxiv_1810_09262.dotProduct_delta_relChange_eq_popVar_relFitness`: variance in
  fitness $V_w = \mathbf{q}\cdot\mathbf{a}^2 = \mathrm{Var}_{\mathbf{q}}(w)$.
- `Papers.arxiv_1810_09262.ftns_transmissible_eq`,
  `Papers.arxiv_1810_09262.ftns_variance_partition`,
  `Papers.arxiv_1810_09262.ftns_ols_variance_partition`: regression decomposition
  $V_w = V_g + V_\varepsilon$ and transmissible natural selection component
  $\Delta_{\mathrm{NS}}\bar{a} = V_g$.
- `Papers.arxiv_1810_09262.dotProduct_delta_eq_popCov`,
  `Papers.arxiv_1810_09262.replicator_equation`: covariance form and replicator dynamics
  $\Delta\bar{p} = \mathrm{Cov}_{\mathbf{q}}(w, p)$.
- `Papers.arxiv_1810_09262.multilevel_price_equation`: multilevel selection form
  $\Delta\bar{z} = \mathrm{Cov}_{\mathbf{q}}(w, z) + \mathbb{E}_{\mathbf{q}}(w\,\Delta z)$.

## Source correspondence

Steven A. Frank, *The Price equation program* (`arXiv:1810.09262v3`, *Entropy* 20:978, 2018):

- Section *The abstract Price equation* (Eq. (1)): `delta_mul_eq`, `delta_popMean_eq`.
- Section *Canonical form* (Eqs. (2)–(3)): `delta_popMean_relChange_eq_zero`,
  `canonical_price_equation`.
- Section *Temporal dynamics*: `sum_reassignment_eq_zero`, `isProbDist_of_reassignment`,
  `delta_two_step_eq`, `delta_popMean_two_step`, `two_step_price_decomposition`.
- Section *History of earlier forms*:
  - *Fitness and average excess* (Eq. (10)): `relChange_eq_relFitness_sub_one`,
    `relChange_eq_relFitness_sub_mean`, `delta_eq_mul_relChange`.
  - *Variance in fitness* (Eq. (11)): `dotProduct_delta_relChange_eq_sum_sq`,
    `dotProduct_delta_relChange_eq_popVar_relFitness`.
  - *Fundamental theorem* (Eq. (12)): `ftns_transmissible_eq`, `ftns_variance_partition`,
    `ftns_ols_variance_partition`.
  - *Covariance form and replicators* (Eqs. (13)–(14)): `dotProduct_delta_eq_popCov`,
    `price_eq_popCov_of_const_val`, `replicator_equation`.
  - *Levels of selection* (Eqs. (15)–(17)): `dotProduct_q'_delta_eq_popMean`,
    `multilevel_price_equation`, `group_selection_price_equation`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1810_09262

section AbstractPriceEquation

/-- Discrete product rule for finite differences:
$\Delta(qz)_i = (\Delta q_i) z_i + q'_i (\Delta z_i)$. -/
theorem delta_mul_eq {ι : Type*} (q q' z z' : ι → ℝ) (i : ι) :
    delta (fun j ↦ q j * z j) (fun j ↦ q' j * z' j) i =
      delta q q' i * z i + q' i * delta z z' i := by
  simp only [delta_apply]
  ring

/-- Abstract Price equation: the total change in population average partitions into direct
frequency-change and inertial value-change components,
$\Delta\bar{z} = \Delta\mathbf{q}\cdot\mathbf{z} + \mathbf{q}'\cdot\Delta\mathbf{z}$. -/
theorem delta_popMean_eq {ι : Type*} [Fintype ι] (q q' z z' : ι → ℝ) :
    popMean q' z' - popMean q z =
      delta q q' ⬝ᵥ z + q' ⬝ᵥ delta z z' := by
  simp only [popMean_eq_sum, dotProduct, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [delta_apply] using delta_mul_eq q q' z z' i

/-- Conservation of total probability implies that the change in mean relative frequency change
vanishes across consecutive steps: $\bar{a}' - \bar{a} = 0$. -/
theorem delta_popMean_relChange_eq_zero {ι : Type*} [Fintype ι] {q q' q'' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (hq'' : ProbabilityTheory.IsProbDist q'')
    (hpos : ∀ i, 0 < q i) (hpos' : ∀ i, 0 < q' i) :
    popMean q' (relChange q' q'') - popMean q (relChange q q') = 0 := by
  rw [popMean_relChange_eq_zero hq' hq'' hpos', popMean_relChange_eq_zero hq hq' hpos, sub_self]

/-- Canonical form of the Price equation: setting $\mathbf{z} \equiv \mathbf{a}$ yields the
conservation partition
$\Delta\mathbf{q}\cdot\mathbf{a} + \mathbf{q}'\cdot\Delta\mathbf{a} = 0$. -/
theorem canonical_price_equation {ι : Type*} [Fintype ι] {q q' q'' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (hq'' : ProbabilityTheory.IsProbDist q'')
    (hpos : ∀ i, 0 < q i) (hpos' : ∀ i, 0 < q' i) :
    delta q q' ⬝ᵥ relChange q q' +
      q' ⬝ᵥ delta (relChange q q') (relChange q' q'') = 0 := by
  rw [← delta_popMean_eq, delta_popMean_relChange_eq_zero hq hq' hq'' hpos hpos']

end AbstractPriceEquation

section TemporalDynamics

/-- Net frequency changes induced by balanced pairwise type-reassignment fluxes $T_{ij}$ sum
to zero: $\sum_j (q'_j - q^*_j) = 0$. -/
theorem sum_reassignment_eq_zero {ι : Type*} [Fintype ι] {qStar q' : ι → ℝ} {T : ι → ι → ℝ}
    (hflux : ∀ j, q' j - qStar j = (∑ i, T i j) - (∑ i, T j i)) :
    ∑ j, (q' j - qStar j) = 0 := by
  simp only [hflux, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, sub_self]

/-- Nonnegative frequencies obtained from a probability distribution `qStar` by balanced
type-reassignment fluxes form a probability distribution. -/
theorem isProbDist_of_reassignment {ι : Type*} [Fintype ι] {qStar q' : ι → ℝ} {T : ι → ι → ℝ}
    (hqStar : ProbabilityTheory.IsProbDist qStar) (hnonneg : ∀ j, 0 ≤ q' j)
    (hflux : ∀ j, q' j - qStar j = (∑ i, T i j) - (∑ i, T j i)) :
    ProbabilityTheory.IsProbDist q' := by
  refine ⟨hnonneg, ?_⟩
  have hsum : ∑ j, q' j - ∑ j, qStar j = 0 := by
    rw [← Finset.sum_sub_distrib]
    exact sum_reassignment_eq_zero hflux
  linarith [hqStar.sum_eq_one]

/-- Additivity of discrete frequency differences across an intermediate distribution `qStar`:
$\Delta q_j = (q^*_j - q_j) + (q'_j - q^*_j)$. -/
theorem delta_two_step_eq {ι : Type*} (q qStar q' : ι → ℝ) (j : ι) :
    delta q q' j = delta q qStar j + delta qStar q' j := by
  simp only [delta_apply]
  ring

/-- Two-step Price decomposition of $\Delta\bar{z}$ into type-preserving selection
($\mathbf{q} \to \mathbf{q}^*$), type reassignment ($\mathbf{q}^* \to \mathbf{q}'$), and
inertial property change ($\mathbf{z} \to \mathbf{z}'$). -/
theorem delta_popMean_two_step {ι : Type*} [Fintype ι] (q qStar q' z z' : ι → ℝ) :
    popMean q' z' - popMean q z =
      delta q qStar ⬝ᵥ z + delta qStar q' ⬝ᵥ z + q' ⬝ᵥ delta z z' := by
  rw [delta_popMean_eq]
  have hsplit :
      delta q q' ⬝ᵥ z = delta q qStar ⬝ᵥ z + delta qStar q' ⬝ᵥ z := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [delta_two_step_eq q qStar q' j, add_mul]
  rw [hsplit]

/-- Two-step Price decomposition expressing the type-reassignment component explicitly in terms
of pairwise transition fluxes $T_{ij}$:
$\Delta\bar{z} = (\mathbf{q}^* - \mathbf{q})\cdot\mathbf{z} +
\sum_{i,j} T_{ij}(z_j - z_i) + \mathbf{q}'\cdot\Delta\mathbf{z}$. -/
theorem two_step_price_decomposition {ι : Type*} [Fintype ι] {q qStar q' : ι → ℝ}
    {T : ι → ι → ℝ} (hflux : ∀ j, q' j - qStar j = (∑ i, T i j) - (∑ i, T j i))
    (z z' : ι → ℝ) :
    popMean q' z' - popMean q z =
      delta q qStar ⬝ᵥ z +
        (∑ i, ∑ j, T i j * (z j - z i)) +
        q' ⬝ᵥ delta z z' := by
  rw [delta_popMean_two_step q qStar q' z z']
  congr 1
  congr 1
  simp only [dotProduct, delta_apply, hflux, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, mul_sub]
  rw [Finset.sum_comm]

end TemporalDynamics

section FitnessAndAverageExcess

/-- Fisher's average excess equals relative fitness minus one: $a_i = w_i - 1$. -/
theorem relChange_eq_relFitness_sub_one {ι : Type*} {q q' : ι → ℝ} {i : ι} (hq : q i ≠ 0) :
    relChange q q' i = relFitness q q' i - 1 := by
  rw [relChange_apply, relFitness_apply, sub_div, div_self hq]

/-- Fisher's average excess equals relative fitness centered by mean fitness:
$a_i = w_i - \bar{w}$. -/
theorem relChange_eq_relFitness_sub_mean {ι : Type*} [Fintype ι] {q q' : ι → ℝ}
    (hq' : ProbabilityTheory.IsProbDist q') (hpos : ∀ i, 0 < q i) (i : ι) :
    relChange q q' i = relFitness q q' i - popMean q (relFitness q q') := by
  rw [popMean_relFitness_eq_one hq' hpos]
  exact relChange_eq_relFitness_sub_one (hpos i).ne'

/-- Discrete frequency change expressed via average excess: $\Delta q_i = q_i a_i$. -/
theorem delta_eq_mul_relChange {ι : Type*} {q q' : ι → ℝ} {i : ι} (hq : q i ≠ 0) :
    delta q q' i = q i * relChange q q' i := by
  rw [delta_apply, relChange_apply, mul_div_cancel₀ _ hq]

/-- Direct-force term in the canonical Price equation equals the $q$-weighted second moment of
average excess: $\Delta\mathbf{q}\cdot\mathbf{a} = \sum_i q_i a_i^2$. -/
theorem dotProduct_delta_relChange_eq_sum_sq {ι : Type*} [Fintype ι] {q q' : ι → ℝ}
    (hpos : ∀ i, 0 < q i) :
    delta q q' ⬝ᵥ relChange q q' = ∑ i, q i * relChange q q' i ^ 2 := by
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [delta_eq_mul_relChange (hpos i).ne', sq, mul_assoc]

/-- Direct-force term in the canonical Price equation equals the population variance in relative
fitness: $\Delta\mathbf{q}\cdot\mathbf{a} = \mathrm{Var}_{\mathbf{q}}(w)$. -/
theorem dotProduct_delta_relChange_eq_popVar_relFitness {ι : Type*} [Fintype ι] {q q' : ι → ℝ}
    (hq' : ProbabilityTheory.IsProbDist q') (hpos : ∀ i, 0 < q i) :
    delta q q' ⬝ᵥ relChange q q' = popVar q (relFitness q q') := by
  rw [dotProduct_delta_relChange_eq_sum_sq hpos, popVar_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [relChange_eq_relFitness_sub_mean hq' hpos i]

end FitnessAndAverageExcess

section FundamentalTheorem

/-- Transmissible natural selection component in the orthogonal regression $a_i = \alpha x_i +
\varepsilon_i$ with $g_i = \alpha x_i$ and $\sum_i q_i x_i \varepsilon_i = 0$:
$\sum_i q_i a_i g_i = \sum_i q_i g_i^2$. -/
theorem ftns_transmissible_eq {ι : Type*} [Fintype ι] (q q' x g ε : ι → ℝ) (α : ℝ)
    (hg : ∀ i, g i = α * x i)
    (hreg : ∀ i, relChange q q' i = g i + ε i)
    (horth : ∑ i, q i * x i * ε i = 0) :
    ∑ i, q i * relChange q q' i * g i = ∑ i, q i * g i ^ 2 := by
  have hexpand :
      ∑ i, q i * relChange q q' i * g i =
        (∑ i, q i * g i ^ 2) + α * (∑ i, q i * x i * ε i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hreg i, hg i]
    ring
  rw [hexpand, horth, mul_zero, add_zero]

/-- Regression partition of fitness variance: for $a_i = \alpha x_i + \varepsilon_i$ with
$g_i = \alpha x_i$ and $\sum_i q_i x_i \varepsilon_i = 0$,
$\Delta\mathbf{q}\cdot\mathbf{a} = \sum_i q_i g_i^2 + \sum_i q_i \varepsilon_i^2$. -/
theorem ftns_variance_partition {ι : Type*} [Fintype ι] {q q' : ι → ℝ}
    (hpos : ∀ i, 0 < q i) (x g ε : ι → ℝ) (α : ℝ)
    (hg : ∀ i, g i = α * x i)
    (hreg : ∀ i, relChange q q' i = g i + ε i)
    (horth : ∑ i, q i * x i * ε i = 0) :
    delta q q' ⬝ᵥ relChange q q' = (∑ i, q i * g i ^ 2) + (∑ i, q i * ε i ^ 2) := by
  rw [dotProduct_delta_relChange_eq_sum_sq hpos]
  have hexpand :
      ∑ i, q i * relChange q q' i ^ 2 =
        (∑ i, q i * g i ^ 2) + (∑ i, q i * ε i ^ 2) + 2 * α * (∑ i, q i * x i * ε i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hreg i, hg i]
    ring
  rw [hexpand, horth, mul_zero, add_zero]

/-- Centered OLS regression partition of fitness variance (Eq. (12)): for
$g_i = \alpha (x_i - \bar{x})$ and $a_i = g_i + \varepsilon_i$ with
$\sum_i q_i (x_i - \bar{x})\varepsilon_i = 0$,
$\mathrm{Var}_{\mathbf{q}}(w) = \mathrm{Var}_{\mathbf{q}}(g) +
\mathrm{Var}_{\mathbf{q}}(\varepsilon)$. -/
theorem ftns_ols_variance_partition {ι : Type*} [Fintype ι] {q q' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (hpos : ∀ i, 0 < q i) (x g ε : ι → ℝ) (α : ℝ)
    (hg : ∀ i, g i = α * (x i - popMean q x))
    (hreg : ∀ i, relChange q q' i = g i + ε i)
    (horth : ∑ i, q i * (x i - popMean q x) * ε i = 0) :
    popVar q (relFitness q q') = popVar q g + popVar q ε := by
  have hmean_g : popMean q g = 0 := by
    rw [popMean_eq_sum]
    have hcongr : ∑ i, q i * g i = α * (∑ i, q i * (x i - popMean q x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hg i]
      ring
    have hcenter : ∑ i, q i * (x i - popMean q x) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.sum_eq_one, one_mul,
        ← popMean_eq_sum, sub_self]
    rw [hcongr, hcenter, mul_zero]
  have hmean_eps : popMean q ε = 0 := by
    have hsplit : popMean q (relChange q q') = popMean q g + popMean q ε := by
      rw [← popMean_add]
      simp only [popMean_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hreg i]
    linarith [popMean_relChange_eq_zero hq hq' hpos, hmean_g]
  have hvar_g : popVar q g = ∑ i, q i * g i ^ 2 := by
    simp only [popVar_def, hmean_g, sub_zero]
  have hvar_eps : popVar q ε = ∑ i, q i * ε i ^ 2 := by
    simp only [popVar_def, hmean_eps, sub_zero]
  rw [← dotProduct_delta_relChange_eq_popVar_relFitness hq' hpos, hvar_g, hvar_eps]
  exact ftns_variance_partition hpos (fun i ↦ x i - popMean q x) g ε α hg hreg horth

end FundamentalTheorem

section CovarianceAndMultilevel

/-- Covariance form of the direct selection term:
$\Delta\mathbf{q}\cdot\mathbf{z} = \mathrm{Cov}_{\mathbf{q}}(w, z)$. -/
theorem dotProduct_delta_eq_popCov {ι : Type*} [Fintype ι] {q q' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (hpos : ∀ i, 0 < q i) (z : ι → ℝ) :
    delta q q' ⬝ᵥ z = popCov q (relFitness q q') z := by
  rw [dotProduct, popCov_def]
  have hsum_zero : ∑ i, q i * (relFitness q q' i - popMean q (relFitness q q')) = 0 := by
    have hcongr : ∑ i, q i * (relFitness q q' i - popMean q (relFitness q q')) =
        popMean q (relChange q q') := by
      rw [popMean_eq_sum q (relChange q q')]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [relChange_eq_relFitness_sub_mean hq' hpos i]
    rw [hcongr, popMean_relChange_eq_zero hq hq' hpos]
  have hshift :
      ∑ i, q i * (relFitness q q' i - popMean q (relFitness q q')) * (z i - popMean q z) =
        ∑ i, q i * (relFitness q q' i - popMean q (relFitness q q')) * z i := by
    have hexpand :
        ∑ i, q i * (relFitness q q' i - popMean q (relFitness q q')) * (z i - popMean q z) =
          (∑ i, q i * (relFitness q q' i - popMean q (relFitness q q')) * z i) -
            (∑ i, q i * (relFitness q q' i - popMean q (relFitness q q'))) * popMean q z := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexpand, hsum_zero, zero_mul, sub_zero]
  rw [hshift]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← relChange_eq_relFitness_sub_mean hq' hpos i, ← delta_eq_mul_relChange (hpos i).ne']

/-- Robertson–Price covariance equation when trait values are preserved in transmission
($\mathbf{z}' = \mathbf{z}$): $\Delta\bar{z} = \mathrm{Cov}_{\mathbf{q}}(w, z)$. -/
theorem price_eq_popCov_of_const_val {ι : Type*} [Fintype ι] {q q' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (hpos : ∀ i, 0 < q i) {z z' : ι → ℝ} (hz : z' = z) :
    popMean q' z' - popMean q z = popCov q (relFitness q q') z := by
  rw [delta_popMean_eq, dotProduct_delta_eq_popCov hq hq' hpos z, hz]
  have hzero : q' ⬝ᵥ delta z z = 0 := by
    simp only [dotProduct, delta_apply, sub_self, mul_zero, Finset.sum_const_zero]
  rw [hzero, add_zero]

/-- Replicator equation for type frequencies $\mathbf{p}$ unchanged during transmission
($\mathbf{p}' = \mathbf{p}$): $\Delta\bar{p} = \mathrm{Cov}_{\mathbf{q}}(w, p)$. -/
theorem replicator_equation {ι : Type*} [Fintype ι] {q q' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (hpos : ∀ i, 0 < q i) {p p' : ι → ℝ} (hp : p' = p) :
    popMean q' p' - popMean q p = popCov q (relFitness q q') p :=
  price_eq_popCov_of_const_val hq hq' hpos hp

/-- Fitness-weighted expectation form of the inertial transmission term:
$\mathbf{q}'\cdot\Delta\mathbf{z} = \mathbb{E}_{\mathbf{q}}(w\,\Delta z)$. -/
theorem dotProduct_q'_delta_eq_popMean {ι : Type*} [Fintype ι] {q q' : ι → ℝ}
    (hpos : ∀ i, 0 < q i) (z z' : ι → ℝ) :
    q' ⬝ᵥ delta z z' = popMean q (fun i ↦ relFitness q q' i * delta z z' i) := by
  rw [dotProduct, popMean_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [relFitness_apply, ← mul_assoc, mul_div_cancel₀ _ (hpos i).ne']

/-- Multilevel Price equation partitioning total mean change into between-group covariance and
fitness-weighted within-group change:
$\Delta\bar{z} = \mathrm{Cov}_{\mathbf{q}}(w, z) + \mathbb{E}_{\mathbf{q}}(w\,\Delta z)$. -/
theorem multilevel_price_equation {ι : Type*} [Fintype ι] {q q' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (hpos : ∀ i, 0 < q i) (z z' : ι → ℝ) :
    popMean q' z' - popMean q z =
      popCov q (relFitness q q') z + popMean q (fun i ↦ relFitness q q' i * delta z z' i) := by
  rw [delta_popMean_eq, dotProduct_delta_eq_popCov hq hq' hpos z,
    dotProduct_q'_delta_eq_popMean hpos z z']

/-- Group-selection form of the multilevel Price equation for within-group type frequencies
$\mathbf{p}$:
$\Delta\bar{p} = \mathrm{Cov}_{\mathbf{q}}(w, p) + \mathbb{E}_{\mathbf{q}}(w\,\Delta p)$. -/
theorem group_selection_price_equation {ι : Type*} [Fintype ι] {q q' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (hpos : ∀ i, 0 < q i) (p p' : ι → ℝ) :
    popMean q' p' - popMean q p =
      popCov q (relFitness q q') p + popMean q (fun i ↦ relFitness q q' i * delta p p' i) :=
  multilevel_price_equation hq hq' hpos p p'

end CovarianceAndMultilevel

end Papers.arxiv_1810_09262

end
