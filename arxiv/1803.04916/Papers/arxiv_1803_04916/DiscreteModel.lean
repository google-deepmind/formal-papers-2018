module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_1803_04916.RandomWalk

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Model A: Discrete Particle Process and Removal of Space (Sections 3.B–3.C)

This module formalizes Sections 3.B and 3.C of Luca Curcuraci, *"On non-commutativity in quantum
theory (II): toy models for non-commutative kinematics"* (`arXiv:1803.04916v2`,
`b2.tex`), building on Section 3.A
(`Papers.«arxiv-1803.04916».RandomWalk`), verified in Lean 4 with standard Lean axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

## Main declarations

* `Papers.«arxiv-1803.04916».discretePosition`, `Papers.«arxiv-1803.04916».discretePositionOn`,
  `Papers.«arxiv-1803.04916».condProb_discretePositionOn_eq_zero_of_not_mem`,
  `Papers.«arxiv-1803.04916».condProb_discretePositionOn_ne_of_not_mem`,
  `Papers.«arxiv-1803.04916».jointProb_discretePositionOn_ne_mul_of_not_mem`,
  `Papers.«arxiv-1803.04916».discretePosition_non_indep`: particle position $X_N$ and its
  non-independence from $\mathbb{S}^A_N$ (Section 3.B, Definition 3, Eq. (7)).
* `Papers.«arxiv-1803.04916».discreteVelocity`,
  `Papers.«arxiv-1803.04916».discreteParticleProcess`,
  `Papers.«arxiv-1803.04916».transitionProb`,
  `Papers.«arxiv-1803.04916».condProb_discreteVelocity_eq_transitionProb`,
  `Papers.«arxiv-1803.04916».prob_discreteVelocity_eq_tsum_transitionProb`,
  `Papers.«arxiv-1803.04916».IsSymmetricVelocityTransition`: velocity $V_N = X_{N+1} - X_N$,
  particle process $\mathscr{P}_N = (X_N, V_N)$, transition probabilities $\alpha(b, a)$,
  Proposition 1, Eq. (10), and Eq. (11).
* `Papers.«arxiv-1803.04916».condSpaceMeasure`, `Papers.«arxiv-1803.04916».condTransitionProb`,
  `Papers.«arxiv-1803.04916».condTransitionProb_mul_eq_swap`,
  `Papers.«arxiv-1803.04916».velocityInterference`,
  `Papers.«arxiv-1803.04916».condProb_discreteVelocity_eq_tsum_add_velocityInterference`,
  `Papers.«arxiv-1803.04916».velocityInterference_eq_sub`,
  `Papers.«arxiv-1803.04916».summable_velocityInterference`,
  `Papers.«arxiv-1803.04916».tsum_velocityInterference_eq_zero`,
  `Papers.«arxiv-1803.04916».velocityInterference_mem_Icc`,
  `Papers.«arxiv-1803.04916».exists_modelA_velocityInterference_ne_zero_and_noBayes`: space
  conditioning $P_{\mathbf{s}_N}$, conditional Bayes symmetry, Theorem 1 interference correction
  $\delta(c \mid X_N, \mathbf{s}_N)$ (Eqs. (12)–(15)), and an $M = 2$ product-space witness.
-/

@[expose] public section

namespace Papers.arxiv_1803_04916

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Section 3.B: The particle process -/

private lemma cond_real_apply {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) (s t : Set Ω) :
    (P[|s]).real t = (P.real s)⁻¹ * P.real (t ∩ s) := by
  rw [ProbabilityTheory.cond, measureReal_ennreal_smul_apply,
    measureReal_restrict_apply MeasurableSet.of_discrete, ENNReal.toReal_inv, ← measureReal_def]

private lemma cond_real_mul_eq_inter {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (s t : Set Ω) :
    (P[|s]).real t * P.real s = P.real (t ∩ s) := by
  rw [cond_real_apply]
  by_cases hs : P.real s = 0
  · simp [hs, measureReal_mono_null Set.inter_subset_right hs]
  · rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

private lemma summable_measureReal_inter_preimage {Ω α : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Countable α]
    (P : Measure Ω) [IsFiniteMeasure P] (E : Set Ω) (f : Ω → α) :
    Summable fun x : α ↦ P.real (E ∩ f ⁻¹' {x}) := by
  apply ENNReal.summable_toReal
  have hpw : Pairwise fun x y : α ↦ Disjoint (E ∩ f ⁻¹' {x}) (E ∩ f ⁻¹' {y}) := by
    intro x y hxy
    rw [Set.disjoint_iff]
    rintro ω ⟨⟨_, hwx⟩, ⟨_, hwy⟩⟩
    exact hxy (by simp_all)
  rw [← MeasureTheory.measure_iUnion hpw (fun _ ↦ MeasurableSet.of_discrete)]
  exact measure_ne_top P _

private lemma measureReal_eq_tsum_inter_preimage {Ω α : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Countable α]
    (P : Measure Ω) [IsFiniteMeasure P] (E : Set Ω) (f : Ω → α) :
    P.real E = ∑' x : α, P.real (E ∩ f ⁻¹' {x}) := by
  have hpw : Pairwise fun x y : α ↦ Disjoint (E ∩ f ⁻¹' {x}) (E ∩ f ⁻¹' {y}) := by
    intro x y hxy
    rw [Set.disjoint_iff]
    rintro ω ⟨⟨_, hwx⟩, ⟨_, hwy⟩⟩
    exact hxy (by simp_all)
  have hunion : E = ⋃ x : α, (E ∩ f ⁻¹' {x}) := by ext ω; simp
  conv_lhs =>
    rw [Measure.real, hunion, MeasureTheory.measure_iUnion hpw (fun _ ↦ MeasurableSet.of_discrete),
      ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top P _)]
  rfl

private lemma tsum_eq_add_tsum_subtype_ne {α : Type*} (f : α → ℝ) (hf : Summable f) (s : α) :
    ∑' x : α, f x = f s + ∑' x : {x : α // x ≠ s}, f x.1 := by
  have hunion := hf.tsum_subtype_add_tsum_subtype_compl ({s} : Set α)
  have hsing : ∑' x : ({s} : Set α), f x.1 = f s :=
    tsum_eq_single (⟨s, rfl⟩ : ({s} : Set α)) fun x hx ↦
      absurd (Subtype.ext (Set.mem_singleton_iff.mp x.2)) hx
  let e : ↑({s} : Set α)ᶜ ≃ {x : α // x ≠ s} :=
    { toFun := fun x ↦ ⟨x.1, Set.mem_compl_singleton_iff.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, Set.mem_compl_singleton_iff.mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcompl : ∑' x : ↑({s} : Set α)ᶜ, f x.1 = ∑' x : {x : α // x ≠ s}, f x.1 :=
    (e.tsum_eq (fun x : {x : α // x ≠ s} ↦ f x.1)).symm
  rw [← hunion, hsing, hcompl]

/-- Discrete particle position random variable $X_N(\omega_I, \mathbf{s}) =
\pi_{I_N(\omega_I)}(\mathbb{S}^A_N(\mathbf{s})) - S^{(i_O)}_N(\mathbf{s})$ on the product sample
space $\Omega_I \times \Omega_{\mathbb{S}^A}$ with reference origin index $i_O$. -/
def discretePosition {M : ℕ} {Ω_I Ω_S : Type*}
    (S_N : Ω_S → Fin M → ℤ) (I_N : Ω_I → Fin M) (i_O : Fin M) (ω : Ω_I × Ω_S) : ℤ :=
  S_N ω.2 (I_N ω.1) - S_N ω.2 i_O

lemma discretePosition_def {M : ℕ} {Ω_I Ω_S : Type*} (S_N : Ω_S → Fin M → ℤ)
    (I_N : Ω_I → Fin M) (i_O : Fin M) (ω : Ω_I × Ω_S) :
    discretePosition S_N I_N i_O ω = S_N ω.2 (I_N ω.1) - S_N ω.2 i_O := rfl

@[simp, grind =] lemma discretePosition_apply {M : ℕ} {Ω_I Ω_S : Type*} (S_N : Ω_S → Fin M → ℤ)
    (I_N : Ω_I → Fin M) (i_O : Fin M) (ω : Ω_I × Ω_S) :
    discretePosition S_N I_N i_O ω = S_N ω.2 (I_N ω.1) - S_N ω.2 i_O := rfl

/-- Discrete particle position random variable $X_N(\omega) = S_N(\omega, I_N(\omega)) -
S_N(\omega, i_O)$ when the space process and selection process are defined on a common sample
space $\Omega$. -/
def discretePositionOn {M : ℕ} {Ω : Type*}
    (S_N : Ω → Fin M → ℤ) (I_N : Ω → Fin M) (i_O : Fin M) (ω : Ω) : ℤ :=
  S_N ω (I_N ω) - S_N ω i_O

lemma discretePositionOn_def {M : ℕ} {Ω : Type*} (S_N : Ω → Fin M → ℤ) (I_N : Ω → Fin M)
    (i_O : Fin M) (ω : Ω) : discretePositionOn S_N I_N i_O ω = S_N ω (I_N ω) - S_N ω i_O := rfl

@[simp, grind =] lemma discretePositionOn_apply {M : ℕ} {Ω : Type*} (S_N : Ω → Fin M → ℤ)
    (I_N : Ω → Fin M) (i_O : Fin M) (ω : Ω) :
    discretePositionOn S_N I_N i_O ω = S_N ω (I_N ω) - S_N ω i_O := rfl

@[simp] lemma discretePositionOn_prod {M : ℕ} {Ω_I Ω_S : Type*} (S_N : Ω_S → Fin M → ℤ)
    (I_N : Ω_I → Fin M) (i_O : Fin M) (ω : Ω_I × Ω_S) :
    discretePositionOn (fun p : Ω_I × Ω_S ↦ S_N p.2) (fun p : Ω_I × Ω_S ↦ I_N p.1) i_O ω =
      discretePosition S_N I_N i_O ω := rfl

/-- If $z + s'_{i_O}$ does not belong to the range of space configuration $s'$, the event
$\{X_N = z\} \cap \{\mathbb{S}^A_N = s'\}$ is empty. -/
theorem discretePositionOn_preimage_inter_eq_empty_of_not_mem {M : ℕ} {Ω : Type*}
    (S_N : Ω → Fin M → ℤ) (I_N : Ω → Fin M) (i_O : Fin M) (s' : Fin M → ℤ) (z : ℤ)
    (hz : z + s' i_O ∉ Set.range s') :
    discretePositionOn S_N I_N i_O ⁻¹' {z} ∩ S_N ⁻¹' {s'} = ∅ := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    discretePositionOn_apply, Set.mem_empty_iff_false, iff_false, not_and]
  intro hpos hS; apply hz; refine ⟨I_N ω, ?_⟩; rw [hS] at hpos; omega

/-- If $z + s'_{i_O}$ does not belong to the range of space configuration $s'$, then the
conditional probability $P[X_N = z \mid \mathbb{S}^A_N = s']$ vanishes. -/
theorem condProb_discretePositionOn_eq_zero_of_not_mem {M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (P : Measure Ω)
    (S_N : Ω → Fin M → ℤ) (I_N : Ω → Fin M) (i_O : Fin M) (s' : Fin M → ℤ) (z : ℤ)
    (hz : z + s' i_O ∉ Set.range s') :
    (P[|S_N ⁻¹' {s'}]).real (discretePositionOn S_N I_N i_O ⁻¹' {z}) = 0 := by
  rw [cond_real_apply, discretePositionOn_preimage_inter_eq_empty_of_not_mem S_N I_N i_O s' z hz,
    measureReal_empty, mul_zero]

/-- If configuration $s$ assigns positive conditional probability to $X_N = z$ while
$z + s'_{i_O} \notin \mathrm{range}(s')$, then the conditional distributions of $X_N$ given
$\mathbb{S}^A_N = s$ and $\mathbb{S}^A_N = s'$ differ at $z$. -/
theorem condProb_discretePositionOn_ne_of_not_mem {M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (P : Measure Ω)
    (S_N : Ω → Fin M → ℤ) (I_N : Ω → Fin M) (i_O : Fin M) (s s' : Fin M → ℤ) (z : ℤ)
    (hs : 0 < (P[|S_N ⁻¹' {s}]).real (discretePositionOn S_N I_N i_O ⁻¹' {z}))
    (hz : z + s' i_O ∉ Set.range s') :
    (P[|S_N ⁻¹' {s}]).real (discretePositionOn S_N I_N i_O ⁻¹' {z}) ≠
      (P[|S_N ⁻¹' {s'}]).real (discretePositionOn S_N I_N i_O ⁻¹' {z}) := by
  rw [condProb_discretePositionOn_eq_zero_of_not_mem P S_N I_N i_O s' z hz]; exact ne_of_gt hs

/-- Non-independence of the particle position $X_N$ and the space process $\mathbb{S}^A_N$: if
$P[X_N = z \mid \mathbb{S}^A_N = s] > 0$ for some configuration $s$ while $z + s'_{i_O} \notin
\mathrm{range}(s')$ for a configuration $s'$ with $P[\mathbb{S}^A_N = s'] > 0$, then the joint
probability $P[X_N = z \wedge \mathbb{S}^A_N = s']$ does not factor as
$P[X_N = z] P[\mathbb{S}^A_N = s']$. -/
theorem jointProb_discretePositionOn_ne_mul_of_not_mem {M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (S_N : Ω → Fin M → ℤ) (I_N : Ω → Fin M) (i_O : Fin M) (s s' : Fin M → ℤ) (z : ℤ)
    (hs : 0 < (P[|S_N ⁻¹' {s}]).real (discretePositionOn S_N I_N i_O ⁻¹' {z}))
    (hz : z + s' i_O ∉ Set.range s') (hs' : 0 < P.real (S_N ⁻¹' {s'})) :
    P.real (discretePositionOn S_N I_N i_O ⁻¹' {z} ∩ S_N ⁻¹' {s'}) ≠
      P.real (discretePositionOn S_N I_N i_O ⁻¹' {z}) * P.real (S_N ⁻¹' {s'}) := by
  rw [discretePositionOn_preimage_inter_eq_empty_of_not_mem S_N I_N i_O s' z hz,
    measureReal_empty]
  have hpos_inter : 0 < P.real (discretePositionOn S_N I_N i_O ⁻¹' {z} ∩ S_N ⁻¹' {s}) := by
    rw [cond_real_apply] at hs; by_contra hle; push Not at hle
    simp [le_antisymm hle measureReal_nonneg] at hs
  exact ne_of_lt
    (mul_pos (lt_of_lt_of_le hpos_inter (measureReal_mono Set.inter_subset_left)) hs')

/-- Non-independence of `discretePosition (spaceProcessEval S N) I_N i_O` and the space process
`spaceProcessEval S N` on the Model A product space `Ω_I × (∀ i : Fin M, Ω_walk i)`: whenever
`P[X_N = z | S_N = s] > 0`, `z + s' i_O ∉ Set.range s'`, and `P[S_N = s'] > 0`, the joint
probability `P[X_N = z ∧ S_N = s']` does not factor as `P[X_N = z] * P[S_N = s']`. -/
theorem discretePosition_non_indep {M : ℕ} {Ω_I : Type*} {Ω_walk : Fin M → Type*}
    [MeasurableSpace Ω_I] [Countable Ω_I] [MeasurableSingletonClass Ω_I]
    [∀ i, MeasurableSpace (Ω_walk i)] [∀ i, Countable (Ω_walk i)]
    [∀ i, MeasurableSingletonClass (Ω_walk i)]
    (P : Measure (Ω_I × (∀ i : Fin M, Ω_walk i))) [IsFiniteMeasure P]
    (S : ∀ i : Fin M, ℕ → Ω_walk i → ℤ) (N : ℕ) (I_N : Ω_I → Fin M) (i_O : Fin M)
    (s s' : Fin M → ℤ) (z : ℤ)
    (hs : 0 < (P[|(fun ω : Ω_I × (∀ i : Fin M, Ω_walk i) ↦
        spaceProcessEval S N ω.2) ⁻¹' {s}]).real
      (discretePosition (spaceProcessEval S N) I_N i_O ⁻¹' {z}))
    (hz : z + s' i_O ∉ Set.range s')
    (hs' : 0 < P.real ((fun ω : Ω_I × (∀ i : Fin M, Ω_walk i) ↦
        spaceProcessEval S N ω.2) ⁻¹' {s'})) :
    P.real (discretePosition (spaceProcessEval S N) I_N i_O ⁻¹' {z} ∩
        (fun ω : Ω_I × (∀ i : Fin M, Ω_walk i) ↦ spaceProcessEval S N ω.2) ⁻¹' {s'}) ≠
      P.real (discretePosition (spaceProcessEval S N) I_N i_O ⁻¹' {z}) *
        P.real ((fun ω : Ω_I × (∀ i : Fin M, Ω_walk i) ↦ spaceProcessEval S N ω.2) ⁻¹' {s'}) :=
  jointProb_discretePositionOn_ne_mul_of_not_mem P
    (fun ω ↦ spaceProcessEval S N ω.2) (fun ω ↦ I_N ω.1) i_O s s' z hs hz hs'

/-- Discrete particle velocity random variable $V_N(\omega) = X_{N+1}(\omega) - X_N(\omega)$. -/
def discreteVelocity {Ω : Type*} (X_N X_succ : Ω → ℤ) (ω : Ω) : ℤ := X_succ ω - X_N ω

/-- Non-independence of the particle velocity $V_N$ and the space process $\mathbb{S}^A_N$
(Section 3.B, `b2.tex`, line 418): whenever $P[V_N = c \mid \mathbb{S}^A_N = s] > 0$,
$P[V_N = c \wedge \mathbb{S}^A_N = s'] = 0$, and $P[\mathbb{S}^A_N = s'] > 0$, the joint
probability $P[V_N = c \wedge \mathbb{S}^A_N = s']$ does not factor as
$P[V_N = c] P[\mathbb{S}^A_N = s']$. -/
theorem discreteVelocity_non_indep {Ω α : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (S_N : Ω → α) (X_N X_succ : Ω → ℤ) (s s' : α) (c : ℤ)
    (hs : 0 < (P[|S_N ⁻¹' {s}]).real (discreteVelocity X_N X_succ ⁻¹' {c}))
    (hzero : P.real (discreteVelocity X_N X_succ ⁻¹' {c} ∩ S_N ⁻¹' {s'}) = 0)
    (hs' : 0 < P.real (S_N ⁻¹' {s'})) :
    P.real (discreteVelocity X_N X_succ ⁻¹' {c} ∩ S_N ⁻¹' {s'}) ≠
      P.real (discreteVelocity X_N X_succ ⁻¹' {c}) * P.real (S_N ⁻¹' {s'}) := by
  rw [hzero]
  have hpos_inter : 0 < P.real (discreteVelocity X_N X_succ ⁻¹' {c} ∩ S_N ⁻¹' {s}) := by
    rw [cond_real_apply] at hs
    by_contra hle; push Not at hle
    simp [le_antisymm hle measureReal_nonneg] at hs
  exact ne_of_lt
    (mul_pos (lt_of_lt_of_le hpos_inter (measureReal_mono Set.inter_subset_left)) hs')

lemma discreteVelocity_def {Ω : Type*} (X_N X_succ : Ω → ℤ) (ω : Ω) :
    discreteVelocity X_N X_succ ω = X_succ ω - X_N ω := rfl

@[simp, grind =] lemma discreteVelocity_apply {Ω : Type*} (X_N X_succ : Ω → ℤ) (ω : Ω) :
    discreteVelocity X_N X_succ ω = X_succ ω - X_N ω := rfl

/-- Discrete particle process $\mathscr{P}_N(\omega) = (X_N(\omega), V_N(\omega))$ pairing
position and velocity at time step $N$. -/
def discreteParticleProcess {Ω : Type*} (X_N X_succ : Ω → ℤ) (ω : Ω) : ℤ × ℤ :=
  (X_N ω, discreteVelocity X_N X_succ ω)

lemma discreteParticleProcess_def {Ω : Type*} (X_N X_succ : Ω → ℤ) (ω : Ω) :
    discreteParticleProcess X_N X_succ ω = (X_N ω, discreteVelocity X_N X_succ ω) := rfl

@[simp, grind =] lemma discreteParticleProcess_apply {Ω : Type*} (X_N X_succ : Ω → ℤ) (ω : Ω) :
    discreteParticleProcess X_N X_succ ω = (X_N ω, discreteVelocity X_N X_succ ω) := rfl

@[simp] lemma discreteParticleProcess_fst {Ω : Type*} (X_N X_succ : Ω → ℤ) (ω : Ω) :
    (discreteParticleProcess X_N X_succ ω).1 = X_N ω := rfl

@[simp] lemma discreteParticleProcess_snd {Ω : Type*} (X_N X_succ : Ω → ℤ) (ω : Ω) :
    (discreteParticleProcess X_N X_succ ω).2 = discreteVelocity X_N X_succ ω := rfl

/-- One-step position transition probability $\alpha(b, a) = P[X_{N+1} = b \mid X_N = a]$. -/
noncomputable def transitionProb {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X_N X_succ : Ω → ℤ) (b a : ℤ) : ℝ :=
  (P[|X_N ⁻¹' {a}]).real (X_succ ⁻¹' {b})

lemma transitionProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X_N X_succ : Ω → ℤ)
    (b a : ℤ) : transitionProb P X_N X_succ b a = (P[|X_N ⁻¹' {a}]).real (X_succ ⁻¹' {b}) := rfl

/-- Transition probabilities $\alpha(b, a)$ are always nonnegative. -/
theorem transitionProb_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X_N X_succ : Ω → ℤ) (b a : ℤ) :
    0 ≤ transitionProb P X_N X_succ b a := measureReal_nonneg

/-- On the conditioning fiber $\{X_N = a\}$, the velocity fiber $\{V_N = c\}$ coincides with the
next-step position fiber $\{X_{N+1} = a + c\}$. -/
theorem discreteVelocity_preimage_inter_eq {Ω : Type*} (X_N X_succ : Ω → ℤ) (a c : ℤ) :
    discreteVelocity X_N X_succ ⁻¹' {c} ∩ X_N ⁻¹' {a} =
      X_succ ⁻¹' {a + c} ∩ X_N ⁻¹' {a} := by
  ext ω; simp [discreteVelocity_apply]; omega

/-- Conditional velocity probability identity: $P[V_N = c \mid X_N = a] =
P[X_{N+1} = a + c \mid X_N = a] = \alpha(a + c, a)$. -/
theorem condProb_discreteVelocity_eq_transitionProb {Ω : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) (X_N X_succ : Ω → ℤ) (a c : ℤ) :
    (P[|X_N ⁻¹' {a}]).real (discreteVelocity X_N X_succ ⁻¹' {c}) =
      transitionProb P X_N X_succ (a + c) a := by
  rw [transitionProb_def, cond_real_apply, cond_real_apply, discreteVelocity_preimage_inter_eq]

/-- Law of total probability for the discrete velocity random variable $V_N$:
$P[V_N = c] = \sum_{a \in \mathbb{Z}} \alpha(a + c, a) P[X_N = a]$. -/
theorem prob_discreteVelocity_eq_tsum_transitionProb {Ω : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X_N X_succ : Ω → ℤ) (c : ℤ) :
    P.real (discreteVelocity X_N X_succ ⁻¹' {c}) =
      ∑' a : ℤ, transitionProb P X_N X_succ (a + c) a * P.real (X_N ⁻¹' {a}) := by
  rw [measureReal_eq_tsum_inter_preimage P _ X_N]
  exact tsum_congr fun a ↦ by
    rw [← condProb_discreteVelocity_eq_transitionProb, cond_real_mul_eq_inter]

/-- Pointwise finite-support specialization of `prob_discreteVelocity_eq_tsum_transitionProb`
when $X_N(\omega) \in \mathrm{supportX}$ for all $\omega \in \Omega$. -/
theorem prob_discreteVelocity_eq_sum_transitionProb_of_forall_mem {Ω : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X_N X_succ : Ω → ℤ)
    (supportX : Finset ℤ) (hX : ∀ ω, X_N ω ∈ supportX) (c : ℤ) :
    P.real (discreteVelocity X_N X_succ ⁻¹' {c}) =
      ∑ a ∈ supportX, transitionProb P X_N X_succ (a + c) a * P.real (X_N ⁻¹' {a}) := by
  rw [prob_discreteVelocity_eq_tsum_transitionProb]
  refine tsum_eq_sum fun a ha ↦ ?_
  have hpre : X_N ⁻¹' {a} = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro hEq
    exact ha (hEq ▸ hX ω)
  rw [hpre, measureReal_empty, mul_zero]

/-- Symmetry condition $P[V_N = c \mid X_N = a] = P[X_N = a \mid V_N = c]$ between position and
velocity conditional probabilities. -/
def IsSymmetricVelocityTransition {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X_N X_succ : Ω → ℤ) : Prop :=
  ∀ a c : ℤ, (P[|X_N ⁻¹' {a}]).real (discreteVelocity X_N X_succ ⁻¹' {c}) =
    (P[|discreteVelocity X_N X_succ ⁻¹' {c}]).real (X_N ⁻¹' {a})

lemma isSymmetricVelocityTransition_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X_N X_succ : Ω → ℤ) :
    IsSymmetricVelocityTransition P X_N X_succ ↔ ∀ a c : ℤ,
      (P[|X_N ⁻¹' {a}]).real (discreteVelocity X_N X_succ ⁻¹' {c}) =
        (P[|discreteVelocity X_N X_succ ⁻¹' {c}]).real (X_N ⁻¹' {a}) := Iff.rfl

@[simp, grind =] lemma isSymmetricVelocityTransition_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X_N X_succ : Ω → ℤ) :
    IsSymmetricVelocityTransition P X_N X_succ ↔ ∀ a c : ℤ,
      (P[|X_N ⁻¹' {a}]).real (discreteVelocity X_N X_succ ⁻¹' {c}) =
        (P[|discreteVelocity X_N X_succ ⁻¹' {c}]).real (X_N ⁻¹' {a}) := Iff.rfl

/-! ### Section 3.C: Removal of the space process and Theorem 1 -/

/-- The probability measure $P_{\mathbf{s}_N} = P[\cdot \mid \mathbb{S}^A_N = \mathbf{s}_N]$
obtained by conditioning $P$ on a fixed configuration $s$ of the space process at time $N$. -/
noncomputable def condSpaceMeasure {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S_N : Ω → α) (s : α) : Measure Ω := P[|S_N ⁻¹' {s}]

lemma condSpaceMeasure_def {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S_N : Ω → α) (s : α) : condSpaceMeasure P S_N s = P[|S_N ⁻¹' {s}] := rfl

instance instIsZeroOrProbabilityMeasureCondSpaceMeasure {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S_N : Ω → α) (s : α) :
    IsZeroOrProbabilityMeasure (condSpaceMeasure P S_N s) :=
  condSpaceMeasure_def P S_N s ▸ inferInstance

/-- When $P[\mathbb{S}^A_N = s] \neq 0$ on a finite measure space, the conditioned space measure
$P_s$ is a probability measure. -/
theorem condSpaceMeasure_isProbabilityMeasure {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (S_N : Ω → α) (s : α)
    (hs : P (S_N ⁻¹' {s}) ≠ 0) :
    IsProbabilityMeasure (condSpaceMeasure P S_N s) :=
  condSpaceMeasure_def P S_N s ▸ ProbabilityTheory.cond_isProbabilityMeasure hs

/-- Evaluation of the real-valued conditioned measure $P_s(E) = P(S_N = s)^{-1} P(E \cap
\{S_N = s\})$. -/
theorem condSpaceMeasure_real_apply {Ω α : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) (S_N : Ω → α) (s : α) (E : Set Ω) :
    (condSpaceMeasure P S_N s).real E =
      (P.real (S_N ⁻¹' {s}))⁻¹ * P.real (E ∩ S_N ⁻¹' {s}) :=
  condSpaceMeasure_def P S_N s ▸ cond_real_apply P (S_N ⁻¹' {s}) E

/-- Conditional transition probability $\alpha_{\mathbf{s}_N}(c, a) = P_{\mathbf{s}_N}[V_N = c
\mid X_N = a]$ between position and velocity after conditioning on $\mathbb{S}^A_N = s$. -/
noncomputable def condTransitionProb {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S_N : Ω → α) (s : α) (X_N X_succ : Ω → ℤ) (c a : ℤ) : ℝ :=
  ((condSpaceMeasure P S_N s)[|X_N ⁻¹' {a}]).real (discreteVelocity X_N X_succ ⁻¹' {c})

lemma condTransitionProb_def {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S_N : Ω → α) (s : α) (X_N X_succ : Ω → ℤ) (c a : ℤ) :
    condTransitionProb P S_N s X_N X_succ c a =
      ((condSpaceMeasure P S_N s)[|X_N ⁻¹' {a}]).real
        (discreteVelocity X_N X_succ ⁻¹' {c}) := rfl

/-- Conditional Bayes symmetry on the single conditioned probability space
$(\Omega, P_{\mathbf{s}_N})$: $\alpha_{\mathbf{s}_N}(c, a) P_{\mathbf{s}_N}[X_N = a] =
P_{\mathbf{s}_N}[X_N = a \mid V_N = c] P_{\mathbf{s}_N}[V_N = c]$. -/
theorem condTransitionProb_mul_eq_swap {Ω α : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) (S_N : Ω → α) (s : α) (X_N X_succ : Ω → ℤ) (c a : ℤ) :
    condTransitionProb P S_N s X_N X_succ c a * (condSpaceMeasure P S_N s).real (X_N ⁻¹' {a}) =
      ((condSpaceMeasure P S_N s)[|discreteVelocity X_N X_succ ⁻¹' {c}]).real (X_N ⁻¹' {a}) *
        (condSpaceMeasure P S_N s).real (discreteVelocity X_N X_succ ⁻¹' {c}) := by
  rw [condTransitionProb_def, cond_real_mul_eq_inter, cond_real_mul_eq_inter, Set.inter_comm]

/-- Space-removal interference correction term
$$\delta(c \mid X_N, \mathbf{s}_N) = \frac{1}{P[\mathbb{S}^A_N = \mathbf{s}_N]}
\sum_{\mathbf{s}'_N \neq \mathbf{s}_N} \left(\sum_a \alpha(a + c, a) P[X_N = a, \mathbb{S}^A_N =
\mathbf{s}'_N] - P[V_N = c, \mathbb{S}^A_N = \mathbf{s}'_N]\right)$$
arising when expressing $P_{\mathbf{s}_N}[V_N = c]$ in terms of the unconditional transition
probabilities $\alpha(a + c, a)$ and $P_{\mathbf{s}_N}[X_N = a]$. -/
noncomputable def velocityInterference {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S_N : Ω → α) (X_N X_succ : Ω → ℤ) (s : α) (c : ℤ) : ℝ :=
  (P.real (S_N ⁻¹' {s}))⁻¹ *
    ∑' s' : {s' : α // s' ≠ s},
      (∑' a : ℤ,
          transitionProb P X_N X_succ (a + c) a * P.real (X_N ⁻¹' {a} ∩ S_N ⁻¹' {s'.1}) -
        P.real (discreteVelocity X_N X_succ ⁻¹' {c} ∩ S_N ⁻¹' {s'.1}))

lemma velocityInterference_def {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S_N : Ω → α) (X_N X_succ : Ω → ℤ) (s : α) (c : ℤ) :
    velocityInterference P S_N X_N X_succ s c =
      (P.real (S_N ⁻¹' {s}))⁻¹ *
        ∑' s' : {s' : α // s' ≠ s},
          (∑' a : ℤ,
              transitionProb P X_N X_succ (a + c) a * P.real (X_N ⁻¹' {a} ∩ S_N ⁻¹' {s'.1}) -
            P.real (discreteVelocity X_N X_succ ⁻¹' {c} ∩ S_N ⁻¹' {s'.1})) := rfl

private lemma transitionProb_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X_N X_succ : Ω → ℤ) (b a : ℤ) :
    transitionProb P X_N X_succ b a ≤ 1 := by
  rw [transitionProb_def]; exact measureReal_le_one

private lemma summable_joint_measureReal {Ω α : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Countable α]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ℤ) (g : Ω → α) :
    Summable fun q : ℤ × α ↦ P.real (f ⁻¹' {q.1} ∩ g ⁻¹' {q.2}) := by
  have hset : ∀ q : ℤ × α,
      Set.univ ∩ (fun ω ↦ (f ω, g ω)) ⁻¹' {q} = f ⁻¹' {q.1} ∩ g ⁻¹' {q.2} := fun ⟨a, b⟩ ↦ by
    ext ω; simp [Prod.ext_iff]
  simpa only [hset] using summable_measureReal_inter_preimage P Set.univ (fun ω ↦ (f ω, g ω))

private lemma summable_transitionProb_mul_joint {Ω α : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Countable α]
    (P : Measure Ω) [IsFiniteMeasure P] (S_N : Ω → α) (X_N X_succ : Ω → ℤ) (c : ℤ) :
    Summable fun q : ℤ × α ↦
      transitionProb P X_N X_succ (q.1 + c) q.1 * P.real (X_N ⁻¹' {q.1} ∩ S_N ⁻¹' {q.2}) := by
  refine Summable.of_nonneg_of_le
    (fun q ↦ mul_nonneg (transitionProb_nonneg P X_N X_succ (q.1 + c) q.1) measureReal_nonneg)
    (fun q ↦ mul_le_of_le_one_left measureReal_nonneg (transitionProb_le_one P X_N X_succ _ _))
    (summable_joint_measureReal P X_N S_N)

private lemma hasSum_transitionProb_mul_inter {Ω : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X_N X_succ : Ω → ℤ) (E : Set Ω) (a : ℤ) :
    HasSum (fun c : ℤ ↦
      transitionProb P X_N X_succ (a + c) a * P.real (X_N ⁻¹' {a} ∩ E))
      (P.real (X_N ⁻¹' {a} ∩ E)) := by
  by_cases ha : P.real (X_N ⁻¹' {a}) = 0
  · have hzero : P.real (X_N ⁻¹' {a} ∩ E) = 0 :=
      measureReal_mono_null Set.inter_subset_left ha
    simpa only [hzero, mul_zero] using hasSum_zero
  · have _ := ProbabilityTheory.cond_isProbabilityMeasure ((measureReal_ne_zero_iff).mp ha)
    have hsum1 : HasSum (fun c : ℤ ↦ transitionProb P X_N X_succ (a + c) a) 1 := by
      have hsumm := summable_measureReal_inter_preimage (P[|X_N ⁻¹' {a}]) Set.univ
        (discreteVelocity X_N X_succ)
      have heq := measureReal_eq_tsum_inter_preimage (P[|X_N ⁻¹' {a}]) Set.univ
        (discreteVelocity X_N X_succ)
      simp only [Set.univ_inter, probReal_univ, condProb_discreteVelocity_eq_transitionProb]
        at hsumm heq
      rw [heq]
      exact hsumm.hasSum
    simpa only [one_mul] using hsum1.mul_right (P.real (X_N ⁻¹' {a} ∩ E))

private lemma summable_triple_transitionProb {Ω α : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Countable α]
    (P : Measure Ω) [IsFiniteMeasure P] (S_N : Ω → α) (X_N X_succ : Ω → ℤ) (s : α) :
    Summable fun q : (ℤ × {s' : α // s' ≠ s}) × ℤ ↦
      transitionProb P X_N X_succ (q.2 + q.1.1) q.2 *
        P.real (X_N ⁻¹' {q.2} ∩ S_N ⁻¹' {q.1.2.1}) := by
  have hp_tri : Summable fun q : (ℤ × {s' : α // s' ≠ s}) × ℤ ↦
      transitionProb P X_N X_succ (q.1.1 + q.2) q.1.1 *
        P.real (X_N ⁻¹' {q.1.1} ∩ S_N ⁻¹' {q.1.2.1}) := by
    rw [summable_prod_of_nonneg (fun _ ↦
      mul_nonneg (transitionProb_nonneg P X_N X_succ _ _) measureReal_nonneg)]
    refine ⟨fun as' ↦
      (hasSum_transitionProb_mul_inter P X_N X_succ (S_N ⁻¹' {as'.2.1}) as'.1).summable, ?_⟩
    have hsum_fn : (fun as' : ℤ × {s' : α // s' ≠ s} ↦
        ∑' c : ℤ, transitionProb P X_N X_succ (as'.1 + c) as'.1 *
          P.real (X_N ⁻¹' {as'.1} ∩ S_N ⁻¹' {as'.2.1})) =
        fun as' ↦ P.real (X_N ⁻¹' {as'.1} ∩ S_N ⁻¹' {as'.2.1}) :=
      funext fun as' ↦
        (hasSum_transitionProb_mul_inter P X_N X_succ (S_N ⁻¹' {as'.2.1}) as'.1).tsum_eq
    rw [hsum_fn]
    have h_inj := (summable_joint_measureReal P X_N S_N).comp_injective
      (show Function.Injective (fun as' : ℤ × {s' : α // s' ≠ s} ↦ (as'.1, as'.2.1)) from
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
          simp only [Prod.mk.injEq, Subtype.coe_inj] at h; exact Prod.ext h.1 h.2)
    simpa only [Function.comp_def] using h_inj
  have h_tri_inj := hp_tri.comp_injective
    (show Function.Injective (fun q : (ℤ × {s' : α // s' ≠ s}) × ℤ ↦ ((q.2, q.1.2), q.1.1)) from
      fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.2 h.1.2) h.1.1)
  simpa only [Function.comp_def] using h_tri_inj

/-- Modified law of total probability for the conditioned velocity distribution
$P_{\mathbf{s}_N}[V_N = c]$ using unconditional transition probabilities $\alpha(a + c, a)$:
$P_{\mathbf{s}_N}[V_N = c] = \sum_{a \in \mathbb{Z}} \alpha(a + c, a)
P_{\mathbf{s}_N}[X_N = a] + \delta(c \mid X_N, \mathbf{s}_N)$. -/
theorem condProb_discreteVelocity_eq_tsum_add_velocityInterference {Ω α : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Countable α]
    (P : Measure Ω) [IsFiniteMeasure P] (S_N : Ω → α) (X_N X_succ : Ω → ℤ)
    (s : α) (c : ℤ) :
    (condSpaceMeasure P S_N s).real (discreteVelocity X_N X_succ ⁻¹' {c}) =
      (∑' a : ℤ,
        transitionProb P X_N X_succ (a + c) a * (condSpaceMeasure P S_N s).real (X_N ⁻¹' {a})) +
      velocityInterference P S_N X_N X_succ s c := by
  let fV : α → ℝ := fun s' ↦ P.real (discreteVelocity X_N X_succ ⁻¹' {c} ∩ S_N ⁻¹' {s'})
  let p : ℤ → α → ℝ := fun a s' ↦
    transitionProb P X_N X_succ (a + c) a * P.real (X_N ⁻¹' {a} ∩ S_N ⁻¹' {s'})
  have hfV_sum : Summable fV := summable_measureReal_inter_preimage P _ S_N
  have hV_split : P.real (discreteVelocity X_N X_succ ⁻¹' {c}) =
      fV s + ∑' s' : {s' : α // s' ≠ s}, fV s'.1 :=
    (measureReal_eq_tsum_inter_preimage P _ S_N).trans (tsum_eq_add_tsum_subtype_ne fV hfV_sum s)
  have hp_sum : Summable (Function.uncurry p) :=
    summable_transitionProb_mul_joint P S_N X_N X_succ c
  have hp_swap_raw := hp_sum.comp_injective
    (show Function.Injective (fun q : α × ℤ ↦ (q.2, q.1)) from
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
  have hp_swap : Summable fun q : α × ℤ ↦ p q.2 q.1 := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using hp_swap_raw
  have hp_col_sum : Summable fun s' : α ↦ ∑' a : ℤ, p a s' := hp_swap.prod
  have hp_s_sum : Summable fun a : ℤ ↦ p a s := hp_swap.prod_factor s
  have htot := prob_discreteVelocity_eq_tsum_transitionProb P X_N X_succ c
  have htot_rhs : (∑' a : ℤ, transitionProb P X_N X_succ (a + c) a * P.real (X_N ⁻¹' {a})) =
      (∑' a : ℤ, p a s) + ∑' s' : {s' : α // s' ≠ s}, ∑' a : ℤ, p a s'.1 := by
    have h1 : (∑' a : ℤ, transitionProb P X_N X_succ (a + c) a * P.real (X_N ⁻¹' {a})) =
        ∑' a : ℤ, ∑' s' : α, p a s' := by
      refine tsum_congr fun a ↦ ?_
      have hXa_sum := summable_measureReal_inter_preimage P (X_N ⁻¹' {a}) S_N
      rw [measureReal_eq_tsum_inter_preimage P (X_N ⁻¹' {a}) S_N, ← hXa_sum.tsum_mul_left _]
    have h2 : (∑' a : ℤ, ∑' s' : α, p a s') = ∑' s' : α, ∑' a : ℤ, p a s' :=
      hp_sum.tsum_comm.symm
    rw [h1, h2, tsum_eq_add_tsum_subtype_ne _ hp_col_sum s]
  rw [hV_split, htot_rhs] at htot
  have hdiff_sum : (∑' s' : {s' : α // s' ≠ s}, ∑' a : ℤ, p a s'.1) -
      (∑' s' : {s' : α // s' ≠ s}, fV s'.1) =
      ∑' s' : {s' : α // s' ≠ s}, ((∑' a : ℤ, p a s'.1) - fV s'.1) :=
    ((hp_col_sum.subtype _).tsum_sub (hfV_sum.subtype _)).symm
  have hjoint_eq : P.real (discreteVelocity X_N X_succ ⁻¹' {c} ∩ S_N ⁻¹' {s}) =
      (∑' a : ℤ, p a s) + ∑' s' : {s' : α // s' ≠ s}, ((∑' a : ℤ, p a s'.1) - fV s'.1) := by
    have hlin : fV s = (∑' a : ℤ, p a s) +
        ((∑' s' : {s' : α // s' ≠ s}, ∑' a : ℤ, p a s'.1) -
          (∑' s' : {s' : α // s' ≠ s}, fV s'.1)) := by linarith
    rw [← hdiff_sum]; exact hlin
  simp_rw [condSpaceMeasure_real_apply, velocityInterference_def]
  rw [hjoint_eq, mul_add, ← hp_s_sum.tsum_mul_left _]
  congr 1
  exact tsum_congr fun a ↦ by dsimp only [p]; ring

/-- The interference term $\delta(c \mid X_N, \mathbf{s}_N)$ equals the difference between the
conditioned velocity distribution $P_{\mathbf{s}_N}[V_N = c]$ and the naive Markov projection
$\sum_{a \in \mathbb{Z}} \alpha(a + c, a) P_{\mathbf{s}_N}[X_N = a]$. -/
theorem velocityInterference_eq_sub {Ω α : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Countable α]
    (P : Measure Ω) [IsFiniteMeasure P] (S_N : Ω → α) (X_N X_succ : Ω → ℤ)
    (s : α) (c : ℤ) :
    velocityInterference P S_N X_N X_succ s c =
      (condSpaceMeasure P S_N s).real (discreteVelocity X_N X_succ ⁻¹' {c}) -
        ∑' a : ℤ, transitionProb P X_N X_succ (a + c) a *
          (condSpaceMeasure P S_N s).real (X_N ⁻¹' {a}) := by
  linarith [condProb_discreteVelocity_eq_tsum_add_velocityInterference P S_N X_N X_succ s c]

/-- Summability of the interference correction term $\delta(c \mid X_N, \mathbf{s}_N)$ over
$c \in \mathbb{Z}$. -/
theorem summable_velocityInterference {Ω α : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Countable α]
    (P : Measure Ω) [IsFiniteMeasure P] (S_N : Ω → α) (X_N X_succ : Ω → ℤ) (s : α) :
    Summable (velocityInterference P S_N X_N X_succ s) := by
  have hp_csa := summable_triple_transitionProb P S_N X_N X_succ s
  have hq_cs'_raw := (summable_joint_measureReal P (discreteVelocity X_N X_succ) S_N).comp_injective
    (show Function.Injective (fun q : ℤ × {s' : α // s' ≠ s} ↦ (q.1, q.2.1)) from
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        simp only [Prod.mk.injEq, Subtype.coe_inj] at h; exact Prod.ext h.1 h.2)
  have hq_cs' : Summable fun q : ℤ × {s' : α // s' ≠ s} ↦
      P.real (discreteVelocity X_N X_succ ⁻¹' {q.1} ∩ S_N ⁻¹' {q.2.1}) := by
    simpa only [Function.comp_def] using hq_cs'_raw
  let term : ℤ → {s' : α // s' ≠ s} → ℝ := fun c s' ↦
    (∑' a : ℤ, transitionProb P X_N X_succ (a + c) a * P.real (X_N ⁻¹' {a} ∩ S_N ⁻¹' {s'.1})) -
      P.real (discreteVelocity X_N X_succ ⁻¹' {c} ∩ S_N ⁻¹' {s'.1})
  have hdiff : Summable (Function.uncurry term) := hp_csa.prod.sub hq_cs'
  change Summable fun c : ℤ ↦ velocityInterference P S_N X_N X_succ s c
  simp_rw [velocityInterference_def]
  change Summable fun c : ℤ ↦ (P.real (S_N ⁻¹' {s}))⁻¹ * ∑' s' : {s' : α // s' ≠ s}, term c s'
  exact hdiff.prod.mul_left _

/-- Normalization conservation property of the interference correction term:
$\sum'_{c \in \mathbb{Z}} \delta(c \mid X_N, \mathbf{s}_N) = 0$. -/
theorem tsum_velocityInterference_eq_zero {Ω α : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Countable α]
    (P : Measure Ω) [IsFiniteMeasure P] (S_N : Ω → α) (X_N X_succ : Ω → ℤ) (s : α) :
    ∑' c : ℤ, velocityInterference P S_N X_N X_succ s c = 0 := by
  have hp_csa := summable_triple_transitionProb P S_N X_N X_succ s
  have hq_cs'_raw := (summable_joint_measureReal P (discreteVelocity X_N X_succ) S_N).comp_injective
    (show Function.Injective (fun q : ℤ × {s' : α // s' ≠ s} ↦ (q.1, q.2.1)) from
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        simp only [Prod.mk.injEq, Subtype.coe_inj] at h; exact Prod.ext h.1 h.2)
  have hq_cs' : Summable fun q : ℤ × {s' : α // s' ≠ s} ↦
      P.real (discreteVelocity X_N X_succ ⁻¹' {q.1} ∩ S_N ⁻¹' {q.2.1}) := by
    simpa only [Function.comp_def] using hq_cs'_raw
  let term : ℤ → {s' : α // s' ≠ s} → ℝ := fun c s' ↦
    (∑' a : ℤ, transitionProb P X_N X_succ (a + c) a * P.real (X_N ⁻¹' {a} ∩ S_N ⁻¹' {s'.1})) -
      P.real (discreteVelocity X_N X_succ ⁻¹' {c} ∩ S_N ⁻¹' {s'.1})
  have hdiff_pair : Summable fun q : ℤ × {s' : α // s' ≠ s} ↦ term q.1 q.2 :=
    hp_csa.prod.sub hq_cs'
  have hdiff : Summable (Function.uncurry term) := hdiff_pair
  simp_rw [velocityInterference_def]
  change (∑' c : ℤ, (P.real (S_N ⁻¹' {s}))⁻¹ * ∑' s' : {s' : α // s' ≠ s}, term c s') = 0
  rw [hdiff_pair.prod.tsum_mul_left _, ← hdiff.tsum_comm]
  suffices hzero : ∀ s' : {s' : α // s' ≠ s}, ∑' c : ℤ, term c s' = 0 by
    simp [hzero]
  intro s'
  let f_ca : ℤ → ℤ → ℝ := fun c a ↦
    transitionProb P X_N X_succ (a + c) a * P.real (X_N ⁻¹' {a} ∩ S_N ⁻¹' {s'.1})
  have hp_s'_raw := hp_csa.comp_injective
    (show Function.Injective (fun q : ℤ × ℤ ↦ ((q.1, s'), q.2)) from
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 h.2)
  have hp_s'_pair : Summable fun q : ℤ × ℤ ↦ f_ca q.1 q.2 := by
    simpa only [Function.comp_def] using hp_s'_raw
  have hp_s' : Summable (Function.uncurry f_ca) := hp_s'_pair
  have hp_row : Summable fun c : ℤ ↦ ∑' a : ℤ, f_ca c a := hp_s'_pair.prod
  have hq_row_raw := hq_cs'.comp_injective
    (show Function.Injective (fun c : ℤ ↦ (c, s')) from
      fun _ _ h ↦ (Prod.ext_iff.mp h).1)
  have hq_row : Summable fun c : ℤ ↦
      P.real (discreteVelocity X_N X_succ ⁻¹' {c} ∩ S_N ⁻¹' {s'.1}) := by
    simpa only [Function.comp_def] using hq_row_raw
  rw [hp_row.tsum_sub hq_row, ← hp_s'.tsum_comm]
  have hX_sum : (∑' a : ℤ, ∑' c : ℤ, f_ca c a) = P.real (S_N ⁻¹' {s'.1}) := by
    dsimp only [f_ca]
    simp_rw [fun a ↦ (hasSum_transitionProb_mul_inter P X_N X_succ (S_N ⁻¹' {s'.1}) a).tsum_eq]
    rw [measureReal_eq_tsum_inter_preimage P (S_N ⁻¹' {s'.1}) X_N]
    exact tsum_congr fun a ↦ Set.inter_comm _ _ ▸ rfl
  have hV_sum : (∑' c : ℤ, P.real (discreteVelocity X_N X_succ ⁻¹' {c} ∩ S_N ⁻¹' {s'.1})) =
      P.real (S_N ⁻¹' {s'.1}) := by
    rw [measureReal_eq_tsum_inter_preimage P (S_N ⁻¹' {s'.1}) (discreteVelocity X_N X_succ)]
    exact tsum_congr fun c ↦ Set.inter_comm _ _ ▸ rfl
  rw [hX_sum, hV_sum, sub_self]

/-- The interference correction term $\delta(c \mid X_N, \mathbf{s}_N)$ lies in $[-1, 1]$. -/
theorem velocityInterference_mem_Icc {Ω α : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Countable α]
    (P : Measure Ω) [IsFiniteMeasure P] (S_N : Ω → α) (X_N X_succ : Ω → ℤ)
    (s : α) (c : ℤ) :
    velocityInterference P S_N X_N X_succ s c ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hPs : P.real (S_N ⁻¹' {s}) = 0
  · rw [velocityInterference_def, hPs, inv_zero, zero_mul]; constructor <;> norm_num
  · have _ := condSpaceMeasure_isProbabilityMeasure P S_N s ((measureReal_ne_zero_iff).mp hPs)
    rw [velocityInterference_eq_sub P S_N X_N X_succ s c]
    have hA0 : 0 ≤ (condSpaceMeasure P S_N s).real (discreteVelocity X_N X_succ ⁻¹' {c}) :=
      measureReal_nonneg
    have hA1 : (condSpaceMeasure P S_N s).real (discreteVelocity X_N X_succ ⁻¹' {c}) ≤ 1 :=
      measureReal_le_one
    have hXs : Summable fun a : ℤ ↦ (condSpaceMeasure P S_N s).real (X_N ⁻¹' {a}) := by
      simpa only [Set.univ_inter] using
        summable_measureReal_inter_preimage (condSpaceMeasure P S_N s) Set.univ X_N
    have hP_sum : Summable fun a : ℤ ↦
        transitionProb P X_N X_succ (a + c) a * (condSpaceMeasure P S_N s).real (X_N ⁻¹' {a}) :=
      Summable.of_nonneg_of_le
        (fun a ↦ mul_nonneg (transitionProb_nonneg P X_N X_succ _ _) measureReal_nonneg)
        (fun a ↦ mul_le_of_le_one_left measureReal_nonneg (transitionProb_le_one P X_N X_succ _ _))
        hXs
    have hB0 : 0 ≤ ∑' a : ℤ, transitionProb P X_N X_succ (a + c) a *
        (condSpaceMeasure P S_N s).real (X_N ⁻¹' {a}) :=
      tsum_nonneg fun a ↦
        mul_nonneg (transitionProb_nonneg P X_N X_succ (a + c) a) measureReal_nonneg
    have hB1 : (∑' a : ℤ, transitionProb P X_N X_succ (a + c) a *
        (condSpaceMeasure P S_N s).real (X_N ⁻¹' {a})) ≤ 1 := by
      calc (∑' a : ℤ, transitionProb P X_N X_succ (a + c) a *
            (condSpaceMeasure P S_N s).real (X_N ⁻¹' {a}))
          ≤ ∑' a : ℤ, (condSpaceMeasure P S_N s).real (X_N ⁻¹' {a}) :=
            hP_sum.tsum_le_tsum (fun a ↦ mul_le_of_le_one_left measureReal_nonneg
              (transitionProb_le_one P X_N X_succ _ _)) hXs
        _ = 1 := by
            have huniv :=
              measureReal_eq_tsum_inter_preimage (condSpaceMeasure P S_N s) Set.univ X_N
            simp only [Set.univ_inter, probReal_univ] at huniv
            exact huniv.symm
    rw [Set.mem_Icc]; constructor <;> linarith

private noncomputable def witnessWalkMeasure (i : Fin 2) : Measure (Bool × Bool) :=
  if i = 0 then (Measure.dirac true).prod (bernoulliStepMeasure (1 / 2))
  else (bernoulliStepMeasure (1 / 2)).prod (bernoulliStepMeasure (1 / 2))

private instance instIsProbabilityMeasure_witnessWalkMeasure (i : Fin 2) :
    IsProbabilityMeasure (witnessWalkMeasure i) := by
  have _ := isProbabilityMeasure_bernoulliStepMeasure (p := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  by_cases hi : i = 0 <;> simp only [witnessWalkMeasure, hi, ↓reduceIte] <;> infer_instance

private lemma bernoulliHalf_real_singleton (b : Bool) :
    (bernoulliStepMeasure (1 / 2)).real {b} = 1 / 2 := by
  cases b
  · simp [bernoulliStepMeasure_real_singleton_false]
  · rw [bernoulliStepMeasure_real_singleton_true (p := (1 / 2 : ℝ)) (by norm_num)]; norm_num

private lemma witnessWalkMeasure_real (i : Fin 2) (A B : Set Bool) :
    (witnessWalkMeasure i).real (A ×ˢ B) =
      (if i = 0 then (Measure.dirac true).real A else (bernoulliStepMeasure (1 / 2)).real A) *
        (bernoulliStepMeasure (1 / 2)).real B := by
  have _ := isProbabilityMeasure_bernoulliStepMeasure (p := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  by_cases hi : i = 0 <;> simp only [witnessWalkMeasure, hi, ↓reduceIte, measureReal_prod_prod]

private lemma witnessMeasure_rect_prod (A A0 B0 A1 B1 : Set Bool) :
    ((bernoulliStepMeasure (1 / 2)).prod (Measure.pi witnessWalkMeasure)).real
        (A ×ˢ Set.univ.pi (fun i : Fin 2 ↦ if i = 0 then A0 ×ˢ B0 else A1 ×ˢ B1)) =
      (bernoulliStepMeasure (1 / 2)).real A *
        ((Measure.dirac true).real A0 * (bernoulliStepMeasure (1 / 2)).real B0 *
          ((bernoulliStepMeasure (1 / 2)).real A1 *
            (bernoulliStepMeasure (1 / 2)).real B1)) := by
  have _ := isProbabilityMeasure_bernoulliStepMeasure (p := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  rw [measureReal_prod_prod]; congr 1
  rw [Measure.real, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
    witnessWalkMeasure_real, witnessWalkMeasure_real]
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]

/-- Concrete $M = 2$ Model A product-space witness built from `bernoulliStepMeasure (1 / 2)`,
`intRandomWalkPos`, `spaceProcessEval`, and `discretePosition`, demonstrating both that the
interference term $\delta(c \mid X_N, \mathbf{s}_N)$ in Theorem 1 can be strictly nonzero
($\pm 1 / 8$ across configurations) and that unconditional Bayes symmetry fails after
conditioning on $\mathbf{s}_N$ ($1 / 8 \neq 1 / 4$). -/
theorem exists_modelA_velocityInterference_ne_zero_and_noBayes :
    ∃ (Ω_I Ω_walk : Type) (_ : MeasurableSpace Ω_I) (_ : MeasurableSpace Ω_walk)
      (P_I : Measure Ω_I) (_ : IsProbabilityMeasure P_I)
      (P_walk : Fin 2 → Measure Ω_walk) (_ : ∀ i, IsProbabilityMeasure (P_walk i))
      (y₀ : Fin 2 → Ω_walk → ℤ) (Y : Fin 2 → ℕ → Ω_walk → ℤ)
      (I_N I_succ : Ω_I → Fin 2) (s_A s_B : Fin 2 → ℤ) (a c : ℤ),
      let P : Measure (Ω_I × (Fin 2 → Ω_walk)) := P_I.prod (Measure.pi P_walk)
      let S : Fin 2 → ℕ → Ω_walk → ℤ := fun i ↦ intRandomWalkPos (y₀ i) (Y i)
      let S_N_space : (Fin 2 → Ω_walk) → Fin 2 → ℤ := spaceProcessEval S 0
      let S_succ_space : (Fin 2 → Ω_walk) → Fin 2 → ℤ := spaceProcessEval S 1
      let S_N : Ω_I × (Fin 2 → Ω_walk) → Fin 2 → ℤ := fun ω ↦ S_N_space ω.2
      let X_N := discretePosition S_N_space I_N 0
      let X_succ := discretePosition S_succ_space I_succ 0
      (∀ i, (P_walk i).real {ω_i | Y i 1 ω_i = 1} = 1 / 2) ∧
      (∀ i, (P_walk i).real {ω_i | Y i 1 ω_i = -1} = 1 / 2) ∧
      (∀ ω i, S_succ_space ω i - S_N_space ω i = 1 ∨
        S_succ_space ω i - S_N_space ω i = -1) ∧
      0 < P.real (S_N ⁻¹' {s_A}) ∧ 0 < P.real (S_N ⁻¹' {s_B}) ∧
      velocityInterference P S_N X_N X_succ s_A c = 1 / 8 ∧
      velocityInterference P S_N X_N X_succ s_B c = -(1 / 8) ∧
      velocityInterference P S_N X_N X_succ s_A c ≠ 0 ∧
      transitionProb P X_N X_succ (a + c) a *
          (condSpaceMeasure P S_N s_A).real (X_N ⁻¹' {a}) ≠
        (P[|discreteVelocity X_N X_succ ⁻¹' {c}]).real (X_N ⁻¹' {a}) *
          (condSpaceMeasure P S_N s_A).real (discreteVelocity X_N X_succ ⁻¹' {c}) := by
  let P_I : Measure Bool := bernoulliStepMeasure (1 / 2)
  have hP_I : IsProbabilityMeasure P_I :=
    isProbabilityMeasure_bernoulliStepMeasure (by norm_num) (by norm_num)
  let P_walk : Fin 2 → Measure (Bool × Bool) := witnessWalkMeasure
  have hP_walk : ∀ i, IsProbabilityMeasure (P_walk i) := fun _ ↦ inferInstance
  let y₀ : Fin 2 → (Bool × Bool) → ℤ := fun i ω_i ↦ if i = 0 then 0 else (if ω_i.1 then 1 else 2)
  let Y : Fin 2 → ℕ → (Bool × Bool) → ℤ :=
    fun _ k ω_i ↦ if k = 1 then (if ω_i.2 then 1 else -1) else 1
  let I_N : Bool → Fin 2 := fun ω_I ↦ if ω_I then 1 else 0
  let I_succ : Bool → Fin 2 := fun _ ↦ 1
  let P : Measure (Bool × (Fin 2 → Bool × Bool)) := P_I.prod (Measure.pi P_walk)
  let S : Fin 2 → ℕ → (Bool × Bool) → ℤ := fun i ↦ intRandomWalkPos (y₀ i) (Y i)
  let S_N_space : (Fin 2 → Bool × Bool) → Fin 2 → ℤ := spaceProcessEval S 0
  let S_succ_space : (Fin 2 → Bool × Bool) → Fin 2 → ℤ := spaceProcessEval S 1
  let S_N : Bool × (Fin 2 → Bool × Bool) → Fin 2 → ℤ := fun ω ↦ S_N_space ω.2
  let X_N := discretePosition S_N_space I_N 0
  let X_succ := discretePosition S_succ_space I_succ 0
  let s_A : Fin 2 → ℤ := fun i ↦ if i = 0 then 0 else 1
  let s_B : Fin 2 → ℤ := fun i ↦ if i = 0 then 0 else 2
  let supportX : Finset ℤ := {0, 1, 2}
  have hSN_iff (b : Bool) (s : Fin 2 → ℤ) (hs0 : s 0 = 0) (hs1 : s 1 = if b then 1 else 2) :
      ∀ ω : Bool × (Fin 2 → Bool × Bool), S_N ω = s ↔ (ω.2 1).1 = b := by
    rintro ⟨bI, f⟩; constructor <;> intro h
    · have h1 := congr_fun h 1
      simp only [S_N, S_N_space, spaceProcessEval_apply, S, intRandomWalkPos_zero, y₀,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hs1] at h1
      by_cases hcb : (f 1).1 <;> cases b <;> simp_all
    · dsimp only at h; ext i; fin_cases i <;> simp [S_N, S_N_space, S, y₀, hs0, hs1, h]
  have hSA := hSN_iff true s_A rfl rfl
  have hSB := hSN_iff false s_B rfl rfl
  have hXN_eval : ∀ ω : Bool × (Fin 2 → Bool × Bool),
      X_N ω = if ω.1 then (if (ω.2 1).1 then 1 else 2) else 0 := fun ⟨bI, f⟩ ↦ by
    cases bI <;> simp [X_N, S_N_space, S, I_N, y₀]
  have hXsucc_eval : ∀ ω : Bool × (Fin 2 → Bool × Bool),
      X_succ ω = (if (ω.2 1).1 then 1 else 2) + (if (ω.2 1).2 then 1 else -1) -
        (if (ω.2 0).2 then 1 else -1) := fun ⟨bI, f⟩ ↦ by
    simp [X_succ, S_succ_space, S, I_succ, y₀, Y]
  have hX_mem : ∀ ω, X_N ω ∈ supportX := fun ω ↦ by
    rw [hXN_eval]; cases ω.1 <;> cases (ω.2 1).1 <;> simp [supportX]
  have hRect_prob (A : Set Bool) (b : Bool) :
      P.real (A ×ˢ Set.univ.pi (fun i : Fin 2 ↦
        if i = 0 then Set.univ ×ˢ Set.univ else {b} ×ˢ Set.univ)) =
        (bernoulliStepMeasure (1 / 2)).real A * (1 / 2) := by
    dsimp [P, P_I, P_walk]; rw [witnessMeasure_rect_prod]
    simp only [probReal_univ, bernoulliHalf_real_singleton]; ring
  have hS_prob {b s} (hs : ∀ ω : Bool × (Fin 2 → Bool × Bool), S_N ω = s ↔ (ω.2 1).1 = b) :
      P.real (S_N ⁻¹' {s}) = 1 / 2 := by
    have hrect : S_N ⁻¹' {s} = Set.univ ×ˢ Set.univ.pi (fun i : Fin 2 ↦
        if i = 0 then Set.univ ×ˢ Set.univ else {b} ×ˢ Set.univ) := by
      ext ⟨x, f⟩; simp [Set.mem_preimage, Set.mem_singleton_iff, hs (x, f), Fin.forall_fin_two]
    rw [hrect, hRect_prob, probReal_univ, one_mul]
  have hPsA : P.real (S_N ⁻¹' {s_A}) = 1 / 2 := hS_prob hSA
  have hPsB : P.real (S_N ⁻¹' {s_B}) = 1 / 2 := hS_prob hSB
  have hPX0 : P.real (X_N ⁻¹' {0}) = 1 / 2 := by
    have hset : X_N ⁻¹' {0} = ({false} : Set Bool) ×ˢ Set.univ := by
      ext ⟨bI, f⟩; rw [Set.mem_preimage, Set.mem_singleton_iff, hXN_eval]
      cases bI <;> cases (f 1).1 <;> simp
    rw [hset]; dsimp [P]
    rw [measureReal_prod_prod, probReal_univ, mul_one, bernoulliHalf_real_singleton]
  let R (b : Bool) : Set (Bool × (Fin 2 → Bool × Bool)) := {false} ×ˢ
    Set.univ.pi (fun i : Fin 2 ↦ if i = 0 then Set.univ ×ˢ {b} else {true} ×ˢ {b})
  have hV_eq : discreteVelocity X_N X_succ ⁻¹' {1} = R true ∪ R false := by
    ext ⟨bI, f⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, discreteVelocity_apply, Set.mem_union,
      Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const, Fin.forall_fin_two, Fin.isValue,
      ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, true_and, R, hXN_eval, hXsucc_eval]
    cases bI <;> cases (f 1).1 <;> cases (f 1).2 <;> cases (f 0).2 <;> simp
  have hdisj : Disjoint (R true) (R false) := by
    rw [Set.disjoint_left]; rintro ⟨bI, f⟩ ⟨_, h1⟩ ⟨_, h2⟩
    have ha := (h1 0 trivial).2; have hb := (h2 0 trivial).2
    rw [ha] at hb; exact Bool.noConfusion hb
  have hPV1 : P.real (discreteVelocity X_N X_succ ⁻¹' {1}) = 1 / 8 := by
    have hPR (b : Bool) : P.real (R b) = 1 / 16 := by
      dsimp [P, P_I, P_walk, R]; rw [witnessMeasure_rect_prod]
      simp only [probReal_univ, bernoulliHalf_real_singleton]; norm_num
    rw [hV_eq, measureReal_union hdisj MeasurableSet.of_discrete, hPR true, hPR false]; norm_num
  have hsub_X0 : discreteVelocity X_N X_succ ⁻¹' {1} ⊆ X_N ⁻¹' {0} := fun ω hω ↦ by
    rw [hV_eq] at hω; have hb : ω.1 = false := by rcases hω with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    rw [Set.mem_preimage, Set.mem_singleton_iff, hXN_eval, hb]; rfl
  have hsub_SA : discreteVelocity X_N X_succ ⁻¹' {1} ⊆ S_N ⁻¹' {s_A} := fun ω hω ↦ by
    rw [hV_eq] at hω; refine (hSA ω).2 ?_
    rcases hω with ⟨_, h⟩ | ⟨_, h⟩ <;> exact ((h 1 trivial).1 : (ω.2 1).1 = true)
  have hα10 : transitionProb P X_N X_succ (0 + 1) 0 = 1 / 4 := by
    rw [transitionProb_def, cond_real_apply, hPX0, ← discreteVelocity_preimage_inter_eq,
      Set.inter_eq_left.mpr hsub_X0, hPV1]; norm_num
  have hα_zero : ∀ k ∈ ({1, 2} : Finset ℤ), transitionProb P X_N X_succ (k + 1) k = 0 := by
    intro k hk; rw [transitionProb_def, cond_real_apply]
    have hempty : X_succ ⁻¹' {k + 1} ∩ X_N ⁻¹' {k} = ∅ := by
      ext ⟨bI, f⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and, hXN_eval, hXsucc_eval]
      have hk' : k = 1 ∨ k = 2 := by simpa using hk
      rcases hk' with rfl | rfl <;>
        cases bI <;> cases (f 1).1 <;> cases (f 1).2 <;> cases (f 0).2 <;> simp
    rw [hempty, measureReal_empty, mul_zero]
  have hCondVA :
      (condSpaceMeasure P S_N s_A).real (discreteVelocity X_N X_succ ⁻¹' {1}) = 1 / 4 := by
    rw [condSpaceMeasure_real_apply, hPsA, Set.inter_eq_left.mpr hsub_SA, hPV1]; norm_num
  have hCondVB :
      (condSpaceMeasure P S_N s_B).real (discreteVelocity X_N X_succ ⁻¹' {1}) = 0 := by
    rw [condSpaceMeasure_real_apply, hPsB]
    have hempty : discreteVelocity X_N X_succ ⁻¹' {1} ∩ S_N ⁻¹' {s_B} = ∅ := by
      ext ⟨bI, f⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        discreteVelocity_apply, Set.mem_empty_iff_false, iff_false, not_and,
        hXN_eval, hXsucc_eval, hSB (bI, f)]
      cases bI <;> cases (f 1).1 <;> cases (f 1).2 <;> cases (f 0).2 <;> simp
    rw [hempty, measureReal_empty, mul_zero]
  have hCondX0 {b s} (hs : ∀ ω : Bool × (Fin 2 → Bool × Bool), S_N ω = s ↔ (ω.2 1).1 = b)
      (hPs : P.real (S_N ⁻¹' {s}) = 1 / 2) :
      (condSpaceMeasure P S_N s).real (X_N ⁻¹' {0}) = 1 / 2 := by
    rw [condSpaceMeasure_real_apply, hPs]
    have hinter : X_N ⁻¹' {0} ∩ S_N ⁻¹' {s} = {false} ×ˢ Set.univ.pi (fun i : Fin 2 ↦
        if i = 0 then Set.univ ×ˢ Set.univ else {b} ×ˢ Set.univ) := by
      ext ⟨bI, f⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        hs (bI, f), Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const, Fin.forall_fin_two,
        Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, true_and, hXN_eval]
      cases bI <;> cases (f 1).1 <;> simp
    rw [hinter, hRect_prob, bernoulliHalf_real_singleton]; norm_num
  have hCondXA0 := hCondX0 hSA hPsA
  have hCondXB0 := hCondX0 hSB hPsB
  have hsum_step (s : Fin 2 → ℤ) (hs0 : (condSpaceMeasure P S_N s).real (X_N ⁻¹' {0}) = 1 / 2) :
      (∑' k : ℤ, transitionProb P X_N X_succ (k + 1) k *
        (condSpaceMeasure P S_N s).real (X_N ⁻¹' {k})) = 1 / 8 := by
    rw [tsum_eq_sum (s := supportX) fun k hk ↦ by
      have hpre : X_N ⁻¹' {k} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hEq
        exact hk (hEq ▸ hX_mem ω)
      rw [condSpaceMeasure_real_apply, hpre, Set.empty_inter, measureReal_empty, mul_zero,
        mul_zero]]
    dsimp [supportX]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hα10, hs0, hα_zero 1 (by simp), hα_zero 2 (by simp)]; ring
  have hδA : velocityInterference P S_N X_N X_succ s_A 1 = 1 / 8 := by
    rw [velocityInterference_eq_sub, hCondVA, hsum_step s_A hCondXA0]; norm_num
  have hδB : velocityInterference P S_N X_N X_succ s_B 1 = -(1 / 8) := by
    rw [velocityInterference_eq_sub, hCondVB, hsum_step s_B hCondXB0]; norm_num
  have hCondXV : (P[|discreteVelocity X_N X_succ ⁻¹' {1}]).real (X_N ⁻¹' {0}) = 1 := by
    rw [cond_real_apply, Set.inter_eq_right.mpr hsub_X0, hPV1]; norm_num
  have hstep_prob (b : Bool) (z : ℤ) (hb : z = if b then 1 else -1) (i : Fin 2) :
      (P_walk i).real {ω_i | Y i 1 ω_i = z} = 1 / 2 := by
    rw [show {ω_i : Bool × Bool | Y i 1 ω_i = z} = Set.univ ×ˢ {b} by
      ext ⟨_, b2⟩; cases b <;> cases b2 <;> simp [Y, hb]]
    dsimp [P_walk]; rw [witnessWalkMeasure_real, bernoulliHalf_real_singleton]
    split_ifs <;> simp only [probReal_univ, one_mul]
  refine ⟨Bool, Bool × Bool, inferInstance, inferInstance,
    P_I, hP_I, P_walk, hP_walk, y₀, Y, I_N, I_succ, s_A, s_B, 0, 1,
    hstep_prob true 1 rfl, hstep_prob false (-1) rfl, ?_,
    by rw [hPsA]; norm_num, by rw [hPsB]; norm_num,
    hδA, hδB, by rw [hδA]; norm_num, ?_⟩
  · intro ω i
    simp only [spaceProcessEval_apply, intRandomWalkPos_succ, intRandomWalkPos_zero,
      add_sub_cancel_left]; cases (ω i).2 <;> simp [Y]
  · rw [show (0 + 1 : ℤ) = 1 from rfl] at hα10; dsimp; rw [hα10, hCondXA0, hCondXV, hCondVA]
    norm_num

end Papers.arxiv_1803_04916
