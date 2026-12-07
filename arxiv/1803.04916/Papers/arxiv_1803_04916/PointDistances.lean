module

public import PaperLib.Topology.MetricSpace.WilsonSemimetric
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment

import Mathlib.Tactic.FinCases

/-!
# Appendix B: Semimetric Point-Distribution Distances

Formalization of Appendix B of L. Curcuraci, *"On non-commutativity in quantum theory (II): toy
models for non-commutative kinematics"*, `arXiv:1803.04916v2` (`b2.tex`, ll. 1259–1338;
`ApB4.png`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Semimetrics, metric distances, and Wilson's metrization theorem.
2. NNG-distance $d_1$, asymmetry of $\delta$ (Fig. 6), and triangle failure.
3. Open-segment T-distance $d_2$, $1$-D $0$-simplex specialization
   (`openSegment_inter_singleton_nonempty_iff_real`, `triangularDistance_singletons_real`), and
   Figure 8 violation (`exists_triangularDistance_figure8_violation`).

## Formalization notes

* **Appendix B Remark (`b2.tex`, lines 1329 and 1338, `arXiv:1803.04916v2`)**: The remark states
  that the $1$-D $0$-simplex T-distance $d_2$ is a semimetric on a discrete set of points,
  whereas adjacent points $a \neq b$ with no intermediate sample point satisfy $d_2(a, b) = 0$
  (`exists_triangularDistance_singletons_real_not_isSemimetric`). On the full ambient space
  $\mathbb{R}^n$, $d_2$ is a semimetric whenever every pair of distinct points is separated by
  some simplex in the family (`isSemimetric_triangularDistance_on`). See `README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1803_04916

open Filter Set Topology

/-! ### Semimetrics, Metric Distances, and Wilson's Metrization Theorem -/

section SemimetricsAndWilson

variable {G : Type*}

/-- A function $d$ is a semimetric iff it is nonnegative, symmetric, and zero only on the
diagonal. -/
theorem isSemimetric_iff_symm_and_eq_zero {d : G → G → ℝ} :
    Metric.IsSemimetric d ↔
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = d y x) ∧ (∀ x y, d x y = 0 ↔ x = y) := by
  rw [Metric.isSemimetric_iff]; tauto

/-- A function $d$ is a *metric distance* if it is a semimetric with the triangle inequality. -/
def IsMetricDistance (d : G → G → ℝ) : Prop :=
  Metric.IsSemimetric d ∧ ∀ x y z : G, d x z ≤ d x y + d y z

/-- Equational unfolding of `Papers.«arxiv-1803.04916».IsMetricDistance`. -/
theorem isMetricDistance_def (d : G → G → ℝ) :
    IsMetricDistance d = (Metric.IsSemimetric d ∧ ∀ x y z : G, d x z ≤ d x y + d y z) := rfl
/-- Logical characterization of `Papers.«arxiv-1803.04916».IsMetricDistance`. -/
@[simp, grind =]
theorem isMetricDistance_iff {d : G → G → ℝ} :
    IsMetricDistance d ↔ Metric.IsSemimetric d ∧ ∀ x y z : G, d x z ≤ d x y + d y z := Iff.rfl
/-- Every metric distance is a semimetric. -/
theorem IsMetricDistance.isSemimetric {d : G → G → ℝ} (hd : IsMetricDistance d) :
    Metric.IsSemimetric d := hd.1
/-- The triangle inequality for a metric distance. -/
theorem IsMetricDistance.triangle {d : G → G → ℝ} (hd : IsMetricDistance d) (x y z : G) :
    d x z ≤ d x y + d y z := hd.2 x y z
/-- Every metric distance is a regular semimetric. -/
theorem IsMetricDistance.isRegularSemimetric {d : G → G → ℝ} (hd : IsMetricDistance d) :
    Metric.IsRegularSemimetric d := by
  rw [Metric.isRegularSemimetric_iff]
  exact ⟨hd.isSemimetric, fun ε hε ↦ ⟨ε / 2, half_pos hε, fun x y z _ _ ↦ by
    linarith [hd.triangle x y z]⟩⟩
/-- Every metric distance is a Wilson semimetric. -/
theorem IsMetricDistance.isWilsonSemimetric {d : G → G → ℝ} (hd : IsMetricDistance d) :
    PaperLib.Metric.IsWilsonSemimetric d :=
  PaperLib.Metric.IsRegularSemimetric.isWilsonSemimetric hd.isRegularSemimetric

variable (G) in
/-- The distance function `dist` on any `MetricSpace` satisfies `IsMetricDistance`. -/
theorem isMetricDistance_dist [MetricSpace G] : IsMetricDistance (dist : G → G → ℝ) :=
  ⟨Metric.isSemimetric_dist G, dist_triangle⟩

/-- **Wilson's (1931) Condition II semimetric metrization theorem**. -/
theorem wilson_semimetric_metrizableSpace {d : G → G → ℝ} (hd : Metric.IsSemimetric d)
    (hw : ∀ a : G, ∀ k > 0, ∃ r > 0, ∀ b : G, k ≤ d a b → ∀ c : G, r ≤ d a c + d b c) :
    @TopologicalSpace.MetrizableSpace G (Metric.semimetricTopology d) :=
  PaperLib.Metric.IsWilsonSemimetric.metrizableSpace_semimetricTopology ⟨hd, hw⟩

/-- **Wilson's (1931) Condition II semimetric homeomorphism theorem**. -/
theorem wilson_semimetric_homeomorphic_metricSpace {d : G → G → ℝ} (hd : Metric.IsSemimetric d)
    (hw : ∀ a : G, ∀ k > 0, ∃ r > 0, ∀ b : G, k ≤ d a b → ∀ c : G, r ≤ d a c + d b c) :
    ∃ m : MetricSpace G, Nonempty (@Homeomorph G G (Metric.semimetricTopology d)
      m.toUniformSpace.toTopologicalSpace) :=
  PaperLib.Metric.IsWilsonSemimetric.exists_metricSpace_homeomorph ⟨hd, hw⟩

end SemimetricsAndWilson

/-! ### Nearest-Neighbor Greedy Distance (NNG-Distance $d_1$) -/

section NNGDistance

variable {Λ : Type*} [DecidableEq Λ]

/-- The closest-point selection set $\mathrm{Cl}(a \mid S)$ of $a \in \Lambda$ within $S$. -/
def closestPoints (h : Λ → Λ → ℝ) (S : Finset Λ) (a : Λ) : Set Λ :=
  {x ∈ (S.erase a : Set Λ) | ∀ y ∈ S.erase a, h x a ≤ h y a}

/-- Equational unfolding of `Papers.«arxiv-1803.04916».closestPoints`. -/
theorem closestPoints_def (h : Λ → Λ → ℝ) (S : Finset Λ) (a : Λ) :
    closestPoints h S a = {x ∈ (S.erase a : Set Λ) | ∀ y ∈ S.erase a, h x a ≤ h y a} := rfl
/-- Membership characterization for `Papers.«arxiv-1803.04916».closestPoints`. -/
@[simp, grind =]
theorem mem_closestPoints_iff {h : Λ → Λ → ℝ} {S : Finset Λ} {a x : Λ} :
    x ∈ closestPoints h S a ↔ x ∈ S.erase a ∧ ∀ y ∈ S.erase a, h x a ≤ h y a := Iff.rfl
/-- Every element of `closestPoints h S a` belongs to `S.erase a`. -/
theorem mem_erase_of_mem_closestPoints {h : Λ → Λ → ℝ} {S : Finset Λ} {a x : Λ}
    (hx : x ∈ closestPoints h S a) : x ∈ S.erase a := hx.1
/-- When $S \setminus \{a\}$ is nonempty, `closestPoints h S a` is nonempty. -/
theorem closestPoints_nonempty (h : Λ → Λ → ℝ) {S : Finset Λ} {a : Λ}
    (hne : (S.erase a).Nonempty) : (closestPoints h S a).Nonempty :=
  Finset.exists_min_image (S.erase a) (fun x ↦ h x a) hne

/-- Uniqueness of the closest point under strict minimality. -/
theorem closestPoints_eq_singleton_of_lt {h : Λ → Λ → ℝ} {S : Finset Λ} {a x₁ : Λ}
    (hx₁ : x₁ ∈ S.erase a) (hlt : ∀ y ∈ (S.erase a).erase x₁, h x₁ a < h y a) :
    closestPoints h S a = {x₁} := by
  ext x; rw [mem_closestPoints_iff, mem_singleton_iff]
  refine ⟨fun ⟨hx, hm⟩ ↦ by_contra fun hne ↦
      (hlt x (Finset.mem_erase.mpr ⟨hne, hx⟩)).not_ge (hm x₁ hx₁), fun hx ↦ hx ▸ ⟨hx₁, fun y hy ↦
    if hyx : y = x₁ then hyx ▸ le_rfl else (hlt y (Finset.mem_erase.mpr ⟨hyx, hy⟩)).le⟩⟩

/-- Non-backtracking greedy nearest-neighbor chains $D(a, b)$ from $a$ to $b$ in $S$. -/
inductive IsGreedyNNChain (h : Λ → Λ → ℝ) : Finset Λ → Λ → Λ → List Λ → Prop
  | refl (S : Finset Λ) (a : Λ) : IsGreedyNNChain h S a a []
  | step {S : Finset Λ} {a b x₁ : Λ} {rest : List Λ} (hne : a ≠ b)
      (hx₁ : x₁ ∈ closestPoints h S a) (hrest : IsGreedyNNChain h (S.erase a) x₁ b rest) :
      IsGreedyNNChain h S a b (x₁ :: rest)

/-- The empty list is a greedy nearest-neighbor chain from $a$ to $b$ iff $a = b$. -/
@[simp, grind =]
theorem isGreedyNNChain_nil_iff {h : Λ → Λ → ℝ} {S : Finset Λ} {a b : Λ} :
    IsGreedyNNChain h S a b [] ↔ a = b :=
  ⟨fun hc ↦ by cases hc; rfl, fun hab ↦ hab ▸ IsGreedyNNChain.refl S a⟩
/-- Characterization of non-empty greedy nearest-neighbor chains `x₁ :: rest`. -/
@[simp, grind =]
theorem isGreedyNNChain_cons_iff {h : Λ → Λ → ℝ} {S : Finset Λ} {a b x₁ : Λ} {rest : List Λ} :
    IsGreedyNNChain h S a b (x₁ :: rest) ↔
      a ≠ b ∧ x₁ ∈ closestPoints h S a ∧ IsGreedyNNChain h (S.erase a) x₁ b rest :=
  ⟨fun hc ↦ by cases hc with | step hne hx₁ hrest => exact ⟨hne, hx₁, hrest⟩,
    fun ⟨hne, hx₁, hrest⟩ ↦ IsGreedyNNChain.step hne hx₁ hrest⟩
/-- Any greedy chain from $a$ to $b$ in $S$ has length at most `(S.erase a).card`. -/
theorem IsGreedyNNChain.length_le_card_erase {h : Λ → Λ → ℝ} {S : Finset Λ} {a b : Λ}
    {L : List Λ} (hc : IsGreedyNNChain h S a b L) : L.length ≤ (S.erase a).card := by
  induction hc with
  | refl => exact Nat.zero_le _
  | @step S' a' _ x₁' rest' _ hx₁ _ ih =>
    have := Finset.card_erase_add_one hx₁.1; change rest'.length + 1 ≤ (S'.erase a').card; omega
/-- Every greedy nearest-neighbor chain from $a$ to $b$ in $S$ has length at most `S.card`. -/
theorem IsGreedyNNChain.length_le_card {h : Λ → Λ → ℝ} {S : Finset Λ} {a b : Λ} {L : List Λ}
    (hc : IsGreedyNNChain h S a b L) : L.length ≤ S.card :=
  hc.length_le_card_erase.trans Finset.card_erase_le
/-- Every greedy nearest-neighbor chain between distinct points $a \neq b$ has positive length. -/
theorem IsGreedyNNChain.length_pos_of_ne {h : Λ → Λ → ℝ} {S : Finset Λ} {a b : Λ} {L : List Λ}
    (hc : IsGreedyNNChain h S a b L) (hne : a ≠ b) : 0 < L.length := by
  cases hc with | refl => exact (hne rfl).elim | step => simp

/-- For finite $S \subseteq \Lambda$ and $a, b \in S$, a greedy chain from $a$ to $b$ exists. -/
theorem exists_isGreedyNNChain (h : Λ → Λ → ℝ) (S : Finset Λ) {a b : Λ}
    (ha : a ∈ S) (hb : b ∈ S) : ∃ L : List Λ, IsGreedyNNChain h S a b L := by
  induction hn : S.card using Nat.strong_induction_on generalizing S a b with
  | ind n ih =>
    by_cases hab : a = b
    · subst hab; exact ⟨[], IsGreedyNNChain.refl S a⟩
    · have hb_erase : b ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
      obtain ⟨x₁, hx₁⟩ := closestPoints_nonempty h ⟨b, hb_erase⟩
      obtain ⟨rest, hrest⟩ :=
        ih (S.erase a).card (hn ▸ Finset.card_erase_lt_of_mem ha) (S.erase a) hx₁.1 hb_erase rfl
      exact ⟨x₁ :: rest, IsGreedyNNChain.step hab hx₁ hrest⟩

/-- The directed nearest-neighbor greedy step count $\delta(a, b)$ in $S$. -/
noncomputable def nngStepCount (h : Λ → Λ → ℝ) (S : Finset Λ) (a b : Λ) : ℕ :=
  sInf {n : ℕ | ∃ L : List Λ, IsGreedyNNChain h S a b L ∧ L.length = n}

/-- Equational unfolding of `Papers.«arxiv-1803.04916».nngStepCount`. -/
theorem nngStepCount_def (h : Λ → Λ → ℝ) (S : Finset Λ) (a b : Λ) :
    nngStepCount h S a b =
      sInf {n : ℕ | ∃ L : List Λ, IsGreedyNNChain h S a b L ∧ L.length = n} := rfl
/-- The symmetrized NNG-distance $d_1(a, b) = (\delta(a, b) + \delta(b, a))/2$. -/
noncomputable def nngDistance (h : Λ → Λ → ℝ) (S : Finset Λ) (a b : Λ) : ℝ :=
  ((nngStepCount h S a b : ℝ) + (nngStepCount h S b a : ℝ)) / 2
/-- Equational unfolding of `Papers.«arxiv-1803.04916».nngDistance`. -/
theorem nngDistance_def (h : Λ → Λ → ℝ) (S : Finset Λ) (a b : Λ) :
    nngDistance h S a b = ((nngStepCount h S a b : ℝ) + (nngStepCount h S b a : ℝ)) / 2 := rfl
/-- For any greedy chain $L$ from $a$ to $b$ in $S$, `nngStepCount h S a b ≤ L.length`. -/
theorem nngStepCount_le_length {h : Λ → Λ → ℝ} {S : Finset Λ} {a b : Λ} {L : List Λ}
    (hc : IsGreedyNNChain h S a b L) : nngStepCount h S a b ≤ L.length := Nat.sInf_le ⟨L, hc, rfl⟩
/-- When $a, b \in S$, some greedy chain attains `nngStepCount h S a b`. -/
theorem exists_isGreedyNNChain_length_eq_nngStepCount (h : Λ → Λ → ℝ) {S : Finset Λ} {a b : Λ}
    (ha : a ∈ S) (hb : b ∈ S) :
    ∃ L : List Λ, IsGreedyNNChain h S a b L ∧ L.length = nngStepCount h S a b := by
  obtain ⟨L, hL⟩ := exists_isGreedyNNChain h S ha hb
  exact Nat.sInf_mem
    (s := {n : ℕ | ∃ L : List Λ, IsGreedyNNChain h S a b L ∧ L.length = n}) ⟨L.length, L, hL, rfl⟩
/-- The directed step count from any point $a$ to itself vanishes: $\delta(a, a) = 0$. -/
@[simp, grind =]
theorem nngStepCount_self (h : Λ → Λ → ℝ) (S : Finset Λ) (a : Λ) : nngStepCount h S a a = 0 :=
  Nat.eq_zero_of_le_zero (nngStepCount_le_length (IsGreedyNNChain.refl S a))
/-- For distinct $a, b \in S$, the directed step count $\delta(a, b)$ is strictly positive. -/
theorem nngStepCount_pos_of_ne (h : Λ → Λ → ℝ) {S : Finset Λ} {a b : Λ}
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) : 0 < nngStepCount h S a b := by
  obtain ⟨L, hL, hlen⟩ := exists_isGreedyNNChain_length_eq_nngStepCount h ha hb
  exact hlen ▸ hL.length_pos_of_ne hne
/-- For $a, b \in S$, $\delta(a, b) = 0$ if and only if $a = b$. -/
theorem nngStepCount_eq_zero_iff (h : Λ → Λ → ℝ) {S : Finset Λ} {a b : Λ}
    (ha : a ∈ S) (hb : b ∈ S) : nngStepCount h S a b = 0 ↔ a = b :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (nngStepCount_pos_of_ne h ha hb hne).ne' h0,
    fun hab ↦ hab ▸ nngStepCount_self h S a⟩

/-- One-step recursion for `nngStepCount` when $x_1$ is the unique closest point to $a$. -/
theorem nngStepCount_eq_add_one_of_lt (h : Λ → Λ → ℝ) {S : Finset Λ} {a b x₁ : Λ}
    (hne : a ≠ b) (hx₁ : x₁ ∈ S.erase a) (hb : b ∈ S.erase a)
    (hlt : ∀ y ∈ (S.erase a).erase x₁, h x₁ a < h y a) :
    nngStepCount h S a b = nngStepCount h (S.erase a) x₁ b + 1 := by
  have hcl := closestPoints_eq_singleton_of_lt hx₁ hlt
  obtain ⟨rest, hrest, hlen⟩ := exists_isGreedyNNChain_length_eq_nngStepCount h hx₁ hb
  have hchain : IsGreedyNNChain h S a b (x₁ :: rest) :=
    IsGreedyNNChain.step hne (hcl ▸ mem_singleton x₁) hrest
  refine le_antisymm (by simpa [hlen] using nngStepCount_le_length hchain) ?_
  obtain ⟨L, hL, hLlen⟩ := Nat.sInf_mem
    (s := {n : ℕ | ∃ L : List Λ, IsGreedyNNChain h S a b L ∧ L.length = n})
    ⟨(x₁ :: rest).length, x₁ :: rest, hchain, rfl⟩
  cases hL with
  | refl => exact (hne rfl).elim
  | step _ hx' hrest' =>
    have hx'_eq : _ = x₁ := mem_singleton_iff.mp (hcl ▸ hx')
    subst hx'_eq; have := nngStepCount_le_length hrest'
    change _ + 1 = nngStepCount h S a b at hLlen; omega

/-- Symmetry of the NNG-distance $d_1(a, b) = d_1(b, a)$. -/
theorem nngDistance_comm (h : Λ → Λ → ℝ) (S : Finset Λ) (a b : Λ) :
    nngDistance h S a b = nngDistance h S b a := by rw [nngDistance_def, nngDistance_def, add_comm]
/-- Nonnegativity of the NNG-distance $d_1(a, b) \ge 0$. -/
theorem nngDistance_nonneg (h : Λ → Λ → ℝ) (S : Finset Λ) (a b : Λ) :
    0 ≤ nngDistance h S a b := by rw [nngDistance_def]; positivity
/-- The NNG-distance from any point to itself vanishes: $d_1(a, a) = 0$. -/
@[simp, grind =]
theorem nngDistance_self (h : Λ → Λ → ℝ) (S : Finset Λ) (a : Λ) :
    nngDistance h S a a = 0 := by simp [nngDistance_def]
/-- For distinct points $a, b \in S$, the NNG-distance is strictly positive: $d_1(a, b) > 0$. -/
theorem nngDistance_pos_of_ne (h : Λ → Λ → ℝ) {S : Finset Λ} {a b : Λ}
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) : 0 < nngDistance h S a b := by
  have : (0 : ℝ) < nngStepCount h S a b := Nat.cast_pos.mpr (nngStepCount_pos_of_ne h ha hb hne)
  have : (0 : ℝ) < nngStepCount h S b a :=
    Nat.cast_pos.mpr (nngStepCount_pos_of_ne h hb ha (Ne.symm hne))
  rw [nngDistance_def]; linarith
/-- For $a, b \in S$, the NNG-distance vanishes if and only if $a = b$. -/
theorem nngDistance_eq_zero_iff (h : Λ → Λ → ℝ) {S : Finset Λ} {a b : Λ}
    (ha : a ∈ S) (hb : b ∈ S) : nngDistance h S a b = 0 ↔ a = b :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (nngDistance_pos_of_ne h ha hb hne).ne' h0,
    fun hab ↦ hab ▸ nngDistance_self h S a⟩

/-- On any finite $S \subseteq \Lambda$, $d_1$ on `{x // x ∈ S}` is a semimetric. -/
theorem isSemimetric_nngDistance (h : Λ → Λ → ℝ) (S : Finset Λ) :
    Metric.IsSemimetric (fun x y : {z // z ∈ S} ↦ nngDistance h S x.1 y.1) := by
  rw [Metric.isSemimetric_iff]
  exact ⟨fun x y ↦ nngDistance_nonneg h S x.1 y.1,
    fun x y ↦ (nngDistance_eq_zero_iff h x.2 y.2).trans Subtype.ext_iff.symm,
    fun x y ↦ nngDistance_comm h S x.1 y.1⟩

end NNGDistance

/-! ### Asymmetry of $\delta$ and Non-Metricity of $d_1$ -/

section NNGCounterexamples

private lemma nngStepCount_insert_eq_add_one {Λ : Type*} [DecidableEq Λ] (h : Λ → Λ → ℝ)
    {S' : Finset Λ} {a b : Λ} (x₁ : Λ) (ha : a ∉ S') (hne : a ≠ b)
    (hx₁ : x₁ ∈ S') (hb : b ∈ S') (hlt : ∀ y ∈ S', y ≠ x₁ → h x₁ a < h y a) :
    nngStepCount h (insert a S') a b = nngStepCount h S' x₁ b + 1 := by
  have herase : (insert a S').erase a = S' := Finset.erase_insert ha
  have hstep := nngStepCount_eq_add_one_of_lt h hne (herase.symm ▸ hx₁) (herase.symm ▸ hb)
    fun y hy ↦ by rw [herase, Finset.mem_erase] at hy; exact hlt y hy.2 hy.1
  rwa [herase] at hstep

/-- On distinct $\{a, b, c\}$ with $h(b, a) < h(c, a)$, $\delta(\{a, b, c\}, a, b) = 1$. -/
theorem nngStepCount_triple_eq_one_of_lt {Λ : Type*} [DecidableEq Λ] (h : Λ → Λ → ℝ)
    {a b c : Λ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hlt : h b a < h c a) :
    nngStepCount h ({a, b, c} : Finset Λ) a b = 1 := by
  rw [nngStepCount_insert_eq_add_one h b (by simp [hab, hac]) hab (by simp) (by simp)]
  · simp
  · intro y hy hyb; rcases Finset.mem_insert.mp hy with rfl | hyc
    · exact (hyb rfl).elim
    · rwa [Finset.mem_singleton.mp hyc]

/-- On distinct $\{a, b, c\}$ with $h(c, a) < h(b, a)$, $\delta(\{a, b, c\}, a, b) = 2$. -/
theorem nngStepCount_triple_eq_two_of_lt {Λ : Type*} [DecidableEq Λ] (h : Λ → Λ → ℝ)
    {a b c : Λ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hlt : h c a < h b a) :
    nngStepCount h ({a, b, c} : Finset Λ) a b = 2 := by
  rw [nngStepCount_insert_eq_add_one h c (by simp [hab, hac]) hab (by simp) (by simp)]
  · rw [show ({b, c} : Finset Λ) = insert c {b} by ext x; simp [or_comm],
      nngStepCount_insert_eq_add_one h b (by simp [Ne.symm hbc]) (Ne.symm hbc) (by simp) (by simp)]
    · simp
    · intro y hy hyb; exact (hyb (Finset.mem_singleton.mp hy)).elim
  · intro y hy hyc; rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hlt
    · exact (hyc (Finset.mem_singleton.mp hy')).elim

/-- Asymmetry of $\delta$ on $\{0, 2, 3\}$: $\delta(0, 2) = 1 \neq 2 = \delta(2, 0)$. -/
theorem exists_nngStepCount_ne_comm [DecidableEq ℝ] :
    let h : ℝ → ℝ → ℝ := fun x y ↦ |x - y|
    let S : Finset ℝ := {0, 2, 3}
    nngStepCount h S 0 2 = 1 ∧ nngStepCount h S 2 0 = 2 ∧
      nngStepCount h S 0 2 ≠ nngStepCount h S 2 0 := by
  dsimp only
  have h02 : nngStepCount (fun x y : ℝ ↦ |x - y|) ({0, 2, 3} : Finset ℝ) 0 2 = 1 :=
    nngStepCount_triple_eq_one_of_lt _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20 : nngStepCount (fun x y : ℝ ↦ |x - y|) ({0, 2, 3} : Finset ℝ) 2 0 = 2 := by
    rw [show ({0, 2, 3} : Finset ℝ) = {2, 0, 3} by ext x; simp; tauto]
    exact nngStepCount_triple_eq_two_of_lt _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h02, h20, by omega⟩

private lemma nngStepCount_seven_five_to_seven [DecidableEq ℝ] :
    nngStepCount (fun x y : ℝ ↦ |x - y|) ({5, 4, 3, 2, 1, 0, 7} : Finset ℝ) 5 7 = 6 := by
  have st : ∀ {S' : Finset ℝ} (a x₁ : ℝ), a ∉ S' → a ≠ 7 → x₁ ∈ S' → (7 : ℝ) ∈ S' →
      (∀ y ∈ S', y ≠ x₁ → |x₁ - a| < |y - a|) →
      nngStepCount (fun x y : ℝ ↦ |x - y|) (insert a S') a 7 =
        nngStepCount (fun x y : ℝ ↦ |x - y|) S' x₁ 7 + 1 :=
    fun a x₁ ha hne hx₁ h7 hlt ↦ nngStepCount_insert_eq_add_one _ x₁ ha hne hx₁ h7 hlt
  rw [st (S' := {4, 3, 2, 1, 0, 7}) 5 4, st (S' := {3, 2, 1, 0, 7}) 4 3,
    st (S' := {2, 1, 0, 7}) 3 2, st (S' := {1, 0, 7}) 2 1,
    st (S' := {0, 7}) 1 0, st (S' := {7}) 0 7, nngStepCount_self]
  all_goals norm_num

private lemma closestPoints_abs [DecidableEq ℝ] {S' : Finset ℝ} {a x : ℝ} (hx : x ∈ S')
    (hxa : x ≠ a) (hm : ∀ y ∈ S', y ≠ a → |x - a| ≤ |y - a|) :
    x ∈ closestPoints (fun u v : ℝ ↦ |u - v|) S' a :=
  mem_closestPoints_iff.mpr ⟨Finset.mem_erase.mpr ⟨hxa, hx⟩, fun y hy ↦
    hm y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1⟩

/-- $d_1$ fails the triangle inequality on $\{0, 1, 2, 3, 4, 5, 7\} \subset \mathbb{R}$. -/
theorem exists_nngDistance_not_triangle [DecidableEq ℝ] :
    ∃ (S : Finset ℝ) (a b c : ℝ),
      a ∈ S ∧ b ∈ S ∧ c ∈ S ∧
        nngDistance (fun x y : ℝ ↦ |x - y|) S a c +
          nngDistance (fun x y : ℝ ↦ |x - y|) S c b <
            nngDistance (fun x y : ℝ ↦ |x - y|) S a b := by
  let h : ℝ → ℝ → ℝ := fun x y ↦ |x - y|
  let S : Finset ℝ := {5, 4, 3, 2, 1, 0, 7}
  refine ⟨S, 5, 7, 4, by simp [S], by simp [S], by simp [S], ?_⟩
  have h5_4 : (5 : ℝ) ∈ closestPoints h S 4 := closestPoints_abs (by simp [S]) (by norm_num)
    fun y hy hn ↦ by rcases by simpa [S] using hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact (hn rfl).elim | norm_num
  have h4_5 : (4 : ℝ) ∈ closestPoints h S 5 := closestPoints_abs (by simp [S]) (by norm_num)
    fun y hy hn ↦ by rcases by simpa [S] using hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact (hn rfl).elim | norm_num
  have h5_7 : (5 : ℝ) ∈ closestPoints h S 7 := closestPoints_abs (by simp [S]) (by norm_num)
    fun y hy hn ↦ by rcases by simpa [S] using hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact (hn rfl).elim | norm_num
  have h7_5e4 : (7 : ℝ) ∈ closestPoints h (S.erase 4) 5 := closestPoints_abs (by simp [S])
    (by norm_num) fun y hy hn ↦ by
      rcases by simpa [S] using hy with ⟨hy4, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
        first | exact (hy4 rfl).elim | exact (hn rfl).elim | norm_num
  have h4_5e7 : (4 : ℝ) ∈ closestPoints h (S.erase 7) 5 := closestPoints_abs (by simp [S])
    (by norm_num) fun y hy hn ↦ by
      rcases by simpa [S] using hy with ⟨_, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
        first | exact (hn rfl).elim | norm_num
  have hle : ∀ {a b : ℝ} {L}, IsGreedyNNChain h S a b L →
      (nngStepCount h S a b : ℝ) ≤ L.length := fun hc ↦ by exact_mod_cast nngStepCount_le_length hc
  have h54 : (nngStepCount h S 5 4 : ℝ) ≤ 1 := by
    simpa using hle (.step (by norm_num) h4_5 (.refl _ 4))
  have h45 : (nngStepCount h S 4 5 : ℝ) ≤ 1 := by
    simpa using hle (.step (by norm_num) h5_4 (.refl _ 5))
  have h47 : (nngStepCount h S 4 7 : ℝ) ≤ 2 := by
    simpa using hle (.step (by norm_num) h5_4 (.step (by norm_num) h7_5e4 (.refl _ 7)))
  have h74 : (nngStepCount h S 7 4 : ℝ) ≤ 2 := by
    simpa using hle (.step (by norm_num) h5_7 (.step (by norm_num) h4_5e7 (.refl _ 4)))
  have h57 : (nngStepCount h S 5 7 : ℝ) = 6 := by exact_mod_cast nngStepCount_seven_five_to_seven
  have h75 : (1 : ℝ) ≤ nngStepCount h S 7 5 := by
    exact_mod_cast nngStepCount_pos_of_ne h (by simp [S]) (by simp [S]) (by norm_num)
  rw [nngDistance_def, nngDistance_def, nngDistance_def]; linarith

end NNGCounterexamples

/-! ### Triangular / Simplex Distance (T-Distance $d_2$) -/

section TriangularDistance

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The subcollection of sets $\Delta \in \mathcal{T}$ intersected by `openSegment ℝ a b`. -/
noncomputable def touchedSimplices (T : Finset (Set E)) (a b : E) : Finset (Set E) := by
  classical
  exact T.filter fun Δ ↦ (openSegment ℝ a b ∩ Δ).Nonempty
/-- Membership characterization for `Papers.«arxiv-1803.04916».touchedSimplices`. -/
@[simp, grind =]
theorem mem_touchedSimplices_iff {T : Finset (Set E)} {a b : E} {Δ : Set E} :
    Δ ∈ touchedSimplices T a b ↔ Δ ∈ T ∧ (openSegment ℝ a b ∩ Δ).Nonempty := by
  classical
  change Δ ∈ T.filter (fun Δ ↦ (openSegment ℝ a b ∩ Δ).Nonempty) ↔ _; rw [Finset.mem_filter]
/-- Symmetry of `Papers.«arxiv-1803.04916».touchedSimplices` under endpoint swap. -/
theorem touchedSimplices_comm (T : Finset (Set E)) (a b : E) :
    touchedSimplices T a b = touchedSimplices T b a := by
  ext Δ; rw [mem_touchedSimplices_iff, mem_touchedSimplices_iff, openSegment_symm ℝ a b]

/-- The T-distance $d_2(a, b)$: $0$ when $a = b$, else `(touchedSimplices T a b).card`. -/
noncomputable def triangularDistance (T : Finset (Set E)) (a b : E) : ℝ := by
  classical
  exact if a = b then 0 else ((touchedSimplices T a b).card : ℝ)
/-- The T-distance from any point to itself vanishes: $d_2(a, a) = 0$. -/
@[simp, grind =]
theorem triangularDistance_self (T : Finset (Set E)) (a : E) : triangularDistance T a a = 0 := by
  classical
  change (if a = a then (0 : ℝ) else _) = 0; simp
/-- For distinct $a \neq b$, `triangularDistance T a b = (touchedSimplices T a b).card`. -/
theorem triangularDistance_of_ne (T : Finset (Set E)) {a b : E} (hne : a ≠ b) :
    triangularDistance T a b = ((touchedSimplices T a b).card : ℝ) := by
  classical
  change (if a = b then (0 : ℝ) else ((touchedSimplices T a b).card : ℝ)) = _; simp [hne]
/-- Equational unfolding of `Papers.«arxiv-1803.04916».triangularDistance`. -/
theorem triangularDistance_def [DecidableEq E] (T : Finset (Set E)) (a b : E) :
    triangularDistance T a b = if a = b then 0 else ((touchedSimplices T a b).card : ℝ) := by
  split_ifs with hab
  · exact hab ▸ triangularDistance_self T a
  · exact triangularDistance_of_ne T hab
/-- Nonnegativity of the T-distance: $0 \le d_2(a, b)$. -/
theorem triangularDistance_nonneg (T : Finset (Set E)) (a b : E) :
    0 ≤ triangularDistance T a b := by
  classical
  by_cases hab : a = b
  · exact hab ▸ (by simp)
  · exact (triangularDistance_of_ne T hab) ▸ by positivity
/-- Symmetry of the T-distance: $d_2(a, b) = d_2(b, a)$. -/
theorem triangularDistance_comm (T : Finset (Set E)) (a b : E) :
    triangularDistance T a b = triangularDistance T b a := by
  classical
  by_cases hab : a = b
  · subst hab; rfl
  · rw [triangularDistance_of_ne T hab, triangularDistance_of_ne T (Ne.symm hab),
      touchedSimplices_comm]

/-- If every distinct pair $a \neq b$ in $V$ has `openSegment ℝ a b` meeting some
$\Delta \in \mathcal{T}$, then `triangularDistance T` is a semimetric on `{z : E // z ∈ V}`. -/
theorem isSemimetric_triangularDistance (V : Set E) {T : Finset (Set E)}
    (hsep : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → ∃ Δ ∈ T, (openSegment ℝ a b ∩ Δ).Nonempty) :
    Metric.IsSemimetric (fun x y : {z : E // z ∈ V} ↦ triangularDistance T x.1 y.1) := by
  rw [Metric.isSemimetric_iff]
  refine ⟨fun x y ↦ triangularDistance_nonneg T x.1 y.1, fun x y ↦ ⟨fun h0 ↦ by_contra fun hne ↦ ?_,
      fun hxy ↦ hxy ▸ triangularDistance_self T x.1⟩, fun x y ↦ triangularDistance_comm T x.1 y.1⟩
  have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
  rw [triangularDistance_of_ne T hne', Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.ext_iff] at h0
  obtain ⟨Δ, hΔT, hΔne⟩ := hsep x.1 x.2 y.1 y.2 hne'
  exact Finset.notMem_empty Δ ((h0 Δ).mp (mem_touchedSimplices_iff.mpr ⟨hΔT, hΔne⟩))

/-- Finset-domain specialization of `isSemimetric_triangularDistance` on `{z : E // z ∈ V}`. -/
theorem isSemimetric_triangularDistance_on (V : Finset E) {T : Finset (Set E)}
    (hsep : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → ∃ Δ ∈ T, (openSegment ℝ a b ∩ Δ).Nonempty) :
    Metric.IsSemimetric (fun x y : {z : E // z ∈ V} ↦ triangularDistance T x.1 y.1) :=
  isSemimetric_triangularDistance (V : Set E) hsep

/-- In $\mathbb{R}$, for $a \neq b$, `openSegment ℝ a b` meets `{x}` iff $x \in
\mathrm{Ioo}\,(\min a\,b)\,(\max a\,b)$. -/
theorem openSegment_inter_singleton_nonempty_iff_real {a b x : ℝ} (hne : a ≠ b) :
    (openSegment ℝ a b ∩ ({x} : Set ℝ)).Nonempty ↔ x ∈ Set.Ioo (min a b) (max a b) := by
  rw [inter_singleton_nonempty, openSegment_eq_Ioo' hne]

/-- In $1$-D, for $P \subset \mathbb{R}$ as singleton $0$-simplices, $d_2(a, b)$ ($a \neq b$)
counts points of $P$ strictly between $a$ and $b$. -/
theorem triangularDistance_singletons_real (P : Finset ℝ) {a b : ℝ}
    [DecidablePred fun x : ℝ ↦ x ∈ Set.Ioo (min a b) (max a b)] (hne : a ≠ b) :
    triangularDistance
      (P.map ⟨fun x : ℝ ↦ ({x} : Set ℝ), fun _ _ h ↦ Set.singleton_injective h⟩) a b =
        ((P.filter fun x : ℝ ↦ x ∈ Set.Ioo (min a b) (max a b)).card : ℝ) := by
  let emb : ℝ ↪ Set ℝ := ⟨fun x : ℝ ↦ ({x} : Set ℝ), fun _ _ h ↦ Set.singleton_injective h⟩
  rw [triangularDistance_of_ne _ hne]; congr 1
  rw [show touchedSimplices (P.map emb) a b =
      (P.filter fun x : ℝ ↦ x ∈ Set.Ioo (min a b) (max a b)).map emb from ?_, Finset.card_map]
  ext Δ; simp only [emb, mem_touchedSimplices_iff, Finset.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hxP, rfl⟩, hseg⟩
    exact ⟨x, Finset.mem_filter.mpr
      ⟨hxP, (openSegment_inter_singleton_nonempty_iff_real hne).mp hseg⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩; rcases Finset.mem_filter.mp hx with ⟨hxP, hxu⟩
    exact ⟨⟨x, hxP, rfl⟩, (openSegment_inter_singleton_nonempty_iff_real hne).mpr hxu⟩

/-- **Appendix B Remark discrepancy (`b2.tex`, lines 1329 and 1338)**: in 1-D with $0$-simplices
(singleton points of $P$), two distinct adjacent points have no points of $P$ strictly between
them, so $d_2(0, 1) = 0$ on $P = \{0, 1\}$ even though $0 \neq 1$. Hence the 1-D $0$-simplex
T-distance fails semimetric definiteness (`Metric.IsSemimetric`). -/
theorem exists_triangularDistance_singletons_real_not_isSemimetric :
    ∃ (P : Finset ℝ) (a b : {x : ℝ // x ∈ P}),
      let emb : ℝ ↪ Set ℝ := ⟨fun x : ℝ ↦ ({x} : Set ℝ), fun _ _ h ↦ Set.singleton_injective h⟩
      a ≠ b ∧ triangularDistance (P.map emb) a.1 b.1 = 0 ∧
        ¬ Metric.IsSemimetric (fun x y : {z : ℝ // z ∈ P} ↦
          triangularDistance (P.map emb) x.1 y.1) := by
  classical
  let P : Finset ℝ := {0, 1}
  let emb : ℝ ↪ Set ℝ := ⟨fun x : ℝ ↦ ({x} : Set ℝ), fun _ _ h ↦ Set.singleton_injective h⟩
  let a : {x : ℝ // x ∈ P} := ⟨0, by simp [P]⟩
  let b : {x : ℝ // x ∈ P} := ⟨1, by simp [P]⟩
  have hab : a ≠ b := by intro h; exact zero_ne_one (congrArg Subtype.val h)
  have hzero : triangularDistance (P.map emb) a.1 b.1 = 0 := by
    rw [triangularDistance_singletons_real P (by norm_num : (0 : ℝ) ≠ 1)]
    have hfilt : P.filter (fun x : ℝ ↦ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1)) = ∅ := by
      ext x
      simp only [P, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and, Set.mem_Ioo]
      rintro (rfl | rfl) h1 h2
      · norm_num at h1
      · norm_num at h2
    rw [hfilt, Finset.card_empty, Nat.cast_zero]
  refine ⟨P, a, b, hab, hzero, fun hsm ↦ ?_⟩
  exact hab ((Metric.isSemimetric_iff.mp hsm).2.1 a b |>.mp hzero)

end TriangularDistance

/-! ### Triangle-Inequality Violation for T-Distance $d_2$ (Figure 8) -/

section TriangularCounterexample

private lemma mem_convexHull_triple {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p q r : E} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    a • p + b • q + c • r ∈ convexHull ℝ ({p, q, r} : Set E) := by
  have hconv : Convex ℝ (convexHull ℝ ({p, q, r} : Set E)) := convex_convexHull ℝ _
  have hp : p ∈ convexHull ℝ ({p, q, r} : Set E) := subset_convexHull ℝ _ (by simp)
  have hq : q ∈ convexHull ℝ ({p, q, r} : Set E) := subset_convexHull ℝ _ (by simp)
  have hr : r ∈ convexHull ℝ ({p, q, r} : Set E) := subset_convexHull ℝ _ (by simp)
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · have : a = 0 ∧ b = 0 ∧ c = 1 := ⟨by linarith, by linarith, by linarith⟩
    simpa [this] using hr
  · have hpq := hconv hp hq (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le) (by field_simp)
    convert hconv hpq hr hab_pos.le hc hsum using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab_pos.ne',
      mul_div_cancel₀ _ hab_pos.ne']

private def triOrient (p q z : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (z.2 - p.2) - (q.2 - p.2) * (z.1 - p.1)
private lemma linear_combo_eval (a b u v : ℝ) (x y : ℝ × ℝ) :
    a * (u • x + v • y).1 + b * (u • x + v • y).2 =
      u * (a * x.1 + b * x.2) + v * (a * y.1 + b * y.2) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring
private lemma linear_combo_le {a b c u v : ℝ} {x y : ℝ × ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hx : a * x.1 + b * x.2 ≤ c) (hy : a * y.1 + b * y.2 ≤ c) :
    a * (u • x + v • y).1 + b * (u • x + v • y).2 ≤ c := by
  rw [linear_combo_eval]
  calc u * (a * x.1 + b * x.2) + v * (a * y.1 + b * y.2) ≤ u * c + v * c :=
        add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
    _ = c := by rw [← add_mul, huv, one_mul]
private lemma linear_le_of_mem_convexHull_triple {p q r z : ℝ × ℝ} (a b c : ℝ)
    (hp : a * p.1 + b * p.2 ≤ c) (hq : a * q.1 + b * q.2 ≤ c) (hr : a * r.1 + b * r.2 ≤ c)
    (hz : z ∈ convexHull ℝ ({p, q, r} : Set (ℝ × ℝ))) : a * z.1 + b * z.2 ≤ c :=
  convexHull_min (t := {w : ℝ × ℝ | a * w.1 + b * w.2 ≤ c})
    (fun w hw ↦ by rcases hw with rfl | rfl | rfl <;> assumption)
    (fun _ hx _ hy _ _ hu hv huv ↦ linear_combo_le hu hv huv hx hy) hz
private lemma triOrient_nonneg_of_mem {a b c z : ℝ × ℝ} (hpos : 0 ≤ triOrient a b c)
    (hz : z ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))) : 0 ≤ triOrient a b z := by
  have hid : ∀ w : ℝ × ℝ, triOrient a b w =
      ((b.2 - a.2) * a.1 + (a.1 - b.1) * a.2) - ((b.2 - a.2) * w.1 + (a.1 - b.1) * w.2) :=
    fun w ↦ by simp only [triOrient]; ring
  have h := linear_le_of_mem_convexHull_triple (b.2 - a.2) (a.1 - b.1)
    ((b.2 - a.2) * a.1 + (a.1 - b.1) * a.2) le_rfl
    (by rw [← sub_nonneg, ← hid b]; simp [triOrient, mul_comm])
    (by rw [← sub_nonneg, ← hid c]; exact hpos) hz
  rw [hid z]; linarith
private lemma notMem_convexHull_of_triOrient {p q r v : ℝ × ℝ} (hpos : 0 ≤ triOrient p q r)
    (hv : triOrient p q v < 0 ∨ triOrient q r v < 0 ∨ triOrient r p v < 0) :
    v ∉ convexHull ℝ ({p, q, r} : Set (ℝ × ℝ)) := by
  intro hm
  have h1 := triOrient_nonneg_of_mem hpos hm
  have h2 := triOrient_nonneg_of_mem
    ((by simp only [triOrient]; ring : triOrient q r p = triOrient p q r).symm ▸ hpos)
    ((by ext x; simp; tauto : ({p, q, r} : Set _) = {q, r, p}) ▸ hm)
  have h3 := triOrient_nonneg_of_mem
    ((by simp only [triOrient]; ring : triOrient r p q = triOrient p q r).symm ▸ hpos)
    ((by ext x; simp; tauto : ({p, q, r} : Set _) = {r, p, q}) ▸ hm)
  rcases hv with hlt | hlt | hlt <;> linarith

private lemma not_inter_openSegment_convexHull_of_linear
    {X Y p q r : ℝ × ℝ} (p₀ : ℝ × ℝ) (a b c : ℝ)
    (hX : a * X.1 + b * X.2 = c) (hY : a * Y.1 + b * Y.2 = c)
    (hp₀_val : a * p₀.1 + b * p₀.2 = c) (hp₀ : p₀ ∉ openSegment ℝ X Y)
    (hp : a * p.1 + b * p.2 < c ∨ p = p₀) (hq : a * q.1 + b * q.2 < c ∨ q = p₀)
    (hr : a * r.1 + b * r.2 < c ∨ r = p₀) :
    ¬ (openSegment ℝ X Y ∩ convexHull ℝ ({p, q, r} : Set (ℝ × ℝ))).Nonempty := by
  let S : Set (ℝ × ℝ) := {z | a * z.1 + b * z.2 ≤ c ∧ (a * z.1 + b * z.2 = c → z = p₀)}
  have hS_conv : Convex ℝ S := fun x hx y hy u v hu hv huv ↦
    ⟨linear_combo_le hu hv huv hx.1 hy.1, fun hval ↦ by
      change a * (u • x + v • y).1 + b * (u • x + v • y).2 = c at hval
      rw [linear_combo_eval] at hval
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hv1 : v = 1 := by linarith
        rw [zero_mul, zero_add, hv1, one_mul] at hval
        rw [zero_smul, zero_add, hv1, one_smul, hy.2 hval]
      · rcases eq_or_lt_of_le hv with rfl | hv_pos
        · have hu1 : u = 1 := by linarith
          rw [hu1, one_mul, zero_mul, add_zero] at hval
          rw [hu1, one_smul, zero_smul, add_zero, hx.2 hval]
        · have hsum0 : u * (c - (a * x.1 + b * x.2)) + v * (c - (a * y.1 + b * y.2)) = 0 := by
            calc _ = (u + v) * c - (u * (a * x.1 + b * x.2) + v * (a * y.1 + b * y.2)) := by ring
              _ = 0 := by rw [huv, one_mul, hval, sub_self]
          have h1 : 0 ≤ u * (c - (a * x.1 + b * x.2)) := mul_nonneg hu_pos.le (sub_nonneg.mpr hx.1)
          have h2 : 0 ≤ v * (c - (a * y.1 + b * y.2)) := mul_nonneg hv_pos.le (sub_nonneg.mpr hy.1)
          have hu0 : u * (c - (a * x.1 + b * x.2)) = 0 := by linarith
          have hv0 : v * (c - (a * y.1 + b * y.2)) = 0 := by linarith
          rw [hx.2 (by linarith [(mul_eq_zero.mp hu0).resolve_left hu_pos.ne']),
            hy.2 (by linarith [(mul_eq_zero.mp hv0).resolve_left hv_pos.ne']),
            ← add_smul, huv, one_smul]⟩
  have hmem : ∀ w, (a * w.1 + b * w.2 < c ∨ w = p₀) → w ∈ S := fun w hw ↦
    hw.elim (fun h ↦ ⟨h.le, fun he ↦ (h.ne he).elim⟩) (fun h ↦ h ▸ ⟨hp₀_val.le, fun _ ↦ rfl⟩)
  rintro ⟨z, ⟨u, v, hu_open, hv_open, huv, rfl⟩, hz_hull⟩
  have hval : a * (u • X + v • Y).1 + b * (u • X + v • Y).2 = c := by
    rw [linear_combo_eval, hX, hY, ← add_mul, huv, one_mul]
  exact hp₀ ((convexHull_min (t := S) (fun w hw ↦ by
    rcases hw with rfl | rfl | rfl <;> [exact hmem _ hp; exact hmem _ hq; exact hmem _ hr])
      hS_conv hz_hull).2 hval ▸ ⟨u, v, hu_open, hv_open, huv, rfl⟩)
private lemma fig8_disj_endpoints {X Y p q r : ℝ × ℝ} (a b c : ℝ) (hne : X ≠ Y)
    (hX : a * X.1 + b * X.2 = c) (hY : a * Y.1 + b * Y.2 = c)
    (hok : ((a * p.1 + b * p.2 < c ∨ p = X) ∧ (a * q.1 + b * q.2 < c ∨ q = X) ∧
        (a * r.1 + b * r.2 < c ∨ r = X)) ∨
      ((a * p.1 + b * p.2 < c ∨ p = Y) ∧ (a * q.1 + b * q.2 < c ∨ q = Y) ∧
        (a * r.1 + b * r.2 < c ∨ r = Y))) :
    ¬ (openSegment ℝ X Y ∩ convexHull ℝ ({p, q, r} : Set (ℝ × ℝ))).Nonempty :=
  hok.elim
    (fun ⟨hp, hq, hr⟩ ↦
      not_inter_openSegment_convexHull_of_linear X a b c hX hY hX (by simp [hne]) hp hq hr)
    (fun ⟨hp, hq, hr⟩ ↦
      not_inter_openSegment_convexHull_of_linear Y a b c hX hY hY (by simp [hne]) hp hq hr)

private abbrev fig8A : ℝ × ℝ := (0, 10)
private abbrev fig8B : ℝ × ℝ := (10, 8)
private abbrev fig8C : ℝ × ℝ := (8, 0)
private abbrev fig8U1 : ℝ × ℝ := (3, 11)
private abbrev fig8U2 : ℝ × ℝ := (7, 10)
private abbrev fig8L1 : ℝ × ℝ := (2, 8)
private noncomputable abbrev fig8L2 : ℝ × ℝ := (5, 38 / 5)
private abbrev fig8L3 : ℝ × ℝ := (8, 7)

private noncomputable def fig8Vertices : Finset (ℝ × ℝ) := by
  classical
  exact {fig8A, fig8B, fig8C, fig8U1, fig8U2, fig8L1, fig8L2, fig8L3}
private noncomputable def fig8Tri (p q r : ℝ × ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ ({p, q, r} : Set (ℝ × ℝ))
private noncomputable def fig8Spec : Fin 9 → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)
  | ⟨0, _⟩ => (fig8A, fig8L1, fig8U1) | ⟨1, _⟩ => (fig8U1, fig8L1, fig8L2)
  | ⟨2, _⟩ => (fig8U1, fig8L2, fig8U2) | ⟨3, _⟩ => (fig8U2, fig8L2, fig8L3)
  | ⟨4, _⟩ => (fig8U2, fig8L3, fig8B) | ⟨5, _⟩ => (fig8A, fig8C, fig8L1)
  | ⟨6, _⟩ => (fig8C, fig8B, fig8L3) | ⟨7, _⟩ => (fig8L1, fig8C, fig8L2)
  | ⟨8, _⟩ => (fig8L2, fig8C, fig8L3)
private noncomputable def fig8TriAt (i : Fin 9) : Set (ℝ × ℝ) :=
  fig8Tri (fig8Spec i).1 (fig8Spec i).2.1 (fig8Spec i).2.2
private noncomputable def fig8VertKey (Δ : Set (ℝ × ℝ)) : ℝ := by
  classical
  let s := (fig8Vertices.filter (· ∈ Δ)).sum id; exact s.1 + 100 * s.2
private def fig8KeyVal : Fin 9 → ℕ
  | ⟨0, _⟩ => 2905 | ⟨1, _⟩ => 2670 | ⟨2, _⟩ => 2875 | ⟨3, _⟩ => 2480 | ⟨4, _⟩ => 2525
  | ⟨5, _⟩ => 1810 | ⟨6, _⟩ => 1526 | ⟨7, _⟩ => 1575 | ⟨8, _⟩ => 1481

private lemma fig8_empty_check {p q r : ℝ × ℝ} (hpos : 0 ≤ triOrient p q r)
    (hV : ∀ v ∈ fig8Vertices, v = p ∨ v = q ∨ v = r ∨
      triOrient p q v < 0 ∨ triOrient q r v < 0 ∨ triOrient r p v < 0) :
    ∀ v ∈ fig8Vertices, v ∈ fig8Tri p q r ↔ v = p ∨ v = q ∨ v = r := fun v hv ↦
  ⟨fun hm ↦ by
    rcases hV v hv with rfl | rfl | rfl | hor
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact (notMem_convexHull_of_triOrient hpos hor hm).elim,
   fun heq ↦ by rcases heq with rfl | rfl | rfl <;> exact subset_convexHull ℝ _ (by simp)⟩
private lemma fig8TriAt_empty (i : Fin 9) :
    ∀ v ∈ fig8Vertices, v ∈ fig8TriAt i ↔
      v = (fig8Spec i).1 ∨ v = (fig8Spec i).2.1 ∨ v = (fig8Spec i).2.2 := by
  fin_cases i <;>
    refine fig8_empty_check (by norm_num [fig8Spec, triOrient]) fun v hv ↦ ?_ <;>
    simp only [fig8Vertices, Finset.mem_insert, Finset.mem_singleton] at hv <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [fig8Spec, Prod.mk.injEq] <;> norm_num [triOrient]
private lemma fig8TriAt_verts (i : Fin 9) :
    (fig8Spec i).1 ∈ fig8Vertices ∧ (fig8Spec i).2.1 ∈ fig8Vertices ∧
      (fig8Spec i).2.2 ∈ fig8Vertices ∧ (fig8Spec i).1 ≠ (fig8Spec i).2.1 ∧
      (fig8Spec i).1 ≠ (fig8Spec i).2.2 ∧ (fig8Spec i).2.1 ≠ (fig8Spec i).2.2 := by
  fin_cases i <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [fig8Vertices, fig8Spec]
private lemma fig8VertKey_triAt (i : Fin 9) : fig8VertKey (fig8TriAt i) = (fig8KeyVal i : ℝ) := by
  classical
  have hv := fig8TriAt_verts i; have he := fig8TriAt_empty i
  have hfilt : fig8Vertices.filter (· ∈ fig8TriAt i) =
      {(fig8Spec i).1, (fig8Spec i).2.1, (fig8Spec i).2.2} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hvm, hm⟩ ↦ (he v hvm).mp hm, fun h ↦ ?_⟩
    rcases h with rfl | rfl | rfl <;>
      [exact ⟨hv.1, (he _ hv.1).mpr (.inl rfl)⟩;
       exact ⟨hv.2.1, (he _ hv.2.1).mpr (.inr (.inl rfl))⟩;
       exact ⟨hv.2.2.1, (he _ hv.2.2.1).mpr (.inr (.inr rfl))⟩]
  have hsum : (fig8Vertices.filter (· ∈ fig8TriAt i)).sum id =
      (fig8Spec i).1 + (fig8Spec i).2.1 + (fig8Spec i).2.2 := by
    rw [hfilt, Finset.sum_insert (by simp [hv.2.2.2.1, hv.2.2.2.2.1]),
      Finset.sum_insert (by simp [hv.2.2.2.2.2]), Finset.sum_singleton, id, id, id, add_assoc]
  dsimp only [fig8VertKey]; rw [hsum]; fin_cases i <;> norm_num [fig8Spec, fig8KeyVal]
private lemma fig8TriAt_injective : Function.Injective fig8TriAt := fun i j h ↦ by
  have hkey : (fig8KeyVal i : ℝ) = (fig8KeyVal j : ℝ) := by
    rw [← fig8VertKey_triAt i, ← fig8VertKey_triAt j, h]
  exact (by decide : ∀ a b : Fin 9, fig8KeyVal a = fig8KeyVal b → a = b) i j
    (Nat.cast_injective hkey)
private lemma fig8_hit {X Y p q r : ℝ × ℝ} (t a b c : ℝ)
    (h : 0 < t ∧ t < 1 ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1)
    (heq : (1 - t) • X + t • Y = a • p + b • q + c • r) :
    (openSegment ℝ X Y ∩ fig8Tri p q r).Nonempty :=
  ⟨(1 - t) • X + t • Y, ⟨1 - t, t, sub_pos.mpr h.2.1, h.1, sub_add_cancel 1 t, rfl⟩,
    heq ▸ mem_convexHull_triple h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩
private lemma fig8_mem_touched_AC (i : Fin 9)
    (hne : (openSegment ℝ fig8A fig8C ∩ fig8TriAt i).Nonempty) : i = 5 := by
  fin_cases i <;> dsimp only [fig8TriAt, fig8Spec] at hne
  all_goals first | rfl | exfalso
  all_goals exact (fig8_disj_endpoints (-5) (-4) (-40) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [Prod.mk.injEq]; norm_num) hne).elim
private lemma fig8_mem_touched_CB (i : Fin 9)
    (hne : (openSegment ℝ fig8C fig8B ∩ fig8TriAt i).Nonempty) : i = 6 := by
  fin_cases i <;> dsimp only [fig8TriAt, fig8Spec] at hne
  all_goals first | rfl | exfalso
  all_goals exact (fig8_disj_endpoints 4 (-1) 32 (by norm_num) (by norm_num) (by norm_num)
    (by simp only [Prod.mk.injEq]; norm_num) hne).elim
private lemma fig8_mem_touched_AB (i : Fin 9)
    (hne : (openSegment ℝ fig8A fig8B ∩ fig8TriAt i).Nonempty) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> dsimp only [fig8TriAt, fig8Spec] at hne <;> first
  | decide
  | exact (fig8_disj_endpoints 1 5 50 (by norm_num) (by norm_num) (by norm_num)
      (by simp only [Prod.mk.injEq]; norm_num) hne).elim
private lemma fig8_touched_singleton {X Y : ℝ × ℝ} {k : Fin 9}
    (honly : ∀ i : Fin 9, (openSegment ℝ X Y ∩ fig8TriAt i).Nonempty → i = k)
    (hhit : (openSegment ℝ X Y ∩ fig8TriAt k).Nonempty) :
    touchedSimplices (Finset.univ.image fig8TriAt) X Y = {fig8TriAt k} := by
  classical
  ext Δ; simp only [mem_touchedSimplices_iff, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i, rfl⟩, h⟩; exact congrArg fig8TriAt (honly i h)
  · rintro rfl; exact ⟨⟨k, rfl⟩, hhit⟩

private def fig8PtZ : Fin 8 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 50) | ⟨1, _⟩ => (50, 40) | ⟨2, _⟩ => (40, 0) | ⟨3, _⟩ => (15, 55)
  | ⟨4, _⟩ => (35, 50) | ⟨5, _⟩ => (10, 40) | ⟨6, _⟩ => (25, 38) | ⟨7, _⟩ => (40, 35)
private def fig8SpecIdx : Fin 9 → Fin 8 × Fin 8 × Fin 8
  | ⟨0, _⟩ => (0, 5, 3) | ⟨1, _⟩ => (3, 5, 6) | ⟨2, _⟩ => (3, 6, 4) | ⟨3, _⟩ => (4, 6, 7)
  | ⟨4, _⟩ => (4, 7, 1) | ⟨5, _⟩ => (0, 2, 5) | ⟨6, _⟩ => (2, 1, 7) | ⟨7, _⟩ => (5, 2, 6)
  | ⟨8, _⟩ => (6, 2, 7)
private def fig8HitZ : Fin 8 → Fin 8 → Fin 9 × ℕ × ℕ × ℕ
  | ⟨0, _⟩, ⟨1, _⟩ => (2, 7, 15, 7) | ⟨0, _⟩, ⟨2, _⟩ => (5, 1, 1, 0)
  | ⟨0, _⟩, ⟨3, _⟩ => (0, 1, 0, 1) | ⟨0, _⟩, ⟨4, _⟩ => (1, 66, 3, 25)
  | ⟨0, _⟩, ⟨5, _⟩ => (0, 1, 1, 0) | ⟨0, _⟩, ⟨6, _⟩ => (1, 26, 61, 7)
  | ⟨0, _⟩, ⟨7, _⟩ => (1, 23, 16, 55) | ⟨1, _⟩, ⟨2, _⟩ => (6, 1, 1, 0)
  | ⟨1, _⟩, ⟨3, _⟩ => (2, 2, 25, 89) | ⟨1, _⟩, ⟨4, _⟩ => (4, 1, 0, 1)
  | ⟨1, _⟩, ⟨5, _⟩ => (3, 9, 25, 8) | ⟨1, _⟩, ⟨6, _⟩ => (3, 3, 1, 8)
  | ⟨1, _⟩, ⟨7, _⟩ => (4, 0, 1, 1) | ⟨2, _⟩, ⟨3, _⟩ => (7, 25, 61, 130)
  | ⟨2, _⟩, ⟨4, _⟩ => (8, 5, 9, 16) | ⟨2, _⟩, ⟨5, _⟩ => (5, 0, 1, 1)
  | ⟨2, _⟩, ⟨6, _⟩ => (7, 0, 1, 1) | ⟨2, _⟩, ⟨7, _⟩ => (6, 1, 0, 1)
  | ⟨3, _⟩, ⟨4, _⟩ => (2, 1, 0, 1) | ⟨3, _⟩, ⟨5, _⟩ => (0, 0, 1, 1)
  | ⟨3, _⟩, ⟨6, _⟩ => (1, 1, 0, 1) | ⟨3, _⟩, ⟨7, _⟩ => (2, 16, 55, 45)
  | ⟨4, _⟩, ⟨5, _⟩ => (2, 40, 65, 11) | ⟨4, _⟩, ⟨6, _⟩ => (2, 0, 1, 1)
  | ⟨4, _⟩, ⟨7, _⟩ => (3, 1, 0, 1) | ⟨5, _⟩, ⟨6, _⟩ => (1, 0, 1, 1)
  | ⟨5, _⟩, ⟨7, _⟩ => (7, 1, 1, 70) | ⟨6, _⟩, ⟨7, _⟩ => (3, 0, 1, 1)
  | _, _ => (0, 1, 0, 0)
private lemma fig8HitZ_ok : ∀ i j : Fin 8, i < j →
    let h := fig8HitZ i j; let t := fig8SpecIdx h.1; let d : ℤ := h.2.1 + h.2.2.1 + h.2.2.2
    0 < d ∧
    d * ((fig8PtZ i).1 + (fig8PtZ j).1) = 2 * ((h.2.1 : ℤ) * (fig8PtZ t.1).1 +
      (h.2.2.1 : ℤ) * (fig8PtZ t.2.1).1 + (h.2.2.2 : ℤ) * (fig8PtZ t.2.2).1) ∧
    d * ((fig8PtZ i).2 + (fig8PtZ j).2) = 2 * ((h.2.1 : ℤ) * (fig8PtZ t.1).2 +
      (h.2.2.1 : ℤ) * (fig8PtZ t.2.1).2 + (h.2.2.2 : ℤ) * (fig8PtZ t.2.2).2) := by
  decide
private noncomputable def zPairToR (z : ℤ × ℤ) : ℝ × ℝ := ((z.1 : ℝ) / 5, (z.2 : ℝ) / 5)
private lemma mem_fig8_exists_idx {v : ℝ × ℝ} (hv : v ∈ fig8Vertices) :
    ∃ i : Fin 8, v = zPairToR (fig8PtZ i) := by
  simp only [fig8Vertices, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by simp [zPairToR, fig8PtZ]; norm_num⟩
  · exact ⟨1, by simp [zPairToR, fig8PtZ]; norm_num⟩
  · exact ⟨2, by simp [zPairToR, fig8PtZ]; norm_num⟩
  · exact ⟨3, by simp [zPairToR, fig8PtZ]; norm_num⟩
  · exact ⟨4, by simp [zPairToR, fig8PtZ]; norm_num⟩
  · exact ⟨5, by simp [zPairToR, fig8PtZ]; norm_num⟩
  · exact ⟨6, by simp [zPairToR, fig8PtZ]; norm_num⟩
  · exact ⟨7, by simp [zPairToR, fig8PtZ]; norm_num⟩
private lemma fig8Spec_eq_pt (k : Fin 9) :
    fig8Spec k = (zPairToR (fig8PtZ (fig8SpecIdx k).1),
      zPairToR (fig8PtZ (fig8SpecIdx k).2.1), zPairToR (fig8PtZ (fig8SpecIdx k).2.2)) := by
  fin_cases k <;> simp [fig8Spec, fig8SpecIdx, zPairToR, fig8PtZ] <;> norm_num
private lemma fig8_sep : ∀ a ∈ fig8Vertices, ∀ b ∈ fig8Vertices, a ≠ b →
    ∃ Δ ∈ (Finset.univ.image fig8TriAt), (openSegment ℝ a b ∩ Δ).Nonempty := by
  suffices hlt : ∀ i j : Fin 8, i < j → ∃ k : Fin 9,
      (openSegment ℝ (zPairToR (fig8PtZ i)) (zPairToR (fig8PtZ j)) ∩ fig8TriAt k).Nonempty by
    intro a ha b hb hab
    obtain ⟨i, rfl⟩ := mem_fig8_exists_idx ha; obtain ⟨j, rfl⟩ := mem_fig8_exists_idx hb
    rcases lt_trichotomy i j with hij | rfl | hji
    · obtain ⟨k, hk⟩ := hlt i j hij
      exact ⟨fig8TriAt k, Finset.mem_image_of_mem _ (Finset.mem_univ k), hk⟩
    · exact absurd rfl hab
    · obtain ⟨k, hk⟩ := hlt j i hji
      exact ⟨fig8TriAt k, Finset.mem_image_of_mem _ (Finset.mem_univ k),
        by rwa [openSegment_symm ℝ]⟩
  intro i j hij
  obtain ⟨hd, hx, hy⟩ := fig8HitZ_ok i j hij
  let h := fig8HitZ i j
  let d : ℝ := (h.2.1 : ℝ) + (h.2.2.1 : ℝ) + (h.2.2.2 : ℝ)
  have hd_pos : 0 < d := by simpa [d] using (Int.cast_pos (R := ℝ)).mpr hd
  have hxR := congrArg ((↑) : ℤ → ℝ) hx
  have hyR := congrArg ((↑) : ℤ → ℝ) hy
  push_cast at hxR hyR
  have hsum : (h.2.1 : ℝ) / d + (h.2.2.1 : ℝ) / d + (h.2.2.2 : ℝ) / d = 1 := by
    field_simp [hd_pos.ne']; simp [d]
  refine ⟨h.1, ?_⟩
  dsimp only [fig8TriAt]; rw [fig8Spec_eq_pt h.1]
  refine fig8_hit (1 / 2) ((h.2.1 : ℝ) / d) ((h.2.2.1 : ℝ) / d) ((h.2.2.2 : ℝ) / d)
    ⟨by norm_num, by norm_num, by positivity, by positivity, by positivity, hsum⟩ ?_
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    zPairToR] <;> [ (field_simp [hd_pos.ne']; linarith [hxR]);
      (field_simp [hd_pos.ne']; linarith [hyR]) ]

/-- The T-distance $d_2$ forms a genuine `Metric.IsSemimetric` on the $8$-vertex,
$9$-empty-triangle planar triangulation in $\mathbb{R} \times \mathbb{R}$, yet violates the
triangle inequality: $d_2(A, C) = 1$, $d_2(C, B) = 1$, $d_2(A, B) = 5$, and
$d_2(A, C) + d_2(C, B) < d_2(A, B)$, with $2$ untouched triangles. -/
theorem exists_triangularDistance_figure8_violation :
    ∃ (V : Finset (ℝ × ℝ)) (T : Finset (Set (ℝ × ℝ))) (A B C : ℝ × ℝ),
      V.card = 8 ∧ T.card = 9 ∧ A ∈ V ∧ B ∈ V ∧ C ∈ V ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
        (∀ Δ ∈ T, ∃ p ∈ V, ∃ q ∈ V, ∃ r ∈ V,
          p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ Δ = convexHull ℝ ({p, q, r} : Set (ℝ × ℝ)) ∧
          ∀ v ∈ V, v ∈ Δ ↔ v = p ∨ v = q ∨ v = r) ∧
        (∀ a ∈ V, ∀ b ∈ V, a ≠ b → ∃ Δ ∈ T, (openSegment ℝ a b ∩ Δ).Nonempty) ∧
        Metric.IsSemimetric (fun x y : {z : ℝ × ℝ // z ∈ V} ↦ triangularDistance T x.1 y.1) ∧
        triangularDistance T A C = 1 ∧ triangularDistance T C B = 1 ∧
        triangularDistance T A B = 5 ∧
        triangularDistance T A C + triangularDistance T C B < triangularDistance T A B ∧
        (T \ (touchedSimplices T A B ∪ touchedSimplices T A C ∪
          touchedSimplices T C B)).card = 2 := by
  classical
  let T : Finset (Set (ℝ × ℝ)) := Finset.univ.image fig8TriAt
  have hV_card : fig8Vertices.card = 8 := by
    dsimp only [fig8Vertices]
    repeat rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; norm_num)]
    rw [Finset.card_singleton]
  have hT_card : T.card = 9 := by
    dsimp only [T]; rw [Finset.card_image_of_injective _ fig8TriAt_injective, Finset.card_fin]
  have hAC_ne : fig8A ≠ fig8C := by norm_num
  have hCB_ne : fig8C ≠ fig8B := by norm_num
  have hAB_ne : fig8A ≠ fig8B := by norm_num
  have hAC_set : touchedSimplices T fig8A fig8C = {fig8TriAt 5} :=
    fig8_touched_singleton fig8_mem_touched_AC
      (fig8_hit (1/2) (1/2) (1/2) 0 (by norm_num) (by ext <;> norm_num [fig8Spec]))
  have hCB_set : touchedSimplices T fig8C fig8B = {fig8TriAt 6} :=
    fig8_touched_singleton fig8_mem_touched_CB
      (fig8_hit (1/2) (1/2) (1/2) 0 (by norm_num) (by ext <;> norm_num [fig8Spec]))
  have hAB_set : touchedSimplices T fig8A fig8B =
      ({0, 1, 2, 3, 4} : Finset (Fin 9)).image fig8TriAt := by
    ext Δ; simp only [T, mem_touchedSimplices_iff, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, rfl⟩, hne⟩; exact ⟨i, fig8_mem_touched_AB i hne, rfl⟩
    · rintro ⟨i, hi, rfl⟩; refine ⟨⟨i, rfl⟩, ?_⟩
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact fig8_hit (1/10) (3/5) (1/5) (1/5) (by norm_num) (by ext <;> norm_num [fig8Spec])
      · exact fig8_hit (3/10) (23/47) (16/47) (8/47) (by norm_num) (by ext <;> norm_num [fig8Spec])
      · exact fig8_hit (1/2) (7/29) (15/29) (7/29) (by norm_num) (by ext <;> norm_num [fig8Spec])
      · exact fig8_hit (7/10) (1/2) (1/6) (1/3) (by norm_num) (by ext <;> norm_num [fig8Spec])
      · exact fig8_hit (9/10) (1/5) (1/5) (3/5) (by norm_num) (by ext <;> norm_num [fig8Spec])
  have hAC : triangularDistance T fig8A fig8C = 1 := by
    rw [triangularDistance_of_ne T hAC_ne, hAC_set, Finset.card_singleton, Nat.cast_one]
  have hCB : triangularDistance T fig8C fig8B = 1 := by
    rw [triangularDistance_of_ne T hCB_ne, hCB_set, Finset.card_singleton, Nat.cast_one]
  have hAB : triangularDistance T fig8A fig8B = 5 := by
    rw [triangularDistance_of_ne T hAB_ne, hAB_set,
      Finset.card_image_of_injective _ fig8TriAt_injective]; norm_num
  have h_empty : ∀ Δ ∈ T, ∃ p ∈ fig8Vertices, ∃ q ∈ fig8Vertices, ∃ r ∈ fig8Vertices,
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ Δ = convexHull ℝ ({p, q, r} : Set (ℝ × ℝ)) ∧
      ∀ v ∈ fig8Vertices, v ∈ Δ ↔ v = p ∨ v = q ∨ v = r := by
    rintro Δ hΔ; rcases Finset.mem_image.mp hΔ with ⟨i, _, rfl⟩
    have hv := fig8TriAt_verts i
    exact ⟨(fig8Spec i).1, hv.1, (fig8Spec i).2.1, hv.2.1, (fig8Spec i).2.2, hv.2.2.1,
      hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2, rfl, fig8TriAt_empty i⟩
  refine ⟨fig8Vertices, T, fig8A, fig8B, fig8C, hV_card, hT_card, by simp [fig8Vertices],
    by simp [fig8Vertices], by simp [fig8Vertices], hAB_ne, hAC_ne, hCB_ne.symm, h_empty,
    fig8_sep, isSemimetric_triangularDistance_on fig8Vertices fig8_sep,
    hAC, hCB, hAB, by linarith, ?_⟩
  rw [hAB_set, hAC_set, hCB_set, ← Finset.image_singleton (f := fig8TriAt) 5,
    ← Finset.image_singleton (f := fig8TriAt) 6]
  dsimp only [T]
  rw [← Finset.image_union, ← Finset.image_union, ← Finset.image_sdiff _ _ fig8TriAt_injective,
    Finset.card_image_of_injective _ fig8TriAt_injective]
  decide

end TriangularCounterexample

end Papers.arxiv_1803_04916
