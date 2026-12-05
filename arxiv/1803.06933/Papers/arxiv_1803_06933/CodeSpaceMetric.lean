module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Miculescu, Silviu Urziceanu, "The
   canonical projection associated to certain possibly infinite generalized iterated function
   system as a fixed point", arXiv:1803.06933v1, https://arxiv.org/abs/1803.06933. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.CodeSpace
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Metric, Completeness, Compactness, and Grafting on the Generalized Code Space

This module endows the Mihail–Strobin–Swaczyna $m$-ary tree code space
`Dynamics.CodeSpace I m` with the $C$-weighted Baire-type metric
$d(\alpha, \beta) = \sum_{r=0}^\infty C^{r+1} \mathbf{1}_{\alpha_r \ne \beta_r} =
\sum_{k=1}^\infty C^k d(\alpha^k, \beta^k)$ for $C \in (0, 1)$,
proves completeness and (when $I$ is finite) compactness, establishes clopenness of root cylinders
and Lipschitz continuity of branch shifts, and develops infinite tree assembly and grafting
operators (both point-level and set-level) used in the canonical projection theorems.

## Main declarations

- `WeightedCodeSpace`: wrapper around `Dynamics.CodeSpace I m` carrying the weight parameter
  $C \in \mathbb{R}$.
- `WeightedCodeSpace.metricSpaceOfMemIoo`, `WeightedCodeSpace.completeSpaceOfMemIoo`,
  `WeightedCodeSpace.compactSpaceOfMemIoo`: metric, completeness, and compactness structures on
  `WeightedCodeSpace I m C` for $C \in (0, 1)$ (and finite $I$).
- `WeightedCodeSpace.isClopen_cylinder`, `WeightedCodeSpace.continuous_child`: topological
  properties of root cylinders $\Omega^i$ and branch shifts $\alpha \mapsto \alpha(i)$.
- `WeightedCodeSpace.consSpace`, `WeightedCodeSpace.graftSpace`,
  `WeightedCodeSpace.graftSpaceSet`: top-down infinite code assembly $F_i(\beta_1, \dots, \beta_m)$
  and depth-$k$ point-level and set-level subtree grafting
  $F_{\alpha}(\Lambda_1, \dots, \Lambda_{m^k})$.

## Source correspondence

- `arXiv:1803.06933v1`, Section 2.C:
  - Definition 1.1: `WeightedCodeSpace` (over `Dynamics.CodeSpace`).
  - Remark 1.2: `WeightedCodeSpace.metricSpaceOfMemIoo`, `WeightedCodeSpace.completeSpaceOfMemIoo`,
    `WeightedCodeSpace.instMetricSpace`, `WeightedCodeSpace.instCompleteSpace`.
  - Remark 1.3: `WeightedCodeSpace.compactSpaceOfMemIoo`, `WeightedCodeSpace.instCompactSpace`.
- `arXiv:1803.06933v1`, Section 2.E (Remark 1.5(ii)): `WeightedCodeSpace.cylinder`,
  `WeightedCodeSpace.isClopen_cylinder`, `WeightedCodeSpace.iUnion_cylinder`,
  `WeightedCodeSpace.continuous_child`.
- `arXiv:1803.06933v1`, Section 4 (Proposition 4.3): `WeightedCodeSpace.consSpace`,
  `WeightedCodeSpace.graftSpace`, `WeightedCodeSpace.prefixOf_graftSpace`,
  `WeightedCodeSpace.graftSpace_prefixOf_subtree`, `WeightedCodeSpace.graftSpaceSet`,
  `WeightedCodeSpace.graftSpaceSet_univ_eq`,
  `WeightedCodeSpace.iInter_graftSpaceSet_prefixOf_succ_univ`.
-/

public section

namespace Papers.arxiv_1803_06933

open Set Filter
open scoped Topology

/-- The Mihail–Strobin–Swaczyna generalized code space $\Omega(I, m)$ equipped with a weight
parameter $C \in (0, 1)$ for the metric
$d(\alpha, \beta) = \sum_{r=0}^\infty C^{r+1} \mathbf{1}_{\alpha_r \ne \beta_r} =
\sum_{k=1}^\infty C^k d(\alpha^k, \beta^k)$ (where depth-$r$ `CodeLayer I m r` represents the
$1$-indexed layer $\Omega_{r+1}$). -/
structure WeightedCodeSpace (I : Type*) (m : ℕ) (C : ℝ) where
  /-- Underlying infinite $m$-ary tree code in `Dynamics.CodeSpace I m`. -/
  toCodeSpace : Dynamics.CodeSpace I m

namespace WeightedCodeSpace

section BasicAPI

variable {I : Type*} {m : ℕ} {C : ℝ}

@[ext] lemma ext {α β : WeightedCodeSpace I m C}
    (h : ∀ r : ℕ, α.toCodeSpace.layer r = β.toCodeSpace.layer r) : α = β :=
  congr_arg mk (Dynamics.CodeSpace.ext h)

/-- Canonical equivalence between `WeightedCodeSpace I m C` and `Dynamics.CodeSpace I m`. -/
@[expose, simps] def equivCodeSpace (I : Type*) (m : ℕ) (C : ℝ) :
    WeightedCodeSpace I m C ≃ Dynamics.CodeSpace I m where
  toFun := toCodeSpace
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Constant infinite tree code assigning `a : I` to every node at every depth. -/
@[expose] def const (m : ℕ) (C : ℝ) (a : I) : WeightedCodeSpace I m C :=
  ⟨Dynamics.CodeSpace.const m a⟩
lemma const_def (m : ℕ) (C : ℝ) (a : I) : const m C a = ⟨Dynamics.CodeSpace.const m a⟩ := rfl
@[simp, grind =] lemma const_toCodeSpace (m : ℕ) (C : ℝ) (a : I) :
    (const m C a).toCodeSpace = Dynamics.CodeSpace.const m a := rfl

instance instInhabited [Inhabited I] : Inhabited (WeightedCodeSpace I m C) :=
  ⟨const m C default⟩

instance instNonempty [Nonempty I] : Nonempty (WeightedCodeSpace I m C) :=
  Nonempty.map (const m C) ‹Nonempty I›

instance instNontrivial [Nontrivial I] : Nontrivial (WeightedCodeSpace I m C) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne I
  refine ⟨const m C a, const m C b, fun h ↦ hab ?_⟩
  have hl := congr_arg (fun α : WeightedCodeSpace I m C ↦ α.toCodeSpace.rootSymbol) h
  simpa using hl

/-- Depth-$r$ tree code layer of `α : WeightedCodeSpace I m C`. -/
@[expose] def layer (α : WeightedCodeSpace I m C) (r : ℕ) : Dynamics.CodeLayer I m r :=
  α.toCodeSpace.layer r
lemma layer_def (α : WeightedCodeSpace I m C) (r : ℕ) :
    α.layer r = α.toCodeSpace.layer r := rfl
@[simp, grind =] lemma layer_mk (ω : Dynamics.CodeSpace I m) (r : ℕ) :
    (mk ω : WeightedCodeSpace I m C).layer r = ω.layer r := rfl

/-- Root symbol $\alpha^1 \in I$ of an infinite tree code. -/
@[expose] def rootSymbol (α : WeightedCodeSpace I m C) : I := α.toCodeSpace.rootSymbol
lemma rootSymbol_def (α : WeightedCodeSpace I m C) :
    α.rootSymbol = α.toCodeSpace.rootSymbol := rfl
@[simp, grind =] lemma rootSymbol_mk (ω : Dynamics.CodeSpace I m) :
    (mk ω : WeightedCodeSpace I m C).rootSymbol = ω.rootSymbol := rfl
@[simp, grind =] lemma rootSymbol_const (m : ℕ) (C : ℝ) (a : I) :
    (const m C a).rootSymbol = a := rfl

/-- Branch shift $\alpha(i) \in \Omega$ along branch $i \in \mathrm{Fin}\,m$. -/
@[expose] def child (α : WeightedCodeSpace I m C) (i : Fin m) : WeightedCodeSpace I m C :=
  ⟨α.toCodeSpace.child i⟩
lemma child_def (α : WeightedCodeSpace I m C) (i : Fin m) :
    α.child i = ⟨α.toCodeSpace.child i⟩ := rfl
@[simp, grind =] lemma child_toCodeSpace (α : WeightedCodeSpace I m C) (i : Fin m) :
    (α.child i).toCodeSpace = α.toCodeSpace.child i := rfl
@[simp, grind =] lemma child_layer (α : WeightedCodeSpace I m C) (i : Fin m) (r : ℕ) :
    (α.child i).layer r = (α.layer (r + 1)).child i := rfl
@[simp, grind =] lemma child_const (m : ℕ) (C : ℝ) (a : I) (i : Fin m) :
    (const m C a).child i = const m C a := rfl

/-- Subtree shift $\alpha(\varepsilon) \in \Omega$ along a finite path
$\varepsilon : \mathrm{Fin}\,p \to \mathrm{Fin}\,m$. -/
@[expose] def subtree {p : ℕ} (α : WeightedCodeSpace I m C) (ε : Fin p → Fin m) :
    WeightedCodeSpace I m C :=
  ⟨α.toCodeSpace.subtree ε⟩
lemma subtree_def {p : ℕ} (α : WeightedCodeSpace I m C) (ε : Fin p → Fin m) :
    α.subtree ε = ⟨α.toCodeSpace.subtree ε⟩ := rfl
@[simp, grind =] lemma subtree_toCodeSpace {p : ℕ} (α : WeightedCodeSpace I m C)
    (ε : Fin p → Fin m) :
    (α.subtree ε).toCodeSpace = α.toCodeSpace.subtree ε := rfl

/-- Depth-$k$ prefix truncation $\alpha|_k \in {}_k\Omega(I, m)$. -/
@[expose] def prefixOf (α : WeightedCodeSpace I m C) (k : ℕ) : Dynamics.CodePrefix I m k :=
  α.toCodeSpace.prefixOf k
lemma prefixOf_def (α : WeightedCodeSpace I m C) (k : ℕ) :
    α.prefixOf k = α.toCodeSpace.prefixOf k := rfl
@[simp, grind =] lemma prefixOf_layer (α : WeightedCodeSpace I m C) (k : ℕ) (r : Fin k) :
    (α.prefixOf k).layer r = α.layer r := rfl
@[simp, grind =] lemma rootSymbol_prefixOf (α : WeightedCodeSpace I m C) (k : ℕ) :
    (α.prefixOf (k + 1)).rootSymbol = α.rootSymbol := rfl
@[simp, grind =] lemma prefixOf_child (α : WeightedCodeSpace I m C) (i : Fin m) (k : ℕ) :
    (α.child i).prefixOf k = (α.prefixOf (k + 1)).child i := rfl

end BasicAPI

section MetricStructure

variable {I : Type*} {m : ℕ}

/-- Layer indicator term $C^{r+1} \mathbf{1}_{\alpha_r \ne \beta_r} = C^k d(\alpha^k, \beta^k)$
($k = r + 1 \ge 1$) used in the $C$-weighted code-space metric of Remark 1.2. -/
@[expose] noncomputable def layerDiffTerm (C : ℝ) (α β : WeightedCodeSpace I m C) (r : ℕ) : ℝ :=
  @ite _ (α.layer r = β.layer r) (Classical.propDecidable _) 0 (C ^ (r + 1))

lemma layerDiffTerm_eq_zero {C : ℝ} {α β : WeightedCodeSpace I m C} {r : ℕ}
    (h : α.layer r = β.layer r) : layerDiffTerm C α β r = 0 := by
  unfold layerDiffTerm
  split_ifs
  rfl

lemma layerDiffTerm_eq_pow {C : ℝ} {α β : WeightedCodeSpace I m C} {r : ℕ}
    (h : α.layer r ≠ β.layer r) : layerDiffTerm C α β r = C ^ (r + 1) := by
  unfold layerDiffTerm
  split_ifs with h'
  · exact absurd h' h
  · rfl

lemma layerDiffTerm_nonneg {C : ℝ} (hC0 : 0 ≤ C) (α β : WeightedCodeSpace I m C) (r : ℕ) :
    0 ≤ layerDiffTerm C α β r := by
  unfold layerDiffTerm
  split_ifs
  · exact le_rfl
  · exact pow_nonneg hC0 (r + 1)

lemma layerDiffTerm_le_pow {C : ℝ} (hC0 : 0 ≤ C) (α β : WeightedCodeSpace I m C) (r : ℕ) :
    layerDiffTerm C α β r ≤ C ^ (r + 1) := by
  unfold layerDiffTerm
  split_ifs
  · exact pow_nonneg hC0 (r + 1)
  · exact le_rfl

lemma summable_layerDiffTerm {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C < 1)
    (α β : WeightedCodeSpace I m C) : Summable (layerDiffTerm C α β) :=
  Summable.of_nonneg_of_le (layerDiffTerm_nonneg hC0 α β) (layerDiffTerm_le_pow hC0 α β)
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hC0 hC1))

/-- The $C$-weighted metric distance
$d(\alpha, \beta) = \sum_{r=0}^\infty C^{r+1} \mathbf{1}_{\alpha_r \ne \beta_r} =
\sum_{k=1}^\infty C^k d(\alpha^k, \beta^k)$ on `WeightedCodeSpace I m C` (Remark 1.2). -/
@[expose] noncomputable def weightedDist {C : ℝ} (α β : WeightedCodeSpace I m C) : ℝ :=
  ∑' r : ℕ, layerDiffTerm C α β r

lemma weightedDist_def {C : ℝ} (α β : WeightedCodeSpace I m C) :
    weightedDist α β = ∑' r : ℕ, layerDiffTerm C α β r := rfl

lemma weightedDist_self (C : ℝ) (α : WeightedCodeSpace I m C) :
    weightedDist α α = 0 := by
  have hzero : layerDiffTerm C α α = fun _ ↦ (0 : ℝ) :=
    funext fun r ↦ layerDiffTerm_eq_zero rfl
  rw [weightedDist_def, hzero, tsum_zero]

lemma weightedDist_comm (C : ℝ) (α β : WeightedCodeSpace I m C) :
    weightedDist α β = weightedDist β α := by
  have hcomm : layerDiffTerm C α β = layerDiffTerm C β α := by
    funext r
    by_cases h : α.layer r = β.layer r
    · rw [layerDiffTerm_eq_zero h, layerDiffTerm_eq_zero h.symm]
    · rw [layerDiffTerm_eq_pow h, layerDiffTerm_eq_pow (Ne.symm h)]
  rw [weightedDist_def, weightedDist_def, hcomm]

lemma weightedDist_triangle {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C < 1)
    (α β γ : WeightedCodeSpace I m C) :
    weightedDist α γ ≤ weightedDist α β + weightedDist β γ := by
  have hpoint : ∀ r : ℕ,
      layerDiffTerm C α γ r ≤ layerDiffTerm C α β r + layerDiffTerm C β γ r := fun r ↦ by
    by_cases h1 : α.layer r = β.layer r
    · by_cases h2 : β.layer r = γ.layer r
      · rw [layerDiffTerm_eq_zero (h1.trans h2), layerDiffTerm_eq_zero h1,
          layerDiffTerm_eq_zero h2, add_zero]
      · rw [layerDiffTerm_eq_pow (fun h3 ↦ h2 (h1.symm.trans h3)), layerDiffTerm_eq_zero h1,
          layerDiffTerm_eq_pow h2, zero_add]
    · by_cases h2 : β.layer r = γ.layer r
      · rw [layerDiffTerm_eq_pow (fun h3 ↦ h1 (h3.trans h2.symm)), layerDiffTerm_eq_pow h1,
          layerDiffTerm_eq_zero h2, add_zero]
      · rw [layerDiffTerm_eq_pow h1, layerDiffTerm_eq_pow h2]
        exact (layerDiffTerm_le_pow hC0 α γ r).trans
          (le_add_of_nonneg_right (pow_nonneg hC0 (r + 1)))
  have hs1 := summable_layerDiffTerm hC0 hC1 α β
  have hs2 := summable_layerDiffTerm hC0 hC1 β γ
  have hs3 := summable_layerDiffTerm hC0 hC1 α γ
  calc weightedDist α γ
      = ∑' r : ℕ, layerDiffTerm C α γ r := rfl
    _ ≤ ∑' r : ℕ, (layerDiffTerm C α β r + layerDiffTerm C β γ r) :=
        hs3.tsum_le_tsum hpoint (hs1.add hs2)
    _ = weightedDist α β + weightedDist β γ := hs1.tsum_add hs2

lemma layerDiffTerm_le_weightedDist {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C < 1)
    (α β : WeightedCodeSpace I m C) (r : ℕ) :
    layerDiffTerm C α β r ≤ weightedDist α β :=
  (summable_layerDiffTerm hC0 hC1 α β).le_tsum r (fun k _ ↦ layerDiffTerm_nonneg hC0 α β k)

lemma eq_of_weightedDist_eq_zero {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    {α β : WeightedCodeSpace I m C} (h : weightedDist α β = 0) : α = β := by
  refine ext fun r ↦ ?_
  by_contra hne
  have hle : C ^ (r + 1) ≤ 0 := by
    calc C ^ (r + 1) = layerDiffTerm C α β r := (layerDiffTerm_eq_pow hne).symm
      _ ≤ weightedDist α β := layerDiffTerm_le_weightedDist hC0.le hC1 α β r
      _ = 0 := h
  exact not_lt_of_ge hle (pow_pos hC0 (r + 1))

/-- **Remark 1.2 (Metric structure)**: for any $C \in (0, 1)$, `WeightedCodeSpace I m C` is a
metric space under $d(\alpha, \beta) = \sum_{k=1}^\infty C^k d(\alpha^k, \beta^k)$. -/
@[expose, reducible]
noncomputable def metricSpaceOfMemIoo {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1) :
    MetricSpace (WeightedCodeSpace I m C) where
  dist := weightedDist
  dist_self := weightedDist_self C
  dist_comm := weightedDist_comm C
  dist_triangle := weightedDist_triangle hC0.le hC1
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero := eq_of_weightedDist_eq_zero hC0 hC1

/-- Canonical `MetricSpace` instance on `WeightedCodeSpace I m C` whenever $C \in (0, 1)$ is
provided via `[Fact (0 < C ∧ C < 1)]`. -/
noncomputable instance instMetricSpace {C : ℝ} [hC : Fact (0 < C ∧ C < 1)] :
    MetricSpace (WeightedCodeSpace I m C) :=
  metricSpaceOfMemIoo hC.out.1 hC.out.2

section MemIooLemmas

variable {C : ℝ} [hC : Fact (0 < C ∧ C < 1)]

lemma dist_eq_weightedDist (α β : WeightedCodeSpace I m C) :
    dist α β = weightedDist α β := rfl

lemma dist_eq_tsum (α β : WeightedCodeSpace I m C) :
    dist α β = ∑' r : ℕ, layerDiffTerm C α β r := rfl

lemma layer_eq_of_dist_lt_pow {α β : WeightedCodeSpace I m C} {r : ℕ}
    (h : dist α β < C ^ (r + 1)) : α.layer r = β.layer r := by
  by_contra hne
  have hterm : C ^ (r + 1) ≤ dist α β :=
    (layerDiffTerm_eq_pow hne).symm.trans_le
      (layerDiffTerm_le_weightedDist hC.out.1.le hC.out.2 α β r)
  exact not_lt_of_ge hterm h

lemma dist_le_pow_div_one_sub {α β : WeightedCodeSpace I m C} {N : ℕ}
    (h : ∀ r < N, α.layer r = β.layer r) :
    dist α β ≤ C ^ (N + 1) / (1 - C) := by
  have hC0 : 0 ≤ C := hC.out.1.le
  have hC1 : C < 1 := hC.out.2
  let g : ℕ → ℝ := fun r ↦ if r < N then 0 else C ^ (r + 1)
  have hpoint : ∀ r : ℕ, layerDiffTerm C α β r ≤ g r := fun r ↦ by
    dsimp only [g]
    split_ifs with hr
    · rw [layerDiffTerm_eq_zero (h r hr)]
    · exact layerDiffTerm_le_pow hC0 α β r
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le
      (fun r ↦ by
        dsimp only [g]
        split_ifs
        · exact le_rfl
        · exact pow_nonneg hC0 (r + 1))
      (fun r ↦ by
        dsimp only [g]
        split_ifs
        · exact pow_nonneg hC0 (r + 1)
        · exact le_rfl)
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hC0 hC1))
  have htsum_g : ∑' r : ℕ, g r = C ^ (N + 1) / (1 - C) := by
    have hsplit : ∑' r : ℕ, g r = ∑ r ∈ Finset.range N, g r + ∑' r : ℕ, g (r + N) :=
      (hg_sum.sum_add_tsum_nat_add N).symm
    have hfin : ∑ r ∈ Finset.range N, g r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ ite_eq_left_iff.mpr fun hnot ↦
        absurd (Finset.mem_range.mp hr) hnot
    have htail : (fun k : ℕ ↦ g (k + N)) = fun k : ℕ ↦ C ^ (N + 1) * C ^ k := by
      funext k
      have hnot : ¬ (k + N < N) := by omega
      simp only [g, hnot, ↓reduceIte, pow_add]
      ring
    rw [hsplit, hfin, zero_add, htail, tsum_mul_left, tsum_geometric_of_lt_one hC0 hC1]
    ring
  calc dist α β
      = ∑' r : ℕ, layerDiffTerm C α β r := rfl
    _ ≤ ∑' r : ℕ, g r := (summable_layerDiffTerm hC0 hC1 α β).tsum_le_tsum hpoint hg_sum
    _ = C ^ (N + 1) / (1 - C) := htsum_g

/-- **Remark 1.2 (Completeness)**: for any $C \in (0, 1)$, `WeightedCodeSpace I m C` is a
complete metric space. -/
theorem completeSpace_of_fact : CompleteSpace (WeightedCodeSpace I m C) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hC0 : 0 < C := hC.out.1
  have hC1 : C < 1 := hC.out.2
  have hstab : ∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N, (u n).layer r = (u N).layer r := fun r ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (C ^ (r + 1)) (pow_pos hC0 (r + 1))
    exact ⟨N, fun n hn ↦ layer_eq_of_dist_lt_pow (hN n hn N le_rfl)⟩
  choose N hN using hstab
  let lim : WeightedCodeSpace I m C := ⟨⟨fun r ↦ (u (N r)).layer r⟩⟩
  refine ⟨lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have htend : Tendsto (fun K : ℕ ↦ C ^ (K + 1) / (1 - C)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun K : ℕ ↦ C ^ (K + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one hC0.le hC1)
    simpa [zero_div] using hpow.div_const (1 - C)
  obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  let M : ℕ := (Finset.range K).sup N
  refine ⟨M, fun n hn ↦ ?_⟩
  have hagree : ∀ r < K, (u n).layer r = lim.layer r := fun r hr ↦ by
    have hrM : N r ≤ M := Finset.le_sup (Finset.mem_range.mpr hr)
    exact hN r n (hrM.trans hn)
  exact (dist_le_pow_div_one_sub hagree).trans_lt hK

instance instCompleteSpace : CompleteSpace (WeightedCodeSpace I m C) :=
  completeSpace_of_fact

/-- **Remark 1.3 (Compactness)**: when the index set $I$ is finite and $C \in (0, 1)$,
`WeightedCodeSpace I m C` is a compact metric space. -/
theorem compactSpace_of_finite [Finite I] : CompactSpace (WeightedCodeSpace I m C) := by
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hU hcover ↦ ?_⟩
  by_contra hno
  have hC0 : 0 < C := hC.out.1
  have hC1 : C < 1 := hC.out.2
  let Good : ∀ k : ℕ, Set (Dynamics.CodePrefix I m k) := fun k ↦
    {α | ∀ s : Finset ι, ¬ ({ω : WeightedCodeSpace I m C | ω.prefixOf k = α} ⊆ ⋃ i ∈ s, U i)}
  have hGood0 : Dynamics.CodePrefix.empty I m ∈ Good 0 := fun s hs ↦
    hno ⟨s, fun ω _ ↦ hs (Subsingleton.elim (ω.prefixOf 0) (Dynamics.CodePrefix.empty I m))⟩
  have hstep : ∀ (k : ℕ) (α : Dynamics.CodePrefix I m k), α ∈ Good k →
      ∃ γ : Dynamics.CodeLayer I m k, α.snoc γ ∈ Good (k + 1) := by
    intro k α hα
    by_contra hall
    have hall' : ∀ γ : Dynamics.CodeLayer I m k,
        ∃ s : Finset ι, {ω : WeightedCodeSpace I m C | ω.prefixOf (k + 1) = α.snoc γ} ⊆
          ⋃ i ∈ s, U i := fun γ ↦ by
      by_contra hγ
      exact hall ⟨γ, fun s hs ↦ hγ ⟨s, hs⟩⟩
    choose f hf using hall'
    classical
    let _ : Fintype (Dynamics.CodeLayer I m k) := Fintype.ofFinite _
    let S : Finset ι := Finset.univ.biUnion f
    refine hα S fun ω hω ↦ ?_
    have hsnoc : ω.prefixOf (k + 1) = α.snoc (ω.layer k) := by
      apply Dynamics.CodePrefix.ext
      intro r
      refine Fin.lastCases ?_ (fun r ↦ ?_) r
      · exact (Dynamics.CodePrefix.snoc_layer_last α (ω.layer k)).symm
      · have hr : (ω.prefixOf k).layer r = α.layer r := by rw [hω]
        simpa [prefixOf] using hr
    obtain ⟨i, hiU, hi⟩ := mem_iUnion₂.mp (hf (ω.layer k) hsnoc)
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨ω.layer k, Finset.mem_univ _, hiU⟩, hi⟩
  let seq : ∀ k : ℕ, {α : Dynamics.CodePrefix I m k // α ∈ Good k} :=
    Nat.rec ⟨Dynamics.CodePrefix.empty I m, hGood0⟩ fun k prev ↦
      ⟨prev.1.snoc (hstep k prev.1 prev.2).choose, (hstep k prev.1 prev.2).choose_spec⟩
  let ω₀ : WeightedCodeSpace I m C := ⟨⟨fun k ↦ (seq (k + 1)).1.layer (Fin.last k)⟩⟩
  have hω₀_prefix : ∀ k : ℕ, ω₀.prefixOf k = (seq k).1 := fun k ↦ by
    induction k with
    | zero => exact Subsingleton.elim _ _
    | succ k ih =>
      apply Dynamics.CodePrefix.ext
      intro r
      refine Fin.lastCases ?_ (fun r ↦ ?_) r
      · rfl
      · have heq : (seq (k + 1)).1 = (seq k).1.snoc (hstep k (seq k).1 (seq k).2).choose := rfl
        have h1 : (ω₀.prefixOf k).layer r = (seq k).1.layer r := by rw [ih]
        have h2 : (ω₀.prefixOf (k + 1)).layer r.castSucc = (ω₀.prefixOf k).layer r := rfl
        rw [h2, h1, heq, Dynamics.CodePrefix.snoc_layer_castSucc]
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcover (mem_univ ω₀))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU i₀) ω₀ hi₀
  have htend : Tendsto (fun K : ℕ ↦ C ^ (K + 1) / (1 - C)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun K : ℕ ↦ C ^ (K + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one hC0.le hC1)
    simpa [zero_div] using hpow.div_const (1 - C)
  obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine (seq K).2 {i₀} fun ω hω ↦ ?_
  have hagree : ∀ r < K, ω.layer r = ω₀.layer r := fun r hr ↦ by
    have h1 : (ω.prefixOf K).layer ⟨r, hr⟩ = (ω₀.prefixOf K).layer ⟨r, hr⟩ := by
      rw [hω, hω₀_prefix K]
    exact h1
  have hdist : dist ω ω₀ < ε := (dist_le_pow_div_one_sub hagree).trans_lt hK
  simpa using hball hdist

instance instCompactSpace [Finite I] : CompactSpace (WeightedCodeSpace I m C) :=
  compactSpace_of_finite

end MemIooLemmas

/-- **Remark 1.2 (Explicit $C \in (0, 1)$ completeness)**: completeness of
`WeightedCodeSpace I m C` equipped with `metricSpaceOfMemIoo hC0 hC1`. -/
theorem completeSpaceOfMemIoo {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1) :
    @CompleteSpace (WeightedCodeSpace I m C) (metricSpaceOfMemIoo hC0 hC1).toUniformSpace := by
  have : Fact (0 < C ∧ C < 1) := ⟨⟨hC0, hC1⟩⟩
  exact completeSpace_of_fact

/-- **Remark 1.3 (Explicit $C \in (0, 1)$ compactness)**: compactness of
`WeightedCodeSpace I m C` for finite $I$ equipped with `metricSpaceOfMemIoo hC0 hC1`. -/
theorem compactSpaceOfMemIoo [Finite I] {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1) :
    @CompactSpace (WeightedCodeSpace I m C)
      (metricSpaceOfMemIoo hC0 hC1).toUniformSpace.toTopologicalSpace := by
  have : Fact (0 < C ∧ C < 1) := ⟨⟨hC0, hC1⟩⟩
  exact compactSpace_of_finite

end MetricStructure

section CylindersAndShifts

/-- Root cylinder $\Omega^i = \{\alpha \in \Omega \mid \alpha^1 = i\}$ (Remark 1.5(ii)). -/
@[expose] def cylinder (I : Type*) (m : ℕ) (C : ℝ) (i : I) : Set (WeightedCodeSpace I m C) :=
  {α | α.rootSymbol = i}
lemma cylinder_def (I : Type*) (m : ℕ) (C : ℝ) (i : I) :
    cylinder I m C i = {α | α.rootSymbol = i} := rfl
@[simp, grind =] lemma mem_cylinder_iff {I : Type*} {m : ℕ} {C : ℝ} {i : I}
    {α : WeightedCodeSpace I m C} :
    α ∈ cylinder I m C i ↔ α.rootSymbol = i := Iff.rfl

/-- Root cylinders cover the whole generalized code space: $\Omega = \bigcup_{i \in I} \Omega^i$. -/
theorem iUnion_cylinder (I : Type*) (m : ℕ) (C : ℝ) :
    (⋃ i : I, cylinder I m C i) = Set.univ := by
  ext α
  simp [cylinder]

/-- Every root cylinder $\Omega^i$ is clopen in `WeightedCodeSpace I m C`. -/
theorem isClopen_cylinder {I : Type*} {m : ℕ} {C : ℝ} [hC : Fact (0 < C ∧ C < 1)] (i : I) :
    IsClopen (cylinder I m C i) := by
  have hopen : ∀ j : I, IsOpen (cylinder I m C j) := fun j ↦ by
    refine Metric.isOpen_iff.mpr fun α hα ↦ ⟨C, hC.out.1, fun β hβ ↦ ?_⟩
    have hlt : dist β α < C ^ (0 + 1) := by simpa using hβ
    have hl : β.layer 0 = α.layer 0 := layer_eq_of_dist_lt_pow hlt
    have hr : β.rootSymbol = α.rootSymbol := by
      rw [rootSymbol, rootSymbol, Dynamics.CodeSpace.rootSymbol_def,
        Dynamics.CodeSpace.rootSymbol_def]
      exact congr_arg (fun w : Dynamics.CodeLayer I m 0 ↦ w Fin.elim0) hl
    exact hr.trans hα
  refine ⟨?_, hopen i⟩
  rw [← isOpen_compl_iff]
  have hcompl : (cylinder I m C i)ᶜ = ⋃ (j : I) (_ : j ≠ i), cylinder I m C j := by
    ext α
    simp [cylinder, eq_comm]
  rw [hcompl]
  exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hopen j

/-- The branch shift $\alpha \mapsto \alpha(i)$ is $C^{-1}$-Lipschitz on
`WeightedCodeSpace I m C`. -/
theorem dist_child_le {I : Type*} {m : ℕ} {C : ℝ} [hC : Fact (0 < C ∧ C < 1)] (i : Fin m)
    (α β : WeightedCodeSpace I m C) :
    dist (α.child i) (β.child i) ≤ C⁻¹ * dist α β := by
  have hC0 : 0 < C := hC.out.1
  have hC1 : C < 1 := hC.out.2
  have hpoint : ∀ r : ℕ,
      layerDiffTerm C (α.child i) (β.child i) r ≤ C⁻¹ * layerDiffTerm C α β (r + 1) := fun r ↦ by
    by_cases h1 : α.layer (r + 1) = β.layer (r + 1)
    · have h2 : (α.child i).layer r = (β.child i).layer r := by simp [h1]
      rw [layerDiffTerm_eq_zero h2, layerDiffTerm_eq_zero h1, mul_zero]
    · rw [layerDiffTerm_eq_pow h1]
      refine (layerDiffTerm_le_pow hC0.le (α.child i) (β.child i) r).trans_eq ?_
      rw [pow_succ' C (r + 1), inv_mul_cancel_left₀ hC0.ne']
  have hs_lhs := summable_layerDiffTerm hC0.le hC1 (α.child i) (β.child i)
  have hs_shift : Summable (fun r : ℕ ↦ layerDiffTerm C α β (r + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_layerDiffTerm hC0.le hC1 α β)
  have hsum_split :
      layerDiffTerm C α β 0 + ∑' r : ℕ, layerDiffTerm C α β (r + 1) = weightedDist α β := by
    have hfull := (summable_layerDiffTerm hC0.le hC1 α β).sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at hfull
    exact hfull
  calc dist (α.child i) (β.child i)
      = ∑' r : ℕ, layerDiffTerm C (α.child i) (β.child i) r := rfl
    _ ≤ ∑' r : ℕ, C⁻¹ * layerDiffTerm C α β (r + 1) :=
        hs_lhs.tsum_le_tsum hpoint (hs_shift.mul_left C⁻¹)
    _ = C⁻¹ * ∑' r : ℕ, layerDiffTerm C α β (r + 1) := tsum_mul_left
    _ ≤ C⁻¹ * dist α β := by
        gcongr
        calc ∑' r : ℕ, layerDiffTerm C α β (r + 1)
            ≤ layerDiffTerm C α β 0 + ∑' r : ℕ, layerDiffTerm C α β (r + 1) :=
              le_add_of_nonneg_left (layerDiffTerm_nonneg hC0.le α β 0)
          _ = dist α β := hsum_split

/-- Every branch shift $\alpha \mapsto \alpha(i)$ is continuous on `WeightedCodeSpace I m C`. -/
theorem continuous_child {I : Type*} {m : ℕ} {C : ℝ} [hC : Fact (0 < C ∧ C < 1)] (i : Fin m) :
    Continuous (fun α : WeightedCodeSpace I m C ↦ α.child i) := by
  refine Metric.continuous_iff.mpr fun α ε hε ↦ ?_
  have hC0 : 0 < C := hC.out.1
  refine ⟨C * ε, mul_pos hC0 hε, fun β hβ ↦ ?_⟩
  calc dist (β.child i) (α.child i)
      ≤ C⁻¹ * dist β α := dist_child_le i β α
    _ < C⁻¹ * (C * ε) := mul_lt_mul_of_pos_left hβ (inv_pos.mpr hC0)
    _ = ε := inv_mul_cancel_left₀ hC0.ne' ε

end CylindersAndShifts

section InfiniteGrafting

variable {I : Type*} {m : ℕ} {C : ℝ}

/-- Top-down infinite tree assembly $F_a(\beta_1, \dots, \beta_m) \in \Omega$ placing symbol
`a : I` at the root and infinite subtrees `β i : WeightedCodeSpace I m C` along each branch
$i \in \mathrm{Fin}\,m$ (Proposition 4.3). -/
@[expose] def consSpace (a : I) (β : Fin m → WeightedCodeSpace I m C) : WeightedCodeSpace I m C :=
  ⟨⟨Nat.rec (motive := fun r : ℕ ↦ Dynamics.CodeLayer I m r)
    (Dynamics.CodeLayer.const m 0 a)
    (fun r _ ↦ Dynamics.CodeLayer.succEquiv I m r (fun i ↦ (β i).layer r))⟩⟩
lemma consSpace_def (a : I) (β : Fin m → WeightedCodeSpace I m C) :
    consSpace a β = ⟨⟨Nat.rec (motive := fun r : ℕ ↦ Dynamics.CodeLayer I m r)
      (Dynamics.CodeLayer.const m 0 a)
      (fun r _ ↦ Dynamics.CodeLayer.succEquiv I m r (fun i ↦ (β i).layer r))⟩⟩ := rfl

@[simp, grind =] lemma rootSymbol_consSpace (a : I) (β : Fin m → WeightedCodeSpace I m C) :
    (consSpace a β).rootSymbol = a := rfl

@[simp, grind =] lemma layer_consSpace_zero (a : I) (β : Fin m → WeightedCodeSpace I m C) :
    (consSpace a β).layer 0 = Dynamics.CodeLayer.const m 0 a := rfl

@[simp, grind =] lemma layer_consSpace_succ (a : I) (β : Fin m → WeightedCodeSpace I m C)
    (r : ℕ) :
    (consSpace a β).layer (r + 1) =
      Dynamics.CodeLayer.succEquiv I m r (fun i ↦ (β i).layer r) := rfl

@[simp, grind =] lemma child_consSpace (a : I) (β : Fin m → WeightedCodeSpace I m C)
    (i : Fin m) : (consSpace a β).child i = β i := by
  ext r ε
  simp only [WeightedCodeSpace.child_def, Dynamics.CodeSpace.child_def,
    Dynamics.CodeLayer.child_def, consSpace]
  rfl

@[simp, grind =] lemma consSpace_rootSymbol_child (α : WeightedCodeSpace I m C) :
    consSpace α.rootSymbol α.child = α := by
  ext r ε
  cases r with
  | zero =>
    rw [consSpace, rootSymbol, Dynamics.CodeSpace.rootSymbol_def]
    exact congr_arg (α.toCodeSpace.layer 0) (Subsingleton.elim _ _)
  | succ r =>
    simp only [WeightedCodeSpace.child_def, Dynamics.CodeSpace.child_def,
      Dynamics.CodeLayer.child_def, consSpace]
    exact congr_arg (α.toCodeSpace.layer (r + 1)) (Fin.cons_self_tail ε)

private lemma layer_apply_reindex (γ : WeightedCodeSpace I m C) {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (p₁ : Fin n₁ → Fin m) (p₂ : Fin n₂ → Fin m)
    (hp : ∀ j : Fin n₁, p₁ j = p₂ (Fin.cast hn j)) :
    γ.toCodeSpace.layer n₁ p₁ = γ.toCodeSpace.layer n₂ p₂ := by
  subst hn
  congr 1
  exact funext hp

lemma subtree_cons (γ : WeightedCodeSpace I m C) (i : Fin m) {k : ℕ}
    (ε : Fin k → Fin m) :
    γ.subtree (Fin.cons i ε) = (γ.child i).subtree ε := by
  ext r δ
  refine layer_apply_reindex γ (Nat.succ_add k r) _ _ fun j ↦ ?_
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
  · refine Fin.cases ?_ (fun j ↦ ?_) j
    · rfl
    · have hcast : Fin.cast (Nat.succ_add k r) (Fin.castAdd r j.succ) = (Fin.castAdd r j).succ :=
        rfl
      rw [hcast, Fin.cons_succ, Fin.append_left, Fin.append_left, Fin.cons_succ]
  · have hcast : Fin.cast (Nat.succ_add k r) (Fin.natAdd (k + 1) j) = (Fin.natAdd k j).succ := by
      ext
      simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
      omega
    rw [hcast, Fin.cons_succ, Fin.append_right, Fin.append_right]

/-- Depth-$k$ infinite subtree grafting $F_\alpha((\beta_\varepsilon)_{\varepsilon : [k] \to [m]})
\in \Omega$ placing a finite prefix $\alpha \in {}_k\Omega(I, m)$ at the top $k$ layers and
attaching infinite subtrees $\beta_\varepsilon \in \Omega$ at every depth-$k$ leaf
(Proposition 4.3). -/
@[expose] def graftSpace : ∀ {k : ℕ}, Dynamics.CodePrefix I m k →
    ((Fin k → Fin m) → WeightedCodeSpace I m C) → WeightedCodeSpace I m C
  | 0, _, β => β Fin.elim0
  | _ + 1, α, β =>
    consSpace α.rootSymbol (fun i ↦ graftSpace (α.child i) (fun ε ↦ β (Fin.cons i ε)))

@[simp, grind =] lemma graftSpace_zero (α : Dynamics.CodePrefix I m 0)
    (β : (Fin 0 → Fin m) → WeightedCodeSpace I m C) :
    graftSpace α β = β Fin.elim0 := rfl

@[simp, grind =] lemma graftSpace_succ {k : ℕ} (α : Dynamics.CodePrefix I m (k + 1))
    (β : (Fin (k + 1) → Fin m) → WeightedCodeSpace I m C) :
    graftSpace α β =
      consSpace α.rootSymbol (fun i ↦ graftSpace (α.child i) (fun ε ↦ β (Fin.cons i ε))) := rfl

/-- Truncating `graftSpace α β` at depth `k` recovers the prefix `α`. -/
@[simp, grind =] theorem prefixOf_graftSpace :
    ∀ {k : ℕ} (α : Dynamics.CodePrefix I m k)
      (β : (Fin k → Fin m) → WeightedCodeSpace I m C),
      (graftSpace α β).prefixOf k = α
  | 0, α, _ => Subsingleton.elim _ α
  | k + 1, α, β => by
    apply Dynamics.CodePrefix.ext
    rintro ⟨_ | r, hr⟩
    · ext ε
      exact congr_arg (α.layer 0) (funext fun j ↦ Fin.elim0 (j.cast rfl))
    · ext ε
      have ih := prefixOf_graftSpace (α.child (ε 0)) (fun δ ↦ β (Fin.cons (ε 0) δ))
      have hlayer : ((graftSpace (α.child (ε 0)) (fun δ ↦ β (Fin.cons (ε 0) δ))).prefixOf k).layer
          ⟨r, Nat.lt_of_succ_lt_succ hr⟩ =
          (α.child (ε 0)).layer ⟨r, Nat.lt_of_succ_lt_succ hr⟩ := by rw [ih]
      have hval := congr_arg (fun w ↦ w (Fin.tail ε)) hlayer
      exact hval.trans (congr_arg (α.layer ⟨r + 1, hr⟩) (Fin.cons_self_tail ε))

/-- Grafting a code's depth-$k$ prefix `γ.prefixOf k` with its depth-$k$ subtrees
`γ.subtree ε` reconstructs `γ` identically for every $k \in \mathbb{N}$. -/
@[simp, grind =] theorem graftSpace_prefixOf_subtree :
    ∀ (k : ℕ) (γ : WeightedCodeSpace I m C),
      graftSpace (γ.prefixOf k) (fun ε ↦ γ.subtree ε) = γ
  | 0, γ => by
    ext r δ
    refine layer_apply_reindex γ (Nat.zero_add r) _ _ fun j ↦ ?_
    have hj : j = Fin.natAdd 0 (Fin.cast (Nat.zero_add r) j) :=
      Fin.ext (Nat.zero_add (j : ℕ)).symm
    conv_lhs => rw [hj, Fin.append_right]
  | k + 1, γ => by
    rw [graftSpace_succ, rootSymbol_prefixOf]
    have hchild : ∀ i : Fin m,
        graftSpace ((γ.prefixOf (k + 1)).child i) (fun ε ↦ γ.subtree (Fin.cons i ε)) =
          γ.child i := fun i ↦ by
      rw [← prefixOf_child]
      have hsub : (fun ε : Fin k → Fin m ↦ γ.subtree (Fin.cons i ε)) =
          fun ε ↦ (γ.child i).subtree ε :=
        funext fun ε ↦ subtree_cons γ i ε
      rw [hsub]
      exact graftSpace_prefixOf_subtree k (γ.child i)
    simp_rw [hchild]
    exact consSpace_rootSymbol_child γ

/-- Set-level depth-$k$ subtree grafting
$F_{\alpha}(\Lambda_1, \dots, \Lambda_{m^k}) =
\{ F_\alpha(\beta) \mid \forall \varepsilon,\, \beta_\varepsilon \in \Lambda_\varepsilon \}
\subseteq \Omega$ for a finite prefix $\alpha \in {}_k\Omega(I, m)$ and subset family
$\Lambda : (\mathrm{Fin}\,k \to \mathrm{Fin}\,m) \to \mathrm{Set}\,\Omega$
(Proposition 4.3, Claim (1)). -/
@[expose] def graftSpaceSet {k : ℕ} (α : Dynamics.CodePrefix I m k)
    (Λ : (Fin k → Fin m) → Set (WeightedCodeSpace I m C)) :
    Set (WeightedCodeSpace I m C) :=
  graftSpace α '' Set.pi Set.univ Λ

lemma graftSpaceSet_def {k : ℕ} (α : Dynamics.CodePrefix I m k)
    (Λ : (Fin k → Fin m) → Set (WeightedCodeSpace I m C)) :
    graftSpaceSet α Λ = graftSpace α '' Set.pi Set.univ Λ := rfl

@[simp, grind =] lemma mem_graftSpaceSet_iff {k : ℕ} {α : Dynamics.CodePrefix I m k}
    {Λ : (Fin k → Fin m) → Set (WeightedCodeSpace I m C)} {γ : WeightedCodeSpace I m C} :
    γ ∈ graftSpaceSet α Λ ↔
      ∃ β : (Fin k → Fin m) → WeightedCodeSpace I m C,
        (∀ ε, β ε ∈ Λ ε) ∧ graftSpace α β = γ := by
  simp [graftSpaceSet]

/-- At depth $k$, grafting the full space $\Omega$ (`Set.univ`) at every leaf yields the exact
depth-$k$ prefix cylinder $\{\gamma \in \Omega \mid \gamma|_k = \alpha\}$. -/
theorem graftSpaceSet_univ_eq {k : ℕ} (α : Dynamics.CodePrefix I m k) :
    graftSpaceSet α (fun _ ↦ (Set.univ : Set (WeightedCodeSpace I m C))) =
      {γ : WeightedCodeSpace I m C | γ.prefixOf k = α} := by
  ext γ
  simp only [mem_graftSpaceSet_iff, mem_univ, implies_true, true_and, mem_ofPred_eq]
  refine ⟨?_, fun h ↦ ⟨fun ε ↦ γ.subtree ε, ?_⟩⟩
  · rintro ⟨β, rfl⟩
    exact prefixOf_graftSpace α β
  · rw [← h]
    exact graftSpace_prefixOf_subtree k γ

/-- For every $\gamma \in \Omega$, the intersection $\bigcap_{k \in \mathbb{N}^*}
F_{\gamma|_k}(\Omega, \dots, \Omega)$ is the singleton $\{\gamma\}$ (Proposition 4.3). -/
theorem iInter_graftSpaceSet_prefixOf_succ_univ (γ : WeightedCodeSpace I m C) :
    (⋂ k : ℕ, graftSpaceSet (γ.prefixOf (k + 1))
      (fun _ ↦ (Set.univ : Set (WeightedCodeSpace I m C)))) = {γ} := by
  ext ω
  simp only [mem_iInter, graftSpaceSet_univ_eq, mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun h ↦ ext fun r ↦ ?_, fun h k ↦ by rw [h]⟩
  have hr : (ω.prefixOf (r + 1)).layer ⟨r, Nat.lt_succ_self r⟩ =
      (γ.prefixOf (r + 1)).layer ⟨r, Nat.lt_succ_self r⟩ := by rw [h r]
  exact hr

end InfiniteGrafting

end WeightedCodeSpace

end Papers.arxiv_1803_06933
