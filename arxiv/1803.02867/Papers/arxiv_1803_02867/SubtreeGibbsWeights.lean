module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Golibjon Botirov, Benedikt Jahnel, "Phase
   transitions for a model with uncountable spin space on the Cayley tree: the general case",
   arXiv:1803.02867v1, https://arxiv.org/abs/1803.02867v1. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import Papers.arxiv_1803_02867.Defs

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Boundary-Law Disk Marginals and Subtree Boltzmann Weights on $\Gamma^k$

Finite-volume boundary-law disk marginals $\mu_\varphi^{(m)}$, subtree Boltzmann weights,
partition functions, and volume-splitting measurable equivalences for Golibjon Botirov and
Benedikt Jahnel, *Phase transitions for a model with uncountable spin space on the Cayley tree:
the general case* (`arXiv:1803.02867v1`).

## Main declarations (`Papers.arxiv_1803_02867.*`)

- `boundaryLawDiskMeasure`, `boundaryLawDiskMeasure_def`: finite-volume Gibbs marginal
  $\mu_\varphi^{(m)}$ on the $m$-disk $V_m$ associated with a continuous boundary law
  $\varphi \in C([0,1], \mathbb{R})$.
- `degIn`, `degIn_eq_card`, `boundaryExp`, `boundaryExp_def`, `boundaryExp_diskFinset_eq`:
  internal vertex degrees and boundary exponents $k + 1 - \deg_\Lambda(x)$ on finite subsets
  $\Lambda \subset V$.
- `subtreeWeight`, `subtreePartition`, `subtreeGibbsMeasure`,
  `boundaryLawDiskMeasure_eq_subtreeGibbsMeasure`, `isProbabilityMeasure_boundaryLawDiskMeasure`:
  subtree Boltzmann weights and normalized Gibbs measures on arbitrary finite subsets
  $\Lambda \subset V$, identifying $\mu_\varphi^{(m)}$ with `subtreeGibbsMeasure` on $V_m$.
- `splitVolEquiv`, `splitVolEquiv_fst`, `splitVolEquiv_snd`, `measurePreserving_splitVolEquiv`:
  product decomposition of `volPrior k (Λ₁ ∪ Λ₂)` for disjoint finite subsets `Λ₁, Λ₂`.

## Source correspondence

In `main.tex` (`arXiv:1803.02867v1`):
- Eq. (2.2), Eq. (2.3): `boundaryLawDiskMeasure`, `subtreeWeight`, `subtreeGibbsMeasure`,
  `isProbabilityMeasure_boundaryLawDiskMeasure`.
-/

public section

open MeasureTheory Set Filter SimpleGraph
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_1803_02867

section BoundaryLawWeights

/-- Equivalence between subtype domains induced by an equality of finite sets `A = B`. -/
@[expose] def finsetSubtypeEquiv {α : Type*} {A B : Finset α} (h : A = B) : A ≃ B where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite-volume Gibbs marginal on the $m$-disk $V_m$ associated with a continuous boundary law
$\varphi \in C([0,1], \mathbb{R})$:
$$\mu^{(m)}_\varphi(d\sigma_{V_m}) \propto
  \left(\prod_{\{x,y\} \subset V_m} K(\sigma(x), \sigma(y))\right)
  \left(\prod_{x \in W_m} \varphi(\sigma(x))^{|S(x)|}\right) \lambda_{V_m}(d\sigma_{V_m}).$$ -/
@[expose] noncomputable def boundaryLawDiskMeasure (k n : ℕ) (θ : ℝ) (φ : C(Spin, ℝ))
    (m : ℕ) : Measure (diskFinset k m → Spin) :=
  MeasureTheory.gibbsMeasure (volPrior k (diskFinset k m)) 1
    (fun σ_in ↦
      -(∑ e ∈ (internalEdgeFinset k (diskFinset k m)).attach,
          (1 / 2 : ℝ) * interactionPotential n θ
            (σ_in ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
            (σ_in ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩)) -
        ∑ x ∈ ((diskFinset k m).filter
            (fun x ↦ (cayleyTree k).dist (rootVertex k) x = m)).attach,
          ((successorsFinset k x.1).card : ℝ) *
            Real.log (φ (σ_in ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)))

/-- Definitional unfolding of `boundaryLawDiskMeasure`. -/
theorem boundaryLawDiskMeasure_def (k n : ℕ) (θ : ℝ) (φ : C(Spin, ℝ)) (m : ℕ) :
    boundaryLawDiskMeasure k n θ φ m =
      MeasureTheory.gibbsMeasure (volPrior k (diskFinset k m)) 1
        (fun σ_in ↦
          -(∑ e ∈ (internalEdgeFinset k (diskFinset k m)).attach,
              (1 / 2 : ℝ) * interactionPotential n θ
                (σ_in ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
                (σ_in ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩)) -
            ∑ x ∈ ((diskFinset k m).filter
                (fun x ↦ (cayleyTree k).dist (rootVertex k) x = m)).attach,
              ((successorsFinset k x.1).card : ℝ) *
                Real.log (φ (σ_in ⟨x.1, (Finset.mem_filter.mp x.2).1⟩))) := rfl

/-- Number of neighbors of $x$ inside a finite subset $\Lambda \subset V$. -/
noncomputable def degIn (k : ℕ) (Λ : Finset (CayleyVertex k)) (x : CayleyVertex k) : ℕ := by
  classical
  exact (Λ.filter fun y ↦ (cayleyTree k).Adj x y).card

/-- Cardinality formula for `degIn` under any decidable adjacency predicate. -/
theorem degIn_eq_card (k : ℕ) (Λ : Finset (CayleyVertex k)) (x : CayleyVertex k)
    [DecidablePred fun y ↦ (cayleyTree k).Adj x y] :
    degIn k Λ x = (Λ.filter fun y ↦ (cayleyTree k).Adj x y).card := by
  dsimp only [degIn]
  congr

/-- Boundary exponent $k + 1 - \deg_\Lambda(x)$ of a vertex $x$ relative to
$\Lambda \subset V$. -/
@[expose] noncomputable def boundaryExp (k : ℕ) (Λ : Finset (CayleyVertex k))
    (x : CayleyVertex k) : ℕ :=
  k + 1 - degIn k Λ x

/-- Definitional unfolding of `boundaryExp`. -/
theorem boundaryExp_def (k : ℕ) (Λ : Finset (CayleyVertex k)) (x : CayleyVertex k) :
    boundaryExp k Λ x = k + 1 - degIn k Λ x := rfl

/-- On the disk $\Lambda = V_m$, the boundary exponent at $x \in V_m$ equals $|S(x)|$ on the outer
sphere $W_m$ and $0$ in the interior $V_{m-1}$. -/
theorem boundaryExp_diskFinset_eq (k m : ℕ) {x : CayleyVertex k} (hx : x ∈ diskFinset k m) :
    boundaryExp k (diskFinset k m) x =
      if (cayleyTree k).dist (rootVertex k) x = m then (successorsFinset k x).card else 0 := by
  classical
  rw [mem_diskFinset_iff] at hx
  split_ifs with hdist
  · have hunion :
        (diskFinset k m).filter (fun y ↦ (cayleyTree k).Adj x y) ∪ successorsFinset k x =
          (cayleyTree k).neighborFinset x := by
      ext y
      simp only [Finset.mem_union, Finset.mem_filter, mem_diskFinset_iff,
        mem_successorsFinset_iff, mem_neighborFinset]
      constructor
      · rintro (⟨_, hadj⟩ | ⟨hadj, _⟩) <;> exact hadj
      · intro hadj
        rcases SimpleGraph.adj_involutionCayleyTree_wordLen_cases (α := Fin (k + 1)) hadj with
          hup | hdown
        · rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hup
          exact Or.inr ⟨hadj, hup⟩
        · rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hdown
          exact Or.inl ⟨by omega, hadj⟩
    have hdisj :
        Disjoint ((diskFinset k m).filter (fun y ↦ (cayleyTree k).Adj x y))
          (successorsFinset k x) := by
      rw [Finset.disjoint_left]; intro y hy₁ hy₂
      rw [Finset.mem_filter, mem_diskFinset_iff] at hy₁
      rw [mem_successorsFinset_iff] at hy₂; omega
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_eq_degree,
      degree_cayleyTree] at hcard
    have hdeg_eq :
        degIn k (diskFinset k m) x =
          ((diskFinset k m).filter (fun y ↦ (cayleyTree k).Adj x y)).card :=
      degIn_eq_card k (diskFinset k m) x
    rw [boundaryExp_def, hdeg_eq]; omega
  · have heq :
        (diskFinset k m).filter (fun y ↦ (cayleyTree k).Adj x y) =
          (cayleyTree k).neighborFinset x := by
      ext y
      simp only [Finset.mem_filter, mem_diskFinset_iff, mem_neighborFinset,
        and_iff_right_iff_imp]
      intro hadj
      rcases SimpleGraph.adj_involutionCayleyTree_wordLen_cases (α := Fin (k + 1)) hadj with
        hup | hdown
      · rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hup; omega
      · rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hdown; omega
    have hdeg : degIn k (diskFinset k m) x = k + 1 := by
      rw [degIn_eq_card, heq, card_neighborFinset_eq_degree, degree_cayleyTree]
    rw [boundaryExp_def, hdeg, Nat.sub_self]

/-- Unnormalized finite-subtree Boltzmann weight on $\Lambda \subset V$ with boundary law
$\varphi \in C([0,1], \mathbb{R})$:
$$w_\Lambda(\sigma) = \left(\prod_{\{x,y\} \subset \Lambda} \exp(\xi_{\sigma(x),\sigma(y)})\right)
  \left(\prod_{x \in \Lambda} \varphi(\sigma(x))^{k + 1 - \deg_\Lambda(x)}\right).$$ -/
@[expose] noncomputable def subtreeWeight (k n : ℕ) (θ : ℝ) (φ : C(Spin, ℝ))
    (Λ : Finset (CayleyVertex k)) (σ : Λ → Spin) : ℝ :=
  (∏ e ∈ (internalEdgeFinset k Λ).attach,
      Real.exp ((1 / 2 : ℝ) * interactionPotential n θ
        (σ ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
        (σ ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩))) *
    (∏ x ∈ Λ.attach, (φ (σ x)) ^ boundaryExp k Λ x.1)

/-- Definitional unfolding of `subtreeWeight`. -/
theorem subtreeWeight_def (k n : ℕ) (θ : ℝ) (φ : C(Spin, ℝ))
    (Λ : Finset (CayleyVertex k)) (σ : Λ → Spin) :
    subtreeWeight k n θ φ Λ σ =
      (∏ e ∈ (internalEdgeFinset k Λ).attach,
          Real.exp ((1 / 2 : ℝ) * interactionPotential n θ
            (σ ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
            (σ ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩))) *
        (∏ x ∈ Λ.attach, (φ (σ x)) ^ boundaryExp k Λ x.1) := rfl

/-- Strict positivity of `subtreeWeight` when $\varphi > 0$ on $[0, 1]$. -/
theorem subtreeWeight_pos {n : ℕ} {θ : ℝ} {φ : C(Spin, ℝ)} (hφ_pos : ∀ t : Spin, 0 < φ t)
    (k : ℕ) (Λ : Finset (CayleyVertex k)) (σ : Λ → Spin) :
    0 < subtreeWeight k n θ φ Λ σ := by
  rw [subtreeWeight_def]
  exact mul_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
    (Finset.prod_pos fun x _ ↦ pow_pos (hφ_pos (σ x)) _)

/-- Continuity of finite products of continuous real-valued functions indexed by a `Finset`. -/
theorem continuous_finset_prod' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of $(u, v) \mapsto \exp(c\, \xi_{u,v})$ on $[0,1]^2$ for $0 \le \theta < 1$. -/
theorem continuous_exp_potential (n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (c : ℝ) :
    Continuous fun p : Spin × Spin ↦ Real.exp (c * interactionPotential n θ p.1 p.2) := by
  have h1 : Continuous fun p : Spin × Spin ↦
      (4 : ℝ) * ((p.1 : ℝ) - 1 / 2) * ((p.2 : ℝ) - 1 / 2) :=
    ((continuous_const.mul ((continuous_subtype_val.comp continuous_fst).sub
      continuous_const)).mul ((continuous_subtype_val.comp continuous_snd).sub continuous_const))
  have h2 : Continuous fun p : Spin × Spin ↦ hammersteinKernel n θ p.1.1 p.2.1 :=
    continuous_const.add (continuous_const.mul ((continuous_oddRoot n).comp h1))
  have hlog : Continuous fun p : Spin × Spin ↦ Real.log (hammersteinKernel n θ p.1.1 p.2.1) :=
    h2.log fun p ↦ (hammersteinKernel_pos n hθ0 hθ1 p.1.2 p.2.2).ne'
  exact Real.continuous_exp.comp (continuous_const.mul hlog)

/-- Continuity of `subtreeWeight k n θ φ Λ` on $[0, 1]^\Lambda$ for $0 \le \theta < 1$. -/
theorem continuous_subtreeWeight (k n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (φ : C(Spin, ℝ)) (Λ : Finset (CayleyVertex k)) :
    Continuous (subtreeWeight k n θ φ Λ) := by
  have heq : subtreeWeight k n θ φ Λ = fun σ ↦
      (∏ e ∈ (internalEdgeFinset k Λ).attach,
          Real.exp ((1 / 2 : ℝ) * interactionPotential n θ
            (σ ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
            (σ ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩))) *
        (∏ x ∈ Λ.attach, (φ (σ x)) ^ boundaryExp k Λ x.1) := by
    funext σ
    exact subtreeWeight_def k n θ φ Λ σ
  rw [heq]
  refine Continuous.mul ?_ ?_
  · refine continuous_finset_prod' _ _ fun e _ ↦ ?_
    let u : Λ := ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩
    let v : Λ := ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩
    exact (continuous_exp_potential n hθ0 hθ1 (1 / 2)).comp
      (Continuous.prodMk (continuous_apply u) (continuous_apply v) :
        Continuous fun σ : Λ → Spin ↦ (σ u, σ v))
  · refine continuous_finset_prod' _ _ fun x _ ↦ ?_
    exact (φ.continuous.comp (continuous_apply x)).pow _

/-- Measurability of the Hammerstein kernel `(u, v) ↦ K(u, v)` on $[0, 1]^2$. -/
theorem measurable_hammersteinKernel (n : ℕ) (θ : ℝ) :
    Measurable fun p : Spin × Spin ↦ hammersteinKernel n θ p.1.1 p.2.1 := by
  have h1 : Continuous fun p : Spin × Spin ↦
      (4 : ℝ) * ((p.1 : ℝ) - 1 / 2) * ((p.2 : ℝ) - 1 / 2) :=
    ((continuous_const.mul ((continuous_subtype_val.comp continuous_fst).sub
      continuous_const)).mul ((continuous_subtype_val.comp continuous_snd).sub continuous_const))
  exact (continuous_const.add (continuous_const.mul ((continuous_oddRoot n).comp h1))).measurable

/-- Integrability of `subtreeWeight k n θ φ Λ` with respect to `volPrior k Λ`. -/
theorem integrable_subtreeWeight (k n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (φ : C(Spin, ℝ)) (Λ : Finset (CayleyVertex k)) :
    Integrable (subtreeWeight k n θ φ Λ) (volPrior k Λ) :=
  (continuous_subtreeWeight k n hθ0 hθ1 φ Λ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Partition function $\int \mathrm{subtreeWeight}_\Lambda(\sigma)\, \lambda_\Lambda(d\sigma)$
on a finite subset $\Lambda \subset V$. -/
@[expose] noncomputable def subtreePartition (k n : ℕ) (θ : ℝ) (φ : C(Spin, ℝ))
    (Λ : Finset (CayleyVertex k)) : ℝ :=
  ∫ σ : Λ → Spin, subtreeWeight k n θ φ Λ σ ∂volPrior k Λ

/-- Definitional unfolding of `subtreePartition`. -/
theorem subtreePartition_def (k n : ℕ) (θ : ℝ) (φ : C(Spin, ℝ))
    (Λ : Finset (CayleyVertex k)) :
    subtreePartition k n θ φ Λ =
      ∫ σ : Λ → Spin, subtreeWeight k n θ φ Λ σ ∂volPrior k Λ := rfl

/-- Strict positivity of `subtreePartition` when $0 \le \theta < 1$ and $\varphi > 0$. -/
theorem subtreePartition_pos {n : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {φ : C(Spin, ℝ)} (hφ_pos : ∀ t : Spin, 0 < φ t) (k : ℕ) (Λ : Finset (CayleyVertex k)) :
    0 < subtreePartition k n θ φ Λ := by
  rw [subtreePartition_def, integral_pos_iff_support_of_nonneg
    (fun σ ↦ (subtreeWeight_pos hφ_pos k Λ σ).le)
    (integrable_subtreeWeight k n hθ0 hθ1 φ Λ)]
  have hsupp : Function.support (subtreeWeight k n θ φ Λ) = Set.univ := by
    ext σ; simp [(subtreeWeight_pos hφ_pos k Λ σ).ne']
  rw [hsupp, measure_univ]; exact zero_lt_one

/-- Normalized finite-subtree boundary-law Gibbs probability measure on $[0, 1]^\Lambda$. -/
@[expose] noncomputable def subtreeGibbsMeasure (k n : ℕ) (θ : ℝ) (φ : C(Spin, ℝ))
    (Λ : Finset (CayleyVertex k)) : Measure (Λ → Spin) :=
  MeasureTheory.gibbsMeasure (volPrior k Λ) 1 (fun σ ↦ -Real.log (subtreeWeight k n θ φ Λ σ))

/-- Definitional unfolding of `subtreeGibbsMeasure`. -/
theorem subtreeGibbsMeasure_def (k n : ℕ) (θ : ℝ) (φ : C(Spin, ℝ))
    (Λ : Finset (CayleyVertex k)) :
    subtreeGibbsMeasure k n θ φ Λ =
      MeasureTheory.gibbsMeasure (volPrior k Λ) 1
        (fun σ ↦ -Real.log (subtreeWeight k n θ φ Λ σ)) := rfl

/-- Unnormalized Gibbs density of `subtreeGibbsMeasure` equals `subtreeWeight` when $\varphi > 0$.
-/
theorem exp_neg_log_subtreeWeight {n : ℕ} {θ : ℝ} {φ : C(Spin, ℝ)}
    (hφ_pos : ∀ t : Spin, 0 < φ t) (k : ℕ) (Λ : Finset (CayleyVertex k)) (σ : Λ → Spin) :
    Real.exp (-(1 * -Real.log (subtreeWeight k n θ φ Λ σ))) = subtreeWeight k n θ φ Λ σ := by
  rw [one_mul, neg_neg, Real.exp_log (subtreeWeight_pos hφ_pos k Λ σ)]

/-- The Gibbs partition function of `subtreeGibbsMeasure` equals `subtreePartition`. -/
theorem gibbsPartition_subtreeGibbsMeasure {n : ℕ} {θ : ℝ} {φ : C(Spin, ℝ)}
    (hφ_pos : ∀ t : Spin, 0 < φ t) (k : ℕ) (Λ : Finset (CayleyVertex k)) :
    MeasureTheory.gibbsPartition (volPrior k Λ) 1
      (fun σ ↦ -Real.log (subtreeWeight k n θ φ Λ σ)) =
      subtreePartition k n θ φ Λ := by
  rw [MeasureTheory.gibbsPartition_def, subtreePartition_def]
  exact integral_congr_ae (.of_forall fun σ ↦ exp_neg_log_subtreeWeight hφ_pos k Λ σ)

/-- On every $m$-disk $V_m$, `boundaryLawDiskMeasure` coincides with `subtreeGibbsMeasure`. -/
theorem boundaryLawDiskMeasure_eq_subtreeGibbsMeasure {n : ℕ} {θ : ℝ} {φ : C(Spin, ℝ)}
    (hφ_pos : ∀ t : Spin, 0 < φ t) (k m : ℕ) :
    boundaryLawDiskMeasure k n θ φ m = subtreeGibbsMeasure k n θ φ (diskFinset k m) := by
  classical
  rw [boundaryLawDiskMeasure_def, subtreeGibbsMeasure_def]
  congr 1; ext σ
  have hlog_prod :
      Real.log (subtreeWeight k n θ φ (diskFinset k m) σ) =
        (∑ e ∈ (internalEdgeFinset k (diskFinset k m)).attach,
            (1 / 2 : ℝ) * interactionPotential n θ
              (σ ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
              (σ ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩)) +
          ∑ x ∈ (diskFinset k m).attach,
            (boundaryExp k (diskFinset k m) x.1 : ℝ) * Real.log (φ (σ x)) := by
    rw [subtreeWeight_def,
      Real.log_mul (Finset.prod_pos fun _ _ ↦ Real.exp_pos _).ne'
        (Finset.prod_pos fun x _ ↦ pow_pos (hφ_pos (σ x)) _).ne',
      Real.log_prod (fun _ _ ↦ (Real.exp_pos _).ne'),
      Real.log_prod (fun x _ ↦ (pow_pos (hφ_pos (σ x)) _).ne')]
    simp only [Real.log_exp, Real.log_pow]
  have h1 :
      (∑ x ∈ (diskFinset k m).attach,
          (boundaryExp k (diskFinset k m) x.1 : ℝ) * Real.log (φ (σ x))) =
        ∑ x ∈ diskFinset k m,
          if hx : x ∈ diskFinset k m then
            (boundaryExp k (diskFinset k m) x : ℝ) * Real.log (φ (σ ⟨x, hx⟩)) else 0 := by
    rw [← Finset.sum_attach (diskFinset k m)
      (fun x ↦ if hx : x ∈ diskFinset k m then
        (boundaryExp k (diskFinset k m) x : ℝ) * Real.log (φ (σ ⟨x, hx⟩)) else 0)]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [x.2]
  have h2 :
      (∑ x ∈ ((diskFinset k m).filter
          (fun x ↦ (cayleyTree k).dist (rootVertex k) x = m)).attach,
        ((successorsFinset k x.1).card : ℝ) *
          Real.log (φ (σ ⟨x.1, (Finset.mem_filter.mp x.2).1⟩))) =
        ∑ x ∈ (diskFinset k m).filter
            (fun x ↦ (cayleyTree k).dist (rootVertex k) x = m),
          if hx : x ∈ diskFinset k m then
            ((successorsFinset k x).card : ℝ) * Real.log (φ (σ ⟨x, hx⟩)) else 0 := by
    rw [← Finset.sum_attach ((diskFinset k m).filter
      (fun x ↦ (cayleyTree k).dist (rootVertex k) x = m))
      (fun x ↦ if hx : x ∈ diskFinset k m then
        ((successorsFinset k x).card : ℝ) * Real.log (φ (σ ⟨x, hx⟩)) else 0)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : x.1 ∈ diskFinset k m := (Finset.mem_filter.mp x.2).1
    simp [hx]
  have hsum_sphere :
      (∑ x ∈ (diskFinset k m).attach,
          (boundaryExp k (diskFinset k m) x.1 : ℝ) * Real.log (φ (σ x))) =
        ∑ x ∈ ((diskFinset k m).filter
            (fun x ↦ (cayleyTree k).dist (rootVertex k) x = m)).attach,
          ((successorsFinset k x.1).card : ℝ) *
            Real.log (φ (σ ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)) := by
    rw [h1, h2, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [hx, ↓reduceDIte, boundaryExp_diskFinset_eq k m hx]
    split_ifs <;> simp
  rw [hlog_prod, hsum_sphere]; ring

/-- `boundaryLawDiskMeasure k n θ φ m` is a probability measure whenever $0 \le \theta < 1$ and
$\varphi > 0$. -/
theorem isProbabilityMeasure_boundaryLawDiskMeasure {n : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {φ : C(Spin, ℝ)} (hφ_pos : ∀ t : Spin, 0 < φ t) (k m : ℕ) :
    IsProbabilityMeasure (boundaryLawDiskMeasure k n θ φ m) := by
  rw [boundaryLawDiskMeasure_eq_subtreeGibbsMeasure hφ_pos k m, subtreeGibbsMeasure_def]
  refine MeasureTheory.isProbabilityMeasure_gibbsMeasure ?_
  convert integrable_subtreeWeight k n hθ0 hθ1 φ (diskFinset k m) using 1
  ext σ; exact exp_neg_log_subtreeWeight hφ_pos k (diskFinset k m) σ

/-- Measurable equivalence splitting configurations on `Λ₁ ∪ Λ₂` into pairs of configurations on
disjoint finite subsets `Λ₁` and `Λ₂`. -/
noncomputable def splitVolEquiv {k : ℕ} [DecidableEq (CayleyVertex k)]
    {Λ₁ Λ₂ : Finset (CayleyVertex k)} (hdisj : Disjoint Λ₁ Λ₂) :
    ((Λ₁ ∪ Λ₂ : Finset (CayleyVertex k)) → Spin) ≃ᵐ (Λ₁ → Spin) × (Λ₂ → Spin) :=
  (MeasurableEquiv.piFinsetUnion (π := fun _ : CayleyVertex k ↦ Spin) hdisj).symm

/-- First coordinate of `splitVolEquiv` equals restriction to `Λ₁`. -/
@[simp] theorem splitVolEquiv_fst {k : ℕ} [DecidableEq (CayleyVertex k)]
    {Λ₁ Λ₂ : Finset (CayleyVertex k)} (hdisj : Disjoint Λ₁ Λ₂)
    (σ : (Λ₁ ∪ Λ₂ : Finset (CayleyVertex k)) → Spin) :
    (splitVolEquiv hdisj σ).1 =
      Finset.restrict₂ (π := fun _ ↦ Spin) Finset.subset_union_left σ := by
  funext x
  have h1 : (splitVolEquiv hdisj).symm
      (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.subset_union_left σ,
       Finset.restrict₂ (π := fun _ ↦ Spin) Finset.subset_union_right σ) = σ := by
    funext ⟨z, hz⟩
    dsimp [splitVolEquiv]
    change Equiv.piFinsetUnion (fun _ : CayleyVertex k ↦ Spin) hdisj
      (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.subset_union_left σ,
       Finset.restrict₂ (π := fun _ ↦ Spin) Finset.subset_union_right σ) ⟨z, hz⟩ = σ ⟨z, hz⟩
    by_cases hz₁ : z ∈ Λ₁
    · rw [Equiv.piFinsetUnion_left (fun _ : CayleyVertex k ↦ Spin) hdisj hz₁ hz]; rfl
    · have hz₂ : z ∈ Λ₂ := (Finset.mem_union.mp hz).resolve_left hz₁
      rw [Equiv.piFinsetUnion_right (fun _ : CayleyVertex k ↦ Spin) hdisj hz₂ hz]; rfl
  have h := congrFun (congrArg Prod.fst ((splitVolEquiv hdisj).apply_symm_apply
    (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.subset_union_left σ,
     Finset.restrict₂ (π := fun _ ↦ Spin) Finset.subset_union_right σ))) x
  rw [h1] at h
  exact h

/-- Second coordinate of `splitVolEquiv` equals restriction to `Λ₂`. -/
@[simp] theorem splitVolEquiv_snd {k : ℕ} [DecidableEq (CayleyVertex k)]
    {Λ₁ Λ₂ : Finset (CayleyVertex k)} (hdisj : Disjoint Λ₁ Λ₂)
    (σ : (Λ₁ ∪ Λ₂ : Finset (CayleyVertex k)) → Spin) :
    (splitVolEquiv hdisj σ).2 =
      Finset.restrict₂ (π := fun _ ↦ Spin) Finset.subset_union_right σ := by
  funext x
  have h1 : (splitVolEquiv hdisj).symm
      (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.subset_union_left σ,
       Finset.restrict₂ (π := fun _ ↦ Spin) Finset.subset_union_right σ) = σ := by
    funext ⟨z, hz⟩
    dsimp [splitVolEquiv]
    change Equiv.piFinsetUnion (fun _ : CayleyVertex k ↦ Spin) hdisj
      (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.subset_union_left σ,
       Finset.restrict₂ (π := fun _ ↦ Spin) Finset.subset_union_right σ) ⟨z, hz⟩ = σ ⟨z, hz⟩
    by_cases hz₁ : z ∈ Λ₁
    · rw [Equiv.piFinsetUnion_left (fun _ : CayleyVertex k ↦ Spin) hdisj hz₁ hz]; rfl
    · have hz₂ : z ∈ Λ₂ := (Finset.mem_union.mp hz).resolve_left hz₁
      rw [Equiv.piFinsetUnion_right (fun _ : CayleyVertex k ↦ Spin) hdisj hz₂ hz]; rfl
  have h := congrFun (congrArg Prod.snd ((splitVolEquiv hdisj).apply_symm_apply
    (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.subset_union_left σ,
     Finset.restrict₂ (π := fun _ ↦ Spin) Finset.subset_union_right σ))) x
  rw [h1] at h
  exact h

/-- `splitVolEquiv` preserves `volPrior` onto the product measure on `Λ₁` and `Λ₂`. -/
theorem measurePreserving_splitVolEquiv {k : ℕ} [DecidableEq (CayleyVertex k)]
    {Λ₁ Λ₂ : Finset (CayleyVertex k)} (hdisj : Disjoint Λ₁ Λ₂) :
    MeasurePreserving (splitVolEquiv hdisj) (volPrior k (Λ₁ ∪ Λ₂))
      ((volPrior k Λ₁).prod (volPrior k Λ₂)) :=
  (MeasureTheory.measurePreserving_piFinsetUnion hdisj
    (fun _ : CayleyVertex k ↦ spinPrior)).symm

/-- Transporting `Measure.map (Finset.restrict₂ ...)` of `subtreeGibbsMeasure` across a finset
equality on the domain. -/
theorem subtreeGibbsMeasure_map_restrict₂_eq_of_eq {k n : ℕ} {θ : ℝ} {φ : C(Spin, ℝ)}
    {A B C : Finset (CayleyVertex k)} (hAB : A ⊆ B) (hBC : B = C) :
    (subtreeGibbsMeasure k n θ φ C).map (Finset.restrict₂ (π := fun _ ↦ Spin) (hBC ▸ hAB)) =
      (subtreeGibbsMeasure k n θ φ B).map (Finset.restrict₂ (π := fun _ ↦ Spin) hAB) := by
  subst hBC; rfl

/-- Collapsing `Measure.map (Finset.restrict₂ ...)` when the larger finset equals the smaller one.
-/
theorem subtreeGibbsMeasure_map_restrict₂_self_of_eq {k n : ℕ} {θ : ℝ} {φ : C(Spin, ℝ)}
    {A B : Finset (CayleyVertex k)} (hAB : A ⊆ B) (hEq : B = A) :
    (subtreeGibbsMeasure k n θ φ B).map (Finset.restrict₂ (π := fun _ ↦ Spin) hAB) =
      subtreeGibbsMeasure k n θ φ A := by
  subst hEq
  have hres : Finset.restrict₂ (π := fun _ ↦ Spin) hAB = id := by funext σ x; rfl
  rw [hres, Measure.map_id]

end BoundaryLawWeights

end Papers.arxiv_1803_02867
