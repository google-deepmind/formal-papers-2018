module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manor Mendel, "A Simple proof of
   Johnson-Lindenstrauss extension theorem", arXiv:1803.03606, https://arxiv.org/abs/1803.03606,
   DOI: https://doi.org/10.1080/00029890.2019.1642071. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Data.Finset.Max

/-!
# Finite-Domain Lipschitz Constants and Explicit McShane Extension

Formalizes the difference-quotient characterization of `Metric.lipschitzSeminorm` on finite metric
spaces and the explicit finite-domain McShane extension formula
$Q(x) = \min_{t \in T} (q(t) + L \, d_X(x, t))$, together with parametric continuity and growth
bounds needed for measurable/Bochner $L^2(\Omega)$ families.

## Main declarations

* `Papers.arxiv_1803_03606.isLipschitz_of_finite`,
  `Papers.arxiv_1803_03606.dist_le_lipschitzSeminorm_mul_of_finite`: every map out of a finite
  metric space is Lipschitz and satisfies the pointwise bound
  `dist (f s) (f t) ≤ Metric.lipschitzSeminorm f * dist s t`.
* `Papers.arxiv_1803_03606.lipschitzSeminorm_eq_sSup_quotient_of_finite`: equality of
  `Metric.lipschitzSeminorm` with the supremum of difference quotients over distinct pairs.
* `Papers.arxiv_1803_03606.lipschitzSeminorm_eq_finset_sup'_of_finite`: finite-maximum formula on
  `(Finset.univ : Finset T).offDiag` for nontrivial finite metric spaces.
* `Papers.arxiv_1803_03606.mcshaneExt`: explicit finite-domain McShane extension
  `x ↦ min_{t ∈ T} (q t + L * dist x t)`.
* `Papers.arxiv_1803_03606.mcshaneExt_eq_on`,
  `Papers.arxiv_1803_03606.lipschitzWith_mcshaneExt`,
  `Papers.arxiv_1803_03606.lipschitzSeminorm_mcshaneExt_eq`: exact agreement on `T`, global
  `L`-Lipschitz regularity, and Lipschitz seminorm preservation.
* `Papers.arxiv_1803_03606.continuous_mcshaneExt`,
  `Papers.arxiv_1803_03606.abs_mcshaneExt_le`: continuity in parameters and pointwise growth
  bound.

## Source correspondence

* `main.tex` (`arXiv:1803.03606`):
  - Lines 33–34 ($\mathrm{Lip}(f) = \sup_{x \neq y \in T} d_Y(f(x), f(y)) / d_T(x, y)$):
    `lipschitzSeminorm_eq_sSup_quotient_of_finite`, `dist_le_lipschitzSeminorm_mul_of_finite`.
  - Lines 137–150 (Proof of McShane extension for finite domains):
    `mcshaneExt`, `mcshaneExt_eq_on`, `lipschitzWith_mcshaneExt`,
    `lipschitzSeminorm_mcshaneExt_eq`.
-/

public section

open Set
open scoped NNReal

namespace Papers.arxiv_1803_03606

/-- Witness of nonemptiness for `(Finset.univ : Finset T).offDiag` when `2 ≤ Fintype.card T`. -/
lemma offDiag_univ_nonempty {T : Type*} [Fintype T] (hT : 2 ≤ Fintype.card T) :
    (Finset.univ : Finset T).offDiag.Nonempty := by
  have h1 : 1 < Fintype.card T := by omega
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp h1
  exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩⟩

section FiniteLipschitz

variable {T Y : Type*} [MetricSpace T] [PseudoMetricSpace Y]

/-- Every map from a finite metric space into a pseudometric space is Lipschitz. -/
theorem isLipschitz_of_finite [Finite T] (f : T → Y) : Metric.IsLipschitz f := by
  let Q : Set ℝ := {r : ℝ | ∃ x y : T, x ≠ y ∧ r = dist (f x) (f y) / dist x y}
  have hQ_fin : Q.Finite := by
    have hsub : Q ⊆ (fun p : T × T ↦ dist (f p.1) (f p.2) / dist p.1 p.2) '' Set.univ := by
      rintro r ⟨x, y, -, rfl⟩
      exact ⟨(x, y), Set.mem_univ _, rfl⟩
    exact (Set.finite_univ.image _).subset hsub
  let L : ℝ := sSup (insert (0 : ℝ) Q)
  have hbdd : BddAbove (insert (0 : ℝ) Q) := (hQ_fin.insert 0).bddAbove
  have hL0 : 0 ≤ L := le_csSup hbdd (Set.mem_insert 0 Q)
  refine Metric.isLipschitz_iff_exists_real.mpr ⟨L, hL0, fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hpos : 0 < dist x y := dist_pos.mpr hxy
    have hmem : dist (f x) (f y) / dist x y ∈ insert (0 : ℝ) Q :=
      Set.mem_insert_of_mem 0 ⟨x, y, hxy, rfl⟩
    exact (div_le_iff₀ hpos).mp (le_csSup hbdd hmem)

/-- On any finite metric space, `Metric.lipschitzSeminorm f` equals the supremum of difference
quotients `dist (f x) (f y) / dist x y` over all distinct pairs `x ≠ y`. -/
theorem lipschitzSeminorm_eq_sSup_quotient_of_finite [Finite T] (f : T → Y) :
    Metric.lipschitzSeminorm f =
      sSup {r : ℝ | ∃ x y : T, x ≠ y ∧ r = dist (f x) (f y) / dist x y} := by
  let Q : Set ℝ := {r : ℝ | ∃ x y : T, x ≠ y ∧ r = dist (f x) (f y) / dist x y}
  change Metric.lipschitzSeminorm f = sSup Q
  by_cases hsub : Subsingleton T
  · have hQ : Q = ∅ := by
      ext r
      simp only [Q, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, y, hxy, -⟩
      exact hxy (Subsingleton.elim x y)
    have hzero : Metric.lipschitzSeminorm f = 0 :=
      (Metric.lipschitzSeminorm_eq_zero_iff_dist_eq_zero (isLipschitz_of_finite f)).mpr
        fun x y ↦ by simp [Subsingleton.elim x y]
    rw [hQ, Real.sSup_empty, hzero]
  · have : Nontrivial T := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨x₀, y₀, hne₀⟩ := exists_pair_ne T
    have hQ_ne : Q.Nonempty := ⟨dist (f x₀) (f y₀) / dist x₀ y₀, x₀, y₀, hne₀, rfl⟩
    have hf := isLipschitz_of_finite f
    have hQ_bdd : BddAbove Q := ⟨Metric.lipschitzSeminorm f, fun _ ⟨x, y, hxy, hr⟩ ↦
      hr ▸ (div_le_iff₀ (dist_pos.mpr hxy)).mpr
        (Metric.dist_le_lipschitzSeminorm_mul_dist hf x y)⟩
    have hQ_nonneg : 0 ≤ sSup Q := by
      refine Real.sSup_nonneg ?_
      rintro _ ⟨_, _, _, rfl⟩
      positivity
    refine le_antisymm (Metric.lipschitzSeminorm_le_of_forall hQ_nonneg fun x y ↦ ?_)
      (csSup_le hQ_ne fun _ ⟨x, y, hxy, hr⟩ ↦ hr ▸ (div_le_iff₀ (dist_pos.mpr hxy)).mpr
        (Metric.dist_le_lipschitzSeminorm_mul_dist hf x y))
    by_cases hxy : x = y
    · subst hxy
      simp
    · exact (div_le_iff₀ (dist_pos.mpr hxy)).mp (le_csSup hQ_bdd ⟨x, y, hxy, rfl⟩)

/-- On a finite metric space with at least two points, `Metric.lipschitzSeminorm f` equals the
finite maximum over `(Finset.univ : Finset T).offDiag`. -/
theorem lipschitzSeminorm_eq_finset_sup'_of_finite [Fintype T] (hT : 2 ≤ Fintype.card T)
    (f : T → Y) :
    Metric.lipschitzSeminorm f =
      (Finset.univ : Finset T).offDiag.sup' (offDiag_univ_nonempty hT)
        (fun p ↦ dist (f p.1) (f p.2) / dist p.1 p.2) := by
  have hne : (Finset.univ : Finset T).offDiag.Nonempty := offDiag_univ_nonempty hT
  let M := (Finset.univ : Finset T).offDiag.sup' hne
    (fun p ↦ dist (f p.1) (f p.2) / dist p.1 p.2)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨p, hp⟩ := hne
    exact le_trans (by positivity)
      (Finset.le_sup' (fun q ↦ dist (f q.1) (f q.2) / dist q.1 q.2) hp)
  refine le_antisymm ?_ ?_
  · refine Metric.lipschitzSeminorm_le_of_forall hM_nonneg fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hp : (x, y) ∈ (Finset.univ : Finset T).offDiag :=
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hxy⟩
      have hle : dist (f x) (f y) / dist x y ≤ M :=
        Finset.le_sup' (fun q ↦ dist (f q.1) (f q.2) / dist q.1 q.2) hp
      exact (div_le_iff₀ (dist_pos.mpr hxy)).mp hle
  · refine Finset.sup'_le _ _ fun p hp ↦ ?_
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    exact (div_le_iff₀ (dist_pos.mpr hpne)).mpr
      (Metric.dist_le_lipschitzSeminorm_mul_dist (isLipschitz_of_finite f) p.1 p.2)

/-- For a map `f : T → Y` out of a finite metric space, every pair satisfies
`dist (f s) (f t) ≤ Metric.lipschitzSeminorm f * dist s t`. -/
theorem dist_le_lipschitzSeminorm_mul_of_finite [Finite T] (f : T → Y) (s t : T) :
    dist (f s) (f t) ≤ Metric.lipschitzSeminorm f * dist s t :=
  Metric.dist_le_lipschitzSeminorm_mul_dist (isLipschitz_of_finite f) s t

end FiniteLipschitz

section McShaneFinite

variable {X : Type*} [PseudoMetricSpace X]

/-- Explicit McShane extension of `q : T → ℝ` from a finite subset `T : Set X` with Lipschitz
constant `L`, defined by $Q(x) = \min_{t \in T} (q(t) + L \, d_X(x, t))$ when `T` is nonempty and
`0` otherwise. -/
noncomputable def mcshaneExt (T : Set X) [Fintype T] (q : T → ℝ) (L : ℝ) (x : X) : ℝ :=
  if h : (Finset.univ : Finset T).Nonempty then
    (Finset.univ : Finset T).inf' h (fun t ↦ q t + L * dist x t.1)
  else 0

/-- Definitional unfolding of `mcshaneExt`. -/
theorem mcshaneExt_def (T : Set X) [Fintype T] (q : T → ℝ) (L : ℝ) :
    mcshaneExt T q L = fun x ↦
      if h : (Finset.univ : Finset T).Nonempty then
        (Finset.univ : Finset T).inf' h (fun t ↦ q t + L * dist x t.1)
      else 0 := by rfl

/-- Evaluation formula for `mcshaneExt` on a nonempty finite subset `T`. -/
@[simp]
theorem mcshaneExt_apply (T : Set X) [Fintype T] [Nonempty T] (q : T → ℝ) (L : ℝ) (x : X) :
    mcshaneExt T q L x =
      (Finset.univ : Finset T).inf' Finset.univ_nonempty (fun t ↦ q t + L * dist x t.1) := by
  simp [mcshaneExt_def]

/-- When `T` is empty, `mcshaneExt` vanishes identically. -/
theorem mcshaneExt_of_isEmpty (T : Set X) [Fintype T] [IsEmpty T] (q : T → ℝ) (L : ℝ) (x : X) :
    mcshaneExt T q L x = 0 := by
  simp [mcshaneExt_def]

/-- The explicit finite-domain McShane extension agrees with `q` on `T` whenever `q` satisfies
the `L`-Lipschitz bound `|q s - q t| ≤ L * dist s t` on `T`. -/
theorem mcshaneExt_eq_on {T : Set X} [Fintype T] {q : T → ℝ} {L : ℝ}
    (hq : ∀ s t : T, |q s - q t| ≤ L * dist s t) (s : T) :
    mcshaneExt T q L s.1 = q s := by
  have : Nonempty T := ⟨s⟩
  rw [mcshaneExt_apply]
  refine le_antisymm ?_ ?_
  · have hle := Finset.inf'_le (f := fun t : T ↦ q t + L * dist s.1 t.1)
      (Finset.mem_univ s)
    simpa only [dist_self, mul_zero, add_zero] using hle
  · refine Finset.le_inf' Finset.univ_nonempty _ fun t _ ↦ ?_
    have hlip := (abs_le.mp (hq s t)).2
    rw [Subtype.dist_eq] at hlip
    linarith

/-- One-sided Lipschitz step for the explicit finite-domain McShane extension: for `0 ≤ L` and
`x, y : X`, `mcshaneExt T q L y - mcshaneExt T q L x ≤ L * dist x y`. -/
theorem mcshaneExt_sub_le (T : Set X) [Fintype T] (q : T → ℝ) {L : ℝ} (hL : 0 ≤ L) (x y : X) :
    mcshaneExt T q L y - mcshaneExt T q L x ≤ L * dist x y := by
  by_cases hne : (Finset.univ : Finset T).Nonempty
  · have : Nonempty T := ⟨hne.choose⟩
    simp only [mcshaneExt_apply]
    obtain ⟨t, -, ht⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun s : T ↦ q s + L * dist x s.1)
    have hyle := Finset.inf'_le (f := fun s : T ↦ q s + L * dist y s.1) (Finset.mem_univ t)
    have htri : L * dist y t.1 ≤ L * (dist x y + dist x t.1) := by
      gcongr
      rw [dist_comm x y]
      exact dist_triangle y x t.1
    linarith
  · have : IsEmpty T := not_nonempty_iff.mp fun ⟨t⟩ ↦ hne ⟨t, Finset.mem_univ t⟩
    simp only [mcshaneExt_of_isEmpty, sub_self]
    exact mul_nonneg hL dist_nonneg

/-- Global `L`-Lipschitz regularity of the explicit finite-domain McShane extension. -/
theorem lipschitzWith_mcshaneExt (T : Set X) [Fintype T] (q : T → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    LipschitzWith ⟨L, hL⟩ (mcshaneExt T q L) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  change |mcshaneExt T q L x - mcshaneExt T q L y| ≤ L * dist x y
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h := mcshaneExt_sub_le T q hL x y
    linarith
  · have h := mcshaneExt_sub_le T q hL y x
    rw [dist_comm] at h
    exact h

/-- On a metric space subset `T`, `mcshaneExt T q (Metric.lipschitzSeminorm q)` has the exact
same Lipschitz seminorm as `q`. -/
theorem lipschitzSeminorm_mcshaneExt_eq {M : Type*} [MetricSpace M] {T : Set M} [Fintype T]
    (q : T → ℝ) :
    Metric.lipschitzSeminorm (mcshaneExt T q (Metric.lipschitzSeminorm q)) =
      Metric.lipschitzSeminorm q := by
  have hL : 0 ≤ Metric.lipschitzSeminorm q := Metric.lipschitzSeminorm_nonneg q
  have hq : ∀ s t : T, |q s - q t| ≤ Metric.lipschitzSeminorm q * dist s t := fun s t ↦ by
    simpa [Real.dist_eq] using dist_le_lipschitzSeminorm_mul_of_finite q s t
  have hle : Metric.lipschitzSeminorm (mcshaneExt T q (Metric.lipschitzSeminorm q)) ≤
      Metric.lipschitzSeminorm q :=
    Metric.lipschitzSeminorm_le_coe (lipschitzWith_mcshaneExt T q hL)
  have hge : Metric.lipschitzSeminorm q ≤
      Metric.lipschitzSeminorm (mcshaneExt T q (Metric.lipschitzSeminorm q)) := by
    have hagree : ∀ t : T, mcshaneExt T q (Metric.lipschitzSeminorm q) t.1 = q t :=
      fun t ↦ mcshaneExt_eq_on hq t
    calc Metric.lipschitzSeminorm q
        = Metric.lipschitzSeminorm (fun t : T ↦ mcshaneExt T q (Metric.lipschitzSeminorm q) t.1) :=
          Metric.lipschitzSeminorm_congr fun t ↦ (hagree t).symm
      _ ≤ Metric.lipschitzSeminorm (mcshaneExt T q (Metric.lipschitzSeminorm q)) :=
          Metric.lipschitzSeminorm_restrict_le (lipschitzWith_mcshaneExt T q hL).isLipschitz T
  exact le_antisymm hle hge

private lemma continuous_finset_inf' {Ω ι : Type*} [TopologicalSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {f : Ω → ι → ℝ} (hf : ∀ i ∈ s, Continuous (fun ω ↦ f ω i)) :
    Continuous (fun ω ↦ s.inf' hs (f ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert i t hi ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf i (Finset.mem_singleton_self i)
    · have h1 : Continuous (fun ω ↦ f ω i) := hf i (Finset.mem_insert_self i t)
      have h2 : Continuous (fun ω ↦ t.inf' ht (f ω)) :=
        ih ht fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simpa only [Finset.inf'_insert ht] using h1.min h2

/-- Continuity of the explicit finite-domain McShane extension with respect to a parameter `ω`. -/
theorem continuous_mcshaneExt {Ω : Type*} [TopologicalSpace Ω] (T : Set X) [Fintype T]
    {q : Ω → T → ℝ} {L : Ω → ℝ} (hq : ∀ t : T, Continuous (fun ω ↦ q ω t))
    (hL : Continuous L) (x : X) :
    Continuous (fun ω ↦ mcshaneExt T (q ω) (L ω) x) := by
  by_cases hne : (Finset.univ : Finset T).Nonempty
  · have : Nonempty T := ⟨hne.choose⟩
    simp_rw [mcshaneExt_apply]
    refine continuous_finset_inf' Finset.univ_nonempty fun t _ ↦ ?_
    exact (hq t).add (hL.mul continuous_const)
  · have : IsEmpty T := not_nonempty_iff.mp fun ⟨t⟩ ↦ hne ⟨t, Finset.mem_univ t⟩
    simp_rw [mcshaneExt_of_isEmpty]
    exact continuous_const

/-- Pointwise absolute value bound for `mcshaneExt` relative to a base point `t₀ : T`. -/
theorem abs_mcshaneExt_le {T : Set X} [Fintype T] {q : T → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hq : ∀ s t : T, |q s - q t| ≤ L * dist s t) (t₀ : T) (x : X) :
    |mcshaneExt T q L x| ≤ |q t₀| + L * dist x t₀.1 := by
  have hdiff : |mcshaneExt T q L x - q t₀| ≤ L * dist x t₀.1 := by
    rw [← mcshaneExt_eq_on hq t₀, ← Real.dist_eq]
    exact (lipschitzWith_mcshaneExt T q hL).dist_le_mul x t₀.1
  calc |mcshaneExt T q L x|
      = |(mcshaneExt T q L x - q t₀) + q t₀| := by ring_nf
    _ ≤ |mcshaneExt T q L x - q t₀| + |q t₀| := abs_add_le _ _
    _ ≤ L * dist x t₀.1 + |q t₀| := by gcongr
    _ = |q t₀| + L * dist x t₀.1 := add_comm _ _

end McShaneFinite

end Papers.arxiv_1803_03606
