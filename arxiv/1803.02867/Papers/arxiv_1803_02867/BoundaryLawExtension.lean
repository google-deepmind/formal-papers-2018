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

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Papers.arxiv_1803_02867.SubtreeGibbsWeights

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Leaf-Peeling Consistency and Kolmogorov Extension of Boundary-Law Measures

Leaf-peeling recursion for finite-subtree Boltzmann measures, disk restriction consistency
$\mu_\varphi^{(N)}|_{V_m} = \mu_\varphi^{(m)}$ for positive Hammerstein fixed points $\varphi$,
and Kolmogorov projective extension to infinite-volume boundary-law Gibbs measures $\mu_\varphi$
on $\Omega = [0,1]^V$ for Golibjon Botirov and Benedikt Jahnel, *Phase transitions for a model
with uncountable spin space on the Cayley tree: the general case* (`arXiv:1803.02867v1`).

## Main declarations (`Papers.arxiv_1803_02867.*`)

- `subtreeGibbsMeasure_map_restrict₂_insert_leaf`: integrating out a degree-1 leaf vertex of a
  finite subtree under a positive Hammerstein fixed point $\varphi$ preserves the Gibbs marginal.
- `boundaryLawDiskMeasure_map_restrict₂_succ`, `boundaryLawDiskMeasure_map_restrict₂`:
  consistency of $\{\mu_\varphi^{(m)}\}_{m \ge 0}$ under disk restriction.
- `radiusOfFinset`, `boundaryLawProjFamily`, `isProjectiveMeasureFamily_boundaryLawProjFamily`:
  projective family on arbitrary finite subsets $J \subset V$ induced by $\{\mu_\varphi^{(m)}\}$.
- `splittingGibbsMeasureOfBoundaryLaw`, `isProbabilityMeasure_splittingGibbsMeasureOfBoundaryLaw`,
  `splittingGibbsMeasureOfBoundaryLaw_map_diskFinset`,
  `eq_splittingGibbsMeasureOfBoundaryLaw_of_map_diskFinset`: Kolmogorov projective limit
  $\mu_\varphi$ and its disk marginals and uniqueness from disk marginals.

## Source correspondence

In `main.tex` (`arXiv:1803.02867v1`):
- Eq. (2.2), Eq. (2.3), Theorem 3.1: consistency and extension of boundary-law
  marginals to splitting Gibbs measures $\mu_\varphi$.
-/

public section

open MeasureTheory Set Filter SimpleGraph
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_1803_02867

section ProjectivityAndExtension

private noncomputable def insertVolEquiv {k : ℕ} [DecidableEq (CayleyVertex k)]
    {Λ : Finset (CayleyVertex k)} {y : CayleyVertex k} (hy : y ∉ Λ) :
    (↥(insert y Λ) → Spin) ≃ᵐ (Λ → Spin) × Spin :=
  let h_eq : (insert y Λ : Finset (CayleyVertex k)) = Λ ∪ {y} := by
    ext z; simp [Finset.mem_insert]
  ((MeasurableEquiv.piCongrLeft (fun _ : (Λ ∪ {y} : Finset (CayleyVertex k)) ↦ Spin)
    (finsetSubtypeEquiv h_eq)).trans
    (splitVolEquiv (Finset.disjoint_singleton_right.mpr hy))).trans
    ((MeasurableEquiv.refl (Λ → Spin)).prodCongr
      (MeasurableEquiv.piUnique (fun _ : ({y} : Finset (CayleyVertex k)) ↦ Spin)))

private lemma insertVolEquiv_fst {k : ℕ} [DecidableEq (CayleyVertex k)]
    {Λ : Finset (CayleyVertex k)} {y : CayleyVertex k} (hy : y ∉ Λ)
    (σ : ↥(insert y Λ) → Spin) :
    (insertVolEquiv hy σ).1 =
      Finset.restrict₂ (π := fun _ ↦ Spin) (Finset.subset_insert y Λ) σ := by
  funext x
  dsimp [insertVolEquiv]
  change (splitVolEquiv (Finset.disjoint_singleton_right.mpr hy)
    (MeasurableEquiv.piCongrLeft _ (finsetSubtypeEquiv _) σ)).1 x = _
  rw [splitVolEquiv_fst]
  rfl

private lemma insertVolEquiv_snd {k : ℕ} [DecidableEq (CayleyVertex k)]
    {Λ : Finset (CayleyVertex k)} {y : CayleyVertex k} (hy : y ∉ Λ)
    (σ : ↥(insert y Λ) → Spin) :
    (insertVolEquiv hy σ).2 = σ ⟨y, Finset.mem_insert_self y Λ⟩ := by
  dsimp [insertVolEquiv]
  change (MeasurableEquiv.piUnique _
    (splitVolEquiv (Finset.disjoint_singleton_right.mpr hy)
      (MeasurableEquiv.piCongrLeft _ (finsetSubtypeEquiv _) σ)).2) = _
  rw [splitVolEquiv_snd]
  rfl

private lemma measurePreserving_insertVolEquiv {k : ℕ} [DecidableEq (CayleyVertex k)]
    {Λ : Finset (CayleyVertex k)} {y : CayleyVertex k} (hy : y ∉ Λ) :
    MeasurePreserving (insertVolEquiv hy) (volPrior k (insert y Λ))
      ((volPrior k Λ).prod spinPrior) := by
  let h_eq : (insert y Λ : Finset (CayleyVertex k)) = Λ ∪ {y} := by
    ext z; simp [Finset.mem_insert]
  have hmp_y :
      MeasurePreserving (MeasurableEquiv.piUnique (fun _ : ({y} : Finset (CayleyVertex k)) ↦ Spin))
        (volPrior k {y}) spinPrior := by
    rw [volPrior_def]
    exact MeasureTheory.measurePreserving_piUnique _
  exact ((MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ spinPrior)
    (finsetSubtypeEquiv h_eq)).trans
    (measurePreserving_splitVolEquiv (Finset.disjoint_singleton_right.mpr hy))).trans
    ((MeasurePreserving.id (volPrior k Λ)).prod hmp_y)

private lemma internalEdgeFinset_insert_leaf {k : ℕ} [DecidableEq (CayleyVertex k)]
    {Λ : Finset (CayleyVertex k)} {y x₀ : CayleyVertex k} (hy : y ∉ Λ) (hx₀ : x₀ ∈ Λ)
    (hadj : (cayleyTree k).Adj y x₀) (huniq : ∀ z ∈ Λ, (cayleyTree k).Adj y z → z = x₀) :
    internalEdgeFinset k (insert y Λ) =
      insert (x₀, y) (insert (y, x₀) (internalEdgeFinset k Λ)) := by
  ext ⟨a, b⟩
  simp only [mem_internalEdgeFinset_iff, Finset.mem_insert, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, hab⟩
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact False.elim ((cayleyTree k).irrefl hab)
      · exact Or.inr (Or.inl ⟨rfl, huniq b hb' hab⟩)
    · rcases hb with rfl | hb'
      · exact Or.inl ⟨huniq a ha' hab.symm, rfl⟩
      · exact Or.inr (Or.inr ⟨ha', hb', hab⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩)
    · exact ⟨Or.inr hx₀, Or.inl rfl, hadj.symm⟩
    · exact ⟨Or.inl rfl, Or.inr hx₀, hadj⟩
    · exact ⟨Or.inr ha, Or.inr hb, hab⟩

private lemma boundaryExp_insert_leaf {k : ℕ} [DecidableEq (CayleyVertex k)]
    {Λ : Finset (CayleyVertex k)} {y x₀ : CayleyVertex k} (hy : y ∉ Λ) (hx₀ : x₀ ∈ Λ)
    (hadj : (cayleyTree k).Adj y x₀) (huniq : ∀ z ∈ Λ, (cayleyTree k).Adj y z → z = x₀) :
    boundaryExp k (insert y Λ) y = k ∧
      boundaryExp k (insert y Λ) x₀ + 1 = boundaryExp k Λ x₀ ∧
      ∀ z ∈ Λ, z ≠ x₀ → boundaryExp k (insert y Λ) z = boundaryExp k Λ z := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have hfy : (insert y Λ).filter (fun z ↦ (cayleyTree k).Adj y z) = {x₀} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, hyz⟩ ↦ h.elim (fun h0 ↦ False.elim ((cayleyTree k).irrefl (h0 ▸ hyz)))
        (fun hz ↦ huniq z hz hyz), fun h0 ↦ ⟨Or.inr (h0 ▸ hx₀), h0 ▸ hadj⟩⟩
    have hdeg : degIn k (insert y Λ) y = 1 := by
      rw [degIn_eq_card, hfy, Finset.card_singleton]
    rw [boundaryExp_def, hdeg]; omega
  · have hfx₀ :
        (insert y Λ).filter (fun z ↦ (cayleyTree k).Adj x₀ z) =
          insert y (Λ.filter (fun z ↦ (cayleyTree k).Adj x₀ z)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h, hxz⟩ ↦ h.elim Or.inl (fun hz ↦ Or.inr ⟨hz, hxz⟩),
        fun h ↦ h.elim (fun h0 ↦ ⟨Or.inl h0, h0 ▸ hadj.symm⟩)
          (fun ⟨hz, hxz⟩ ↦ ⟨Or.inr hz, hxz⟩)⟩
    have hy_notMem : y ∉ Λ.filter (fun z ↦ (cayleyTree k).Adj x₀ z) := fun h ↦
      hy (Finset.mem_filter.mp h).1
    have hdeg : degIn k (insert y Λ) x₀ = degIn k Λ x₀ + 1 := by
      rw [degIn_eq_card, degIn_eq_card, hfx₀, Finset.card_insert_of_notMem hy_notMem]
    have hlt : degIn k Λ x₀ < k + 1 := by
      have hsub :
          insert y (Λ.filter (fun z ↦ (cayleyTree k).Adj x₀ z)) ⊆
            (cayleyTree k).neighborFinset x₀ := by
        intro z hz; rw [Finset.mem_insert, Finset.mem_filter] at hz; rw [mem_neighborFinset]
        exact hz.elim (fun h0 ↦ h0 ▸ hadj.symm) And.right
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hy_notMem, card_neighborFinset_eq_degree,
        degree_cayleyTree, ← degIn_eq_card] at hcard
      omega
    rw [boundaryExp_def, boundaryExp_def, hdeg]; omega
  · intro z hz hzx₀
    have hfz :
        (insert y Λ).filter (fun w ↦ (cayleyTree k).Adj z w) =
          Λ.filter (fun w ↦ (cayleyTree k).Adj z w) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_insert, and_congr_left_iff]
      intro hzw
      exact ⟨fun h ↦ h.elim (fun h0 ↦ absurd (huniq z hz (h0 ▸ hzw.symm)) hzx₀) id, Or.inr⟩
    have hdeg : degIn k (insert y Λ) z = degIn k Λ z := by
      rw [degIn_eq_card, degIn_eq_card, hfz]
    rw [boundaryExp_def, boundaryExp_def, hdeg]

private lemma subtreeWeight_insert_leaf {k n : ℕ} [DecidableEq (CayleyVertex k)]
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {φ : C(Spin, ℝ)} (hφ_pos : ∀ t : Spin, 0 < φ t)
    {Λ : Finset (CayleyVertex k)} {y x₀ : CayleyVertex k} (hy : y ∉ Λ) (hx₀ : x₀ ∈ Λ)
    (hadj : (cayleyTree k).Adj y x₀) (huniq : ∀ z ∈ Λ, (cayleyTree k).Adj y z → z = x₀)
    (σ : ↥(insert y Λ) → Spin) :
    subtreeWeight k n θ φ (insert y Λ) σ =
      subtreeWeight k n θ φ Λ
          (Finset.restrict₂ (π := fun _ ↦ Spin) (Finset.subset_insert y Λ) σ) *
        ((φ (σ ⟨x₀, Finset.mem_insert_of_mem hx₀⟩))⁻¹ *
          (hammersteinKernel n θ
              (σ ⟨x₀, Finset.mem_insert_of_mem hx₀⟩).1
              (σ ⟨y, Finset.mem_insert_self y Λ⟩).1 *
            (φ (σ ⟨y, Finset.mem_insert_self y Λ⟩)) ^ k)) := by
  have hedge_eq := internalEdgeFinset_insert_leaf hy hx₀ hadj huniq
  have hyx₀_notMem : (y, x₀) ∉ internalEdgeFinset k Λ := fun h ↦
    hy (mem_internalEdgeFinset_iff.mp h).1
  have hx₀y_notMem : (x₀, y) ∉ insert (y, x₀) (internalEdgeFinset k Λ) := by
    rw [Finset.mem_insert, Prod.mk.injEq]
    rintro (⟨rfl, _⟩ | h)
    · exact hy hx₀
    · exact hy (mem_internalEdgeFinset_iff.mp h).2.1
  let fEdge : CayleyVertex k × CayleyVertex k → ℝ := fun e ↦
    if he : e.1 ∈ insert y Λ ∧ e.2 ∈ insert y Λ then
      Real.exp ((1 / 2 : ℝ) * interactionPotential n θ (σ ⟨e.1, he.1⟩) (σ ⟨e.2, he.2⟩))
    else 1
  have hprod_edge :
      (∏ e ∈ (internalEdgeFinset k (insert y Λ)).attach,
          Real.exp ((1 / 2 : ℝ) * interactionPotential n θ
            (σ ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
            (σ ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩))) =
        hammersteinKernel n θ
          (σ ⟨x₀, Finset.mem_insert_of_mem hx₀⟩).1
          (σ ⟨y, Finset.mem_insert_self y Λ⟩).1 *
        ∏ e ∈ (internalEdgeFinset k Λ).attach,
          Real.exp ((1 / 2 : ℝ) * interactionPotential n θ
            (Finset.restrict₂ (π := fun _ ↦ Spin) (Finset.subset_insert y Λ) σ
              ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
            (Finset.restrict₂ (π := fun _ ↦ Spin) (Finset.subset_insert y Λ) σ
              ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩)) := by
    have h_att1 :
        (∏ e ∈ (internalEdgeFinset k (insert y Λ)).attach,
            Real.exp ((1 / 2 : ℝ) * interactionPotential n θ
              (σ ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
              (σ ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩))) =
          ∏ e ∈ internalEdgeFinset k (insert y Λ), fEdge e := by
      rw [← Finset.prod_attach (internalEdgeFinset k (insert y Λ)) fEdge]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      have h1 := (mem_internalEdgeFinset_iff.mp e.2).1
      have h2 := (mem_internalEdgeFinset_iff.mp e.2).2.1
      simp only [fEdge, h1, h2, and_self, ↓reduceDIte]
    rw [h_att1, hedge_eq, Finset.prod_insert hx₀y_notMem, Finset.prod_insert hyx₀_notMem,
      ← Finset.prod_attach (internalEdgeFinset k Λ) fEdge]
    have hx₀_mem : x₀ ∈ insert y Λ := Finset.mem_insert_of_mem hx₀
    have hy_mem : y ∈ insert y Λ := Finset.mem_insert_self y Λ
    have hpair : fEdge (x₀, y) * fEdge (y, x₀) =
        hammersteinKernel n θ (σ ⟨x₀, hx₀_mem⟩).1 (σ ⟨y, hy_mem⟩).1 := by
      simp only [fEdge, hx₀_mem, hy_mem, and_self, ↓reduceDIte, ← Real.exp_add]
      have hsymm :
          interactionPotential n θ (σ ⟨y, hy_mem⟩) (σ ⟨x₀, hx₀_mem⟩) =
          interactionPotential n θ (σ ⟨x₀, hx₀_mem⟩) (σ ⟨y, hy_mem⟩) := by
        simp only [interactionPotential_def]; ring_nf
      rw [hsymm, ← add_mul]; norm_num; exact exp_interactionPotential n hθ0 hθ1 _ _
    rw [← mul_assoc, hpair]
    congr 1; refine Finset.prod_congr rfl fun e _ ↦ ?_
    have h1 := Finset.mem_insert_of_mem (b := y) (mem_internalEdgeFinset_iff.mp e.2).1
    have h2 := Finset.mem_insert_of_mem (b := y) (mem_internalEdgeFinset_iff.mp e.2).2.1
    simp only [fEdge, h1, h2, and_self, ↓reduceDIte, Finset.restrict₂]
  obtain ⟨hby, hbx₀, hbz⟩ := boundaryExp_insert_leaf hy hx₀ hadj huniq
  let fVert : CayleyVertex k → ℝ := fun z ↦
    if hz : z ∈ insert y Λ then (φ (σ ⟨z, hz⟩)) ^ boundaryExp k (insert y Λ) z else 1
  have hprod_vert :
      (∏ z ∈ (insert y Λ).attach, (φ (σ z)) ^ boundaryExp k (insert y Λ) z.1) =
        (φ (σ ⟨y, Finset.mem_insert_self y Λ⟩)) ^ k *
          (φ (σ ⟨x₀, Finset.mem_insert_of_mem hx₀⟩))⁻¹ *
        ∏ z ∈ Λ.attach,
          (φ (Finset.restrict₂ (π := fun _ ↦ Spin) (Finset.subset_insert y Λ) σ z)) ^
            boundaryExp k Λ z.1 := by
    have h_att_v :
        (∏ z ∈ (insert y Λ).attach, (φ (σ z)) ^ boundaryExp k (insert y Λ) z.1) =
          ∏ z ∈ insert y Λ, fVert z := by
      rw [← Finset.prod_attach (insert y Λ) fVert]
      exact Finset.prod_congr rfl fun z _ ↦ by simp only [fVert, z.2, ↓reduceDIte]
    rw [h_att_v, Finset.prod_insert hy, ← Finset.mul_prod_erase Λ fVert hx₀,
      ← Finset.mul_prod_erase Λ.attach
        (fun z ↦ (φ (Finset.restrict₂ (π := fun _ ↦ Spin) (Finset.subset_insert y Λ) σ z)) ^
          boundaryExp k Λ z.1)
        (Finset.mem_attach Λ ⟨x₀, hx₀⟩)]
    have hy_mem : y ∈ insert y Λ := Finset.mem_insert_self y Λ
    have hx₀_mem : x₀ ∈ insert y Λ := Finset.mem_insert_of_mem hx₀
    have hfy : fVert y = (φ (σ ⟨y, hy_mem⟩)) ^ k := by simp only [fVert, hy_mem, ↓reduceDIte, hby]
    have hfx₀ :
        fVert x₀ =
          (φ (σ ⟨x₀, hx₀_mem⟩))⁻¹ * (φ (σ ⟨x₀, hx₀_mem⟩)) ^ boundaryExp k Λ x₀ := by
      simp only [fVert, hx₀_mem, ↓reduceDIte]; rw [← hbx₀, pow_succ']
      have hne : φ (σ ⟨x₀, hx₀_mem⟩) ≠ 0 := (hφ_pos _).ne'; field_simp
    rw [hfy, hfx₀]
    have hrest :
        (∏ z ∈ Λ.erase x₀, fVert z) =
          ∏ z ∈ Λ.attach.erase ⟨x₀, hx₀⟩,
            (φ (Finset.restrict₂ (π := fun _ ↦ Spin) (Finset.subset_insert y Λ) σ z)) ^
              boundaryExp k Λ z.1 := by
      rw [← Finset.prod_attach (Λ.erase x₀) fVert]
      refine Finset.prod_bij (fun z _ ↦ (⟨z.1, Finset.mem_of_mem_erase z.2⟩ : Λ))
        ?_ ?_ ?_ ?_
      · intro z _; exact Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp z.2).1 (congrArg Subtype.val h),
            Finset.mem_attach Λ _⟩
      · intro z₁ _ z₂ _ h; ext; exact congrArg (fun u : Λ ↦ u.1) h
      · intro w hw
        have hwx₀ : w.1 ≠ x₀ := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
        exact ⟨⟨w.1, Finset.mem_erase.mpr ⟨hwx₀, w.2⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
      · intro z _
        have hz_mem : z.1 ∈ Λ := Finset.mem_of_mem_erase z.2
        have hz_ins : z.1 ∈ insert y Λ := Finset.mem_insert_of_mem hz_mem
        simp only [fVert, hz_ins, ↓reduceDIte, hbz z.1 hz_mem (Finset.mem_erase.mp z.2).1,
          Finset.restrict₂]
    rw [hrest]; dsimp only [Finset.restrict₂]; ring
  rw [subtreeWeight_def, subtreeWeight_def, hprod_edge, hprod_vert]; ring

/-- Single-leaf peel theorem: if $y \notin \Lambda$ attaches to a unique neighbor $x_0 \in \Lambda$
and $\varphi \in C^+[0,1]$ is a positive fixed point of $H_k$, then integrating out $\sigma(y)$
preserves the partition function and pushes `subtreeGibbsMeasure` on `insert y Λ` forward to
`subtreeGibbsMeasure` on `Λ`. -/
theorem subtreeGibbsMeasure_map_restrict₂_insert_leaf {k n : ℕ} [DecidableEq (CayleyVertex k)]
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {φ : C(Spin, ℝ)}
    (hφ : IsPositiveHammersteinFixedPoint k n θ φ) {Λ : Finset (CayleyVertex k)}
    {y x₀ : CayleyVertex k} (hy : y ∉ Λ) (hx₀ : x₀ ∈ Λ) (hadj : (cayleyTree k).Adj y x₀)
    (huniq : ∀ z ∈ Λ, (cayleyTree k).Adj y z → z = x₀) :
    subtreePartition k n θ φ (insert y Λ) = subtreePartition k n θ φ Λ ∧
      (subtreeGibbsMeasure k n θ φ (insert y Λ)).map
        (Finset.restrict₂ (π := fun _ ↦ Spin) (Finset.subset_insert y Λ)) =
        subtreeGibbsMeasure k n θ φ Λ := by
  obtain ⟨hφ_pos, hφ_fix⟩ := (isPositiveHammersteinFixedPoint_iff k n θ φ).mp hφ
  let e := insertVolEquiv hy
  have hmp : MeasurePreserving e (volPrior k (insert y Λ)) ((volPrior k Λ).prod spinPrior) :=
    measurePreserving_insertVolEquiv hy
  let x₀' : Λ := ⟨x₀, hx₀⟩
  have hweight_pair :
      ∀ p : (Λ → Spin) × Spin,
        subtreeWeight k n θ φ (insert y Λ) (e.symm p) =
          (subtreeWeight k n θ φ Λ p.1 * (φ (p.1 x₀'))⁻¹) *
            (hammersteinKernel n θ (p.1 x₀').1 p.2.1 * (φ p.2) ^ k) := by
    intro p
    rw [subtreeWeight_insert_leaf hθ0 hθ1 hφ_pos hy hx₀ hadj huniq]
    have h1 : Finset.restrict₂ (π := fun _ ↦ Spin) (Finset.subset_insert y Λ) (e.symm p) = p.1 := by
      rw [← insertVolEquiv_fst hy (e.symm p), e.apply_symm_apply]
    have h2 : e.symm p ⟨x₀, Finset.mem_insert_of_mem hx₀⟩ = p.1 x₀' := congrFun h1 x₀'
    have h3 : e.symm p ⟨y, Finset.mem_insert_self y Λ⟩ = p.2 := by
      rw [← insertVolEquiv_snd hy (e.symm p), e.apply_symm_apply]
    rw [h1, h2, h3]; ring
  have hinner :
      ∀ σ_Λ : Λ → Spin,
        (∫ u : Spin, subtreeWeight k n θ φ (insert y Λ) (e.symm (σ_Λ, u)) ∂spinPrior) =
          subtreeWeight k n θ φ Λ σ_Λ := by
    intro σ_Λ
    simp_rw [hweight_pair (σ_Λ, _), integral_const_mul, ← hammersteinOp_apply, hφ_fix]
    have hne : φ (σ_Λ x₀') ≠ 0 := (hφ_pos (σ_Λ x₀')).ne'; field_simp
  have hint_prod :
      Integrable (fun p : (Λ → Spin) × Spin ↦ subtreeWeight k n θ φ (insert y Λ) (e.symm p))
        ((volPrior k Λ).prod spinPrior) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (integrable_subtreeWeight k n hθ0 hθ1 φ (insert y Λ))
  have hZ : subtreePartition k n θ φ (insert y Λ) = subtreePartition k n θ φ Λ := by
    rw [subtreePartition_def, subtreePartition_def,
      ← hmp.symm.integral_comp' (subtreeWeight k n θ φ (insert y Λ)),
      MeasureTheory.integral_prod _ hint_prod]
    simp_rw [hinner]
  refine ⟨hZ, ?_⟩
  ext S hS
  have hmeas_res :
      Measurable (Finset.restrict₂ (π := fun _ ↦ Spin) (Finset.subset_insert y Λ)) :=
    Finset.measurable_restrict₂ _
  rw [Measure.map_apply hmeas_res hS, subtreeGibbsMeasure_def, subtreeGibbsMeasure_def,
    MeasureTheory.gibbsMeasure_apply' _ _ _ (hS.preimage hmeas_res),
    MeasureTheory.gibbsMeasure_apply' _ _ _ hS,
    gibbsPartition_subtreeGibbsMeasure hφ_pos, gibbsPartition_subtreeGibbsMeasure hφ_pos, hZ]
  have hpre :
      (Finset.restrict₂ (π := fun _ ↦ Spin) (Finset.subset_insert y Λ)) ⁻¹' S =
        e ⁻¹' (S ×ˢ Set.univ) := by
    ext σ
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    change Finset.restrict₂ (π := fun _ ↦ Spin) (Finset.subset_insert y Λ) σ ∈ S ↔
      (insertVolEquiv hy σ).1 ∈ S
    rw [insertVolEquiv_fst]
  have hdens_meas :
      Measurable fun p : (Λ → Spin) × Spin ↦
        ENNReal.ofReal
          (Real.exp (-(1 * -Real.log (subtreeWeight k n θ φ (insert y Λ) (e.symm p)))) /
            subtreePartition k n θ φ Λ) :=
    ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp
        ((measurable_const.mul ((Real.measurable_log.comp
          ((continuous_subtreeWeight k n hθ0 hθ1 φ (insert y Λ)).measurable.comp
            e.symm.measurable)).neg)).neg)).div_const _)
  rw [hpre]
  have hmap_lint :
      (∫⁻ σ in e ⁻¹' (S ×ˢ Set.univ),
          ENNReal.ofReal
            (Real.exp (-(1 * -Real.log (subtreeWeight k n θ φ (insert y Λ) σ))) /
              subtreePartition k n θ φ Λ) ∂volPrior k (insert y Λ)) =
        ∫⁻ p in S ×ˢ Set.univ,
          ENNReal.ofReal
            (Real.exp (-(1 * -Real.log (subtreeWeight k n θ φ (insert y Λ) (e.symm p)))) /
              subtreePartition k n θ φ Λ) ∂((volPrior k Λ).prod spinPrior) := by
    rw [← hmp.map_eq, MeasureTheory.setLIntegral_map (hS.prod MeasurableSet.univ) hdens_meas
      e.measurable]
    refine setLIntegral_congr_fun ((hS.prod MeasurableSet.univ).preimage e.measurable)
      fun σ _ ↦ ?_
    simp only [e.symm_apply_apply]
  rw [hmap_lint, ← MeasureTheory.Measure.prod_restrict, Measure.restrict_univ,
    MeasureTheory.lintegral_prod _ hdens_meas.aemeasurable]
  refine setLIntegral_congr_fun hS fun σ_Λ _ ↦ ?_
  have hZ_pos : 0 < subtreePartition k n θ φ Λ := subtreePartition_pos hθ0 hθ1 hφ_pos k Λ
  have h_ae :
      (fun u : Spin ↦
        ENNReal.ofReal
          (Real.exp
              (-(1 * -Real.log (subtreeWeight k n θ φ (insert y Λ) (e.symm (σ_Λ, u))))) /
            subtreePartition k n θ φ Λ)) =
      fun u : Spin ↦
        ENNReal.ofReal (subtreeWeight k n θ φ (insert y Λ) (e.symm (σ_Λ, u)) /
          subtreePartition k n θ φ Λ) := by funext u; rw [exp_neg_log_subtreeWeight hφ_pos]
  have hint_slice :
      Integrable (fun u : Spin ↦
        subtreeWeight k n θ φ (insert y Λ) (e.symm (σ_Λ, u)) / subtreePartition k n θ φ Λ)
        spinPrior := by
    have hfun : (fun u : Spin ↦
        subtreeWeight k n θ φ (insert y Λ) (e.symm (σ_Λ, u)) / subtreePartition k n θ φ Λ) =
        fun u : Spin ↦
          ((subtreeWeight k n θ φ Λ σ_Λ * (φ (σ_Λ x₀'))⁻¹) *
            (hammersteinKernel n θ (σ_Λ x₀').1 u.1 * (φ u) ^ k)) /
              subtreePartition k n θ φ Λ := by
      funext u; rw [hweight_pair (σ_Λ, u)]
    rw [hfun]
    have hcont : Continuous fun u : Spin ↦
        ((subtreeWeight k n θ φ Λ σ_Λ * (φ (σ_Λ x₀'))⁻¹) *
          (hammersteinKernel n θ (σ_Λ x₀').1 u.1 * (φ u) ^ k)) /
            subtreePartition k n θ φ Λ := by
      have h1 : Continuous fun u : Spin ↦
          (4 : ℝ) * (((σ_Λ x₀') : ℝ) - 1 / 2) * ((u : ℝ) - 1 / 2) :=
        continuous_const.mul (continuous_subtype_val.sub continuous_const)
      exact (continuous_const.mul
        ((continuous_const.add (continuous_const.mul ((continuous_oddRoot n).comp h1))).mul
          (φ.continuous.pow k))).div_const _
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [h_ae, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_slice
    (.of_forall fun u ↦ div_nonneg (subtreeWeight_pos hφ_pos _ _ _).le hZ_pos.le),
    integral_div, hinner, exp_neg_log_subtreeWeight hφ_pos]

private lemma exists_unique_parent_in_diskFinset {k m : ℕ} {y : CayleyVertex k}
    (hy : (cayleyTree k).dist (rootVertex k) y = m + 1) :
    ∃ x₀ ∈ diskFinset k m, (cayleyTree k).Adj y x₀ ∧
      ∀ z ∈ diskFinset k (m + 1), (cayleyTree k).Adj y z → z = x₀ := by
  have hy_ne : y ≠ rootVertex k := fun h0 ↦ by rw [h0, SimpleGraph.dist_self] at hy; omega
  obtain ⟨x₀, ⟨hadj_yx₀, hx₀_lt⟩, hx₀_uniq⟩ :=
    SimpleGraph.existsUnique_adj_wordLen_lt_of_ne_one (α := Fin (k + 1)) hy_ne
  rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hx₀_lt
  refine ⟨x₀, (mem_diskFinset_iff k _ _).mpr (by omega), hadj_yx₀, fun z hz hadj_yz ↦ ?_⟩
  rw [mem_diskFinset_iff k _ _] at hz
  rcases SimpleGraph.adj_involutionCayleyTree_wordLen_cases (α := Fin (k + 1)) hadj_yz with
    hup | hdown
  · rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hup; omega
  · rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hdown
    rw [dist_rootVertex_eq_wordLen, dist_rootVertex_eq_wordLen] at hdown
    exact hx₀_uniq z ⟨hadj_yz, by omega⟩

/-- One-step consistency $\mu_\varphi^{(m+1)}|_{V_m} = \mu_\varphi^{(m)}$ of the boundary-law
disk marginals for any positive fixed point $\varphi \in C^+[0,1]$ of $H_k$. -/
theorem boundaryLawDiskMeasure_map_restrict₂_succ {k n : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {φ : C(Spin, ℝ)} (hφ : IsPositiveHammersteinFixedPoint k n θ φ) (m : ℕ) :
    (boundaryLawDiskMeasure k n θ φ (m + 1)).map
      (Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k (Nat.le_succ m))) =
      boundaryLawDiskMeasure k n θ φ m := by
  classical
  obtain ⟨hφ_pos, _⟩ := (isPositiveHammersteinFixedPoint_iff k n θ φ).mp hφ
  rw [boundaryLawDiskMeasure_eq_subtreeGibbsMeasure hφ_pos k (m + 1),
    boundaryLawDiskMeasure_eq_subtreeGibbsMeasure hφ_pos k m]
  have hstep :
      ∀ (D : Finset (CayleyVertex k)) (hD_sub : D ⊆ diskFinset k (m + 1) \ diskFinset k m),
        (subtreeGibbsMeasure k n θ φ (diskFinset k m ∪ D)).map
          (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.subset_union_left) =
          subtreeGibbsMeasure k n θ φ (diskFinset k m) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      exact subtreeGibbsMeasure_map_restrict₂_self_of_eq Finset.subset_union_left
        (Finset.union_empty _)
    | @insert y D hyD ih =>
      intro hsub
      have hy_sdiff := hsub (Finset.mem_insert_self y D)
      rw [Finset.mem_sdiff, mem_diskFinset_iff, mem_diskFinset_iff] at hy_sdiff
      obtain ⟨x₀, hx₀_disk, hadj_yx₀, huniq_disk⟩ :=
        exists_unique_parent_in_diskFinset (by omega : (cayleyTree k).dist (rootVertex k) y = m + 1)
      have hy_notMem : y ∉ diskFinset k m ∪ D := by
        rw [Finset.mem_union]; rintro (h1 | h2)
        · rw [mem_diskFinset_iff] at h1; omega
        · exact hyD h2
      have hsub_union : diskFinset k m ∪ D ⊆ diskFinset k (m + 1) := by
        intro z hz; rw [Finset.mem_union] at hz
        rcases hz with h1 | h2
        · exact diskFinset_mono k (Nat.le_succ m) h1
        · exact (Finset.mem_sdiff.mp (hsub (Finset.mem_insert_of_mem h2))).1
      have hpeel :=
        (subtreeGibbsMeasure_map_restrict₂_insert_leaf hθ0 hθ1 hφ hy_notMem
          (Finset.mem_union_left D hx₀_disk) hadj_yx₀
          (fun z hz hadj ↦ huniq_disk z (hsub_union hz) hadj)).2
      have hU_eq : insert y (diskFinset k m ∪ D) = diskFinset k m ∪ insert y D :=
        (Finset.union_insert _ _ _).symm
      have hpeel' :
          (subtreeGibbsMeasure k n θ φ (diskFinset k m ∪ insert y D)).map
            (Finset.restrict₂ (π := fun _ ↦ Spin)
              (hU_eq ▸ Finset.subset_insert y (diskFinset k m ∪ D))) =
            subtreeGibbsMeasure k n θ φ (diskFinset k m ∪ D) :=
        (subtreeGibbsMeasure_map_restrict₂_eq_of_eq
          (Finset.subset_insert y (diskFinset k m ∪ D)) hU_eq).trans hpeel
      have hcomp :
          Finset.restrict₂ (π := fun _ ↦ Spin)
              (Finset.subset_union_left : diskFinset k m ⊆ diskFinset k m ∪ insert y D) =
            (Finset.restrict₂ (π := fun _ ↦ Spin)
              (Finset.subset_union_left : diskFinset k m ⊆ diskFinset k m ∪ D)) ∘
              (Finset.restrict₂ (π := fun _ ↦ Spin)
                (hU_eq ▸ Finset.subset_insert y (diskFinset k m ∪ D))) := by
        funext σ x; rfl
      rw [hcomp, ← Measure.map_map]
      · rw [hpeel', ih (fun z hz ↦ hsub (Finset.mem_insert_of_mem hz))]
      · exact Finset.measurable_restrict₂ _
      · exact Finset.measurable_restrict₂ _
  have hfull := hstep (diskFinset k (m + 1) \ diskFinset k m) (Finset.Subset.refl _)
  have hU_eq : diskFinset k m ∪ (diskFinset k (m + 1) \ diskFinset k m) = diskFinset k (m + 1) :=
    Finset.union_sdiff_of_subset (diskFinset_mono k (Nat.le_succ m))
  exact (subtreeGibbsMeasure_map_restrict₂_eq_of_eq Finset.subset_union_left hU_eq).trans hfull

/-- Multi-step consistency $\mu_\varphi^{(N)}|_{V_m} = \mu_\varphi^{(m)}$ for all $m \le N$. -/
theorem boundaryLawDiskMeasure_map_restrict₂ {k n : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {φ : C(Spin, ℝ)} (hφ : IsPositiveHammersteinFixedPoint k n θ φ) {m N : ℕ} (hmN : m ≤ N) :
    (boundaryLawDiskMeasure k n θ φ N).map
      (Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k hmN)) =
      boundaryLawDiskMeasure k n θ φ m := by
  induction hmN with
  | refl =>
    have hres :
        Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k (le_refl m)) = id := by
      funext σ x; rfl
    rw [hres, Measure.map_id]
  | @step N' hmN' ih =>
    have hcomp :
        Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k (Nat.le_succ_of_le hmN')) =
          (Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k hmN')) ∘
            (Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k (Nat.le_succ N'))) := by
      funext σ x; rfl
    rw [hcomp, ← Measure.map_map]
    · rw [boundaryLawDiskMeasure_map_restrict₂_succ hθ0 hθ1 hφ N', ih]
    · exact Finset.measurable_restrict₂ _
    · exact Finset.measurable_restrict₂ _

/-- Maximum graph distance from the root `rootVertex k` over a finite vertex set `J`. -/
@[expose] noncomputable def radiusOfFinset (k : ℕ) (J : Finset (CayleyVertex k)) : ℕ :=
  J.sup fun x ↦ (cayleyTree k).dist (rootVertex k) x

/-- Definitional unfolding of `radiusOfFinset`. -/
theorem radiusOfFinset_def (k : ℕ) (J : Finset (CayleyVertex k)) :
    radiusOfFinset k J = J.sup fun x ↦ (cayleyTree k).dist (rootVertex k) x := rfl

/-- Every finite set `J` is contained in the disk `diskFinset k (radiusOfFinset k J)`. -/
theorem subset_diskFinset_radiusOfFinset (k : ℕ) (J : Finset (CayleyVertex k)) :
    J ⊆ diskFinset k (radiusOfFinset k J) := fun _ hx ↦
  (mem_diskFinset_iff k _ _).mpr
    (Finset.le_sup (f := fun z ↦ (cayleyTree k).dist (rootVertex k) z) hx)

/-- Projective marginal family on arbitrary finite subsets $J \subset V$ obtained by restricting
`boundaryLawDiskMeasure` from the enclosing disk `diskFinset k (radiusOfFinset k J)`. -/
@[expose] noncomputable def boundaryLawProjFamily (k n : ℕ) (θ : ℝ) (φ : C(Spin, ℝ))
    (J : Finset (CayleyVertex k)) : Measure (J → Spin) :=
  (boundaryLawDiskMeasure k n θ φ (radiusOfFinset k J)).map
    (Finset.restrict₂ (π := fun _ ↦ Spin) (subset_diskFinset_radiusOfFinset k J))

/-- Definitional unfolding of `boundaryLawProjFamily`. -/
theorem boundaryLawProjFamily_def (k n : ℕ) (θ : ℝ) (φ : C(Spin, ℝ))
    (J : Finset (CayleyVertex k)) :
    boundaryLawProjFamily k n θ φ J =
      (boundaryLawDiskMeasure k n θ φ (radiusOfFinset k J)).map
        (Finset.restrict₂ (π := fun _ ↦ Spin) (subset_diskFinset_radiusOfFinset k J)) := rfl

/-- Each marginal `boundaryLawProjFamily k n θ φ J` is a probability measure whenever
$0 \le \theta < 1$ and $\varphi > 0$. -/
theorem isProbabilityMeasure_boundaryLawProjFamily {k n : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {φ : C(Spin, ℝ)} (hφ_pos : ∀ t : Spin, 0 < φ t)
    (J : Finset (CayleyVertex k)) :
    IsProbabilityMeasure (boundaryLawProjFamily k n θ φ J) := by
  have := isProbabilityMeasure_boundaryLawDiskMeasure (n := n) hθ0 hθ1 hφ_pos k
    (radiusOfFinset k J)
  rw [boundaryLawProjFamily_def]
  exact (Measure.isProbabilityMeasure_map_iff (Finset.measurable_restrict₂ _).aemeasurable).mpr
    inferInstance

/-- The boundary-law marginals `boundaryLawProjFamily k n θ φ` form a projective family of
measures over finite subsets of `CayleyVertex k` whenever $\varphi$ is a positive fixed point of
$H_k$. -/
theorem isProjectiveMeasureFamily_boundaryLawProjFamily {k n : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {φ : C(Spin, ℝ)}
    (hφ : IsPositiveHammersteinFixedPoint k n θ φ) :
    MeasureTheory.IsProjectiveMeasureFamily (α := fun _ : CayleyVertex k ↦ Spin)
      (boundaryLawProjFamily k n θ φ) := by
  intro J I hJI
  let rJ := radiusOfFinset k J
  let rI := radiusOfFinset k I
  have hmJI : Measurable (Finset.restrict₂ (π := fun _ ↦ Spin) hJI) :=
    Finset.measurable_restrict₂ _
  have hmJ :
      Measurable (Finset.restrict₂ (π := fun _ ↦ Spin) (subset_diskFinset_radiusOfFinset k J)) :=
    Finset.measurable_restrict₂ _
  have hmMaxJ :
      Measurable (Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k (le_max_left rJ rI))) :=
    Finset.measurable_restrict₂ _
  have hmI :
      Measurable (Finset.restrict₂ (π := fun _ ↦ Spin) (subset_diskFinset_radiusOfFinset k I)) :=
    Finset.measurable_restrict₂ _
  have hmMaxI :
      Measurable (Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k (le_max_right rJ rI))) :=
    Finset.measurable_restrict₂ _
  have hL :
      (boundaryLawProjFamily k n θ φ J).map (Finset.restrict₂ (π := fun _ ↦ Spin) hJI) =
        (boundaryLawDiskMeasure k n θ φ (max rJ rI)).map
          (Finset.restrict₂ (π := fun _ ↦ Spin) hJI ∘
            (Finset.restrict₂ (π := fun _ ↦ Spin) (subset_diskFinset_radiusOfFinset k J) ∘
              Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k (le_max_left rJ rI)))) := by
    rw [boundaryLawProjFamily_def,
      ← boundaryLawDiskMeasure_map_restrict₂ hθ0 hθ1 hφ (le_max_left rJ rI),
      Measure.map_map hmJ hmMaxJ, Measure.map_map hmJI (hmJ.comp hmMaxJ)]
  have hR :
      boundaryLawProjFamily k n θ φ I =
        (boundaryLawDiskMeasure k n θ φ (max rJ rI)).map
          (Finset.restrict₂ (π := fun _ ↦ Spin) (subset_diskFinset_radiusOfFinset k I) ∘
            Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k (le_max_right rJ rI))) := by
    rw [boundaryLawProjFamily_def,
      ← boundaryLawDiskMeasure_map_restrict₂ hθ0 hθ1 hφ (le_max_right rJ rI),
      Measure.map_map hmI hmMaxI]
  rw [hL, hR]
  congr 1

/-- The infinite-volume translation-invariant splitting Gibbs measure $\mu_\varphi$ on
$\Omega = [0,1]^V$ associated with a positive Hammerstein fixed point $\varphi \in C^+[0,1]$,
constructed as the Kolmogorov projective limit of the boundary-law disk marginals. -/
@[expose] noncomputable def splittingGibbsMeasureOfBoundaryLaw (k n : ℕ) (θ : ℝ)
    (φ : C(Spin, ℝ)) : Measure (Config k) := by
  classical
  exact if h : 0 ≤ θ ∧ θ < 1 ∧ IsPositiveHammersteinFixedPoint k n θ φ then
    have : ∀ J : Finset (CayleyVertex k),
        IsProbabilityMeasure (boundaryLawProjFamily k n θ φ J) := fun J ↦
      isProbabilityMeasure_boundaryLawProjFamily h.1 h.2.1
        ((isPositiveHammersteinFixedPoint_iff k n θ φ).mp h.2.2).1 J
    MeasureTheory.projectiveLimitExtension (boundaryLawProjFamily k n θ φ)
      (isProjectiveMeasureFamily_boundaryLawProjFamily h.1 h.2.1 h.2.2)
  else 0

/-- `splittingGibbsMeasureOfBoundaryLaw k n θ φ` is a probability measure whenever
$0 \le \theta < 1$ and $\varphi \in C^+[0,1]$ satisfies $H_k \varphi = \varphi$. -/
theorem isProbabilityMeasure_splittingGibbsMeasureOfBoundaryLaw {k n : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {φ : C(Spin, ℝ)}
    (hφ : IsPositiveHammersteinFixedPoint k n θ φ) :
    IsProbabilityMeasure (splittingGibbsMeasureOfBoundaryLaw k n θ φ) := by
  classical
  have hcond : 0 ≤ θ ∧ θ < 1 ∧ IsPositiveHammersteinFixedPoint k n θ φ := ⟨hθ0, hθ1, hφ⟩
  have hprob : ∀ J : Finset (CayleyVertex k),
      IsProbabilityMeasure (boundaryLawProjFamily k n θ φ J) := fun J ↦
    isProbabilityMeasure_boundaryLawProjFamily hθ0 hθ1
      ((isPositiveHammersteinFixedPoint_iff k n θ φ).mp hφ).1 J
  refine ⟨?_⟩
  rw [splittingGibbsMeasureOfBoundaryLaw, dite_eq_left hcond, MeasureTheory.projectiveLimit_univ]
  exact @measure_univ _ _ _ (hprob ∅)

/-- Pushing `splittingGibbsMeasureOfBoundaryLaw k n θ φ` forward along `(diskFinset k m).restrict`
recovers `boundaryLawDiskMeasure k n θ φ m`. -/
theorem splittingGibbsMeasureOfBoundaryLaw_map_diskFinset {k n : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {φ : C(Spin, ℝ)}
    (hφ : IsPositiveHammersteinFixedPoint k n θ φ) (m : ℕ) :
    (splittingGibbsMeasureOfBoundaryLaw k n θ φ).map (diskFinset k m).restrict =
      boundaryLawDiskMeasure k n θ φ m := by
  classical
  have hcond : 0 ≤ θ ∧ θ < 1 ∧ IsPositiveHammersteinFixedPoint k n θ φ := ⟨hθ0, hθ1, hφ⟩
  have hm1 : Measurable (Finset.restrict₂ (π := fun _ ↦ Spin)
      (subset_diskFinset_radiusOfFinset k (diskFinset k m))) := Finset.measurable_restrict₂ _
  have hm2 : Measurable (Finset.restrict₂ (π := fun _ ↦ Spin)
      (diskFinset_mono k (le_max_right m (radiusOfFinset k (diskFinset k m))))) :=
    Finset.measurable_restrict₂ _
  rw [splittingGibbsMeasureOfBoundaryLaw, dite_eq_left hcond,
    MeasureTheory.map_restrict_projectiveLimit, boundaryLawProjFamily_def,
    ← boundaryLawDiskMeasure_map_restrict₂ hθ0 hθ1 hφ (le_max_right m _),
    Measure.map_map hm1 hm2]
  have hcomp :
      (Finset.restrict₂ (π := fun _ ↦ Spin)
          (subset_diskFinset_radiusOfFinset k (diskFinset k m))) ∘
        (Finset.restrict₂ (π := fun _ ↦ Spin)
          (diskFinset_mono k (le_max_right m (radiusOfFinset k (diskFinset k m))))) =
        Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k (le_max_left m _)) := by
    funext σ x; rfl
  rw [hcomp, boundaryLawDiskMeasure_map_restrict₂ hθ0 hθ1 hφ (le_max_left m _)]

/-- Uniqueness identification: any probability measure `μ` on `Config k` whose disk marginals
agree with `boundaryLawDiskMeasure k n θ φ m` for every `m` equals
`splittingGibbsMeasureOfBoundaryLaw k n θ φ`. -/
theorem eq_splittingGibbsMeasureOfBoundaryLaw_of_map_diskFinset {k n : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {φ : C(Spin, ℝ)}
    (hφ : IsPositiveHammersteinFixedPoint k n θ φ) {μ : Measure (Config k)}
    (hdisk : ∀ m : ℕ, μ.map (diskFinset k m).restrict = boundaryLawDiskMeasure k n θ φ m) :
    μ = splittingGibbsMeasureOfBoundaryLaw k n θ φ := by
  classical
  obtain ⟨hφ_pos, _⟩ := (isPositiveHammersteinFixedPoint_iff k n θ φ).mp hφ
  have : ∀ J : Finset (CayleyVertex k),
      IsProbabilityMeasure (boundaryLawProjFamily k n θ φ J) := fun J ↦
    isProbabilityMeasure_boundaryLawProjFamily hθ0 hθ1 hφ_pos J
  have hproj : MeasureTheory.IsProjectiveLimit μ (boundaryLawProjFamily k n θ φ) := by
    intro J
    let m := radiusOfFinset k J
    have hJm : J ⊆ diskFinset k m := subset_diskFinset_radiusOfFinset k J
    rw [← Finset.restrict₂_comp_restrict (π := fun _ ↦ Spin) hJm,
      ← Measure.map_map (Finset.measurable_restrict₂ _) (Finset.measurable_restrict _),
      hdisk m, boundaryLawProjFamily_def]
  have hcond : 0 ≤ θ ∧ θ < 1 ∧ IsPositiveHammersteinFixedPoint k n θ φ := ⟨hθ0, hθ1, hφ⟩
  rw [splittingGibbsMeasureOfBoundaryLaw, dite_eq_left hcond]
  exact MeasureTheory.projectiveLimit_eq_of_isProjectiveLimit
    (isProjectiveMeasureFamily_boundaryLawProjFamily hθ0 hθ1 hφ) hproj

end ProjectivityAndExtension

end Papers.arxiv_1803_02867
