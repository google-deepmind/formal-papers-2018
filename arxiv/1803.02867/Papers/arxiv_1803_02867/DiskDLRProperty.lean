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

public import Papers.arxiv_1803_02867.BoundaryLawExtension

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.PiSystem
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Finite-Volume Disk DLR Property of Boundary-Law Measures

Verification under standard Lean axioms that the Kolmogorov projective limit measure
$\mu_\varphi$ (`splittingGibbsMeasureOfBoundaryLaw`) associated with a positive Hammerstein fixed
point $\varphi \in C^+[0,1]$ satisfies the finite-volume Dobrushin--Lanford--Ruelle (DLR)
equation on every finite disk $V_m \subset V$ of $\Gamma^k$, for Golibjon Botirov and Benedikt
Jahnel, *Phase transitions for a model with uncountable spin space on the Cayley tree: the
general case* (`arXiv:1803.02867v1`).

## Main declarations (`Papers.arxiv_1803_02867.*`)

- `isDiskDLRGibbsMeasure_splittingGibbsMeasureOfBoundaryLaw`: $\mu_\varphi$ satisfies the
  finite-volume DLR specification on every disk $V_m$ for $(\Gamma^k, \xi, \beta = 1)$.

## Source correspondence

In `main.tex` (`arXiv:1803.02867v1`):
- Eq. (2.2), Eq. (2.3), Theorem 3.1:
  `isDiskDLRGibbsMeasure_splittingGibbsMeasureOfBoundaryLaw`.
-/

public section

open MeasureTheory Set Filter SimpleGraph
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_1803_02867

section DiskDLR

private lemma disk_weight_factorization {k n m N : ℕ} [DecidableEq (CayleyVertex k)]
    (hmN : m < N) (θ : ℝ) {φ : C(Spin, ℝ)} (hφ_pos : ∀ t : Spin, 0 < φ t) :
    ∃ outerWeight :
        ((diskFinset k N \ diskFinset k m : Finset (CayleyVertex k)) → Spin) → ℝ,
      Measurable outerWeight ∧
      (∀ σ_out, 0 < outerWeight σ_out) ∧
      ∀ (σ_N : diskFinset k N → Spin) (σ_bc : Config k),
        (∀ z (hz : z ∈ diskFinset k N \ diskFinset k m),
          σ_bc z = σ_N ⟨z, (Finset.mem_sdiff.mp hz).1⟩) →
        subtreeWeight k n θ φ (diskFinset k N) σ_N =
          finiteVolBoltzmannWeight k n θ (diskFinset k m)
            (Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k hmN.le) σ_N) σ_bc *
          outerWeight (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.sdiff_subset σ_N) := by
  let Out := (diskFinset k N \ diskFinset k m : Finset (CayleyVertex k))
  let R_edges : (Out → Spin) → ℝ := fun σ_out ↦
    ∏ e ∈ (internalEdgeFinset k Out).attach,
      Real.exp ((1 / 2 : ℝ) * interactionPotential n θ
        (σ_out ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
        (σ_out ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩))
  let R_verts : (Out → Spin) → ℝ := fun σ_out ↦
    ∏ x ∈ Out.attach, (φ (σ_out x)) ^ boundaryExp k (diskFinset k N) x.1
  refine ⟨fun σ_out ↦ R_edges σ_out * R_verts σ_out, ?_, ?_, ?_⟩
  · refine Measurable.mul ?_ ?_
    · refine Finset.measurable_prod _ fun e _ ↦ ?_
      have h1 := measurable_hammersteinKernel n θ
      have h2 := h1.comp
        ((measurable_pi_apply (X := fun _ : Out ↦ Spin)
            ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩).prodMk
          (measurable_pi_apply (X := fun _ : Out ↦ Spin)
            ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩))
      exact Real.measurable_exp.comp (measurable_const.mul (Real.measurable_log.comp h2))
    · refine Finset.measurable_prod _ fun x _ ↦ ?_
      exact (φ.continuous.measurable.comp (measurable_pi_apply x)).pow_const _
  · intro σ_out
    exact mul_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
      (Finset.prod_pos fun x _ ↦ pow_pos (hφ_pos (σ_out x)) _)
  · intro σ_N σ_bc hagree
    have hvert_split :
        (∏ x ∈ (diskFinset k N).attach, (φ (σ_N x)) ^ boundaryExp k (diskFinset k N) x.1) =
          R_verts (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.sdiff_subset σ_N) := by
      have hunion : diskFinset k m ∪ Out = diskFinset k N :=
        Finset.union_sdiff_of_subset (diskFinset_mono k hmN.le)
      let fV : CayleyVertex k → ℝ := fun z ↦
        if hz : z ∈ diskFinset k N then (φ (σ_N ⟨z, hz⟩)) ^ boundaryExp k (diskFinset k N) z
        else 1
      have h_att_N :
          (∏ x ∈ (diskFinset k N).attach, (φ (σ_N x)) ^ boundaryExp k (diskFinset k N) x.1) =
            ∏ x ∈ diskFinset k N, fV x := by
        rw [← Finset.prod_attach (diskFinset k N) fV]
        exact Finset.prod_congr rfl fun x _ ↦ by simp only [fV, x.2, ↓reduceDIte]
      rw [h_att_N]
      conv_lhs => rw [← hunion, Finset.prod_union Finset.disjoint_sdiff]
      rw [← Finset.prod_attach Out fV]
      have h1 : (∏ x ∈ diskFinset k m, fV x) = 1 := by
        refine Finset.prod_eq_one fun x hx ↦ ?_
        have hx_le : (cayleyTree k).dist (rootVertex k) x ≤ m :=
          (mem_diskFinset_iff k m x).mp hx
        have hxN := diskFinset_mono k hmN.le hx
        simp only [fV, hxN, ↓reduceDIte, boundaryExp_diskFinset_eq k N hxN]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), pow_zero]
      rw [h1, one_mul]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      simp only [fV, (Finset.mem_sdiff.mp x.2).1, ↓reduceDIte, Finset.restrict₂]
    let cross1 := boundaryEdgeFinset k (diskFinset k m)
    let cross2 := (boundaryEdgeFinset k (diskFinset k m)).image Prod.swap
    have hedge_part :
        internalEdgeFinset k (diskFinset k N) =
          (internalEdgeFinset k (diskFinset k m) ∪ internalEdgeFinset k Out) ∪
            (cross1 ∪ cross2) := by
      ext ⟨a, b⟩
      simp only [mem_internalEdgeFinset_iff, Finset.mem_union, cross1, cross2,
        mem_boundaryEdgeFinset_iff, Finset.mem_image, Prod.exists, Prod.swap_prod_mk,
        Prod.mk.injEq, Out, Finset.mem_sdiff]
      constructor
      · rintro ⟨haN, hbN, hab⟩
        by_cases ham : a ∈ diskFinset k m <;> by_cases hbm : b ∈ diskFinset k m
        · exact Or.inl (Or.inl ⟨ham, hbm, hab⟩)
        · exact Or.inr (Or.inl ⟨ham, hbm, hab⟩)
        · exact Or.inr (Or.inr ⟨b, a, ⟨hbm, ham, hab.symm⟩, rfl, rfl⟩)
        · exact Or.inl (Or.inr ⟨⟨haN, ham⟩, ⟨hbN, hbm⟩, hab⟩)
      · rintro ((⟨ham, hbm, hab⟩ | ⟨⟨haN, _⟩, ⟨hbN, _⟩, hab⟩) |
          (⟨ham, hbm, hab⟩ | ⟨u, v, ⟨hvm, hum, hvu⟩, rfl, rfl⟩))
        · exact ⟨diskFinset_mono k hmN.le ham, diskFinset_mono k hmN.le hbm, hab⟩
        · exact ⟨haN, hbN, hab⟩
        · have hbN : b ∈ diskFinset k N := by
            rw [mem_diskFinset_iff] at ham ⊢
            rcases SimpleGraph.adj_involutionCayleyTree_wordLen_cases
                (α := Fin (k + 1)) hab with hup | hdown
            · rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hup; omega
            · rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hdown; omega
          exact ⟨diskFinset_mono k hmN.le ham, hbN, hab⟩
        · have hvN : v ∈ diskFinset k N := by
            rw [mem_diskFinset_iff] at hvm ⊢
            rcases SimpleGraph.adj_involutionCayleyTree_wordLen_cases
                (α := Fin (k + 1)) hvu with hup | hdown
            · rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hup; omega
            · rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hdown; omega
          exact ⟨hvN, diskFinset_mono k hmN.le hvm, hvu.symm⟩
    have hdisj_int :
        Disjoint (internalEdgeFinset k (diskFinset k m)) (internalEdgeFinset k Out) := by
      rw [Finset.disjoint_left]; intro e he₁ he₂
      exact (Finset.mem_sdiff.mp (mem_internalEdgeFinset_iff.mp he₂).1).2
        (mem_internalEdgeFinset_iff.mp he₁).1
    have hdisj_cross : Disjoint cross1 cross2 := by
      rw [Finset.disjoint_left]; intro e he₁ he₂
      rcases Finset.mem_image.mp he₂ with ⟨⟨u, v⟩, huv, rfl⟩
      exact (mem_boundaryEdgeFinset_iff.mp he₁).2.1 (mem_boundaryEdgeFinset_iff.mp huv).1
    have hdisj_all :
        Disjoint (internalEdgeFinset k (diskFinset k m) ∪ internalEdgeFinset k Out)
          (cross1 ∪ cross2) := by
      rw [Finset.disjoint_left]; intro e he₁ he₂
      rcases Finset.mem_union.mp he₁ with h1 | h2 <;>
        rcases Finset.mem_union.mp he₂ with c1 | c2
      · exact (mem_boundaryEdgeFinset_iff.mp c1).2.1 (mem_internalEdgeFinset_iff.mp h1).2.1
      · rcases Finset.mem_image.mp c2 with ⟨⟨u, v⟩, huv, rfl⟩
        exact (mem_boundaryEdgeFinset_iff.mp huv).2.1 (mem_internalEdgeFinset_iff.mp h1).1
      · exact (Finset.mem_sdiff.mp (mem_internalEdgeFinset_iff.mp h2).1).2
          (mem_boundaryEdgeFinset_iff.mp c1).1
      · rcases Finset.mem_image.mp c2 with ⟨⟨u, v⟩, huv, rfl⟩
        exact (Finset.mem_sdiff.mp (mem_internalEdgeFinset_iff.mp h2).2.1).2
          (mem_boundaryEdgeFinset_iff.mp huv).1
    let fE : CayleyVertex k × CayleyVertex k → ℝ := fun e ↦
      if he : e.1 ∈ diskFinset k N ∧ e.2 ∈ diskFinset k N then
        Real.exp ((1 / 2 : ℝ) *
          interactionPotential n θ (σ_N ⟨e.1, he.1⟩) (σ_N ⟨e.2, he.2⟩))
      else 1
    have h_att_N :
        (∏ e ∈ (internalEdgeFinset k (diskFinset k N)).attach,
            Real.exp ((1 / 2 : ℝ) * interactionPotential n θ
              (σ_N ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
              (σ_N ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩))) =
          ∏ e ∈ internalEdgeFinset k (diskFinset k N), fE e := by
      rw [← Finset.prod_attach (internalEdgeFinset k (diskFinset k N)) fE]
      exact Finset.prod_congr rfl fun e _ ↦ by
        simp only [fE, (mem_internalEdgeFinset_iff.mp e.2).1,
          (mem_internalEdgeFinset_iff.mp e.2).2.1, and_self, ↓reduceDIte]
    have hedge_split :
        (∏ e ∈ (internalEdgeFinset k (diskFinset k N)).attach,
            Real.exp ((1 / 2 : ℝ) * interactionPotential n θ
              (σ_N ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
              (σ_N ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩))) =
          finiteVolBoltzmannWeight k n θ (diskFinset k m)
              (Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k hmN.le) σ_N) σ_bc *
            R_edges (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.sdiff_subset σ_N) := by
      rw [h_att_N, hedge_part, Finset.prod_union hdisj_all, Finset.prod_union hdisj_int,
        Finset.prod_union hdisj_cross, finiteVolBoltzmannWeight_def]
      have h_in :
          (∏ e ∈ internalEdgeFinset k (diskFinset k m), fE e) =
            ∏ e ∈ (internalEdgeFinset k (diskFinset k m)).attach,
              Real.exp ((1 / 2 : ℝ) * interactionPotential n θ
                (Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k hmN.le) σ_N
                  ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
                (Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k hmN.le) σ_N
                  ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩)) := by
        rw [← Finset.prod_attach (internalEdgeFinset k (diskFinset k m)) fE]
        exact Finset.prod_congr rfl fun e _ ↦ by
          simp only [fE, diskFinset_mono k hmN.le (mem_internalEdgeFinset_iff.mp e.2).1,
            diskFinset_mono k hmN.le (mem_internalEdgeFinset_iff.mp e.2).2.1,
            and_self, ↓reduceDIte, Finset.restrict₂]
      have h_out :
          (∏ e ∈ internalEdgeFinset k Out, fE e) =
            R_edges (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.sdiff_subset σ_N) := by
        rw [← Finset.prod_attach (internalEdgeFinset k Out) fE]
        exact Finset.prod_congr rfl fun e _ ↦ by
          simp only [fE, (Finset.mem_sdiff.mp (mem_internalEdgeFinset_iff.mp e.2).1).1,
            (Finset.mem_sdiff.mp (mem_internalEdgeFinset_iff.mp e.2).2.1).1,
            and_self, ↓reduceDIte, Finset.restrict₂]
      have h_bdry :
          (∏ e ∈ cross1, fE e) * (∏ e ∈ cross2, fE e) =
            ∏ e ∈ (boundaryEdgeFinset k (diskFinset k m)).attach,
              Real.exp (interactionPotential n θ
                (Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k hmN.le) σ_N
                  ⟨e.1.1, (mem_boundaryEdgeFinset_iff.mp e.2).1⟩)
                (σ_bc e.1.2)) := by
        have hswap : (∏ e ∈ cross2, fE e) = ∏ e ∈ cross1, fE (e.2, e.1) :=
          Finset.prod_image fun _ _ _ _ h ↦ Prod.swap_injective h
        rw [hswap, ← Finset.prod_mul_distrib,
          ← Finset.prod_attach (boundaryEdgeFinset k (diskFinset k m))
            (fun e ↦ fE e * fE (e.2, e.1))]
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        obtain ⟨h1m, h2_not, hadj⟩ := mem_boundaryEdgeFinset_iff.mp e.2
        have h1N : e.1.1 ∈ diskFinset k N := diskFinset_mono k hmN.le h1m
        have h2N : e.1.2 ∈ diskFinset k N := by
          rw [mem_diskFinset_iff] at h1m ⊢
          rcases SimpleGraph.adj_involutionCayleyTree_wordLen_cases
              (α := Fin (k + 1)) hadj with hup | hdown
          · rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hup; omega
          · rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hdown; omega
        have hbc_eq : σ_bc e.1.2 = σ_N ⟨e.1.2, h2N⟩ :=
          hagree e.1.2 (Finset.mem_sdiff.mpr ⟨h2N, h2_not⟩)
        simp only [fE, h1N, h2N, and_self, ↓reduceDIte, ← Real.exp_add, Finset.restrict₂]
        have hsymm :
            interactionPotential n θ (σ_N ⟨e.1.2, h2N⟩) (σ_N ⟨e.1.1, h1N⟩) =
              interactionPotential n θ (σ_N ⟨e.1.1, h1N⟩) (σ_N ⟨e.1.2, h2N⟩) := by
          simp only [interactionPotential_def]
          ring_nf
        rw [hsymm, ← add_mul, hbc_eq]; norm_num
      rw [h_in, h_out, h_bdry]; ring
    rw [subtreeWeight_def, hedge_split, hvert_split]; ring

private lemma finiteVolBoltzmannWeight_pos (k n : ℕ) (θ : ℝ) (Λ : Finset (CayleyVertex k))
    (σ_in : Λ → Spin) (σ_bc : Config k) :
    0 < finiteVolBoltzmannWeight k n θ Λ σ_in σ_bc := by
  rw [finiteVolBoltzmannWeight_def]
  exact mul_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
    (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)

private lemma continuous_finiteVolBoltzmannWeight (k n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (Λ : Finset (CayleyVertex k)) (σ_bc : Config k) :
    Continuous (fun σ_in : Λ → Spin ↦ finiteVolBoltzmannWeight k n θ Λ σ_in σ_bc) := by
  simp_rw [finiteVolBoltzmannWeight_def]
  refine Continuous.mul ?_ ?_
  · refine continuous_finset_prod' _ _ fun e _ ↦ ?_
    let u : Λ := ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩
    let v : Λ := ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩
    exact (continuous_exp_potential n hθ0 hθ1 (1 / 2)).comp
      (Continuous.prodMk (continuous_apply u) (continuous_apply v) :
        Continuous fun σ_in : Λ → Spin ↦ (σ_in u, σ_in v))
  · refine continuous_finset_prod' _ _ fun e _ ↦ ?_
    let u : Λ := ⟨e.1.1, (mem_boundaryEdgeFinset_iff.mp e.2).1⟩
    have hc : Continuous fun σ_in : Λ → Spin ↦
        Real.exp ((1 : ℝ) * interactionPotential n θ (σ_in u) (σ_bc e.1.2)) :=
      (continuous_exp_potential n hθ0 hθ1 1).comp
        (Continuous.prodMk (continuous_apply u) continuous_const :
          Continuous fun σ_in : Λ → Spin ↦ (σ_in u, σ_bc e.1.2))
    simpa only [one_mul] using hc

private lemma integrable_finiteVolBoltzmannWeight (k n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (Λ : Finset (CayleyVertex k)) (σ_bc : Config k) :
    Integrable (fun σ_in : Λ → Spin ↦ finiteVolBoltzmannWeight k n θ Λ σ_in σ_bc)
      (volPrior k Λ) :=
  (continuous_finiteVolBoltzmannWeight k n hθ0 hθ1 Λ σ_bc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma isProbabilityMeasure_finiteVolGibbsMeasure (k n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (Λ : Finset (CayleyVertex k)) (σ_bc : Config k) :
    IsProbabilityMeasure (finiteVolGibbsMeasure k n θ Λ σ_bc) := by
  rw [finiteVolGibbsMeasure_def]
  refine MeasureTheory.isProbabilityMeasure_gibbsMeasure ?_
  convert integrable_finiteVolBoltzmannWeight k n hθ0 hθ1 Λ σ_bc using 1
  funext σ_in
  rw [one_mul, neg_neg, Real.exp_log (finiteVolBoltzmannWeight_pos k n θ Λ σ_in σ_bc)]

private noncomputable def diskDlrKernelIntegral (k n m : ℕ) (θ : ℝ) (g : Config k → ℝ)
    (σ : Config k) : ℝ :=
  ∫ σ_in : diskFinset k m → Spin,
    g (ProbabilityTheory.spliceConfig (diskFinset k m)
      (fun x ↦ if hx : x ∈ diskFinset k m then σ_in ⟨x, hx⟩ else σ x) σ)
    ∂finiteVolGibbsMeasure k n θ (diskFinset k m) σ

private lemma measurable_diskDlrKernelIntegral (k n m : ℕ) (θ : ℝ)
    {g : Config k → ℝ} (hg : Measurable g) :
    Measurable (diskDlrKernelIntegral k n m θ g) := by
  let Λ := diskFinset k m
  let B : (Λ → Spin) × Config k → ℝ := fun p ↦ finiteVolBoltzmannWeight k n θ Λ p.1 p.2
  have hB_meas : Measurable B := by
    simp_rw [B, finiteVolBoltzmannWeight_def]
    have hfst : Measurable (Prod.fst : (Λ → Spin) × Config k → Λ → Spin) := measurable_fst
    have hsnd : Measurable (Prod.snd : (Λ → Spin) × Config k → Config k) := measurable_snd
    refine Measurable.mul ?_ ?_
    · refine Finset.measurable_prod _ fun e _ ↦ ?_
      have h1 := measurable_hammersteinKernel n θ
      have h2 := h1.comp
        (((measurable_pi_apply (X := fun _ : Λ ↦ Spin)
            ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩).comp hfst).prodMk
        ((measurable_pi_apply (X := fun _ : Λ ↦ Spin)
            ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩).comp hfst))
      exact Real.measurable_exp.comp (measurable_const.mul (Real.measurable_log.comp h2))
    · refine Finset.measurable_prod _ fun e _ ↦ ?_
      have h1 := measurable_hammersteinKernel n θ
      have h2 := h1.comp
        (((measurable_pi_apply (X := fun _ : Λ ↦ Spin)
            ⟨e.1.1, (mem_boundaryEdgeFinset_iff.mp e.2).1⟩).comp hfst).prodMk
        ((measurable_pi_apply (X := fun _ : CayleyVertex k ↦ Spin) e.1.2).comp hsnd))
      exact Real.measurable_exp.comp (Real.measurable_log.comp h2)
  let Z : Config k → ℝ := fun σ ↦ ∫ σ_in : Λ → Spin, B (σ_in, σ) ∂volPrior k Λ
  have hZ_meas : Measurable Z := hB_meas.stronglyMeasurable.integral_prod_left.measurable
  let Φ : (Λ → Spin) × Config k → Config k := fun p ↦
    ProbabilityTheory.spliceConfig Λ
      (fun x ↦ if hx : x ∈ Λ then p.1 ⟨x, hx⟩ else p.2 x) p.2
  have hΦ_meas : Measurable Φ := by
    rw [measurable_pi_iff]; intro x; by_cases hx : x ∈ Λ
    · simp only [Φ, ProbabilityTheory.spliceConfig_of_mem hx, hx, ↓reduceDIte]
      exact (measurable_pi_apply (⟨x, hx⟩ : Λ)).comp measurable_fst
    · simp only [Φ, ProbabilityTheory.spliceConfig_of_notMem hx]
      exact (measurable_pi_apply x).comp measurable_snd
  let num : Config k → ℝ := fun σ ↦
    ∫ σ_in : Λ → Spin, B (σ_in, σ) * g (Φ (σ_in, σ)) ∂volPrior k Λ
  have hnum_meas : Measurable num :=
    (hB_meas.mul (hg.comp hΦ_meas)).stronglyMeasurable.integral_prod_left.measurable
  have heq : diskDlrKernelIntegral k n m θ g = fun σ ↦ num σ / Z σ := by
    funext σ
    rw [diskDlrKernelIntegral, finiteVolGibbsMeasure_def, MeasureTheory.integral_gibbsMeasure,
      MeasureTheory.gibbsPartition_def]
    dsimp only [num, Z]
    rw [← integral_div]
    refine integral_congr_ae (.of_forall fun σ_in ↦ ?_)
    dsimp only [Λ, B, Φ]
    simp_rw [one_mul, neg_neg, Real.exp_log (finiteVolBoltzmannWeight_pos k n θ _ _ _)]
    rw [smul_eq_mul, div_mul_eq_mul_div]
  rw [heq]; exact hnum_meas.div hZ_meas

private lemma diskDlr_cylinder {k n m N : ℕ} (hmN : m < N) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {φ : C(Spin, ℝ)} (hφ : IsPositiveHammersteinFixedPoint k n θ φ)
    {S : Set (diskFinset k N → Spin)} (hS : MeasurableSet S) :
    let μ := splittingGibbsMeasureOfBoundaryLaw k n θ φ
    let E := MeasureTheory.cylinder (α := fun _ : CayleyVertex k ↦ Spin) (diskFinset k N) S
    ∫ σ, E.indicator (1 : Config k → ℝ) σ ∂μ =
      ∫ σ, diskDlrKernelIntegral k n m θ (E.indicator (1 : Config k → ℝ)) σ ∂μ := by
  classical
  intro μ E
  obtain ⟨hφ_pos, _⟩ := (isPositiveHammersteinFixedPoint_iff k n θ φ).mp hφ
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_splittingGibbsMeasureOfBoundaryLaw hθ0 hθ1 hφ
  let Vm := diskFinset k m
  let VN := diskFinset k N
  let Out := VN \ Vm
  obtain ⟨outerWeight, _, _, hfactor⟩ := disk_weight_factorization hmN θ hφ_pos
  let f : (VN → Spin) → ℝ := S.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hS
  have hmap_VN : μ.map VN.restrict = subtreeGibbsMeasure k n θ φ VN := by
    rw [splittingGibbsMeasureOfBoundaryLaw_map_diskFinset hθ0 hθ1 hφ N,
      boundaryLawDiskMeasure_eq_subtreeGibbsMeasure hφ_pos k N]
  have hE_eq : E.indicator (1 : Config k → ℝ) = f ∘ VN.restrict := by
    funext σ; simp only [E, f, Set.indicator_apply, mem_cylinder]; rfl
  have hlhs :
      (∫ σ, E.indicator (1 : Config k → ℝ) σ ∂μ) =
        (subtreePartition k n θ φ VN)⁻¹ *
          ∫ σ_N : VN → Spin, subtreeWeight k n θ φ VN σ_N * f σ_N ∂volPrior k VN := by
    rw [hE_eq]
    dsimp only [Function.comp_def]
    rw [← integral_map (Finset.measurable_restrict _).aemeasurable hf_meas.aestronglyMeasurable,
      hmap_VN, subtreeGibbsMeasure_def, MeasureTheory.integral_gibbsMeasure,
      gibbsPartition_subtreeGibbsMeasure hφ_pos]
    simp_rw [exp_neg_log_subtreeWeight hφ_pos, smul_eq_mul, div_eq_inv_mul, mul_assoc]
    rw [integral_const_mul]
  let e₁ : {x : VN // x.1 ∈ Vm} ≃ Vm :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, diskFinset_mono k hmN.le x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : {x : VN // x.1 ∉ Vm} ≃ Out :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_sdiff.mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, (Finset.mem_sdiff.mp x.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e_split : (VN → Spin) ≃ᵐ (Vm → Spin) × (Out → Spin) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : VN ↦ Spin)
        (fun x ↦ x.1 ∈ Vm)).trans
      ((MeasurableEquiv.piCongrLeft (fun _ : Vm ↦ Spin) e₁).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : Out ↦ Spin) e₂))
  have hmp_split :
      MeasurePreserving e_split (volPrior k VN) ((volPrior k Vm).prod (volPrior k Out)) := by
    simp_rw [volPrior_def]
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (fun _ : VN ↦ spinPrior) (fun x ↦ x.1 ∈ Vm)).trans
      ((MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ spinPrior) e₁).prod
        (MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ spinPrior) e₂))
  let σ₀ : Spin := ⟨0, by norm_num⟩
  let extCfg : (Out → Spin) → Config k := fun σ_out x ↦
    if hx : x ∈ Out then σ_out ⟨x, hx⟩ else σ₀
  have h_kernel_factor :
      ∀ σ : Config k,
        diskDlrKernelIntegral k n m θ (E.indicator (1 : Config k → ℝ)) σ =
          diskDlrKernelIntegral k n m θ (E.indicator (1 : Config k → ℝ))
            (extCfg (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.sdiff_subset
              (VN.restrict σ))) := by
    intro σ
    have hbdry_agree :
        ∀ e ∈ (boundaryEdgeFinset k Vm).attach,
          σ e.1.2 = extCfg (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.sdiff_subset
            (VN.restrict σ)) e.1.2 := by
      intro e _
      obtain ⟨h1m, h2_not, hadj⟩ := mem_boundaryEdgeFinset_iff.mp e.2
      have h2N : e.1.2 ∈ VN := by
        rw [mem_diskFinset_iff] at h1m ⊢
        rcases SimpleGraph.adj_involutionCayleyTree_wordLen_cases
            (α := Fin (k + 1)) hadj with hup | hdown
        · rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hup; omega
        · rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hdown; omega
      have h2_out : e.1.2 ∈ Out := Finset.mem_sdiff.mpr ⟨h2N, h2_not⟩
      simp [extCfg, h2_out, Finset.restrict₂]
    have hgibbs_eq :
        finiteVolGibbsMeasure k n θ Vm σ =
          finiteVolGibbsMeasure k n θ Vm
            (extCfg (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.sdiff_subset
              (VN.restrict σ))) := by
      rw [finiteVolGibbsMeasure_def, finiteVolGibbsMeasure_def]; congr 1; funext σ_in
      congr 2
      rw [finiteVolBoltzmannWeight_def, finiteVolBoltzmannWeight_def]; congr 1
      refine Finset.prod_congr rfl fun e he ↦ ?_; rw [hbdry_agree e he]
    rw [diskDlrKernelIntegral, diskDlrKernelIntegral, hgibbs_eq]
    refine integral_congr_ae (.of_forall fun σ_in ↦ ?_)
    dsimp only
    rw [hE_eq]
    dsimp only [Function.comp_def]
    congr 1; funext x
    simp only [Finset.restrict_def, ProbabilityTheory.spliceConfig_def]
    split_ifs with hxm
    · simp
    · have hx_out : x.1 ∈ Out := Finset.mem_sdiff.mpr ⟨x.2, hxm⟩
      simp [extCfg, hx_out, Finset.restrict₂]
  have h_kernel_meas :
      Measurable fun σ_N : VN → Spin ↦
        diskDlrKernelIntegral k n m θ (E.indicator (1 : Config k → ℝ))
          (extCfg (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.sdiff_subset σ_N)) := by
    have h1 := measurable_diskDlrKernelIntegral k n m θ
      ((measurable_const : Measurable (1 : Config k → ℝ)).indicator
        (MeasurableSet.cylinder (α := fun _ : CayleyVertex k ↦ Spin) (diskFinset k N) hS))
    have hext_meas : Measurable extCfg := by
      rw [measurable_pi_iff]; intro x; by_cases hx : x ∈ Out
      · simp only [extCfg, hx, ↓reduceDIte]; exact measurable_pi_apply _
      · simp only [extCfg, hx, ↓reduceDIte]; exact measurable_const
    exact h1.comp (hext_meas.comp (Finset.measurable_restrict₂ _))
  have hrhs :
      (∫ σ, diskDlrKernelIntegral k n m θ (E.indicator (1 : Config k → ℝ)) σ ∂μ) =
        (subtreePartition k n θ φ VN)⁻¹ *
          ∫ σ_N : VN → Spin,
            subtreeWeight k n θ φ VN σ_N *
              diskDlrKernelIntegral k n m θ (E.indicator (1 : Config k → ℝ))
                (extCfg (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.sdiff_subset σ_N))
            ∂volPrior k VN := by
    have hfun_eq :
        (fun σ : Config k ↦
            diskDlrKernelIntegral k n m θ (E.indicator (1 : Config k → ℝ)) σ) =
          (fun σ_N : VN → Spin ↦
            diskDlrKernelIntegral k n m θ (E.indicator (1 : Config k → ℝ))
              (extCfg (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.sdiff_subset σ_N))) ∘
            VN.restrict := by
      funext σ; exact h_kernel_factor σ
    have himg := integral_map (μ := μ)
      (Finset.measurable_restrict VN).aemeasurable h_kernel_meas.aestronglyMeasurable
    rw [hfun_eq]
    dsimp only [Function.comp_def]
    rw [← himg, hmap_VN, subtreeGibbsMeasure_def, MeasureTheory.integral_gibbsMeasure,
      gibbsPartition_subtreeGibbsMeasure hφ_pos]
    simp_rw [exp_neg_log_subtreeWeight hφ_pos, smul_eq_mul, div_eq_inv_mul, mul_assoc]
    rw [integral_const_mul]
  rw [hlhs, hrhs]; congr 1
  let merge : (Vm → Spin) → (Out → Spin) → (VN → Spin) :=
    fun σ_in σ_out ↦ e_split.symm (σ_in, σ_out)
  have hmerge_in :
      ∀ σ_in σ_out,
        Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k hmN.le) (merge σ_in σ_out) =
          σ_in := by
    intro σ_in σ_out; funext x
    change e_split.symm (σ_in, σ_out) ⟨x.1, diskFinset_mono k hmN.le x.2⟩ = σ_in x
    have hx_in : (⟨x.1, diskFinset_mono k hmN.le x.2⟩ : VN).1 ∈ Vm := x.2
    dsimp only [e_split, MeasurableEquiv.trans, MeasurableEquiv.prodCongr,
      MeasurableEquiv.symm, MeasurableEquiv.piCongrLeft]
    simp [hx_in]; rfl
  have hmerge_out :
      ∀ σ_in σ_out,
        Finset.restrict₂ (π := fun _ ↦ Spin) Finset.sdiff_subset (merge σ_in σ_out) = σ_out := by
    intro σ_in σ_out; funext x
    have hx_not : x.1 ∉ Vm := (Finset.mem_sdiff.mp x.2).2
    change e_split.symm (σ_in, σ_out) ⟨x.1, Finset.sdiff_subset x.2⟩ = σ_out x
    dsimp only [e_split, MeasurableEquiv.trans, MeasurableEquiv.prodCongr,
      MeasurableEquiv.symm, MeasurableEquiv.piCongrLeft]
    simp [hx_not]; rfl
  have hmerge_agree :
      ∀ σ_in σ_out (z : CayleyVertex k) (hz : z ∈ Out),
        extCfg σ_out z = merge σ_in σ_out ⟨z, (Finset.mem_sdiff.mp hz).1⟩ := by
    intro σ_in σ_out z hz
    have h1 := congrFun (hmerge_out σ_in σ_out) ⟨z, hz⟩
    simp only [Finset.restrict₂] at h1; simp [extCfg, hz, h1]
  have hf_merge :
      ∀ σ_in σ_out,
        f (merge σ_in σ_out) =
          (E.indicator (1 : Config k → ℝ))
            (ProbabilityTheory.spliceConfig Vm
              (fun x ↦ if hx : x ∈ Vm then σ_in ⟨x, hx⟩ else extCfg σ_out x)
              (extCfg σ_out)) := by
    intro σ_in σ_out; rw [hE_eq]; congr 1; funext x
    simp only [Finset.restrict_def, ProbabilityTheory.spliceConfig_def]
    split_ifs with hxm
    · have h1 := congrFun (hmerge_in σ_in σ_out) ⟨x.1, hxm⟩
      simp only [Finset.restrict₂] at h1; exact h1
    · exact (hmerge_agree σ_in σ_out x.1 (Finset.mem_sdiff.mpr ⟨x.2, hxm⟩)).symm
  rw [← hmp_split.symm.integral_comp' (fun σ_N ↦ subtreeWeight k n θ φ VN σ_N * f σ_N),
    ← hmp_split.symm.integral_comp'
      (fun σ_N ↦ subtreeWeight k n θ φ VN σ_N *
        diskDlrKernelIntegral k n m θ (E.indicator (1 : Config k → ℝ))
          (extCfg (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.sdiff_subset σ_N)))]
  have hint_w := (hmp_split.symm.integrable_comp_emb e_split.symm.measurableEmbedding).mpr
    (integrable_subtreeWeight k n hθ0 hθ1 φ VN)
  have hint_lhs :
      Integrable (fun p : (Vm → Spin) × (Out → Spin) ↦
        subtreeWeight k n θ φ VN (merge p.1 p.2) * f (merge p.1 p.2))
        ((volPrior k Vm).prod (volPrior k Out)) :=
    Integrable.mono' hint_w
      (((continuous_subtreeWeight k n hθ0 hθ1 φ VN).measurable.comp
        e_split.symm.measurable).mul
        (hf_meas.comp e_split.symm.measurable)).aestronglyMeasurable
      (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (subtreeWeight_pos hφ_pos _ _ _)]
        exact mul_le_of_le_one_right (subtreeWeight_pos hφ_pos _ _ _).le
          (by by_cases h : merge p.1 p.2 ∈ S <;> simp [f, h]))
  have hint_rhs :
      Integrable (fun p : (Vm → Spin) × (Out → Spin) ↦
        subtreeWeight k n θ φ VN (merge p.1 p.2) *
          diskDlrKernelIntegral k n m θ (E.indicator (1 : Config k → ℝ))
            (extCfg (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.sdiff_subset
              (merge p.1 p.2))))
        ((volPrior k Vm).prod (volPrior k Out)) :=
    Integrable.mono' hint_w
      (((continuous_subtreeWeight k n hθ0 hθ1 φ VN).measurable.comp
        e_split.symm.measurable).mul
        (h_kernel_meas.comp e_split.symm.measurable)).aestronglyMeasurable
      (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (subtreeWeight_pos hφ_pos _ _ _)]
        have := isProbabilityMeasure_finiteVolGibbsMeasure k n hθ0 hθ1 Vm
          (extCfg (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.sdiff_subset
            (merge p.1 p.2)))
        have hb :
            |diskDlrKernelIntegral k n m θ (E.indicator (1 : Config k → ℝ))
              (extCfg (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.sdiff_subset
                (merge p.1 p.2)))| ≤ 1 := by
          have hind_le (y : Config k) : ‖E.indicator (1 : Config k → ℝ) y‖ ≤ 1 := by
            by_cases hy : y ∈ E <;> simp [hy]
          have hle :
              ‖diskDlrKernelIntegral k n m θ (E.indicator (1 : Config k → ℝ))
                (extCfg (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.sdiff_subset
                  (merge p.1 p.2)))‖ ≤
                1 * (finiteVolGibbsMeasure k n θ Vm
                  (extCfg (Finset.restrict₂ (π := fun _ ↦ Spin) Finset.sdiff_subset
                    (merge p.1 p.2)))).real Set.univ := by
            dsimp only [diskDlrKernelIntegral]
            exact norm_integral_le_of_norm_le_const (.of_forall fun σ_in ↦ hind_le _)
          rw [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] at hle
          simpa [Real.norm_eq_abs] using hle
        exact mul_le_of_le_one_right (subtreeWeight_pos hφ_pos _ _ _).le hb)
  rw [MeasureTheory.integral_prod_symm _ hint_lhs,
    MeasureTheory.integral_prod_symm _ hint_rhs]
  refine integral_congr_ae (.of_forall fun σ_out ↦ ?_)
  have hinner_eq :
      ∀ σ_in : Vm → Spin,
        subtreeWeight k n θ φ VN (merge σ_in σ_out) =
          finiteVolBoltzmannWeight k n θ Vm σ_in (extCfg σ_out) * outerWeight σ_out :=
    fun σ_in ↦ by
      rw [hfactor (merge σ_in σ_out) (extCfg σ_out) (hmerge_agree σ_in σ_out),
        hmerge_in, hmerge_out]
  simp_rw [hinner_eq, hmerge_out, mul_assoc, mul_comm (outerWeight σ_out), ← mul_assoc,
    integral_mul_const]
  congr 1; simp_rw [hf_merge]
  let Z_m : ℝ := MeasureTheory.gibbsPartition (volPrior k Vm) 1
    (fun σ_in ↦ -Real.log (finiteVolBoltzmannWeight k n θ Vm σ_in (extCfg σ_out)))
  have hZ_m_pos : 0 < Z_m := by
    refine MeasureTheory.gibbsPartition_pos ?_
    convert integrable_finiteVolBoltzmannWeight k n hθ0 hθ1 Vm (extCfg σ_out) using 1
    funext σ_in
    rw [one_mul, neg_neg, Real.exp_log (finiteVolBoltzmannWeight_pos k n θ Vm σ_in _)]
  have hZ_m_int :
      (∫ σ_in : Vm → Spin,
          finiteVolBoltzmannWeight k n θ Vm σ_in (extCfg σ_out) ∂volPrior k Vm) =
        Z_m := by
    dsimp only [Z_m]
    rw [MeasureTheory.gibbsPartition_def]
    exact integral_congr_ae (.of_forall fun σ_in ↦ by
      dsimp only
      rw [one_mul, neg_neg, Real.exp_log (finiteVolBoltzmannWeight_pos k n θ Vm σ_in _)])
  rw [hZ_m_int, diskDlrKernelIntegral, finiteVolGibbsMeasure_def,
    MeasureTheory.integral_gibbsMeasure]
  dsimp only [Z_m, Vm] at hZ_m_pos ⊢
  simp_rw [one_mul, neg_neg,
    Real.exp_log (finiteVolBoltzmannWeight_pos k n θ (diskFinset k m) _ (extCfg σ_out)),
    smul_eq_mul, div_mul_eq_mul_div]
  rw [integral_div]
  conv_rhs => rw [mul_comm, div_mul_cancel₀ _ hZ_m_pos.ne']

/-- The boundary-law measure $\mu_\varphi$ satisfies the finite-volume DLR equation on every disk
$V_m$ for the nearest-neighbor model $(\Gamma^k, \xi, \beta = 1)$. -/
theorem isDiskDLRGibbsMeasure_splittingGibbsMeasureOfBoundaryLaw {k n : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {φ : C(Spin, ℝ)}
    (hφ : IsPositiveHammersteinFixedPoint k n θ φ) :
    IsDiskDLRGibbsMeasure k n θ (splittingGibbsMeasureOfBoundaryLaw k n θ φ) := by
  classical
  rw [isDiskDLRGibbsMeasure_iff]
  let μ := splittingGibbsMeasureOfBoundaryLaw k n θ φ
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_splittingGibbsMeasureOfBoundaryLaw hθ0 hθ1 hφ
  refine ⟨hμ_prob, fun m g hg ⟨M, hM⟩ ↦ ?_⟩
  let sp : Config k → (diskFinset k m → Spin) → Config k := fun σ σ_in ↦
    ProbabilityTheory.spliceConfig (diskFinset k m)
      (fun x ↦ if hx : x ∈ diskFinset k m then σ_in ⟨x, hx⟩ else σ x) σ
  have h_sp_meas : ∀ σ, Measurable (sp σ) := fun σ ↦ by
    rw [measurable_pi_iff]; intro x; by_cases hx : x ∈ diskFinset k m
    · simp only [sp, ProbabilityTheory.spliceConfig_of_mem hx, hx, ↓reduceDIte]
      exact measurable_pi_apply _
    · simp only [sp, ProbabilityTheory.spliceConfig_of_notMem hx]
      exact measurable_const
  let κ : Config k → Measure (Config k) := fun σ ↦
    (finiteVolGibbsMeasure k n θ (diskFinset k m) σ).map (sp σ)
  have hκ_meas : Measurable κ := by
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    have hev : ∀ σ, κ σ E =
        ENNReal.ofReal (diskDlrKernelIntegral k n m θ (E.indicator 1) σ) := by
      intro σ
      have := isProbabilityMeasure_finiteVolGibbsMeasure k n hθ0 hθ1 (diskFinset k m) σ
      have hind :
          (fun σ_in ↦ E.indicator (1 : Config k → ℝ) (sp σ σ_in)) =
            (sp σ ⁻¹' E).indicator 1 := by
        funext σ_in; simp [Set.indicator_apply]
      rw [Measure.map_apply (h_sp_meas σ) hE, diskDlrKernelIntegral]
      change _ = ENNReal.ofReal (∫ σ_in, E.indicator (1 : Config k → ℝ) (sp σ σ_in) ∂_)
      rw [hind, integral_indicator_one (hE.preimage (h_sp_meas σ)),
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [hev]
    exact ENNReal.measurable_ofReal.comp
      (measurable_diskDlrKernelIntegral k n m θ (measurable_const.indicator hE))
  have hκ_prob : ∀ σ, IsProbabilityMeasure (κ σ) := fun σ ↦ by
    have := isProbabilityMeasure_finiteVolGibbsMeasure k n hθ0 hθ1 (diskFinset k m) σ
    exact (Measure.isProbabilityMeasure_map_iff (h_sp_meas σ).aemeasurable).mpr inferInstance
  have hbind_prob : IsProbabilityMeasure (μ.bind κ) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hκ_meas.aemeasurable]
    simp_rw [measure_univ]; simp
  have hbind_eq : μ.bind κ = μ := by
    let cylDisk : Set (Set (Config k)) :=
      {E | ∃ (N : ℕ) (_ : m < N) (S : Set (diskFinset k N → Spin)),
        MeasurableSet S ∧
          E = MeasureTheory.cylinder (α := fun _ : CayleyVertex k ↦ Spin) (diskFinset k N) S}
    have hpi : IsPiSystem cylDisk := by
      rintro _ ⟨N₁, hN₁, S₁, hS₁, rfl⟩ _ ⟨N₂, hN₂, S₂, hS₂, rfl⟩ _
      let r₁ :=
        Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k (le_max_left N₁ N₂))
      let r₂ :=
        Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k (le_max_right N₁ N₂))
      refine ⟨max N₁ N₂, lt_of_lt_of_le hN₁ (le_max_left _ _), r₁ ⁻¹' S₁ ∩ r₂ ⁻¹' S₂,
        (hS₁.preimage (Finset.measurable_restrict₂ _)).inter
          (hS₂.preimage (Finset.measurable_restrict₂ _)), ?_⟩
      ext σ
      simp only [mem_inter_iff, mem_cylinder, mem_preimage, r₁, r₂, Finset.restrict₂_def]
      rfl
    have hgen :
        (inferInstance : MeasurableSpace (Config k)) = MeasurableSpace.generateFrom cylDisk := by
      apply le_antisymm
      · rw [MeasurableSpace.pi_eq_generateFrom_projections]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨x, A, hA, rfl⟩
        apply MeasurableSpace.measurableSet_generateFrom
        let N := max (m + 1) ((cayleyTree k).dist (rootVertex k) x)
        have hxN : x ∈ diskFinset k N := (mem_diskFinset_iff k N x).mpr (le_max_right _ _)
        refine ⟨N, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _),
          {η : diskFinset k N → Spin | η ⟨x, hxN⟩ ∈ A},
          hA.preimage (measurable_pi_apply (⟨x, hxN⟩ : diskFinset k N)), ?_⟩
        ext σ; simp [mem_cylinder]
      · refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨N, _, S, hS, rfl⟩
        exact MeasurableSet.cylinder (α := fun _ : CayleyVertex k ↦ Spin) (diskFinset k N) hS
    refine MeasureTheory.ext_of_generate_finite cylDisk hgen hpi ?_ (by simp)
    rintro _ ⟨N, hmN, S, hS, rfl⟩
    let E := MeasureTheory.cylinder (α := fun _ : CayleyVertex k ↦ Spin) (diskFinset k N) S
    have hE_meas : MeasurableSet E :=
      MeasurableSet.cylinder (α := fun _ : CayleyVertex k ↦ Spin) (diskFinset k N) hS
    have h_cyl := diskDlr_cylinder hmN hθ0 hθ1 hφ hS
    have h_lhs_real :
        (μ.bind κ).real E = ∫ σ, diskDlrKernelIntegral k n m θ (E.indicator 1) σ ∂μ := by
      rw [measureReal_def, Measure.bind_apply hE_meas hκ_meas.aemeasurable]
      have h_ev : ∀ σ, κ σ E =
          ENNReal.ofReal (diskDlrKernelIntegral k n m θ (E.indicator 1) σ) := by
        intro σ
        have := isProbabilityMeasure_finiteVolGibbsMeasure k n hθ0 hθ1 (diskFinset k m) σ
        have hind :
            (fun σ_in ↦ E.indicator (1 : Config k → ℝ) (sp σ σ_in)) =
              (sp σ ⁻¹' E).indicator 1 := by
          funext σ_in; simp [Set.indicator_apply]
        rw [Measure.map_apply (h_sp_meas σ) hE_meas, diskDlrKernelIntegral]
        change _ = ENNReal.ofReal (∫ σ_in, E.indicator (1 : Config k → ℝ) (sp σ σ_in) ∂_)
        rw [hind, integral_indicator_one (hE_meas.preimage (h_sp_meas σ)),
          measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp_rw [h_ev]
      have hint_ker : Integrable (diskDlrKernelIntegral k n m θ (E.indicator 1)) μ := by
        refine Integrable.of_bound
          (measurable_diskDlrKernelIntegral k n m θ
            (measurable_const.indicator hE_meas)).aestronglyMeasurable
          1 (.of_forall fun σ ↦ ?_)
        have := isProbabilityMeasure_finiteVolGibbsMeasure k n hθ0 hθ1 (diskFinset k m) σ
        have hind_le (y : Config k) : ‖E.indicator (1 : Config k → ℝ) y‖ ≤ 1 := by
          by_cases hy : y ∈ E <;> simp [hy]
        have hle :
            ‖diskDlrKernelIntegral k n m θ (E.indicator 1) σ‖ ≤
              1 * (finiteVolGibbsMeasure k n θ (diskFinset k m) σ).real Set.univ := by
          dsimp only [diskDlrKernelIntegral]
          exact norm_integral_le_of_norm_le_const (.of_forall fun σ_in ↦ hind_le _)
        rw [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] at hle
        simpa [Real.norm_eq_abs] using hle
      rw [← ofReal_integral_eq_lintegral_ofReal hint_ker (.of_forall fun σ ↦ by
        rw [diskDlrKernelIntegral]
        exact integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _),
        ENNReal.toReal_ofReal (integral_nonneg fun σ ↦ by
          rw [diskDlrKernelIntegral]
          exact integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    have h_rhs_real : μ.real E = ∫ σ, E.indicator (1 : Config k → ℝ) σ ∂μ := by
      rw [integral_indicator_one hE_meas]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (h_lhs_real.trans (h_cyl.symm.trans h_rhs_real.symm))
  have hg_int : Integrable g (μ.bind κ) :=
    Integrable.of_bound hg.aestronglyMeasurable M
      (.of_forall fun σ ↦ by simpa [Real.norm_eq_abs] using hM σ)
  calc ∫ σ, g σ ∂μ
    _ = ∫ σ, g σ ∂(μ.bind κ) := by rw [hbind_eq]
    _ = ∫ σ, ∫ σ', g σ' ∂(κ σ) ∂μ :=
        MeasureTheory.Measure.integral_bind hκ_meas.aemeasurable hg_int
    _ = ∫ σ, diskDlrKernelIntegral k n m θ g σ ∂μ := by
      refine integral_congr_ae (.of_forall fun σ ↦ ?_)
      dsimp only [κ]
      rw [diskDlrKernelIntegral,
        integral_map (h_sp_meas σ).aemeasurable hg.aestronglyMeasurable]

end DiskDLR

end Papers.arxiv_1803_02867
