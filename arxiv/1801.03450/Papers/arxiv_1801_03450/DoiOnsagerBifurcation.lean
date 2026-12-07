module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat, "A new generalization of
   Browder's degree", arXiv:1801.03450v4, https://arxiv.org/abs/1801.03450. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.CrandallRabinowitz
public import Papers.arxiv_1801_03450.DoiOnsagerJacobian

/-!
# Main Bifurcation and Stability Theorem (Theorem 4.4) for the 2D Doi–Onsager Model

This module formalizes **Theorem 4.4** (`main.tex:485–491`, proof at `main.tex:527–581`) of
Mohammad Niksirat, *"A new generalization of Browder's degree"* (`arXiv:1801.03450v4`):

* **Theorem 4.4(1) (`unique_trivial_solution_doiOpY`)**: global degree
  $\deg_{S_+}(A_\lambda, B_R(0)) = 1$ (`sPlusDegree_doiOpAsYDual_ball_eq_one`) and uniqueness of
  the trivial solution $u \equiv 0$ for $\lambda < \|\hat{K}\|_\infty^{-1}$ (in particular for
  $0 \le \lambda < \|\hat{K}\|_\infty^{-1}$), proved via degree excision on isolated zeros
  (Lemma 4.6);
* **Theorem 4.4(2) (`isCrandallRabinowitzAt_doiOpY`, `exists_bifurcation_branch_doiOpY`)**:
  Crandall–Rabinowitz simple-eigenvalue bifurcation from $u \equiv 0$ at
  $\lambda_n = -2 k_{n+1}^{-1}$ for every $n \in \mathbb{N}$ (matching `main.tex:490` and
  resolving the proof sign typo $2 k_n^{-1}$ vs $-2 k_n^{-1}$ in `main.tex:566`; see `README.md`);
* **Theorem 4.4(3) (`linear_stability_trivial_doiOpY`, `linear_instability_trivial_doiOpY`)**:
  linear stability (strict positive-definite coercivity of $\mathrm{Id} - \lambda D\Gamma[0]$) of
  $u \equiv 0$ for $\lambda < \lambda_1 = -2 k_1^{-1}$, and linear instability (an unstable
  negative-eigenvalue mode along $\phi_0$) for $\lambda > \lambda_1$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1801_03450

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace

/-! ### Part 1: Compact Homotopies, Excision, and Local Index of Isolated Zeros -/

private lemma norm_le_of_mem_closure_bounded {E : Type*} [NormedAddCommGroup E] {s : Set E}
    (hs : Bornology.IsBounded s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ closure s, ‖u‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := hs.closure.subset_closedBall (0 : E)
  refine ⟨max B₀ 0, le_max_right _ _, fun u hu ↦ ?_⟩
  have h1 : ‖u‖ ≤ B₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hB₀ hu
  exact h1.trans (le_max_left _ _)

private lemma norm_le_of_isCompact {E : Type*} [NormedAddCommGroup E] {s : Set E}
    (hs : IsCompact s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ s, ‖u‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hs.isBounded.subset_closedBall (0 : E)
  refine ⟨max M₀ 0, le_max_right _ _, fun u hu ↦ ?_⟩
  have h1 : ‖u‖ ≤ M₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hM₀ hu
  exact h1.trans (le_max_left _ _)

private lemma isAdmissibleHomotopy_id_sub_compact {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Set H} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {C : Set H} (hC_comp : IsCompact C)
    {G : ℝ → H → H}
    (hG_cont : Continuous (Function.uncurry G))
    (hG_mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ closure Ω, G t u ∈ C)
    (hG_fr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ frontier Ω, u - G t u ≠ 0) :
    IsAdmissibleHomotopy (ContinuousLinearMap.id ℝ H)
      (fun t u ↦ InnerProductSpace.toDual ℝ H (u - G t u)) Ω where
  isOpen_domain := hΩ_open
  isBounded_domain := hΩ_bdd
  isBounded_homotopy := by
    obtain ⟨B, hB0, hB⟩ := norm_le_of_mem_closure_bounded hΩ_bdd
    obtain ⟨M, hM0, hM⟩ := norm_le_of_isCompact hC_comp
    refine isBounded_iff_forall_norm_le.mpr ⟨B + M, ?_⟩
    rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    dsimp only [Function.uncurry]
    rw [LinearIsometryEquiv.norm_map]
    exact (norm_sub_le u (G t u)).trans (add_le_add (hB u hu) (hM _ (hG_mem t ht u hu)))
  isDemiContinuous_homotopy y := by
    have h1 : Continuous fun p : (Icc (0 : ℝ) 1 ×ˢ closure Ω) ↦ p.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have h2 : Continuous fun p : (Icc (0 : ℝ) 1 ×ˢ closure Ω) ↦ p.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have hc : Continuous fun p : (Icc (0 : ℝ) 1 ×ˢ closure Ω) ↦
        ⟪p.1.2 - G p.1.1 p.1.2, y⟫_ℝ :=
      (h2.sub (hG_cont.comp (h1.prodMk h2))).inner continuous_const
    simpa only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.id_apply] using hc
  zero_notMem_frontier t ht := by
    rintro ⟨u, hu_fr, hzero⟩
    apply hG_fr t ht u hu_fr
    have hval := congrArg (fun f : StrongDual ℝ H ↦ f (u - G t u)) hzero
    rw [InnerProductSpace.toDual_apply_apply, zero_apply, inner_self_eq_zero] at hval
    exact hval
  isSPlus_homotopy t t₀ u z ht ht_lim hu hweak hlim := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    let ψ : ℕ → ℕ := Nat.rec (hfreq 0).choose fun _ acc ↦ (hfreq (acc + 1)).choose
    have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hfreq (ψ k + 1)).choose_spec.1
    have hfar : ∀ k : ℕ, ε ≤ dist (u (ψ k)) z := fun k ↦ by
      cases k with
      | zero => exact (hfreq 0).choose_spec.2
      | succ k => exact (hfreq (ψ k + 1)).choose_spec.2
    obtain ⟨g₀, _, φ, hφ, hg_lim⟩ := hC_comp.tendsto_subseq
      fun k ↦ hG_mem (t (ψ k)) (ht (ψ k)) (u (ψ k)) (hu (ψ k))
    let σ : ℕ → ℕ := ψ ∘ φ
    have hσ : StrictMono σ := hψ.comp hφ
    have hweak_σ : ∀ f : StrongDual ℝ H, Tendsto (fun k ↦ f (u (σ k))) atTop (nhds (f z)) :=
      fun f ↦ (hweak f).comp hσ.tendsto_atTop
    obtain ⟨B, hB0, hB⟩ := norm_le_of_mem_closure_bounded hΩ_bdd
    obtain ⟨M, hM0, hM⟩ := norm_le_of_isCompact hC_comp
    have hbdd_above : IsBoundedUnder (fun x1 x2 ↦ x2 ≥ x1) atTop
        (fun n ↦ InnerProductSpace.toDual ℝ H (u n - G (t n) (u n))
          (ContinuousLinearMap.id ℝ H (u n - z))) := by
      refine ⟨(B + M) * (B + ‖z‖), Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
      have hop : ‖InnerProductSpace.toDual ℝ H (u n - G (t n) (u n))‖ ≤ B + M := by
        rw [LinearIsometryEquiv.norm_map]
        exact (norm_sub_le _ _).trans
          (add_le_add (hB _ (hu n)) (hM _ (hG_mem (t n) (ht n) (u n) (hu n))))
      have habs : |InnerProductSpace.toDual ℝ H (u n - G (t n) (u n))
          (ContinuousLinearMap.id ℝ H (u n - z))| ≤ (B + M) * (B + ‖z‖) := by
        rw [ContinuousLinearMap.id_apply, ← Real.norm_eq_abs]
        exact ((InnerProductSpace.toDual ℝ H (u n - G (t n) (u n))).le_opNorm (u n - z)).trans
          (mul_le_mul hop ((norm_sub_le _ _).trans (add_le_add (hB _ (hu n)) le_rfl))
            (norm_nonneg _) (by positivity))
      exact (abs_le.mp habs).2
    have hpair_G : Tendsto (fun k ↦ ⟪G (t (σ k)) (u (σ k)), u (σ k) - z⟫_ℝ) atTop (nhds 0) := by
      have hdiff_weak : Tendsto (fun k ↦ ⟪g₀, u (σ k) - z⟫_ℝ) atTop (nhds 0) := by
        have hw := hweak_σ (InnerProductSpace.toDual ℝ H g₀)
        simp only [InnerProductSpace.toDual_apply_apply] at hw
        have hsub := hw.sub (tendsto_const_nhds (x := ⟪g₀, z⟫_ℝ))
        rw [sub_self] at hsub
        refine hsub.congr fun k ↦ ?_
        rw [← inner_sub_right]
      let M_u : ℝ := B + ‖z‖
      have hnorm_g : Tendsto (fun k ↦ ‖G (t (σ k)) (u (σ k)) - g₀‖) atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hg_lim)
      have hterm1 :
          Tendsto (fun k ↦ ⟪G (t (σ k)) (u (σ k)) - g₀, u (σ k) - z⟫_ℝ) atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (by simpa using (tendsto_const_nhds (x := M_u)).mul hnorm_g)
        have hdiff_le : ‖u (σ k) - z‖ ≤ M_u :=
          (norm_sub_le _ _).trans (add_le_add (hB _ (hu (σ k))) le_rfl)
        rw [Real.norm_eq_abs]
        calc
          |⟪G (t (σ k)) (u (σ k)) - g₀, u (σ k) - z⟫_ℝ|
              ≤ ‖G (t (σ k)) (u (σ k)) - g₀‖ * ‖u (σ k) - z‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖G (t (σ k)) (u (σ k)) - g₀‖ * M_u :=
                mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)
          _ = M_u * ‖G (t (σ k)) (u (σ k)) - g₀‖ := by ring
      have hsum := hterm1.add hdiff_weak
      rw [zero_add] at hsum
      refine hsum.congr fun k ↦ ?_
      rw [inner_sub_left, sub_add_cancel]
    have hnorm_sq_lim : Tendsto (fun k ↦ ‖u (σ k) - z‖ ^ 2) atTop (nhds 0) := by
      have hweak_z : Tendsto (fun k ↦ ⟪z, u (σ k) - z⟫_ℝ) atTop (nhds 0) := by
        have hw := hweak_σ (InnerProductSpace.toDual ℝ H z)
        simp only [InnerProductSpace.toDual_apply_apply] at hw
        have hsub := hw.sub (tendsto_const_nhds (x := ⟪z, z⟫_ℝ))
        rw [sub_self] at hsub
        refine hsub.congr fun k ↦ ?_
        rw [← inner_sub_right]
      have hid : ∀ k : ℕ, ‖u (σ k) - z‖ ^ 2 =
          ⟪u (σ k) - G (t (σ k)) (u (σ k)), u (σ k) - z⟫_ℝ +
            ⟪G (t (σ k)) (u (σ k)), u (σ k) - z⟫_ℝ - ⟪z, u (σ k) - z⟫_ℝ := fun k ↦ by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_left]
        ring
      rw [Metric.tendsto_nhds]; intro δ hδ
      have hδ3 : (0 : ℝ) < δ / 3 := div_pos hδ three_pos
      have ha_ev : ∀ᶠ k in atTop,
          ⟪u (σ k) - G (t (σ k)) (u (σ k)), u (σ k) - z⟫_ℝ < δ / 3 := by
        have hev := eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim hδ3) hbdd_above
        simpa only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.id_apply]
          using hσ.tendsto_atTop.eventually hev
      have hb_ev : ∀ᶠ k in atTop, ⟪G (t (σ k)) (u (σ k)), u (σ k) - z⟫_ℝ < δ / 3 := by
        filter_upwards [Metric.tendsto_nhds.mp hpair_G (δ / 3) hδ3] with k hk
        rw [Real.dist_eq, sub_zero] at hk; exact (abs_lt.mp hk).2
      have hc_ev : ∀ᶠ k in atTop, -⟪z, u (σ k) - z⟫_ℝ < δ / 3 := by
        filter_upwards [Metric.tendsto_nhds.mp hweak_z.neg (δ / 3) hδ3] with k hk
        rw [Real.dist_eq, neg_zero, sub_zero] at hk; exact (abs_lt.mp hk).2
      filter_upwards [ha_ev, hb_ev, hc_ev] with k ha hb hc
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), hid k]
      linarith
    have hdist_lim : Tendsto (fun k ↦ dist (u (σ k)) z) atTop (nhds 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_lim
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hdist_lim ε hε).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk
    exact not_lt_of_ge (hfar (φ k)) hk
  satisfiesConditionH_homotopy t _ u _ hvan := by
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.id_apply] at hvan
    have hzero : u - G t u = 0 := inner_self_eq_zero.mp (hvan (u - G t u))
    dsimp only
    rw [hzero, map_zero]

private lemma sPlusDegree_excision
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace.SeparableSpace Y]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {i : Y →L[ℝ] X} (F : GalerkinFiltration Y) {A : Y → StrongDual ℝ X} {Ω W : Set Y}
    (hA : IsAdmissibleMap i A Ω) (hW_open : IsOpen W) (hW_sub : W ⊆ Ω)
    (hno_zero : ∀ u ∈ closure Ω \ W, A u ≠ 0) :
    IsAdmissibleMap i A W ∧ sPlusDegree i F A W = sPlusDegree i F A Ω := by
  have hcl_sub : closure W ⊆ closure Ω := closure_mono hW_sub
  have hAW : IsAdmissibleMap i A W :=
    { isOpen_domain := hW_open
      isBounded_domain := hA.isBounded_domain.subset hW_sub
      isBoundedOn := hA.isBoundedOn.mono hcl_sub
      isDemiContinuousOn := hA.isDemiContinuousOn.mono hcl_sub
      isSPlusOn := hA.isSPlusOn.mono hcl_sub
      satisfiesConditionHOn := hA.satisfiesConditionHOn.mono hcl_sub
      zero_notMem_frontier := by
        rintro ⟨u, hu_fr, hAu⟩
        refine hno_zero u ⟨hcl_sub hu_fr.1, ?_⟩ hAu
        intro huW
        exact hu_fr.2 (hW_open.interior_eq.symm ▸ huW) }
  refine ⟨hAW, ?_⟩
  obtain ⟨N₀, hN₀⟩ := hA.exists_sPlusDegree_eq_brouwerDegree hrefl F
  obtain ⟨N₁, hN₁⟩ := hAW.exists_sPlusDegree_eq_brouwerDegree hrefl F
  have hev : ∃ N₂ : ℕ, ∀ n ≥ N₂,
      (0 : EuclideanSpace ℝ (Fin n)) ∉
        galerkinMap i F A n '' (closure (galerkinDomain F Ω n) \ galerkinDomain F W n) := by
    by_contra hcon; push Not at hcon
    obtain ⟨m, hm_mono, c, hc_diff, hc_zero⟩ :
        ∃ (m : ℕ → ℕ), StrictMono m ∧
          ∃ (c : ∀ k : ℕ, EuclideanSpace ℝ (Fin (m k))),
            (∀ k : ℕ, c k ∈ closure (galerkinDomain F Ω (m k)) \ galerkinDomain F W (m k)) ∧
            (∀ k : ℕ, galerkinMap i F A (m k) (c k) = 0) := by
      let step : ℕ → Σ' n : ℕ, {c : EuclideanSpace ℝ (Fin n) //
          c ∈ closure (galerkinDomain F Ω n) \ galerkinDomain F W n ∧
          galerkinMap i F A n c = 0} := fun k ↦
        let n := (hcon k).choose
        let hc := (hcon k).choose_spec.2.choose
        ⟨n, ⟨hc, (hcon k).choose_spec.2.choose_spec.1, (hcon k).choose_spec.2.choose_spec.2⟩⟩
      let m : ℕ → ℕ := Nat.rec (step 0).1 fun _ acc ↦ (step (acc + 1)).1
      have hm_mono : StrictMono m := strictMono_nat_of_lt_succ fun k ↦
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hcon (m k + 1)).choose_spec.1
      let c : ∀ k : ℕ, EuclideanSpace ℝ (Fin (m k)) :=
        Nat.rec (step 0).2.1 fun k _ ↦ (step (m k + 1)).2.1
      refine ⟨m, hm_mono, c, fun k ↦ ?_, fun k ↦ ?_⟩
      · cases k with | zero => exact (step 0).2.2.1 | succ k => exact (step (m k + 1)).2.2.1
      · cases k with | zero => exact (step 0).2.2.2 | succ k => exact (step (m k + 1)).2.2.2
    let u : ℕ → Y := fun k ↦ F.coordCLM (m k) (c k)
    have hu_diff : ∀ k : ℕ, u k ∈ closure Ω \ W := fun k ↦ by
      refine ⟨?_, fun huW ↦ (hc_diff k).2 huW⟩
      have hcl_im := image_closure_subset_closure_image (F.coordCLM (m k)).continuous
        (Set.mem_image_of_mem (F.coordCLM (m k)) (hc_diff k).1)
      exact closure_mono (Set.image_preimage_subset _ _) hcl_im
    have hu_mem : ∀ k : ℕ, u k ∈ (closure Ω \ W) ∩ (F.subspace (m k) : Set Y) := fun k ↦
      ⟨hu_diff k, F.coordCLM_mem_subspace (m k) (c k)⟩
    have hcl_diff : IsClosed (closure Ω \ W) := isClosed_closure.sdiff hW_open
    obtain ⟨z, hz_diff, hAz⟩ := exists_zero_of_finiteRank_zeros hrefl hA.isBounded_domain
      hA.isBoundedOn hA.isDemiContinuousOn hA.isSPlusOn hA.satisfiesConditionHOn
      hcl_diff Set.sdiff_subset hm_mono hu_mem hc_zero
    exact hno_zero z hz_diff hAz
  obtain ⟨N₂, hN₂⟩ := hev
  let N := max (max N₀ N₁) N₂
  refine sPlusDegree_eq_brouwerDegree_of_forall_eq N (sPlusDegree i F A Ω) fun n hn ↦ ?_
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  rw [← hN₀ n hn₀]
  have hopen_n : IsOpen (galerkinDomain F Ω n) := isOpen_galerkinDomain F hA.isOpen_domain n
  have hbdd_n : Bornology.IsBounded (galerkinDomain F Ω n) :=
    isBounded_galerkinDomain F hA.isBounded_domain n
  have hcont_n : ContinuousOn (galerkinMap i F A n) (closure (galerkinDomain F Ω n)) :=
    continuousOn_galerkinMap_closure F hA.isDemiContinuousOn n
  have hopenW_n : IsOpen (galerkinDomain F W n) := isOpen_galerkinDomain F hW_open n
  have hdom_sub : galerkinDomain F W n ⊆ galerkinDomain F Ω n := Set.preimage_mono hW_sub
  have himg_n : (0 : EuclideanSpace ℝ (Fin n)) ∉
      galerkinMap i F A n '' (closure (galerkinDomain F Ω n) \ galerkinDomain F W n) := hN₂ n hn₂
  exact (Dynamics.brouwerDegree_excision
    hopen_n hbdd_n hcont_n hopenW_n hdom_sub himg_n).symm

private lemma sPlusDegree_id_sub_compact_ball_eq_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H))
    (F : GalerkinFiltration H)
    {Φ : H → H} (hΦ_cont : Continuous Φ)
    (hΦ_comp : ∀ s : Set H, Bornology.IsBounded s → IsCompact (closure (Φ '' s)))
    {M_Φ : ℝ} (hM_Φ_nn : 0 ≤ M_Φ) (hΦ_bdd : ∀ u : H, ‖Φ u‖ ≤ M_Φ)
    {lam R : ℝ} (hR : |lam| * M_Φ < R) :
    sPlusDegree (ContinuousLinearMap.id ℝ H) F
      (fun u : H ↦ InnerProductSpace.toDual ℝ H (u - lam • Φ u)) (Metric.ball (0 : H) R) = 1 := by
  have hbound_nn : 0 ≤ |lam| * M_Φ := mul_nonneg (abs_nonneg _) hM_Φ_nn
  have hR_pos : 0 < R := lt_of_le_of_lt hbound_nn hR
  let Ω : Set H := Metric.ball (0 : H) R
  let C_comp : Set H := (fun p : ℝ × H ↦ (p.1 * lam) • p.2) ''
    (Icc (0 : ℝ) 1 ×ˢ closure (Φ '' Ω))
  have hC_comp : IsCompact C_comp :=
    (isCompact_Icc.prod (hΦ_comp Ω Metric.isBounded_ball)).image
      ((continuous_fst.mul continuous_const).smul continuous_snd)
  let G : ℝ → H → H := fun t u ↦ (t * lam) • Φ u
  have hG_cont : Continuous (Function.uncurry G) :=
    (continuous_fst.mul continuous_const).smul (hΦ_cont.comp continuous_snd)
  have hhom : IsAdmissibleHomotopy (ContinuousLinearMap.id ℝ H)
      (fun t u ↦ InnerProductSpace.toDual ℝ H (u - G t u)) Ω := by
    refine isAdmissibleHomotopy_id_sub_compact Metric.isOpen_ball Metric.isBounded_ball
      hC_comp hG_cont ?_ ?_
    · intro t ht u hu
      refine ⟨(t, Φ u), ⟨ht, ?_⟩, rfl⟩
      exact image_closure_subset_closure_image hΦ_cont (Set.mem_image_of_mem _ hu)
    · intro t ht u hu_fr hzero
      rw [frontier_ball (0 : H) hR_pos.ne', Metric.mem_sphere, dist_zero_right] at hu_fr
      have hle : ‖G t u‖ ≤ |lam| * M_Φ := by
        dsimp only [G]
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
        have ht1 : t * |lam| ≤ 1 * |lam| :=
          mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
        rw [one_mul] at ht1
        calc
          t * |lam| * ‖Φ u‖ ≤ |lam| * ‖Φ u‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
          _ ≤ |lam| * M_Φ := mul_le_mul_of_nonneg_left (hΦ_bdd u) (abs_nonneg _)
      have hpos : 0 < ‖u - G t u‖ := by
        have htri := norm_sub_norm_le u (G t u)
        linarith
      exact absurd hzero (norm_pos_iff.mp hpos)
  have h1_eq : (fun u : H ↦ InnerProductSpace.toDual ℝ H (u - G 1 u)) =
      fun u : H ↦ InnerProductSpace.toDual ℝ H (u - lam • Φ u) := by
    ext u y; simp [G]
  have h0_eq : (fun u : H ↦ InnerProductSpace.toDual ℝ H (u - G 0 u)) =
      fun u : H ↦ InnerProductSpace.toDual ℝ H u := by
    ext u y; simp [G]
  have hdeg_eq := hhom.sPlusDegree_eq hrefl F
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  rw [h1_eq, h0_eq] at hdeg_eq
  exact hdeg_eq.symm.trans
    (sPlusDegree_hilbertDual_eq_one F Metric.isOpen_ball
      Metric.isBounded_ball (Metric.mem_ball_self hR_pos)
      (fun u v ↦ InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := H)))

/-- Global degree normalization (`main.tex:536–537`): for any radius
$R > |\lambda| (\|\hat{K}\|_\infty + \|\hat{K}'\|_\infty)\sqrt{2\pi}$,
$$\deg_{S_+}(A_\lambda, B_R(0)) = 1.$$ -/
theorem sPlusDegree_doiOpAsYDual_ball_eq_one (K : DoiKernel) (lam : ℝ) {R : ℝ}
    (hR : |lam| * ((K.supNorm + K.derivBound) * Real.sqrt (2 * Real.pi)) < R) :
    sPlusDegree (ContinuousLinearMap.id ℝ DoiY) doiGalerkinFiltration
      (doiOpAsYDual K lam) (Metric.ball (0 : DoiY) R) = 1 :=
  have : TopologicalSpace.SeparableSpace DoiY := separableSpace_doiY
  sPlusDegree_id_sub_compact_ball_eq_one surjective_inclusionInDoubleDual_doiY
    doiGalerkinFiltration (continuous_doiGammaY K)
    (fun _ hs ↦ isCompact_closure_image_doiGammaY K hs)
    (mul_nonneg (add_nonneg K.supNorm_pos.le K.derivBound_nonneg) (Real.sqrt_nonneg _))
    (norm_doiGammaY_le K) hR

private lemma sPlusDegree_nonlinear_eq_linearization {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H))
    (F : GalerkinFiltration H)
    {Φ : H → H} (hΦ_cont : Continuous Φ)
    (hΦ_comp : ∀ s : Set H, Bornology.IsBounded s → IsCompact (closure (Φ '' s)))
    {T_lin : H →L[ℝ] H} (hT_comp : IsCompactOperator (T_lin : H → H))
    {u : H} (hu : u - Φ u = 0)
    (hdA_fderiv : HasFDerivAt (fun w : H ↦ w - Φ w) (1 - T_lin) u)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀_le : ∀ h : H, c₀ * ‖h‖ ≤ ‖(1 - T_lin) h‖)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r ∈ Ioo (0 : ℝ) r₀,
      sPlusDegree (ContinuousLinearMap.id ℝ H) F
        (fun w ↦ InnerProductSpace.toDual ℝ H (w - Φ w)) (Metric.ball u r) =
      sPlusDegree (ContinuousLinearMap.id ℝ H) F
        (fun w ↦ InnerProductSpace.toDual ℝ H ((1 - T_lin) (w - u))) (Metric.ball u r) := by
  have hlittleO := hdA_fderiv.isLittleO.def (half_pos hc₀_pos)
  rw [Metric.eventually_nhds_iff] at hlittleO
  obtain ⟨δ₁, hδ₁_pos, hδ₁_bound⟩ := hlittleO
  let r : ℝ := min (r₀ / 2) (δ₁ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (half_pos hδ₁_pos)
  have hr_lt : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  refine ⟨r, ⟨hr_pos, hr_lt⟩, ?_⟩
  let B_u : Set H := Metric.ball u r
  let G₁ : ℝ → H → H := fun t w ↦ (1 - t) • Φ w + t • (u + T_lin (w - u))
  have hG₁_id : ∀ (t : ℝ) (w : H),
      w - G₁ t w = (1 - t) • (w - Φ w) + t • (1 - T_lin) (w - u) := fun t w ↦ by
    dsimp only [G₁]
    simp only [sub_apply, one_apply_eq_self]
    module
  have hcomp_lin_u : IsCompact (closure ((fun w : H ↦ u + T_lin (w - u)) '' B_u)) := by
    have hcomp_ball : IsCompact (closure ((T_lin : H → H) '' Metric.ball (0 : H) r)) :=
      (isCompactOperator_iff_isCompact_closure_image_ball T_lin.toLinearMap hr_pos).mp hT_comp
    have hc_shift : IsCompact ((fun y : H ↦ u + y) ''
        closure ((T_lin : H → H) '' Metric.ball (0 : H) r)) :=
      hcomp_ball.image (continuous_const.add continuous_id)
    refine hc_shift.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc_shift.isClosed)
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨T_lin (w - u), subset_closure ?_, rfl⟩
    refine ⟨w - u, ?_, rfl⟩
    simpa [B_u, Metric.mem_ball, dist_eq_norm] using hw
  let C₁ : Set H := (fun p : ℝ × (H × H) ↦ (1 - p.1) • p.2.1 + p.1 • p.2.2) ''
    (Icc (0 : ℝ) 1 ×ˢ
      ((closure (Φ '' B_u)) ×ˢ (closure ((fun w : H ↦ u + T_lin (w - u)) '' B_u))))
  have hC₁_comp : IsCompact C₁ :=
    (isCompact_Icc.prod ((hΦ_comp B_u Metric.isBounded_ball).prod hcomp_lin_u)).image
      (((continuous_const.sub continuous_fst).smul continuous_snd.fst).add
        (continuous_fst.smul continuous_snd.snd))
  have hhom₁ : IsAdmissibleHomotopy (ContinuousLinearMap.id ℝ H)
      (fun t w ↦ InnerProductSpace.toDual ℝ H (w - G₁ t w)) B_u := by
    refine isAdmissibleHomotopy_id_sub_compact Metric.isOpen_ball Metric.isBounded_ball
      hC₁_comp ?_ ?_ ?_
    · exact ((continuous_const.sub continuous_fst).smul (hΦ_cont.comp continuous_snd)).add
        (continuous_fst.smul (continuous_const.add
          (T_lin.continuous.comp (continuous_snd.sub continuous_const))))
    · intro t ht w hw
      refine ⟨(t, (Φ w, u + T_lin (w - u))), ⟨ht, ?_, ?_⟩, rfl⟩
      · exact image_closure_subset_closure_image hΦ_cont (Set.mem_image_of_mem _ hw)
      · exact image_closure_subset_closure_image
          (continuous_const.add (T_lin.continuous.comp (continuous_id.sub continuous_const)))
          (Set.mem_image_of_mem _ hw)
    · intro t ht w hw_fr hzero
      rw [frontier_ball u hr_pos.ne', Metric.mem_sphere, dist_eq_norm] at hw_fr
      have hw_lt_δ : dist w u < δ₁ := by
        rw [dist_eq_norm, hw_fr]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
      have hrem : ‖(w - Φ w) - (1 - T_lin) (w - u)‖ ≤ (c₀ / 2) * ‖w - u‖ := by
        have hb := hδ₁_bound hw_lt_δ
        rw [hu, sub_zero] at hb
        exact hb
      have hbound_t : (c₀ / 2) * r ≤ ‖w - G₁ t w‖ := by
        rw [hG₁_id]
        have hid_split : (1 - t) • (w - Φ w) + t • (1 - T_lin) (w - u) =
            (1 - T_lin) (w - u) + (1 - t) • ((w - Φ w) - (1 - T_lin) (w - u)) := by module
        rw [hid_split]
        have h1 : ‖(1 - t) • ((w - Φ w) - (1 - T_lin) (w - u))‖ ≤ (c₀ / 2) * r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
          calc
            (1 - t) * ‖(w - Φ w) - (1 - T_lin) (w - u)‖
                ≤ 1 * ‖(w - Φ w) - (1 - T_lin) (w - u)‖ :=
                  mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _)
            _ ≤ (c₀ / 2) * ‖w - u‖ := by simpa using hrem
            _ = (c₀ / 2) * r := by rw [hw_fr]
        have h2 : c₀ * r ≤ ‖(1 - T_lin) (w - u)‖ := by rw [← hw_fr]; exact hc₀_le (w - u)
        have htri := norm_sub_norm_le ((1 - T_lin) (w - u))
          (-((1 - t) • ((w - Φ w) - (1 - T_lin) (w - u))))
        rw [sub_neg_eq_add, norm_neg] at htri
        linarith
      have hpos : 0 < ‖w - G₁ t w‖ := lt_of_lt_of_le (by positivity) hbound_t
      exact absurd hzero (norm_pos_iff.mp hpos)
  have h0 : (fun w ↦ InnerProductSpace.toDual ℝ H (w - G₁ 0 w)) =
      fun w ↦ InnerProductSpace.toDual ℝ H (w - Φ w) := by
    ext w y; rw [hG₁_id]; simp
  have h1 : (fun w ↦ InnerProductSpace.toDual ℝ H (w - G₁ 1 w)) =
      fun w ↦ InnerProductSpace.toDual ℝ H ((1 - T_lin) (w - u)) := by
    ext w y; rw [hG₁_id]; simp
  rw [← h0, ← h1]
  exact (hhom₁.sPlusDegree_eq hrefl F (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)).symm

private lemma sPlusDegree_linear_shift_eq_one_abstract {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H))
    (F : GalerkinFiltration H)
    {T_lin : H →L[ℝ] H} (hT_comp : IsCompactOperator (T_lin : H → H))
    (hinj_t : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (1 - t • T_lin : H →L[ℝ] H))
    (u : H) {r : ℝ} (hr_pos : 0 < r) :
    sPlusDegree (ContinuousLinearMap.id ℝ H) F
      (fun w ↦ InnerProductSpace.toDual ℝ H ((1 - T_lin) (w - u))) (Metric.ball u r) = 1 := by
  let B_u : Set H := Metric.ball u r
  let G₂ : ℝ → H → H := fun t w ↦ u + t • T_lin (w - u)
  have hcomp_lin_ball :
      IsCompact (closure ((T_lin : H → H) '' Metric.ball (0 : H) (r + 1))) :=
    (isCompactOperator_iff_isCompact_closure_image_ball
      T_lin.toLinearMap (by positivity)).mp hT_comp
  let C₂ : Set H := (fun p : ℝ × H ↦ u + p.1 • p.2) ''
    (Icc (0 : ℝ) 1 ×ˢ closure ((T_lin : H → H) '' Metric.ball (0 : H) (r + 1)))
  have hC₂_comp : IsCompact C₂ :=
    (isCompact_Icc.prod hcomp_lin_ball).image
      (continuous_const.add (continuous_fst.smul continuous_snd))
  have hhom₂ : IsAdmissibleHomotopy (ContinuousLinearMap.id ℝ H)
      (fun t w ↦ InnerProductSpace.toDual ℝ H (w - G₂ t w)) B_u := by
    refine isAdmissibleHomotopy_id_sub_compact Metric.isOpen_ball Metric.isBounded_ball
      hC₂_comp ?_ ?_ ?_
    · exact continuous_const.add (continuous_fst.smul
        (T_lin.continuous.comp (continuous_snd.sub continuous_const)))
    · intro t ht w hw
      refine ⟨(t, T_lin (w - u)), ⟨ht, subset_closure ?_⟩, rfl⟩
      refine ⟨w - u, ?_, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hcb := Metric.closure_ball_subset_closedBall hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hcb
      linarith
    · intro t ht w hw_fr hzero
      rw [frontier_ball u hr_pos.ne', Metric.mem_sphere, dist_eq_norm] at hw_fr
      have hw_sub_ne : w - u ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hw_fr; exact hr_pos.ne hw_fr
      apply hw_sub_ne
      apply hinj_t t ht
      rw [map_zero]
      have heq_t : (1 - t • T_lin : H →L[ℝ] H) (w - u) = w - G₂ t w := by
        dsimp only [G₂]
        simp only [sub_apply, one_apply_eq_self, smul_apply]
        abel
      rw [heq_t]
      exact hzero
  have hdeg₂ : sPlusDegree (ContinuousLinearMap.id ℝ H) F
      (fun w ↦ InnerProductSpace.toDual ℝ H ((1 - T_lin) (w - u))) B_u =
      sPlusDegree (ContinuousLinearMap.id ℝ H) F
        (fun w ↦ InnerProductSpace.toDual ℝ H (w - u)) B_u := by
    have h1 : (fun w ↦ InnerProductSpace.toDual ℝ H (w - G₂ 1 w)) =
        fun w ↦ InnerProductSpace.toDual ℝ H ((1 - T_lin) (w - u)) := by
      ext w y
      dsimp only [G₂]
      simp only [sub_apply, one_apply_eq_self, one_smul]
      congr 2; abel
    have h0 : (fun w ↦ InnerProductSpace.toDual ℝ H (w - G₂ 0 w)) =
        fun w ↦ InnerProductSpace.toDual ℝ H (w - u) := by
      ext w y; simp [G₂]
    rw [← h1, ← h0]
    exact hhom₂.sPlusDegree_eq hrefl F
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  let R' : ℝ := ‖u‖ + r + 1
  have hR'_pos : 0 < R' := by dsimp [R']; positivity
  have hBu_sub : B_u ⊆ Metric.ball (0 : H) R' := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hw
    calc
      ‖w‖ = ‖u + (w - u)‖ := by abel_nf
      _ ≤ ‖u‖ + ‖w - u‖ := norm_add_le _ _
      _ < R' := by dsimp [R']; linarith
  let G₃ : ℝ → H → H := fun t _ ↦ (1 - t) • u
  let C₃ : Set H := (fun t : ℝ ↦ (1 - t) • u) '' Icc (0 : ℝ) 1
  have hC₃_comp : IsCompact C₃ :=
    isCompact_Icc.image ((continuous_const.sub continuous_id).smul continuous_const)
  have hhom₃ : IsAdmissibleHomotopy (ContinuousLinearMap.id ℝ H)
      (fun t w ↦ InnerProductSpace.toDual ℝ H (w - G₃ t w)) (Metric.ball (0 : H) R') := by
    refine isAdmissibleHomotopy_id_sub_compact Metric.isOpen_ball Metric.isBounded_ball
      hC₃_comp ((continuous_const.sub continuous_fst).smul continuous_const)
      (fun t ht _ _ ↦ ⟨t, ht, rfl⟩) ?_
    intro t ht w hw_fr hzero
    rw [frontier_ball (0 : H) hR'_pos.ne', Metric.mem_sphere, dist_zero_right] at hw_fr
    have hle : ‖G₃ t w‖ ≤ ‖u‖ := by
      dsimp only [G₃]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
    have hpos : 0 < ‖w - G₃ t w‖ := by
      have htri := norm_sub_norm_le w (G₃ t w)
      dsimp [R'] at hw_fr
      linarith
    exact absurd hzero (norm_pos_iff.mp hpos)
  have hadm_shift : IsAdmissibleMap (ContinuousLinearMap.id ℝ H)
      (fun w ↦ InnerProductSpace.toDual ℝ H (w - u)) (Metric.ball (0 : H) R') := by
    have h0 : (fun w ↦ InnerProductSpace.toDual ℝ H (w - G₃ 0 w)) =
        fun w ↦ InnerProductSpace.toDual ℝ H (w - u) := by
      ext w y; simp [G₃]
    rw [← h0]
    exact hhom₃.isAdmissibleMap (left_mem_Icc.mpr zero_le_one)
  have hexc := (sPlusDegree_excision hrefl F
    hadm_shift Metric.isOpen_ball hBu_sub (fun w hw hzero ↦ by
      have hval := congrArg (fun f : StrongDual ℝ H ↦ f (w - u)) hzero
      rw [InnerProductSpace.toDual_apply_apply, zero_apply, inner_self_eq_zero,
        sub_eq_zero] at hval
      exact hw.2 (hval ▸ Metric.mem_ball_self hr_pos))).2
  have hdeg₃ : sPlusDegree (ContinuousLinearMap.id ℝ H) F
      (fun w ↦ InnerProductSpace.toDual ℝ H (w - u)) (Metric.ball (0 : H) R') = 1 := by
    have h0 : (fun w ↦ InnerProductSpace.toDual ℝ H (w - G₃ 0 w)) =
        fun w ↦ InnerProductSpace.toDual ℝ H (w - u) := by
      ext w y; simp [G₃]
    have h1 : (fun w ↦ InnerProductSpace.toDual ℝ H (w - G₃ 1 w)) =
        fun w ↦ InnerProductSpace.toDual ℝ H w := by
      ext w y; simp [G₃]
    rw [← h0]
    refine (hhom₃.sPlusDegree_eq hrefl F
      (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)).trans ?_
    rw [h1]
    exact sPlusDegree_hilbertDual_eq_one F Metric.isOpen_ball
      Metric.isBounded_ball (Metric.mem_ball_self hR'_pos)
      (fun w y ↦ InnerProductSpace.toDual_apply_apply)
  rw [hdeg₂, hexc, hdeg₃]

private lemma sPlusDegree_doiOpAsYDual_nhds_zero_eq_one (K : DoiKernel) {lam : ℝ}
    (hlam : lam < K.supNorm⁻¹) {u : DoiY} (hu : doiOpY K lam u = 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r ∈ Ioo (0 : ℝ) r₀,
      sPlusDegree (ContinuousLinearMap.id ℝ DoiY) doiGalerkinFiltration
        (doiOpAsYDual K lam) (Metric.ball u r) = 1 := by
  have : TopologicalSpace.SeparableSpace DoiY := separableSpace_doiY
  have hlam_div : lam < 1 / K.supNorm := by rwa [one_div]
  have hlam_mul : lam * K.supNorm < 1 := (lt_div_iff₀ K.supNorm_pos).mp hlam_div
  let T_lin : DoiY →L[ℝ] DoiY := lam • doiGammaFDeriv K u
  let dA : DoiY →L[ℝ] DoiY := 1 - T_lin
  have hdA_fderiv : HasFDerivAt (fun w : DoiY ↦ w - lam • doiGammaY K w) dA u :=
    (hasFDerivAt_id u).sub ((hasFDerivAt_doiGammaY K u).const_smul lam)
  have hcomp : IsCompactOperator (T_lin : DoiY → DoiY) :=
    (isCompactOperator_doiGammaFDeriv K u).smul lam
  have hinj : Function.Injective dA :=
    LinearMap.ker_eq_bot.mp (ker_sub_smul_doiGammaFDeriv_eq_bot K u hlam_mul)
  have : FiniteDimensional ℝ (DoiY ⧸ LinearMap.range dA.toLinearMap) :=
    IsCompactOperator.finiteDimensional_quotient_range_one_sub hcomp
  have hbij : Function.Bijective dA :=
    ContinuousLinearMap.bijective_of_injective_of_index_eq_zero dA hinj
      (ContinuousLinearMap.index_one_sub_eq_zero hcomp)
  let e : DoiY ≃L[ℝ] DoiY := ContinuousLinearEquiv.ofBijective dA
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  let c₀ : ℝ := (‖(e.symm : DoiY →L[ℝ] DoiY)‖ + 1)⁻¹
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le : ∀ h : DoiY, c₀ * ‖h‖ ≤ ‖dA h‖ := fun h ↦ by
    have h1 : ‖h‖ ≤ (‖(e.symm : DoiY →L[ℝ] DoiY)‖ + 1) * ‖dA h‖ := by
      calc
        ‖h‖ = ‖e.symm (e h)‖ := by rw [e.symm_apply_apply]
        _ ≤ ‖(e.symm : DoiY →L[ℝ] DoiY)‖ * ‖e h‖ := (e.symm : DoiY →L[ℝ] DoiY).le_opNorm _
        _ ≤ (‖(e.symm : DoiY →L[ℝ] DoiY)‖ + 1) * ‖dA h‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    dsimp only [c₀]
    rwa [inv_mul_le_iff₀ (by positivity)]
  have hΦ_comp : ∀ s : Set DoiY, Bornology.IsBounded s →
      IsCompact (closure ((fun w : DoiY ↦ lam • doiGammaY K w) '' s)) := by
    intro s hs
    by_cases hlam0 : lam = 0
    · subst hlam0
      have heq0 : (fun w : DoiY ↦ (0 : ℝ) • doiGammaY K w) '' s ⊆ {(0 : DoiY)} := by
        rintro _ ⟨w, _, rfl⟩; simp
      exact isCompact_singleton.of_isClosed_subset isClosed_closure
        (closure_minimal heq0 isClosed_singleton)
    · have hc_img : IsCompact ((fun y : DoiY ↦ lam • y) '' closure (doiGammaY K '' s)) :=
        (isCompact_closure_image_doiGammaY K hs).image (continuous_id.const_smul lam)
      refine hc_img.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc_img.isClosed)
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨doiGammaY K w, subset_closure (Set.mem_image_of_mem _ hw), rfl⟩
  obtain ⟨r, hr_mem, hdeg_eq⟩ := sPlusDegree_nonlinear_eq_linearization
    surjective_inclusionInDoubleDual_doiY doiGalerkinFiltration
    ((continuous_doiGammaY K).const_smul lam) hΦ_comp hcomp hu hdA_fderiv hc₀_pos hc₀_le hr₀
  have hinj_t : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (1 - t • T_lin : DoiY →L[ℝ] DoiY) := by
    intro t ht
    rw [show (1 - t • T_lin : DoiY →L[ℝ] DoiY) = 1 - (t * lam) • doiGammaFDeriv K u by
      dsimp only [T_lin]; rw [smul_smul]]
    refine LinearMap.ker_eq_bot.mp (ker_sub_smul_doiGammaFDeriv_eq_bot K u ?_)
    by_cases h0 : 0 ≤ lam
    · have htm : t * lam ≤ 1 * lam := mul_le_mul_of_nonneg_right ht.2 h0
      rw [one_mul] at htm
      calc
        t * lam * K.supNorm ≤ lam * K.supNorm :=
          mul_le_mul_of_nonneg_right htm K.supNorm_pos.le
        _ < 1 := hlam_mul
    · push Not at h0
      have hnonpos : t * lam * K.supNorm ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht.1 h0.le) K.supNorm_pos.le
      linarith
  exact ⟨r, hr_mem, hdeg_eq.trans
    (sPlusDegree_linear_shift_eq_one_abstract surjective_inclusionInDoubleDual_doiY
      doiGalerkinFiltration hcomp hinj_t u hr_mem.1)⟩

private lemma sPlusDegree_biUnion_finset_balls (K : DoiKernel) (lam : ℝ)
    {S_fin : Finset DoiY}
    {r : ℝ} (hr_pos : 0 < r)
    (hball_iso : ∀ w ∈ S_fin, ∀ z ∈ Metric.closedBall w r, doiOpY K lam z = 0 → z = w)
    (hdisj : (S_fin : Set DoiY).PairwiseDisjoint fun w ↦ Metric.ball w r)
    (hball_deg : ∀ w ∈ S_fin,
      sPlusDegree (ContinuousLinearMap.id ℝ DoiY) doiGalerkinFiltration
        (doiOpAsYDual K lam) (Metric.ball w r) = 1) :
    ∀ T : Finset DoiY, (T : Set DoiY) ⊆ S_fin →
      IsAdmissibleMap (ContinuousLinearMap.id ℝ DoiY) (doiOpAsYDual K lam)
        (⋃ w ∈ T, Metric.ball w r) ∧
      sPlusDegree (ContinuousLinearMap.id ℝ DoiY) doiGalerkinFiltration
        (doiOpAsYDual K lam) (⋃ w ∈ T, Metric.ball w r) = (T.card : ℤ) := by
  classical
  have : TopologicalSpace.SeparableSpace DoiY := separableSpace_doiY
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.card_empty,
      Nat.cast_zero]
    refine ⟨isAdmissibleMap_doiOpAsYDual K lam isOpen_empty Bornology.isBounded_empty
      (fun _ h ↦ by simp at h), ?_⟩
    refine sPlusDegree_eq_brouwerDegree_of_forall_eq 0 0 fun n _ ↦ ?_
    have hemp : galerkinDomain doiGalerkinFiltration (∅ : Set DoiY) n = ∅ := by
      rw [galerkinDomain_def, Set.preimage_empty]
    rw [hemp]
    exact Dynamics.brouwerDegree_empty _ _
  | insert a T' ha ih =>
    intro hT_sub
    have haS : a ∈ S_fin := hT_sub (Finset.mem_insert_self a T')
    have hT'_sub : (T' : Set DoiY) ⊆ S_fin := fun x hx ↦ hT_sub (Finset.mem_insert_of_mem hx)
    obtain ⟨_, hdeg_T'⟩ := ih hT'_sub
    have hunion_eq : (⋃ w ∈ insert a T', Metric.ball w r) =
        Metric.ball a r ∪ (⋃ w ∈ T', Metric.ball w r) := by
      ext z
      simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop, Set.mem_union]
      constructor
      · rintro ⟨w, rfl | hw, hz⟩
        · exact Or.inl hz
        · exact Or.inr ⟨w, hw, hz⟩
      · rintro (hz | ⟨w, hw, hz⟩)
        · exact ⟨a, Or.inl rfl, hz⟩
        · exact ⟨w, Or.inr hw, hz⟩
    have hdisj_a : Disjoint (Metric.ball a r) (⋃ w ∈ T', Metric.ball w r) := by
      rw [Set.disjoint_iUnion_right]
      intro w; rw [Set.disjoint_iUnion_right]; intro hw
      exact hdisj haS (hT'_sub hw) (fun h_eq ↦ ha (h_eq ▸ hw))
    have hopen_u : IsOpen (Metric.ball a r ∪ ⋃ w ∈ T', Metric.ball w r) :=
      Metric.isOpen_ball.union (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
    have hbdd_u : Bornology.IsBounded (Metric.ball a r ∪ ⋃ w ∈ T', Metric.ball w r) := by
      refine Metric.isBounded_ball.union ?_
      rw [Bornology.isBounded_biUnion_finset]
      intro _ _
      exact Metric.isBounded_ball
    have hadm_ins : IsAdmissibleMap (ContinuousLinearMap.id ℝ DoiY) (doiOpAsYDual K lam)
        (Metric.ball a r ∪ (⋃ w ∈ T', Metric.ball w r)) :=
      isAdmissibleMap_doiOpAsYDual K lam hopen_u hbdd_u
        (fun z hz_fr hAz ↦ by
          have hz_not_int := hz_fr.2
          rw [hopen_u.interior_eq] at hz_not_int
          have hcl_union : closure (Metric.ball a r ∪ (⋃ w ∈ T', Metric.ball w r)) =
              Metric.closedBall a r ∪ (⋃ w ∈ T', Metric.closedBall w r) := by
            rw [closure_union, closure_ball a hr_pos.ne']
            congr 1
            have hbi : (⋃ w ∈ T', Metric.ball w r) = ⋃ w : T', Metric.ball (w : DoiY) r := by
              ext x; simp
            have hbi_cl : (⋃ w ∈ T', Metric.closedBall w r) =
                ⋃ w : T', Metric.closedBall (w : DoiY) r := by
              ext x; simp
            rw [hbi, hbi_cl, closure_iUnion_of_finite]
            exact iUnion_congr fun w ↦ closure_ball (w : DoiY) hr_pos.ne'
          have hz_in_cl := hz_fr.1
          rw [hcl_union] at hz_in_cl
          rcases hz_in_cl with hza | hzT
          · have hza_eq : z = a := hball_iso a haS z hza hAz
            exact hz_not_int (Or.inl (hza_eq ▸ Metric.mem_ball_self hr_pos))
          · obtain ⟨w, hwT, hzw⟩ := Set.mem_iUnion₂.mp hzT
            have hzw_eq : z = w := hball_iso w (hT'_sub hwT) z hzw hAz
            have hw_mem : z ∈ Metric.ball w r := hzw_eq ▸ Metric.mem_ball_self hr_pos
            exact hz_not_int (Or.inr (Set.mem_iUnion₂.mpr ⟨w, hwT, hw_mem⟩)))
    have hadd := (sPlusDegree_union_of_disjoint surjective_inclusionInDoubleDual_doiY
      doiGalerkinFiltration hadm_ins Metric.isOpen_ball
      (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball) hdisj_a).2.2
    rw [hunion_eq]
    refine ⟨hadm_ins, ?_⟩
    rw [hadd, hball_deg a haS, hdeg_T', Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    ring

/-! ### Part 2: Uniqueness of the Trivial Solution for $\lambda < \|\hat{K}\|_\infty^{-1}$
(Theorem 4.4(1)) -/

private lemma exists_finset_zero_cover_doiOpY (K : DoiKernel) {lam : ℝ} (hlam : lam < K.supNorm⁻¹)
    {R : ℝ} (hsol_in_ball : ∀ w : DoiY, doiOpY K lam w = 0 → w ∈ Metric.ball (0 : DoiY) R) :
    ∃ (S_fin : Finset DoiY) (r_w : DoiY → ℝ),
      (∀ w ∈ S_fin, doiOpY K lam w = 0) ∧
      (∀ w ∈ S_fin, 0 < r_w w) ∧
      (∀ w ∈ S_fin, Metric.closedBall w (r_w w) ⊆ Metric.ball (0 : DoiY) R) ∧
      (∀ w ∈ S_fin, ∀ z ∈ Metric.closedBall w (r_w w), doiOpY K lam z = 0 → z = w) ∧
      (∀ w ∈ S_fin,
        sPlusDegree (ContinuousLinearMap.id ℝ DoiY) doiGalerkinFiltration
          (doiOpAsYDual K lam) (Metric.ball w (r_w w)) = 1) ∧
      (∀ w : DoiY, doiOpY K lam w = 0 → w ∈ S_fin) := by
  classical
  let Ω : Set DoiY := Metric.ball (0 : DoiY) R
  let Z : Set DoiY := {w ∈ closure Ω | doiOpY K lam w = 0}
  have hcont_op : Continuous (doiOpY K lam) :=
    continuous_id.sub ((continuous_doiGammaY K).const_smul lam)
  have hZ_comp : IsCompact Z := by
    have hZ_closed : IsClosed Z := isClosed_closure.inter (isClosed_eq hcont_op continuous_const)
    let K_img : Set DoiY := (fun y : DoiY ↦ lam • y) '' closure (doiGammaY K '' Ω)
    have hK_comp : IsCompact K_img :=
      (isCompact_closure_image_doiGammaY K Metric.isBounded_ball).image
        (continuous_id.const_smul lam)
    refine hK_comp.of_isClosed_subset hZ_closed fun w hw ↦ ?_
    have hw_eq : w = lam • doiGammaY K w := sub_eq_zero.mp hw.2
    refine ⟨doiGammaY K w, ?_, hw_eq.symm⟩
    exact image_closure_subset_closure_image (continuous_doiGammaY K)
      (Set.mem_image_of_mem _ hw.1)
  have hex_rad : ∀ w ∈ Z, ∃ r > 0,
      Metric.closedBall w r ⊆ Ω ∧
      (∀ z ∈ Metric.closedBall w r, doiOpY K lam z = 0 → z = w) ∧
      sPlusDegree (ContinuousLinearMap.id ℝ DoiY) doiGalerkinFiltration
        (doiOpAsYDual K lam) (Metric.ball w r) = 1 := by
    intro w hw
    obtain ⟨U, hU_nhds, hU_iso⟩ := isolated_zeros_doiOpY K hlam hw.2
    have hnhds : Ω ∩ U ∈ 𝓝 w :=
      Filter.inter_mem (Metric.isOpen_ball.mem_nhds (hsol_in_ball w hw.2)) hU_nhds
    rw [Metric.nhds_basis_closedBall.mem_iff] at hnhds
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hnhds
    obtain ⟨r, hr_mem, hdeg_r⟩ := sPlusDegree_doiOpAsYDual_nhds_zero_eq_one K hlam hw.2 hr₀_pos
    have hcb_sub : Metric.closedBall w r ⊆ Metric.closedBall w r₀ :=
      Metric.closedBall_subset_closedBall hr_mem.2.le
    refine ⟨r, hr_mem.1, hcb_sub.trans (hr₀_sub.trans Set.inter_subset_left),
      fun z hz hAz ↦ hU_iso z (hr₀_sub (hcb_sub hz)).2 hAz, hdeg_r⟩
  choose r0 hr0_pos hr0_sub hr0_iso hr0_deg using fun w (hw : w ∈ Z) ↦ hex_rad w hw
  let r_w : DoiY → ℝ := fun w ↦ if hw : w ∈ Z then r0 w hw else 1
  have hr_w_eq : ∀ w (hw : w ∈ Z), r_w w = r0 w hw := fun w hw ↦ dite_eq_left hw
  obtain ⟨S_fin, hS_sub, hS_cov⟩ := hZ_comp.elim_nhds_subcover
    (fun w ↦ if hw : w ∈ Z then Metric.ball w (r0 w hw) else ∅)
    (fun w hw ↦ by
      rw [dite_eq_left hw]
      exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr0_pos w hw)))
  have hZ_eq_S : Z = (S_fin : Set DoiY) := by
    refine Set.Subset.antisymm (fun w hw ↦ ?_) hS_sub
    obtain ⟨w₀, hw₀S, hw_in⟩ := Set.mem_iUnion₂.mp (hS_cov hw)
    have hw₀Z : w₀ ∈ Z := hS_sub w₀ hw₀S
    rw [dite_eq_left hw₀Z] at hw_in
    exact (hr0_iso w₀ hw₀Z w (Metric.ball_subset_closedBall hw_in) hw.2) ▸ hw₀S
  refine ⟨S_fin, r_w,
    fun w hw ↦ (hS_sub w hw).2,
    fun w hw ↦ (hr_w_eq w (hS_sub w hw)).symm ▸ hr0_pos w (hS_sub w hw),
    fun w hw ↦ (hr_w_eq w (hS_sub w hw)).symm ▸ hr0_sub w (hS_sub w hw),
    fun w hw ↦ (hr_w_eq w (hS_sub w hw)).symm ▸ hr0_iso w (hS_sub w hw),
    fun w hw ↦ (hr_w_eq w (hS_sub w hw)).symm ▸ hr0_deg w (hS_sub w hw),
    fun w hw ↦ ?_⟩
  rw [← Finset.mem_coe, ← hZ_eq_S]
  exact ⟨subset_closure (hsol_in_ball w hw), hw⟩

/-- **Theorem 4.4, Part 1** (`main.tex:485–489`): If
$\lambda < \|\hat{K}\|_\infty^{-1}$ (in particular, if $0 \le \lambda < \|\hat{K}\|_\infty^{-1}$),
then the trivial solution $u \equiv 0$ is the unique solution in $Y$ to
$A[u] = u - \lambda \Gamma[u] = 0$. -/
theorem unique_trivial_solution_doiOpY (K : DoiKernel) {lam : ℝ} (hlam : lam < K.supNorm⁻¹)
    {u : DoiY} (hu : doiOpY K lam u = 0) : u = 0 := by
  classical
  have : TopologicalSpace.SeparableSpace DoiY := separableSpace_doiY
  let B_bound : ℝ := |lam| * ((K.supNorm + K.derivBound) * Real.sqrt (2 * Real.pi))
  let R : ℝ := B_bound + 1
  have hB_nn : 0 ≤ B_bound :=
    mul_nonneg (abs_nonneg _)
      (mul_nonneg (add_nonneg K.supNorm_pos.le K.derivBound_nonneg) (Real.sqrt_nonneg _))
  have hR_pos : 0 < R := by dsimp [R]; linarith
  let Ω : Set DoiY := Metric.ball (0 : DoiY) R
  have hsol_in_Ω : ∀ w : DoiY, doiOpY K lam w = 0 → w ∈ Ω := fun w hw ↦ by
    have hw_eq : w = lam • doiGammaY K w := sub_eq_zero.mp hw
    rw [Metric.mem_ball, dist_zero_right, hw_eq, norm_smul, Real.norm_eq_abs]
    calc
      |lam| * ‖doiGammaY K w‖
          ≤ B_bound := mul_le_mul_of_nonneg_left (norm_doiGammaY_le K w) (abs_nonneg _)
      _ < R := by dsimp [R]; linarith
  have hzero_op : doiOpY K lam 0 = 0 := by
    rw [doiOpY_apply, doiGammaY_zero, smul_zero, sub_zero]
  obtain ⟨S_fin, r_w, hS_zero, hr_w_pos, hr_w_sub, hr_w_iso, hr_w_deg, hzero_in_S⟩ :=
    exists_finset_zero_cover_doiOpY K hlam hsol_in_Ω
  let Z : Set DoiY := {w ∈ closure Ω | doiOpY K lam w = 0}
  have hZ_eq_S : Z = (S_fin : Set DoiY) := by
    ext w
    simp only [Z, Set.mem_ofPred_eq, Finset.mem_coe]
    exact ⟨fun hw ↦ hzero_in_S w hw.2,
      fun hw ↦ ⟨subset_closure (hsol_in_Ω w (hS_zero w hw)), hS_zero w hw⟩⟩
  have hS_sub : (S_fin : Set DoiY) ⊆ Z := hZ_eq_S.symm.subset
  have h0_mem : (0 : DoiY) ∈ S_fin := hzero_in_S 0 hzero_op
  have hu_mem : u ∈ S_fin := hzero_in_S u hu
  by_contra hu_ne
  have hS_ne : S_fin.Nonempty := ⟨0, h0_mem⟩
  have hcard_ge : 2 ≤ S_fin.card := by
    have hsub : ({0, u} : Finset DoiY) ⊆ S_fin := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard2 : ({0, u} : Finset DoiY).card = 2 := Finset.card_pair (Ne.symm hu_ne)
    linarith [Finset.card_le_card hsub]
  let r_min : ℝ := S_fin.attach.inf' hS_ne.attach fun w ↦ r_w w.1
  have hr_min_pos : 0 < r_min := by
    rw [Finset.lt_inf'_iff]; intro w _; exact hr_w_pos w.1 w.2
  let pairs : Finset (DoiY × DoiY) := (S_fin ×ˢ S_fin).filter fun p ↦ p.1 ≠ p.2
  let δ_sep : ℝ :=
    if hp : pairs.Nonempty then (pairs.image fun p ↦ dist p.1 p.2).min' (hp.image _) else 1
  have hδ_pos : 0 < δ_sep := by
    dsimp only [δ_sep]
    split_ifs with hp
    · rw [Finset.lt_min'_iff]; intro d hd
      obtain ⟨p, hp_mem, rfl⟩ := Finset.mem_image.mp hd
      exact dist_pos.mpr (Finset.mem_filter.mp hp_mem).2
    · exact zero_lt_one
  let r : ℝ := min (r_min / 2) (δ_sep / 3)
  have hr_pos : 0 < r := lt_min (half_pos hr_min_pos) (by positivity)
  have hr_lt_rw : ∀ w ∈ S_fin, r < r_w w := fun w hw ↦ by
    have hle : r_min ≤ r_w w := Finset.inf'_le _ (Finset.mem_attach S_fin ⟨w, hw⟩)
    exact (min_le_left _ _).trans_lt (by linarith)
  have hdisj : (S_fin : Set DoiY).PairwiseDisjoint fun w ↦ Metric.ball w r := by
    intro w₁ hw₁ w₂ hw₂ hne
    refine Metric.ball_disjoint_ball ?_
    have hp_mem : (w₁, w₂) ∈ pairs := by
      dsimp only [pairs]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw₁, hw₂⟩, hne⟩
    have hp_ne : pairs.Nonempty := ⟨(w₁, w₂), hp_mem⟩
    have hdist_ge : δ_sep ≤ dist w₁ w₂ := by
      dsimp only [δ_sep]; rw [dite_eq_left hp_ne]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp_mem)
    have hr_le : r ≤ δ_sep / 3 := min_le_right _ _
    linarith
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_ball
  let hadm_Ω : IsAdmissibleMap (ContinuousLinearMap.id ℝ DoiY) (doiOpAsYDual K lam) Ω :=
    isAdmissibleMap_doiOpAsYDual K lam hΩ_open hΩ_bdd
      fun w hw_fr hAw ↦ hw_fr.2 (hΩ_open.interior_eq.symm ▸ hsol_in_Ω w hAw)
  have hball_sub : ∀ w ∈ S_fin, Metric.closedBall w r ⊆ Ω := fun w hw ↦
    (Metric.closedBall_subset_closedBall (hr_lt_rw w hw).le).trans (hr_w_sub w hw)
  have hball_iso : ∀ w ∈ S_fin, ∀ z ∈ Metric.closedBall w r, doiOpY K lam z = 0 → z = w :=
    fun w hw z hz hAz ↦
      hr_w_iso w hw z
        (Metric.closedBall_subset_closedBall (hr_lt_rw w hw).le hz) hAz
  have hball_deg : ∀ w ∈ S_fin,
      sPlusDegree (ContinuousLinearMap.id ℝ DoiY) doiGalerkinFiltration
        (doiOpAsYDual K lam) (Metric.ball w r) = 1 := by
    intro w hw
    have hrw_open : IsOpen (Metric.ball w (r_w w)) := Metric.isOpen_ball
    have hrw_bdd : Bornology.IsBounded (Metric.ball w (r_w w)) :=
      Metric.isBounded_ball
    have hadm_rw : IsAdmissibleMap (ContinuousLinearMap.id ℝ DoiY) (doiOpAsYDual K lam)
        (Metric.ball w (r_w w)) :=
      isAdmissibleMap_doiOpAsYDual K lam hrw_open hrw_bdd
        (fun z hz_fr hAz ↦ by
          have hz_eq : z = w := hr_w_iso w hw z
            (Metric.closure_ball_subset_closedBall hz_fr.1) hAz
          have hw_mem : w ∈ Metric.ball w (r_w w) :=
            Metric.mem_ball_self (hr_w_pos w hw)
          exact hz_fr.2 (hrw_open.interior_eq.symm ▸ (hz_eq ▸ hw_mem)))
    have hsub_r : Metric.ball w r ⊆ Metric.ball w (r_w w) :=
      Metric.ball_subset_ball (hr_lt_rw w hw).le
    have hexc_w := sPlusDegree_excision surjective_inclusionInDoubleDual_doiY doiGalerkinFiltration
      hadm_rw Metric.isOpen_ball hsub_r
      (fun z ⟨hz_cl, hz_notB⟩ hAz ↦ by
        have hAzY : doiOpY K lam z = 0 :=
          (InnerProductSpace.toDual ℝ DoiY).injective
            (hAz.trans (LinearIsometryEquiv.map_zero (InnerProductSpace.toDual ℝ DoiY)).symm)
        have hz_eq : z = w := hr_w_iso w hw z
          (Metric.closure_ball_subset_closedBall hz_cl) hAzY
        have hw_mem : w ∈ Metric.ball w r := Metric.mem_ball_self hr_pos
        exact hz_notB (hz_eq ▸ hw_mem))
    exact hexc_w.2.trans (hr_w_deg w hw)
  have hW_open : IsOpen (⋃ w ∈ S_fin, Metric.ball w r) :=
    isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hW_sub : (⋃ w ∈ S_fin, Metric.ball w r) ⊆ Ω := Set.iUnion₂_subset fun w hw ↦
    Metric.ball_subset_closedBall.trans (hball_sub w hw)
  have hexc_W := (sPlusDegree_excision surjective_inclusionInDoubleDual_doiY doiGalerkinFiltration
    hadm_Ω hW_open hW_sub (fun w ⟨hw_cl, hw_notW⟩ hAw ↦ by
      have hAwY : doiOpY K lam w = 0 :=
        (InnerProductSpace.toDual ℝ DoiY).injective
          (hAw.trans (LinearIsometryEquiv.map_zero (InnerProductSpace.toDual ℝ DoiY)).symm)
      have hwS : w ∈ S_fin := Finset.mem_coe.mp (hZ_eq_S ▸ (⟨hw_cl, hAwY⟩ : w ∈ Z))
      exact hw_notW (Set.mem_iUnion₂.mpr ⟨w, hwS, Metric.mem_ball_self hr_pos⟩))).2
  have hdeg_W_eq_one : sPlusDegree (ContinuousLinearMap.id ℝ DoiY) doiGalerkinFiltration
      (doiOpAsYDual K lam) (⋃ w ∈ S_fin, Metric.ball w r) = 1 :=
    hexc_W.trans (sPlusDegree_doiOpAsYDual_ball_eq_one K lam (by dsimp [R]; linarith))
  have hS_deg := (sPlusDegree_biUnion_finset_balls K lam
    hr_pos hball_iso hdisj hball_deg S_fin (fun _ h ↦ h)).2
  have hcard1 : S_fin.card = 1 := Int.ofNat.inj (hS_deg.symm.trans hdeg_W_eq_one)
  omega

/-! ### Part 3: Crandall–Rabinowitz Bifurcation at $\lambda_n = -2 k_{n+1}^{-1}$ (Theorem 4.4(2)) -/

private lemma ker_eq_span_singleton_of_orthogonal_basis {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : ℕ → H) (hdense : Dense (Submodule.span ℝ (Set.range e) : Set H))
    (horth_basis : ∀ n m : ℕ, ⟪e n, e m⟫_ℝ = if n = m then ⟪e n, e n⟫_ℝ else 0)
    (T : H →L[ℝ] H) (n : ℕ) (he_ne : e n ≠ 0) (hTn : T (e n) = 0)
    (hT_symm : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    (hT_other : ∀ m : ℕ, m ≠ n → ∃ c : ℝ, c ≠ 0 ∧ T (e m) = c • e m) :
    T.ker = Submodule.span ℝ {e n} := by
  refine le_antisymm ?_ ?_
  · intro v hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
    have horth : ∀ m : ℕ, m ≠ n → ⟪e m, v⟫_ℝ = 0 := fun m hmn ↦ by
      obtain ⟨c, hc_ne, hTm⟩ := hT_other m hmn
      have h0 : ⟪T (e m), v⟫_ℝ = 0 := by rw [hT_symm, hv, inner_zero_right]
      rw [hTm, inner_smul_left, starRingEnd_apply, star_trivial] at h0
      exact (mul_eq_zero.mp h0).resolve_left hc_ne
    have hnorm_ne : ⟪e n, e n⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr he_ne
    let α : ℝ := ⟪e n, v⟫_ℝ / ⟪e n, e n⟫_ℝ
    have hdiff_zero : v - α • e n = 0 := by
      refine eq_zero_of_forall_mem_orthogonal_span e hdense fun m ↦ ?_
      rw [inner_sub_right, inner_smul_right]
      by_cases hmn : m = n
      · subst hmn
        dsimp only [α]
        rw [div_mul_cancel₀ _ hnorm_ne, sub_self]
      · rw [horth m hmn, horth_basis m n, ite_eq_right (fun h ↦ absurd h hmn),
          mul_zero, sub_zero]
    exact Submodule.mem_span_singleton.mpr ⟨α, (sub_eq_zero.mp hdiff_zero).symm⟩
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact hTn

private lemma rank_ker_eq_one_of_eq_span_singleton {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) {v₀ : H} (hv₀_ne : v₀ ≠ 0) (hker : T.ker = Submodule.span ℝ {v₀}) :
    Module.rank ℝ T.ker = 1 := by
  rw [hker]
  refine rank_eq_one ⟨v₀, Submodule.mem_span_singleton_self _⟩
    (fun h0 ↦ hv₀_ne (congrArg Subtype.val h0)) fun ⟨w, hw⟩ ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨c, rfl⟩

private lemma rank_quotient_range_eq_one_of_compact_sub {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (L : H →L[ℝ] H) (hL_comp : IsCompactOperator (L : H → H))
    {μ₀ : ℝ} (hμ₀_ne : μ₀ ≠ 0)
    (hrank_ker : Module.rank ℝ (L - μ₀ • ContinuousLinearMap.id ℝ H).ker = 1) :
    Module.rank ℝ (H ⧸ (L - μ₀ • ContinuousLinearMap.id ℝ H).range) = 1 := by
  let T : H →L[ℝ] H := L - μ₀ • ContinuousLinearMap.id ℝ H
  let S_op : H →L[ℝ] H := 1 - μ₀⁻¹ • L
  have hcomp_S : IsCompactOperator (μ₀⁻¹ • L : H → H) := hL_comp.smul μ₀⁻¹
  have hT_eq_S : T = (-μ₀) • S_op := by
    ext w
    dsimp only [T, S_op]
    simp only [sub_apply, smul_apply, one_apply_eq_self, ContinuousLinearMap.id_apply]
    rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hμ₀_ne, neg_one_smul]
    module
  have hnegμ_ne : -μ₀ ≠ 0 := neg_ne_zero.mpr hμ₀_ne
  have hrange_eq : T.range = S_op.range := by
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, hT_eq_S, smul_apply]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨(-μ₀) • w, by rw [map_smul]; exact hw⟩
    · rintro ⟨w, hw⟩
      refine ⟨(-μ₀)⁻¹ • w, ?_⟩
      rw [map_smul, smul_smul, mul_inv_cancel₀ hnegμ_ne, one_smul]
      exact hw
  have hfin_coker_S : FiniteDimensional ℝ (H ⧸ S_op.range) :=
    IsCompactOperator.finiteDimensional_quotient_range_one_sub hcomp_S
  have hfin_coker_T : FiniteDimensional ℝ (H ⧸ T.range) := by
    rw [hrange_eq]; exact hfin_coker_S
  have hker_eq : T.ker = S_op.ker := by
    ext w
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hT_eq_S, smul_apply,
      smul_eq_zero, or_iff_right hnegμ_ne]
  have hidx_S : S_op.index = 0 := ContinuousLinearMap.index_one_sub_eq_zero hcomp_S
  rw [ContinuousLinearMap.index_eq_finrank_sub] at hidx_S
  have hfinrank_ker_S : Module.finrank ℝ S_op.ker = 1 := by
    rw [← hker_eq]
    dsimp only [T]
    exact Module.finrank_eq_of_rank_eq (n := 1) (by simpa using hrank_ker)
  have hfinrank_coker_T : Module.finrank ℝ (H ⧸ T.range) = 1 := by
    rw [hrange_eq]; omega
  have hcard : (Module.finrank ℝ (H ⧸ T.range) : Cardinal) = 1 := by
    exact_mod_cast hfinrank_coker_T
  rwa [Module.finrank_eq_rank] at hcard

private lemma isCrandallRabinowitzAt_inv_spectral_basis {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : H →L[ℝ] H) (hL_comp : IsCompactOperator (L : H → H))
    (e : ℕ → H) (hdense : Dense (Submodule.span ℝ (Set.range e) : Set H))
    (horth_basis : ∀ n m : ℕ, ⟪e n, e m⟫_ℝ = if n = m then ⟪e n, e n⟫_ℝ else 0)
    (he_ne : ∀ n : ℕ, e n ≠ 0)
    (hL_symm : ∀ u v : H, ⟪L u, v⟫_ℝ = ⟪u, L v⟫_ℝ)
    (lam_eig : ℕ → ℝ) (hL_eig : ∀ m : ℕ, L (e m) = lam_eig m • e m)
    (hinj_eig : Function.Injective lam_eig) (hne_eig : ∀ m : ℕ, lam_eig m ≠ 0)
    {N : H → H} (hN_cinf : ContDiff ℝ ⊤ N)
    (hN_zero : N 0 = 0)
    (hN_fderiv0 : HasFDerivAt N (0 : H →L[ℝ] H) 0)
    (n : ℕ) :
    Bifurcation.IsCrandallRabinowitzAt
      (fun p : ℝ × H ↦ (p.1 • L - ContinuousLinearMap.id ℝ H) p.2 + p.1 • N p.2)
      (lam_eig n)⁻¹ (e n) := by
  let μ₀ : ℝ := lam_eig n
  have hμ₀_ne : μ₀ ≠ 0 := hne_eig n
  have hμ₀_inv_ne : μ₀⁻¹ ≠ 0 := inv_ne_zero hμ₀_ne
  let T : H →L[ℝ] H := L - μ₀ • ContinuousLinearMap.id ℝ H
  have hT_basis : ∀ m : ℕ, T (e m) = (lam_eig m - μ₀) • e m := fun m ↦ by
    dsimp only [T]
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, hL_eig m, sub_smul]
  have hT_n : T (e n) = 0 := by
    rw [hT_basis n]; dsimp only [μ₀]; rw [sub_self, zero_smul]
  have hT_symm : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := fun u v ↦ by
    dsimp only [T]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [hL_symm u v]
  have hker : T.ker = Submodule.span ℝ {e n} :=
    ker_eq_span_singleton_of_orthogonal_basis e hdense horth_basis T n (he_ne n) hT_n hT_symm
      fun m hmn ↦ ⟨lam_eig m - μ₀, sub_ne_zero.mpr (fun h ↦ hmn (hinj_eig h)), hT_basis m⟩
  have hrank_ker : Module.rank ℝ T.ker = 1 :=
    rank_ker_eq_one_of_eq_span_singleton T (he_ne n) hker
  have hcoker : Module.rank ℝ (H ⧸ T.range) = 1 :=
    rank_quotient_range_eq_one_of_compact_sub L hL_comp hμ₀_ne hrank_ker
  have hriesz : e n ∉ T.range := by
    rintro ⟨w, hw⟩
    have h0 : ⟪T w, e n⟫_ℝ = 0 := by rw [hT_symm, hT_n, inner_zero_right]
    change ⟪(T : H →ₗ[ℝ] H) w, e n⟫_ℝ = 0 at h0
    rw [hw] at h0
    exact inner_self_ne_zero.mpr (he_ne n) h0
  let F : ℝ × H → H := fun p ↦ (p.1 • L - ContinuousLinearMap.id ℝ H) p.2 + p.1 • N p.2
  have hlin_c2 : ContDiff ℝ 2 (fun p : ℝ × H ↦ (p.1 • L - ContinuousLinearMap.id ℝ H) p.2) := by
    rw [show (fun p : ℝ × H ↦ (p.1 • L - ContinuousLinearMap.id ℝ H) p.2) =
      fun p ↦ p.1 • L p.2 - p.2 by ext p; simp]
    exact (contDiff_fst.smul (L.contDiff.comp contDiff_snd)).sub contDiff_snd
  have hnonlin_c2 : ContDiff ℝ 2 (fun p : ℝ × H ↦ p.1 • N p.2) :=
    contDiff_fst.smul ((hN_cinf.of_le le_top).comp contDiff_snd)
  have hF_c2 : ContDiff ℝ 2 F := hlin_c2.add hnonlin_c2
  have hsp : ∀ lam : ℝ, spatialFDeriv (𝕜 := ℝ) F 0 lam = lam • L - ContinuousLinearMap.id ℝ H := by
    intro lam
    have hFd : DifferentiableAt ℝ F (lam, 0) :=
      hF_c2.differentiable (by decide : (2 : ℕ∞ω) ≠ 0) (lam, 0)
    have hs : HasFDerivAt (fun x : H ↦ F (lam, x))
        ((lam • L - ContinuousLinearMap.id ℝ H) + lam • (0 : H →L[ℝ] H)) 0 :=
      (lam • L - ContinuousLinearMap.id ℝ H).hasFDerivAt.add (hN_fderiv0.const_smul lam)
    rw [← fderiv_timeSlice hFd, hs.fderiv, smul_zero, add_zero]
  have hd_sp : _root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) (μ₀⁻¹) = L := by
    rw [funext hsp]
    simpa using (((hasDerivAt_id (μ₀⁻¹)).smul_const L).sub
      (hasDerivAt_const (μ₀⁻¹) (ContinuousLinearMap.id ℝ H))).deriv
  have hT_scale : μ₀⁻¹ • L - ContinuousLinearMap.id ℝ H = μ₀⁻¹ • T := by
    ext w
    dsimp only [T]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hμ₀_ne, one_smul]
  have hker_F : (μ₀⁻¹ • L - ContinuousLinearMap.id ℝ H).ker = Submodule.span ℝ {e n} := by
    rw [← hker, hT_scale]
    ext w
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, smul_apply,
      smul_eq_zero, or_iff_right hμ₀_inv_ne]
  have hrange_F : (μ₀⁻¹ • L - ContinuousLinearMap.id ℝ H).range = T.range := by
    rw [hT_scale]
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, smul_apply]
    constructor
    · rintro ⟨w, hw⟩; exact ⟨μ₀⁻¹ • w, by rw [map_smul]; exact hw⟩
    · rintro ⟨w, hw⟩; refine ⟨μ₀ • w, ?_⟩
      rw [map_smul, smul_smul, inv_mul_cancel₀ hμ₀_ne, one_smul]; exact hw
  have : FiniteDimensional ℝ (H ⧸ T.range) := FiniteDimensional.of_rank_eq_one hcoker
  refine ⟨hF_c2.contDiffAt, Eventually.of_forall fun lam ↦ by simp [hN_zero],
    he_ne n, by rw [hsp (μ₀⁻¹), hker_F],
    by rw [hsp (μ₀⁻¹), hrange_F]; exact ContinuousLinearMap.isClosed_range_of_finite_coker _,
    by rw [hsp (μ₀⁻¹), hrange_F, hcoker], ?_⟩
  rw [hd_sp, hsp (μ₀⁻¹), hrange_F, hL_eig n]
  intro hmem
  exact hriesz ((Submodule.smul_mem_iff _ hμ₀_ne).mp hmem)

private lemma contDiff_and_hasFDerivAt_doiGammaRemainder (K : DoiKernel) :
    ContDiff ℝ ⊤ (fun u : DoiY ↦ doiGammaY K u - doiGammaFDeriv K 0 u) ∧
    (doiGammaY K 0 - doiGammaFDeriv K 0 0 = 0) ∧
    HasFDerivAt (fun u : DoiY ↦ doiGammaY K u - doiGammaFDeriv K 0 u) (0 : DoiY →L[ℝ] DoiY) 0 := by
  refine ⟨(contDiff_doiGammaY K).sub (doiGammaFDeriv K 0).contDiff, ?_, ?_⟩
  · rw [doiGammaY_zero, ContinuousLinearMap.map_zero (doiGammaFDeriv K 0), sub_self]
  · have h1 := (hasFDerivAt_doiGammaY K 0).sub (doiGammaFDeriv K 0).hasFDerivAt
    have h2 : (doiGammaFDeriv K 0 - doiGammaFDeriv K 0 : DoiY →L[ℝ] DoiY) = 0 :=
      sub_self (doiGammaFDeriv K 0)
    rwa [h2] at h1

private lemma isCrandallRabinowitzAt_doiOpY_normalForm (K : DoiKernel) (n : ℕ) :
    Bifurcation.IsCrandallRabinowitzAt
      (fun p : ℝ × DoiY ↦
        (p.1 • doiGammaFDeriv K 0 - ContinuousLinearMap.id ℝ DoiY) p.2 +
          p.1 • (doiGammaY K p.2 - doiGammaFDeriv K 0 p.2))
      (-(K.coeff n / 2))⁻¹ (doiBasisY n) := by
  obtain ⟨hN_cinf, hN_zero, hN_fderiv0⟩ := contDiff_and_hasFDerivAt_doiGammaRemainder K
  refine isCrandallRabinowitzAt_inv_spectral_basis (doiGammaFDeriv K 0)
    (isCompactOperator_doiGammaFDeriv K 0)
    doiBasisY dense_span_doiBasisY
    (fun a b ↦ by
      rw [inner_doiBasisY_eq, inner_doiBasisY_eq]
      split_ifs with hab h
      · rfl
      · exact absurd rfl h
      · rfl)
    (fun m h0 ↦ by
      have hsq := inner_doiBasisY_eq m m
      rw [h0, inner_zero_left] at hsq
      simp only [↓reduceIte] at hsq
      linarith [show (0 : ℝ) < 1 + 4 * (((m : ℝ) + 1) ^ 2) by positivity])
    (inner_doiGammaFDeriv_zero_symm K)
    (fun m ↦ -(K.coeff m / 2)) (doiGammaFDeriv_zero_doiBasisY K)
    (fun a b hab ↦ K.coeff_strictMono.injective (by linarith))
    (fun m ↦ by
      have hk_neg := K.coeff_neg m
      linarith)
    hN_cinf hN_zero hN_fderiv0 n

private lemma isCrandallRabinowitzAt_congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ × E → F} {lam₁ lam₂ : ℝ} {v₀ : E}
    (hfg : f = g) (hlam : lam₁ = lam₂) (hg : Bifurcation.IsCrandallRabinowitzAt g lam₂ v₀) :
    Bifurcation.IsCrandallRabinowitzAt f lam₁ v₀ := by
  subst hfg; subst hlam; exact hg

/-- **Theorem 4.4, Part 2a** (`main.tex:490`): For every $n \in \mathbb{N}$, the
Doi–Onsager equation $A[u] = u - \lambda \Gamma[u] = 0$ satisfies the Crandall–Rabinowitz
simple-eigenvalue bifurcation condition at $(\lambda_n, 0)$ with $\lambda_n = -2 k_{n+1}^{-1}$ and
kernel generator $\phi_n = \mathrm{doiBasisY}\,n$. -/
theorem isCrandallRabinowitzAt_doiOpY (K : DoiKernel) (n : ℕ) :
    Bifurcation.IsCrandallRabinowitzAt
      (fun p : ℝ × DoiY ↦ -(doiOpY K p.1 p.2)) (-2 * (K.coeff n)⁻¹) (doiBasisY n) := by
  have hF_eq : (fun p : ℝ × DoiY ↦ -(doiOpY K p.1 p.2)) =
      fun p : ℝ × DoiY ↦
        (p.1 • doiGammaFDeriv K 0 - ContinuousLinearMap.id ℝ DoiY) p.2 +
          p.1 • (doiGammaY K p.2 - doiGammaFDeriv K 0 p.2) := by
    ext p
    rw [doiOpY_apply]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    rw [smul_sub, neg_sub, add_comm, sub_add_sub_cancel]
  have hμ_eq : -2 * (K.coeff n)⁻¹ = (-(K.coeff n / 2))⁻¹ := by
    have hkn : K.coeff n ≠ 0 := (K.coeff_neg n).ne
    field_simp [hkn]
  exact isCrandallRabinowitzAt_congr hF_eq hμ_eq (isCrandallRabinowitzAt_doiOpY_normalForm K n)

/-- **Theorem 4.4, Part 2b** (`main.tex:490`): For every $n \in \mathbb{N}$, a
non-trivial smooth branch of solutions $(\lambda(s), s\phi_n + s z(s))$
($s \in (-\varepsilon, \varepsilon) \setminus \{0\}$) bifurcates from the trivial solution
$u \equiv 0$ at $\lambda_n = -2 k_{n+1}^{-1}$ along $\phi_n = \mathrm{doiBasisY}\,n$, with
$z(s)$ lying in a closed complement $Z$ of $\mathrm{span}\{\phi_n\}$ and exhausting all
non-trivial solutions near $(\lambda_n, 0)$. -/
theorem exists_bifurcation_branch_doiOpY (K : DoiKernel) (n : ℕ) :
    ∃ (Z : Submodule ℝ DoiY) (ε : ℝ) (W : Set (ℝ × DoiY)) (lam : ℝ → ℝ) (z : ℝ → Z),
      IsClosed (Z : Set DoiY) ∧
      IsCompl (Submodule.span ℝ {doiBasisY n}) Z ∧
      0 < ε ∧ IsOpen W ∧ (-2 * (K.coeff n)⁻¹, (0 : DoiY)) ∈ W ∧
      lam 0 = -2 * (K.coeff n)⁻¹ ∧ z 0 = 0 ∧
      ContDiffOn ℝ 1 lam (Ioo (-ε) ε) ∧ ContDiffOn ℝ 1 z (Ioo (-ε) ε) ∧
      HasDerivAt (fun s : ℝ ↦ s • doiBasisY n + s • (z s : DoiY)) (doiBasisY n) 0 ∧
      (∀ s ∈ Ioo (-ε) ε, s ≠ 0 → s • doiBasisY n + s • (z s : DoiY) ≠ 0) ∧
      (∀ s ∈ Ioo (-ε) ε,
        (lam s, s • doiBasisY n + s • (z s : DoiY)) ∈ W ∧
        doiOpY K (lam s) (s • doiBasisY n + s • (z s : DoiY)) = 0) ∧
      {q ∈ W | doiOpY K q.1 q.2 = 0} =
        {q ∈ W | q.2 = 0} ∪
          (fun s ↦ (lam s, s • doiBasisY n + s • (z s : DoiY))) '' Ioo (-ε) ε := by
  let F : ℝ × DoiY → DoiY := fun p ↦ -(doiOpY K p.1 p.2)
  have hF_cinf : ContDiff ℝ ⊤ F :=
    (contDiff_snd.sub (contDiff_fst.smul ((contDiff_doiGammaY K).comp contDiff_snd))).neg
  obtain ⟨Z, ε, W, lam, z, hZ_cl, hZ_compl, hε, hW, hmW, _, hlam0, hz0, hlam, hz, hxd, hne,
    hbr, hset⟩ :=
    Bifurcation.exists_crandallRabinowitz_branch_of_simple (k := 1)
      isOpen_univ (Set.mem_univ _) le_rfl
      (hF_cinf.of_le le_top).contDiffOn
      (isCrandallRabinowitzAt_doiOpY K n)
  refine ⟨Z, ε, W, lam, z, hZ_cl, hZ_compl, hε, hW, hmW, hlam0, hz0, hlam, hz, hxd, hne,
    fun s hs ↦ ⟨(hbr s hs).1, neg_eq_zero.mp (hbr s hs).2⟩, ?_⟩
  have hset_eq : {q ∈ W | F q = 0} = {q ∈ W | doiOpY K q.1 q.2 = 0} := by
    ext q; simp [F]
  rw [← hset_eq]
  exact hset

/-! ### Part 4: Linear Stability and Instability Around $\lambda_1 = -2 k_1^{-1}$
(Theorem 4.4(3)) -/

private lemma coercive_of_orthogonal_eigenbasis {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : ℕ → H) (hdense : Dense (Submodule.span ℝ (Set.range e) : Set H))
    (horth_basis : ∀ n m : ℕ, ⟪e n, e m⟫_ℝ = if n = m then ⟪e n, e n⟫_ℝ else 0)
    (Lin : H →L[ℝ] H) (μ : ℕ → ℝ) (hLin_eig : ∀ m : ℕ, Lin (e m) = μ m • e m)
    {c₀ : ℝ} (hc₀_le : ∀ m : ℕ, c₀ ≤ μ m) (v : H) :
    c₀ * ‖v‖ ^ 2 ≤ ⟪Lin v, v⟫_ℝ := by
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range e)
  have hS_bound : ∀ w ∈ S, c₀ * ‖w‖ ^ 2 ≤ ⟪Lin w, w⟫_ℝ := by
    intro w hw
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw
    obtain ⟨c, rfl⟩ := hw
    change c₀ * ‖∑ x ∈ c.support, c x • e x‖ ^ 2 ≤
      ⟪Lin (∑ x ∈ c.support, c x • e x), ∑ y ∈ c.support, c y • e y⟫_ℝ
    rw [← real_inner_self_eq_norm_sq, map_sum, sum_inner, sum_inner]
    have hnorm_sum :
        (∑ x ∈ c.support, ⟪c x • e x, ∑ y ∈ c.support, c y • e y⟫_ℝ) =
        ∑ x ∈ c.support, c x ^ 2 * ⟪e x, e x⟫_ℝ := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [inner_sum]
      have hterm : ∀ y ∈ c.support,
          ⟪c x • e x, c y • e y⟫_ℝ = if y = x then c x ^ 2 * ⟪e x, e x⟫_ℝ else 0 := fun y _ ↦ by
        rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, horth_basis x y]
        by_cases hyx : y = x
        · subst hyx
          simp only [↓reduceIte]
          ring
        · have hxy : x ≠ y := Ne.symm hyx
          rw [ite_eq_right (fun h ↦ absurd h hxy), ite_eq_right (fun h ↦ absurd h hyx)]
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' c.support x]
      simp only [hx, ↓reduceIte]
    have hlin_sum :
        (∑ x ∈ c.support, ⟪Lin (c x • e x), ∑ y ∈ c.support, c y • e y⟫_ℝ) =
        ∑ x ∈ c.support, μ x * (c x ^ 2 * ⟪e x, e x⟫_ℝ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [inner_sum]
      have hterm : ∀ y ∈ c.support,
          ⟪Lin (c x • e x), c y • e y⟫_ℝ =
            if y = x then μ x * (c x ^ 2 * ⟪e x, e x⟫_ℝ) else 0 := fun y _ ↦ by
        rw [map_smul, hLin_eig x, smul_smul, inner_smul_left, inner_smul_right,
          starRingEnd_apply, star_trivial, horth_basis x y]
        by_cases hyx : y = x
        · subst hyx
          simp only [↓reduceIte]
          ring
        · have hxy : x ≠ y := Ne.symm hyx
          rw [ite_eq_right (fun h ↦ absurd h hxy), ite_eq_right (fun h ↦ absurd h hyx)]
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' c.support x]
      simp only [hx, ↓reduceIte]
    rw [hnorm_sum, hlin_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hc₀_le m)
      (mul_nonneg (sq_nonneg _) real_inner_self_nonneg)
  have hcl : IsClosed {w : H | c₀ * ‖w‖ ^ 2 ≤ ⟪Lin w, w⟫_ℝ} :=
    isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (Lin.continuous.inner continuous_id)
  have hv_cl : v ∈ closure (S : Set H) := by
    rw [dense_iff_closure_eq.mp hdense]; trivial
  exact hcl.closure_subset_iff.mpr hS_bound hv_cl

/-- **Theorem 4.4, Part 3a** (`main.tex:490, 580`): For all
$\lambda < \lambda_1 := -2 k_1^{-1}$ (where $k_1 = K.\mathrm{coeff}\,0 < 0$), the linearization
$\mathrm{Id} - \lambda D\Gamma[0]$ of $A_\lambda$ at the trivial solution $u \equiv 0$ is
strictly coercive and positive definite on $Y$:
$$\langle (\mathrm{Id} - \lambda D\Gamma[0]) v, v \rangle_Y \ge
    \min\!\left(1, 1 + \frac{\lambda k_1}{2}\right) \|v\|_Y^2
    \quad \text{with } \min\!\left(1, 1 + \frac{\lambda k_1}{2}\right) > 0.$$ -/
theorem linear_stability_trivial_doiOpY (K : DoiKernel) {lam : ℝ}
    (hlam1 : lam < -2 * (K.coeff 0)⁻¹) :
    0 < min 1 (1 + lam * K.coeff 0 / 2) ∧
      ∀ v : DoiY, min 1 (1 + lam * K.coeff 0 / 2) * ‖v‖ ^ 2 ≤
        ⟪(1 - lam • doiGammaFDeriv K 0) v, v⟫_ℝ := by
  have hk0_neg : K.coeff 0 < 0 := K.coeff_neg 0
  have h1_pos : 0 < 1 + lam * K.coeff 0 / 2 := by
    have hmul : lam * K.coeff 0 > (-2 * (K.coeff 0)⁻¹) * K.coeff 0 :=
      mul_lt_mul_of_neg_right hlam1 hk0_neg
    have hinv : (-2 * (K.coeff 0)⁻¹) * K.coeff 0 = -2 := by field_simp [hk0_neg.ne]
    linarith
  refine ⟨lt_min zero_lt_one h1_pos, ?_⟩
  refine coercive_of_orthogonal_eigenbasis doiBasisY dense_span_doiBasisY
    (fun a b ↦ by
      rw [inner_doiBasisY_eq, inner_doiBasisY_eq]
      split_ifs with hab h
      · rfl
      · exact absurd rfl h
      · rfl)
    (1 - lam • doiGammaFDeriv K 0) (fun m ↦ 1 + lam * K.coeff m / 2)
    (fun m ↦ by
      rw [sub_apply, one_apply_eq_self, smul_apply, doiGammaFDeriv_zero_doiBasisY, smul_smul]
      module)
    (fun m ↦ ?_)
  by_cases h0 : 0 ≤ lam
  · have hkm : K.coeff 0 ≤ K.coeff m := K.coeff_strictMono.monotone (Nat.zero_le m)
    exact (min_le_right _ _).trans (by linarith [mul_le_mul_of_nonneg_left hkm h0])
  · push Not at h0
    have hkm_neg : K.coeff m < 0 := K.coeff_neg m
    exact (min_le_left _ _).trans
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg_of_nonpos_of_nonpos h0.le hkm_neg.le)
        (by norm_num)))

/-- Corollary of `linear_stability_trivial_doiOpY` in the nonnegative regime
$0 \le \lambda < \lambda_1 := -2 k_1^{-1}$, where the coercivity constant simplifies to
$1 + \lambda k_1 / 2$. -/
theorem linear_stability_trivial_doiOpY_of_nonneg (K : DoiKernel) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < -2 * (K.coeff 0)⁻¹) :
    0 < 1 + lam * K.coeff 0 / 2 ∧
      ∀ v : DoiY, (1 + lam * K.coeff 0 / 2) * ‖v‖ ^ 2 ≤
        ⟪(1 - lam • doiGammaFDeriv K 0) v, v⟫_ℝ := by
  have hk0_neg : K.coeff 0 < 0 := K.coeff_neg 0
  have hmin : min 1 (1 + lam * K.coeff 0 / 2) = 1 + lam * K.coeff 0 / 2 :=
    min_eq_right (by linarith [mul_nonpos_of_nonneg_of_nonpos hlam0 hk0_neg.le])
  simpa [hmin] using linear_stability_trivial_doiOpY K hlam1

/-- **Theorem 4.4, Part 3b** (`main.tex:490, 580`): For
$\lambda > \lambda_1 := -2 k_1^{-1}$ (where $k_1 = K.\mathrm{coeff}\,0 < 0$), the first Fourier
mode $\phi_0 = \mathrm{doiBasisY}\,0$ is an unstable eigenmode of the linearization
$\mathrm{Id} - \lambda D\Gamma[0]$ with strictly negative eigenvalue
$1 + \frac{\lambda k_1}{2} < 0$. -/
theorem linear_instability_trivial_doiOpY (K : DoiKernel) {lam : ℝ}
    (hlam1 : -2 * (K.coeff 0)⁻¹ < lam) :
    (1 - lam • doiGammaFDeriv K 0) (doiBasisY 0) = (1 + lam * K.coeff 0 / 2) • doiBasisY 0 ∧
      1 + lam * K.coeff 0 / 2 < 0 ∧
      ⟪(1 - lam • doiGammaFDeriv K 0) (doiBasisY 0), doiBasisY 0⟫_ℝ < 0 := by
  have hk0_neg : K.coeff 0 < 0 := K.coeff_neg 0
  have heig : (1 - lam • doiGammaFDeriv K 0) (doiBasisY 0) =
      (1 + lam * K.coeff 0 / 2) • doiBasisY 0 := by
    rw [sub_apply, one_apply_eq_self, smul_apply, doiGammaFDeriv_zero_doiBasisY, smul_smul]
    module
  have hneg : 1 + lam * K.coeff 0 / 2 < 0 := by
    have hmul : lam * K.coeff 0 < (-2 * (K.coeff 0)⁻¹) * K.coeff 0 :=
      mul_lt_mul_of_neg_right hlam1 hk0_neg
    have hinv : (-2 * (K.coeff 0)⁻¹) * K.coeff 0 = -2 := by field_simp [hk0_neg.ne]
    linarith
  refine ⟨heig, hneg, ?_⟩
  rw [heig, inner_smul_left, starRingEnd_apply, star_trivial, inner_doiBasisY_eq]
  simp only [↓reduceIte]
  exact mul_neg_of_neg_of_pos hneg (by positivity)

end Papers.arxiv_1801_03450
