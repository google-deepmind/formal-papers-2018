module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Aqeel Ahmad Khan and Hafiza Arham
   Maqbool, "A multi-step approximant for fixed point problem and convex optimization problem in
   Hadamard spaces", arXiv:1802.09717 (v1), https://arxiv.org/abs/1802.09717. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1802_09717.AsymptoticRegularity

/-!
# $\Delta$-Convergence and Strong Convergence Theorems (`arXiv:1802.09717v1`, Theorems 3.2–3.5)

This module formalizes the $\Delta$-convergence and strong convergence theorems and remarks of
Section 3 of `arXiv:1802.09717v1` (Muhammad Aqeel Ahmad Khan and Hafiza Arham Maqbool, *"A
multi-step approximant for fixed point problem and convex optimization problem in Hadamard spaces"*)
under standard Lean axioms:

- **$\Delta$-convergence in Hadamard spaces (Theorem 3.2)** and **weak convergence in real Hilbert
  spaces (Remark 3.3)** (`Papers.arxiv_1802_09717.tendsto_dist_hadamardResolventOn_zero`,
  `Papers.arxiv_1802_09717.theorem_3_2_delta_convergence`,
  `Papers.arxiv_1802_09717.remark_3_3_hilbert_weak_convergence`).
- **Necessary and sufficient distance-to-solution strong convergence criterion (Theorem 3.4)**
  at full total asymptotically quasi-nonexpansive generality
  (`Papers.arxiv_1802_09717.theorem_3_4_strong_convergence_iff`,
  `Papers.arxiv_1802_09717.theorem_3_4_strong_convergence_iff_of_nonexpansive`).
- **Strong convergence under Condition `(I)` and compactness/semi-compactness (Theorem 3.5 and
  Remark 3.6)** (`Papers.arxiv_1802_09717.theorem_3_5_strong_convergence_of_condition_I`,
  `Papers.arxiv_1802_09717.theorem_3_5_strong_convergence_of_member_condition_I`,
  `Papers.arxiv_1802_09717.remark_3_6_strong_convergence_of_isSemiCompactOn`,
  `Papers.arxiv_1802_09717.remark_3_6_strong_convergence_of_isCompact`).

## Main declarations

- `Papers.arxiv_1802_09717.tendsto_dist_hadamardResolventOn_zero`,
  `Papers.arxiv_1802_09717.theorem_3_2_delta_convergence`,
  `Papers.arxiv_1802_09717.remark_3_3_hilbert_weak_convergence`: Theorem 3.2 and Remark 3.3.
- `Papers.arxiv_1802_09717.theorem_3_4_strong_convergence_iff`,
  `Papers.arxiv_1802_09717.theorem_3_4_strong_convergence_iff_of_nonexpansive`: Theorem 3.4.
- `Papers.arxiv_1802_09717.theorem_3_5_strong_convergence_of_condition_I`,
  `Papers.arxiv_1802_09717.theorem_3_5_strong_convergence_of_member_condition_I`,
  `Papers.arxiv_1802_09717.remark_3_6_strong_convergence_of_isSemiCompactOn`,
  `Papers.arxiv_1802_09717.remark_3_6_strong_convergence_of_isCompact`: Theorem 3.5 and Remark
  3.6.

## Source correspondence

In `arXiv:1802.09717v1`, Section 3 (Main results):
- Theorem 3.2: `Papers.arxiv_1802_09717.tendsto_dist_hadamardResolventOn_zero`,
  `Papers.arxiv_1802_09717.theorem_3_2_delta_convergence`.
- Remark 3.3: `Papers.arxiv_1802_09717.remark_3_3_hilbert_weak_convergence`.
- Theorem 3.4: `Papers.arxiv_1802_09717.theorem_3_4_strong_convergence_iff`,
  `Papers.arxiv_1802_09717.theorem_3_4_strong_convergence_iff_of_nonexpansive`.
- Theorem 3.5: `Papers.arxiv_1802_09717.theorem_3_5_strong_convergence_of_condition_I`,
  `Papers.arxiv_1802_09717.theorem_3_5_strong_convergence_of_member_condition_I`.
- Remark 3.6: `Papers.arxiv_1802_09717.remark_3_6_strong_convergence_of_isSemiCompactOn`,
  `Papers.arxiv_1802_09717.remark_3_6_strong_convergence_of_isCompact`.

## Formalization notes

See `README.md` (`## Formalization Notes`, Entries 2 and 3): Theorems 3.2 and 3.5 (and Remarks
3.3 and 3.6) include the uniform positive lower bound `0 < k₀ ≤ k n` on proximal step sizes and
the two-point `IsTotalAsymptoticallyNonexpansiveOn` hypothesis; Theorem 3.4 holds unconditionally
under `IsTotalAsymptoticallyQuasiNonexpansiveOn` for arbitrary positive `k n > 0`.
-/

public section
noncomputable section

open Bornology Filter Set
open scoped Topology BigOperators NNReal

namespace Papers.arxiv_1802_09717

open Metric

/-! ### 3. $\Delta$-Convergence in Hadamard Spaces and Weak Convergence in Hilbert Spaces -/

section DeltaAndWeakConvergence

section HadamardDelta
variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
  {C : Set X} {f : X → EReal} {m : ℕ} {T : Fin m → X → X}

/-- Under the hypotheses of Lemma 3.1(ii), if `0 < k₀` and `k₀ ≤ k n` eventually, then
`dist (hadamardResolventOn C f k₀ (x_n)) (x_n) → 0`. -/
theorem tendsto_dist_hadamardResolventOn_zero
    (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf_prop : TauCeti.IsProper f) (hf_conv : TauCeti.GeodesicallyConvex 0 f)
    (hf_lsc : LowerSemicontinuous f) (hMaps : ∀ i, Set.MapsTo (T i) C C)
    {lam mu : Fin m → ℕ → ℝ} {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyQuasiNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hC1_lam : ∀ i, Summable (lam i)) (hC1_mu : ∀ i, Summable (mu i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) {α k : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc a b) (hk : ∀ n, 0 < k n) (x₁ : X)
    (hF : (commonSolutionSet C f T).Nonempty)
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk₀_le : ∀ᶠ n in atTop, k₀ ≤ k n) :
    Tendsto
      (fun n ↦ dist (Metric.hadamardResolventOn C f k₀ (multiStepProxSeq C f T α k x₁ n))
        (multiStepProxSeq C f T α k x₁ n))
      atTop (𝓝 0) := by
  have hdom := exists_mem_ne_top_of_commonSolutionSet hF
  set x_seq := multiStepProxSeq C f T α k x₁
  set z_seq := fun n ↦ Metric.hadamardResolventOn C f (k n) (x_seq n)
  have hxz : Tendsto (fun n ↦ dist (x_seq n) (z_seq n)) atTop (𝓝 0) := by
    have h0 := lemma_3_1_dist_prox_tendsto_zero hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT
      hC1_lam hC1_mu hC2 ha hb hα hk x₁ hF
    exact h0.congr fun n ↦ by rw [multiStepProxZ_apply]
  have h2xz : Tendsto (fun n ↦ 2 * dist (x_seq n) (z_seq n)) atTop (𝓝 0) := by
    simpa using hxz.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2xz
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  refine hk₀_le.mono fun n hn ↦ ?_
  rcases hn.eq_or_lt with heq | hlt
  · rw [heq]
    change dist (z_seq n) (x_seq n) ≤ 2 * dist (x_seq n) (z_seq n)
    rw [dist_comm]
    linarith [dist_nonneg (x := x_seq n) (y := z_seq n)]
  · have hid := Metric.hadamardResolventOn_resolvent_identity hCcl hCconv hf_prop hdom hf_conv
      hf_lsc hk₀ hlt (x_seq n)
    set w := TauCeti.catZeroGeodesic (z_seq n) (x_seq n) (k₀ / k n)
    have htri := dist_triangle (Metric.hadamardResolventOn C f k₀ (x_seq n)) (z_seq n) (x_seq n)
    have hnonexp : dist (Metric.hadamardResolventOn C f k₀ (x_seq n)) (z_seq n) ≤
        dist (x_seq n) w := by
      dsimp only [z_seq]
      rw [hid]
      exact Metric.dist_hadamardResolventOn_le hCcl hCconv hf_prop hdom hf_conv hf_lsc k₀
        (x_seq n) w
    have hratio : k₀ / k n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hk₀.le (hk n).le, (div_le_one (hk n)).2 hlt.le⟩
    have hgeo : dist w (x_seq n) = (1 - k₀ / k n) * dist (z_seq n) (x_seq n) :=
      (TauCeti.isGeodesicSegment_catZeroGeodesic (z_seq n) (x_seq n)).dist_apply_target hratio
    have hw_le : dist (x_seq n) w ≤ dist (x_seq n) (z_seq n) := by
      rw [dist_comm (x_seq n) w, hgeo, dist_comm (z_seq n) (x_seq n)]
      exact mul_le_of_le_one_left dist_nonneg (sub_le_self 1 hratio.1)
    have hzx : dist (z_seq n) (x_seq n) = dist (x_seq n) (z_seq n) := dist_comm _ _
    linarith

/-- Subsequence asymptotic center certification: for any bounded sequence `u` in `C` along which
both `J_{k₀}` (`k₀ > 0`) and every `T i` have vanishing displacement, the Hadamard asymptotic
center of `u` in `C` belongs to `commonSolutionSet C f T`. -/
private lemma catZeroAsymptoticCenter_mem_commonSolutionSet
    (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf_prop : TauCeti.IsProper f) (hdom : ∃ y ∈ C, f y ≠ ⊤)
    (hf_conv : TauCeti.GeodesicallyConvex 0 f) (hf_lsc : LowerSemicontinuous f)
    (hMaps : ∀ i, Set.MapsTo (T i) C C) (hT_unif : ∀ i, UniformContinuousOn (T i) C)
    {lam mu : Fin m → ℕ → ℝ} {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i))
    {k₀ : ℝ} (hk₀ : 0 < k₀) {u : ℕ → X} (huC : ∀ n, u n ∈ C)
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hJ_disp : Tendsto (fun n ↦ dist (Metric.hadamardResolventOn C f k₀ (u n)) (u n))
      atTop (𝓝 0))
    (hT_disp : ∀ i : Fin m, Tendsto (fun n ↦ dist (T i (u n)) (u n)) atTop (𝓝 0)) :
    catZeroAsymptoticCenter ⟨u 0, huC 0⟩ hCcl hCconv hu_bdd ∈ commonSolutionSet C f T := by
  have hCne : C.Nonempty := ⟨u 0, huC 0⟩
  set q := catZeroAsymptoticCenter hCne hCcl hCconv hu_bdd
  have hq_mem : q ∈ asymptoticCenterSet C u :=
    catZeroAsymptoticCenter_mem_asymptoticCenterSet hCne hCcl hCconv hu_bdd
  have hqC : q ∈ C := hq_mem.1
  have hq_rad : asymptoticRadius u q = asymptoticRadiusSet C u :=
    asymptoticRadius_catZeroAsymptoticCenter hCne hCcl hCconv hu_bdd
  have hcenter : asymptoticCenterSet C u = {q} :=
    asymptoticCenterSet_eq_singleton_catZeroAsymptoticCenter hCne hCcl hCconv hu_bdd
  have hq_min : q ∈ Metric.minimizersOn C f := by
    set J := Metric.hadamardResolventOn C f k₀
    have hJqC : J q ∈ C :=
      Metric.hadamardResolventOn_mem hCcl hCconv hf_prop hdom hf_conv hf_lsc hk₀ q
    have hrad_le : asymptoticRadius u (J q) ≤ asymptoticRadius u q := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hε2 : 0 < ε / 2 := half_pos hε
      have hev : ∀ᶠ n in atTop, dist (J q) (u n) ≤ asymptoticRadius u q + ε := by
        filter_upwards [eventually_dist_le_asymptoticRadius_add hu_bdd q hε2,
          hJ_disp.eventually (Iio_mem_nhds hε2)] with n hn1 hn2
        have htri := dist_triangle (J q) (J (u n)) (u n)
        have hnonexp : dist (J q) (J (u n)) ≤ dist q (u n) :=
          Metric.dist_hadamardResolventOn_le hCcl hCconv hf_prop hdom hf_conv hf_lsc k₀ q (u n)
        linarith
      exact asymptoticRadius_le_of_eventually
        (by linarith [asymptoticRadius_nonneg hu_bdd q]) hev
    have hJq_mem : J q ∈ asymptoticCenterSet C u :=
      ⟨hJqC, fun y hy ↦ hrad_le.trans (hq_mem.2 y hy)⟩
    rw [hcenter, mem_singleton_iff] at hJq_mem
    exact (Metric.isFixedPt_hadamardResolventOn_iff hCcl hCconv hf_prop hdom hf_conv hf_lsc
      hk₀).1 hJq_mem
  have hq_fix (i : Fin m) : Function.IsFixedPt (T i) q := by
    have hiter_disp (j : ℕ) :
        Tendsto (fun n ↦ dist ((T i)^[j + 1] (u n)) (u n)) atTop (𝓝 0) := by
      induction j with
      | zero => simpa using hT_disp i
      | succ j ih =>
        have hstep_uc :
            Tendsto (fun n ↦ dist ((T i)^[j + 2] (u n)) (T i (u n))) atTop (𝓝 0) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1 (hT_unif i) ε hε
          refine (ih.eventually (Iio_mem_nhds hδ)).mono fun n hn ↦ ?_
          rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg,
            show (T i)^[j + 2] (u n) = T i ((T i)^[j + 1] (u n)) from
              Function.iterate_succ_apply' (T i) (j + 1) (u n)]
          exact huc _ ((hMaps i).iterate (j + 1) (huC n)) _ (huC n) hn
        have hsum : Tendsto (fun n ↦ dist ((T i)^[j + 2] (u n)) (T i (u n)) +
            dist (T i (u n)) (u n)) atTop (𝓝 0) := by
          simpa using hstep_uc.add (hT_disp i)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
          (fun _ ↦ dist_nonneg) fun n ↦ dist_triangle _ _ _
    obtain ⟨hlam_nn, hmu_nn, hlam0, hmu0, hξm, _, hξ0, hdist⟩ :=
      isTotalAsymptoticallyNonexpansiveOn_iff.1 (hT i)
    obtain ⟨hξM_nn, hξ_aff⟩ := (hC2 i).apply_le_add_mul hξm hξ0
    obtain ⟨_, hMs_pos, _⟩ := hasLinearGrowthFrom_iff.1 (hC2 i)
    set z := fun j : ℕ ↦ (T i)^[j + 1] q
    have hzC (j : ℕ) : z j ∈ C := (hMaps i).iterate (j + 1) hqC
    have hrad_z_le (j : ℕ) :
        asymptoticRadius u (z j) ≤
          (1 + lam i j * M_star i) * asymptoticRadiusSet C u + lam i j * ξ i (M i) + mu i j := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set K := 1 + lam i j * M_star i
      have hK_pos : 0 < K := by dsimp only [K]; linarith [mul_nonneg (hlam_nn j) hMs_pos.le]
      have hδ_pos : 0 < ε / (2 * K) := div_pos hε (by positivity)
      have hε2 : 0 < ε / 2 := half_pos hε
      have hev : ∀ᶠ n in atTop,
          dist (z j) (u n) ≤ K * asymptoticRadiusSet C u + lam i j * ξ i (M i) + mu i j + ε := by
        filter_upwards [eventually_dist_le_asymptoticRadius_add hu_bdd q hδ_pos,
          (hiter_disp j).eventually (Iio_mem_nhds hε2)] with n hn1 hn2
        rw [hq_rad] at hn1
        have htri := dist_triangle (z j) ((T i)^[j + 1] (u n)) (u n)
        have hTi := hdist hqC (huC n) j
        have h1 : lam i j * ξ i (dist q (u n)) ≤
            lam i j * (ξ i (M i) + M_star i * dist q (u n)) :=
          mul_le_mul_of_nonneg_left (hξ_aff dist_nonneg) (hlam_nn j)
        have hK_mul : K * dist q (u n) ≤ K * asymptoticRadiusSet C u + ε / 2 := by
          calc K * dist q (u n) ≤ K * (asymptoticRadiusSet C u + ε / (2 * K)) :=
                mul_le_mul_of_nonneg_left hn1 hK_pos.le
            _ = K * asymptoticRadiusSet C u + ε / 2 := by field_simp [hK_pos.ne']
        dsimp only [K] at hK_mul
        linarith
      refine asymptoticRadius_le_of_eventually ?_ hev
      have hρ_nn : 0 ≤ asymptoticRadiusSet C u := asymptoticRadiusSet_nonneg hCne hu_bdd
      have hterm1 : 0 ≤ K * asymptoticRadiusSet C u := mul_nonneg hK_pos.le hρ_nn
      have hterm2 : 0 ≤ lam i j * ξ i (M i) := mul_nonneg (hlam_nn j) hξM_nn
      linarith [hmu_nn j]
    have hup_lim : Tendsto
        (fun j ↦ (1 + lam i j * M_star i) * asymptoticRadiusSet C u + lam i j * ξ i (M i) + mu i j)
        atTop (𝓝 (asymptoticRadiusSet C u)) := by
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add (hlam0.mul_const (M_star i))).mul
        (tendsto_const_nhds (x := asymptoticRadiusSet C u))).add (hlam0.mul_const (ξ i (M i)))
        |>.add hmu0
      simpa using h1
    have hrad_z_lim :
        Tendsto (fun j ↦ asymptoticRadius u (z j)) atTop (𝓝 (asymptoticRadiusSet C u)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup_lim
        (fun j ↦ asymptoticRadiusSet_le hu_bdd (hzC j)) hrad_z_le
    have hz_lim : Tendsto z atTop (𝓝 q) :=
      tendsto_of_tendsto_asymptoticRadius_of_isCATZeroSpace hCne hCconv hu_bdd hcenter hzC
        hrad_z_lim
    have hTz_lim1 : Tendsto (fun j ↦ T i (z j)) atTop (𝓝 (T i q)) :=
      ((hT_unif i).continuousOn q hqC).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hz_lim, Eventually.of_forall hzC⟩)
    have hTz_lim2 : Tendsto (fun j ↦ T i (z j)) atTop (𝓝 q) :=
      ((tendsto_add_atTop_iff_nat 1).2 hz_lim).congr fun j ↦
        Function.iterate_succ_apply' (T i) (j + 1) q
    exact tendsto_nhds_unique hTz_lim1 hTz_lim2
  exact mem_commonSolutionSet_iff.2 ⟨hqC, hq_fix, hq_min⟩

/-- **Theorem 3.2** of `arXiv:1802.09717v1` (repaired form): under uniformly continuous total
asymptotically nonexpansive self-mappings satisfying `(C1)` and `(C2)`, if `k_n ≥ k_min > 0` for
all `n` and `commonSolutionSet C f T` is nonempty, then `(multiStepProxSeq C f T α k x₁)`
$\Delta$-converges to a point of `commonSolutionSet C f T`. -/
theorem theorem_3_2_delta_convergence
    (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf_prop : TauCeti.IsProper f) (hf_conv : TauCeti.GeodesicallyConvex 0 f)
    (hf_lsc : LowerSemicontinuous f) (hMaps : ∀ i, Set.MapsTo (T i) C C)
    (hT_unif : ∀ i, UniformContinuousOn (T i) C)
    {lam mu : Fin m → ℕ → ℝ} {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hC1_lam : ∀ i, Summable (lam i)) (hC1_mu : ∀ i, Summable (mu i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) {α k : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc a b) (hk_min : ∃ k_min > 0, ∀ n, k_min ≤ k n)
    {x₁ : X} (hx₁ : x₁ ∈ C) (hF : (commonSolutionSet C f T).Nonempty) :
    ∃ p ∈ commonSolutionSet C f T, DeltaConverges (multiStepProxSeq C f T α k x₁) p := by
  obtain ⟨k₀, hk₀_pos, hk₀_le⟩ := hk_min
  have hk_pos (n : ℕ) : 0 < k n := hk₀_pos.trans_le (hk₀_le n)
  have hdom := exists_mem_ne_top_of_commonSolutionSet hF
  have hα01 : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨ha.le.trans (hα n).1, (hα n).2.trans hb.le⟩
  have hT_quasi : ∀ i, IsTotalAsymptoticallyQuasiNonexpansiveOn C (lam i) (mu i) (ξ i) (T i) := by
    obtain ⟨p₀, hp₀⟩ := hF
    obtain ⟨hp₀C, hp₀_fix, _⟩ := mem_commonSolutionSet_iff.1 hp₀
    exact fun i ↦ (hT i).isTotalAsymptoticallyQuasiNonexpansiveOn
      ⟨p₀, mem_fixedPointsOn_iff.2 ⟨hp₀C, hp₀_fix i⟩⟩
  obtain ⟨hlim_ex, -, hT_disp⟩ :=
    lemma_3_1_asymptotic_regularity hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT_unif hT
      hC1_lam hC1_mu hC2 ha hb hα hk_pos hx₁ hF
  have hJ_disp := tendsto_dist_hadamardResolventOn_zero hCcl hCconv hf_prop hf_conv hf_lsc hMaps
    hT_quasi hC1_lam hC1_mu hC2 ha hb hα hk_pos x₁ hF hk₀_pos (Eventually.of_forall hk₀_le)
  set x_seq := multiStepProxSeq C f T α k x₁
  have hxC (n : ℕ) : x_seq n ∈ C :=
    multiStepProxSeq_mem hCcl hCconv hf_prop hdom hf_conv hf_lsc hMaps hα01 hk_pos hx₁ n
  have hx_bdd : IsBounded (Set.range x_seq) :=
    isBounded_range_multiStepProxSeq hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT_quasi
      hC1_lam hC1_mu hC2 ha hb hα hk_pos x₁ hF
  have hCne : C.Nonempty := ⟨x_seq 0, hxC 0⟩
  set p := catZeroAsymptoticCenter hCne hCcl hCconv hx_bdd
  have hp_sol : p ∈ commonSolutionSet C f T :=
    catZeroAsymptoticCenter_mem_commonSolutionSet hCcl hCconv hf_prop hdom hf_conv hf_lsc hMaps
      hT_unif hT hC2 hk₀_pos hxC hx_bdd hJ_disp hT_disp
  refine ⟨p, hp_sol,
    (deltaConverges_iff_forall_subseq_asymptoticCenterSet_eq hCne hCcl hCconv hxC).2
      ⟨hx_bdd, fun φ hφ ↦ ?_⟩⟩
  set u := x_seq ∘ φ
  have huC (n : ℕ) : u n ∈ C := hxC (φ n)
  have hu_bdd : IsBounded (Set.range u) := hx_bdd.subset (range_comp_subset_range φ x_seq)
  have hu_J : Tendsto (fun n ↦ dist (Metric.hadamardResolventOn C f k₀ (u n)) (u n))
      atTop (𝓝 0) := hJ_disp.comp hφ.tendsto_atTop
  have hu_T (i : Fin m) : Tendsto (fun n ↦ dist (T i (u n)) (u n)) atTop (𝓝 0) :=
    (hT_disp i).comp hφ.tendsto_atTop
  set q := catZeroAsymptoticCenter ⟨u 0, huC 0⟩ hCcl hCconv hu_bdd
  have hq_sol : q ∈ commonSolutionSet C f T :=
    catZeroAsymptoticCenter_mem_commonSolutionSet hCcl hCconv hf_prop hdom hf_conv hf_lsc hMaps
      hT_unif hT hC2 hk₀_pos huC hu_bdd hu_J hu_T
  obtain ⟨rp, _, hrp⟩ := hlim_ex p hp_sol
  obtain ⟨rq, _, hrq⟩ := hlim_ex q hq_sol
  have hrp' : Tendsto (fun n ↦ dist p (x_seq n)) atTop (𝓝 rp) :=
    hrp.congr fun n ↦ dist_comm _ _
  have hrq' : Tendsto (fun n ↦ dist q (x_seq n)) atTop (𝓝 rq) :=
    hrq.congr fun n ↦ dist_comm _ _
  have hrad_xp : asymptoticRadius x_seq p = rp := asymptoticRadius_eq_of_tendsto_dist hrp'
  have hrad_xq : asymptoticRadius x_seq q = rq := asymptoticRadius_eq_of_tendsto_dist hrq'
  have hrad_up : asymptoticRadius u p = rp :=
    asymptoticRadius_eq_of_tendsto_dist (hrp'.comp hφ.tendsto_atTop)
  have hrad_uq : asymptoticRadius u q = rq :=
    asymptoticRadius_eq_of_tendsto_dist (hrq'.comp hφ.tendsto_atTop)
  have hp_mem : p ∈ asymptoticCenterSet C x_seq :=
    catZeroAsymptoticCenter_mem_asymptoticCenterSet hCne hCcl hCconv hx_bdd
  have hq_mem : q ∈ asymptoticCenterSet C u :=
    catZeroAsymptoticCenter_mem_asymptoticCenterSet ⟨u 0, huC 0⟩ hCcl hCconv hu_bdd
  have hpq_le : rp ≤ rq := by
    rw [← hrad_xp, ← hrad_xq]
    exact hp_mem.2 q (mem_commonSolutionSet_iff.1 hq_sol).1
  have hqp_le : rq ≤ rp := by
    rw [← hrad_up, ← hrad_uq]
    exact hq_mem.2 p (mem_commonSolutionSet_iff.1 hp_sol).1
  have hp_in_Au : p ∈ asymptoticCenterSet C u := by
    refine ⟨(mem_commonSolutionSet_iff.1 hp_sol).1, fun y hy ↦ ?_⟩
    rw [hrad_up, le_antisymm hpq_le hqp_le, ← hrad_uq]
    exact hq_mem.2 y hy
  have hp_eq_q : p = q :=
    eq_catZeroAsymptoticCenter_of_mem_asymptoticCenterSet ⟨u 0, huC 0⟩ hCcl hCconv hu_bdd hp_in_Au
  rw [asymptoticCenterSet_eq_singleton_catZeroAsymptoticCenter ⟨u 0, huC 0⟩ hCcl hCconv hu_bdd,
    hp_eq_q]

end HadamardDelta

/-- **Remark 3.3** of `arXiv:1802.09717v1`: in any real Hilbert space `E`, under the hypotheses of
Theorem 3.2 on a closed convex subset `C ⊆ E`, `(multiStepProxSeq C f T α k x₁)` converges weakly
(equivalently, inner-product-wise against every vector in `E`) to a point of
`commonSolutionSet C f T`. -/
theorem remark_3_3_hilbert_weak_convergence
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set E} (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    {f : E → EReal} (hf_prop : TauCeti.IsProper f) (hf_conv : TauCeti.GeodesicallyConvex 0 f)
    (hf_lsc : LowerSemicontinuous f) {m : ℕ} {T : Fin m → E → E}
    (hMaps : ∀ i, Set.MapsTo (T i) C C) (hT_unif : ∀ i, UniformContinuousOn (T i) C)
    {lam mu : Fin m → ℕ → ℝ} {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hC1_lam : ∀ i, Summable (lam i)) (hC1_mu : ∀ i, Summable (mu i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) {α k : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc a b) (hk_min : ∃ k_min > 0, ∀ n, k_min ≤ k n)
    {x₁ : E} (hx₁ : x₁ ∈ C) (hF : (commonSolutionSet C f T).Nonempty) :
    ∃ p ∈ commonSolutionSet C f T,
      Tendsto (fun n ↦ toWeakSpace ℝ E (multiStepProxSeq C f T α k x₁ n))
        atTop (𝓝 (toWeakSpace ℝ E p)) ∧
      ∀ v : E,
        Tendsto (fun n ↦ inner ℝ (multiStepProxSeq C f T α k x₁ n) v) atTop (𝓝 (inner ℝ p v)) := by
  have hC_geo : IsGeodesicallyConvex C := by
    rw [isGeodesicallyConvex_iff]
    intro γ x y hγ hx hy t ht
    rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_module]
    exact hCconv hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  obtain ⟨p, hp, hΔ⟩ :=
    theorem_3_2_delta_convergence hCcl hC_geo hf_prop hf_conv hf_lsc hMaps hT_unif hT
      hC1_lam hC1_mu hC2 ha hb hα hk_min hx₁ hF
  exact ⟨p, hp, deltaConverges_iff_tendsto_toWeakSpace.1 hΔ,
    deltaConverges_iff_forall_tendsto_inner.1 hΔ⟩

end DeltaAndWeakConvergence

/-! ### 4. Strong Convergence Characterization, Condition `(I)`, and Semi-Compactness -/

section StrongConvergence
variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
  {C : Set X} {f : X → EReal} {m : ℕ} {T : Fin m → X → X}

/-- **Theorem 3.4** of `arXiv:1802.09717v1` (at full total asymptotically quasi-nonexpansive
generality): `(multiStepProxSeq C f T α k x₁)` converges strongly to a point of
`commonSolutionSet C f T` if and only if
`liminf_{n → ∞} infDist (x_n) (commonSolutionSet C f T) = 0`. -/
theorem theorem_3_4_strong_convergence_iff
    (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf_prop : TauCeti.IsProper f) (hf_conv : TauCeti.GeodesicallyConvex 0 f)
    (hf_lsc : LowerSemicontinuous f) (hMaps : ∀ i, Set.MapsTo (T i) C C)
    (hT_unif : ∀ i, UniformContinuousOn (T i) C)
    {lam mu : Fin m → ℕ → ℝ} {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyQuasiNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hC1_lam : ∀ i, Summable (lam i)) (hC1_mu : ∀ i, Summable (mu i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) {α k : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc a b) (hk : ∀ n, 0 < k n) (x₁ : X)
    (hF : (commonSolutionSet C f T).Nonempty) :
    (∃ p ∈ commonSolutionSet C f T, Tendsto (multiStepProxSeq C f T α k x₁) atTop (𝓝 p)) ↔
      Filter.liminf
        (fun n ↦ Metric.infDist (multiStepProxSeq C f T α k x₁ n) (commonSolutionSet C f T))
        atTop = 0 := by
  set x_seq := multiStepProxSeq C f T α k x₁
  set F := commonSolutionSet C f T
  constructor
  · rintro ⟨p, hpF, hxp⟩
    have hinf_lim : Tendsto (fun n ↦ Metric.infDist (x_seq n) F) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_iff_dist_tendsto_zero.1 hxp)
        (fun _ ↦ Metric.infDist_nonneg)
        (fun n ↦ Metric.infDist_le_dist_of_mem hpF)
    exact hinf_lim.liminf_eq
  · intro hliminf
    obtain ⟨β, γ, hβ_nn, hγ_nn, hβ_sum, hγ_sum, hrec⟩ :=
      exists_summable_dist_multiStepProxSeq_succ_le hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT
        hC1_lam hC1_mu hC2 ha hb hα hk x₁ hF
    have hinf_rec (n : ℕ) :
        Metric.infDist (x_seq (n + 1)) F ≤ (1 + β n) * Metric.infDist (x_seq n) F + γ n := by
      have hpos : 0 < 1 + β n := by linarith [hβ_nn n]
      have hdiv_le :
          (Metric.infDist (x_seq (n + 1)) F - γ n) / (1 + β n) ≤ Metric.infDist (x_seq n) F := by
        refine (Metric.le_infDist hF).2 fun p hpF ↦ ?_
        rw [div_le_iff₀ hpos]
        have hstep := (hrec p hpF n).2
        have hle : Metric.infDist (x_seq (n + 1)) F ≤ dist (x_seq (n + 1)) p :=
          Metric.infDist_le_dist_of_mem hpF
        linarith
      rw [div_le_iff₀ hpos] at hdiv_le
      linarith
    obtain ⟨L, _, hL⟩ := Filter.exists_tendsto_of_le_one_add_mul_add
      (fun _ ↦ Metric.infDist_nonneg) hβ_nn hγ_nn hβ_sum hγ_sum hinf_rec
    have hL0 : L = 0 := hL.liminf_eq.symm.trans hliminf
    subst hL0
    set B := Real.exp (∑' n, β n)
    have hB_pos : 0 < B := Real.exp_pos _
    have htail_lim : Tendsto (fun n ↦ ∑' l, γ (n + l)) atTop (𝓝 0) := by
      have hR : Tendsto (fun n ↦ ∑' l, γ l - ∑ l ∈ Finset.range n, γ l) atTop (𝓝 0) := by
        simpa only [sub_self] using
          (tendsto_const_nhds (x := ∑' l, γ l)).sub hγ_sum.hasSum.tendsto_sum_nat
      refine hR.congr fun n ↦ ?_
      have hadd := hγ_sum.sum_add_tsum_nat_add n
      have hcomm : (∑' l, γ (l + n)) = ∑' l, γ (n + l) := tsum_congr fun l ↦ by rw [add_comm]
      linarith
    have hcauchy : CauchySeq x_seq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hη_pos : 0 < ε / (4 * B) := div_pos hε (by positivity)
      obtain ⟨N, hN_inf, hN_tail⟩ :=
        ((hL.eventually (Iio_mem_nhds hη_pos)).and
          (htail_lim.eventually (Iio_mem_nhds hη_pos))).exists
      obtain ⟨p₀, hp₀F, hp₀_dist⟩ := (Metric.infDist_lt_iff hF).1 hN_inf
      refine ⟨N, fun j hj l hl ↦ ?_⟩
      have hbound (r : ℕ) (hr : N ≤ r) : dist (x_seq r) p₀ < ε / 2 := by
        have hexp := Filter.le_exp_tsum_mul_add_tsum_of_le_one_add_mul_add
          (fun _ ↦ dist_nonneg) hβ_nn hγ_nn hβ_sum hγ_sum (fun m ↦ (hrec p₀ hp₀F m).2) hr
        have hlt : B * (dist (x_seq N) p₀ + ∑' s, γ (N + s)) < B * (ε / (4 * B) + ε / (4 * B)) :=
          mul_lt_mul_of_pos_left (add_lt_add hp₀_dist hN_tail) hB_pos
        have hhalf : B * (ε / (4 * B) + ε / (4 * B)) = ε / 2 := by field_simp [hB_pos.ne']; ring
        linarith
      have hj_lt := hbound j hj
      have hl_lt := hbound l hl
      have htri := dist_triangle_right (x_seq j) (x_seq l) p₀
      linarith
    obtain ⟨p, hxp⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hinf_p : Tendsto (fun n ↦ Metric.infDist (x_seq n) F) atTop (𝓝 (Metric.infDist p F)) :=
      ((Metric.continuous_infDist_pt F).tendsto p).comp hxp
    have hp_zero : Metric.infDist p F = 0 := tendsto_nhds_unique hinf_p hL
    have hF_closed : IsClosed F :=
      isClosed_commonSolutionSet hCcl hf_lsc fun i ↦ (hT_unif i).continuousOn
    exact ⟨p, (hF_closed.mem_iff_infDist_zero hF).2 hp_zero, hxp⟩

/-- **Theorem 3.4** specialized to total asymptotically nonexpansive self-mappings. -/
theorem theorem_3_4_strong_convergence_iff_of_nonexpansive
    (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf_prop : TauCeti.IsProper f) (hf_conv : TauCeti.GeodesicallyConvex 0 f)
    (hf_lsc : LowerSemicontinuous f) (hMaps : ∀ i, Set.MapsTo (T i) C C)
    (hT_unif : ∀ i, UniformContinuousOn (T i) C)
    {lam mu : Fin m → ℕ → ℝ} {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hC1_lam : ∀ i, Summable (lam i)) (hC1_mu : ∀ i, Summable (mu i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) {α k : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc a b) (hk : ∀ n, 0 < k n) (x₁ : X)
    (hF : (commonSolutionSet C f T).Nonempty) :
    (∃ p ∈ commonSolutionSet C f T, Tendsto (multiStepProxSeq C f T α k x₁) atTop (𝓝 p)) ↔
      Filter.liminf
        (fun n ↦ Metric.infDist (multiStepProxSeq C f T α k x₁ n) (commonSolutionSet C f T))
        atTop = 0 := by
  obtain ⟨p₀, hp₀⟩ := hF
  obtain ⟨hp₀C, hp₀_fix, _⟩ := mem_commonSolutionSet_iff.1 hp₀
  have hT_quasi : ∀ i, IsTotalAsymptoticallyQuasiNonexpansiveOn C (lam i) (mu i) (ξ i) (T i) :=
    fun i ↦ (hT i).isTotalAsymptoticallyQuasiNonexpansiveOn
      ⟨p₀, mem_fixedPointsOn_iff.2 ⟨hp₀C, hp₀_fix i⟩⟩
  exact theorem_3_4_strong_convergence_iff hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT_unif
    hT_quasi hC1_lam hC1_mu hC2 ha hb hα hk x₁ ⟨p₀, hp₀⟩

/-- **Theorem 3.5** of `arXiv:1802.09717v1` (repaired form): if `0 < k₀ ≤ k_n` for all `n` and the
augmented operator family `augmentedFamily C f T k₀ = {J_{C, k₀}^f} ∪ {T_i}` satisfies Condition
`(I)` on `C`, then `(multiStepProxSeq C f T α k x₁)` converges strongly to a point of
`commonSolutionSet C f T`. -/
theorem theorem_3_5_strong_convergence_of_condition_I
    (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf_prop : TauCeti.IsProper f) (hf_conv : TauCeti.GeodesicallyConvex 0 f)
    (hf_lsc : LowerSemicontinuous f) (hMaps : ∀ i, Set.MapsTo (T i) C C)
    (hT_unif : ∀ i, UniformContinuousOn (T i) C)
    {lam mu : Fin m → ℕ → ℝ} {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hC1_lam : ∀ i, Summable (lam i)) (hC1_mu : ∀ i, Summable (mu i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) {α k : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc a b) {k₀ : ℝ} (hk₀ : 0 < k₀) (hk : ∀ n, k₀ ≤ k n)
    {x₁ : X} (hx₁ : x₁ ∈ C) (hF : (commonSolutionSet C f T).Nonempty)
    (hCondI : SatisfiesFamilyConditionIOn C (augmentedFamily C f T k₀)) :
    ∃ p ∈ commonSolutionSet C f T, Tendsto (multiStepProxSeq C f T α k x₁) atTop (𝓝 p) := by
  have hk_pos (n : ℕ) : 0 < k n := hk₀.trans_le (hk n)
  have hdom := exists_mem_ne_top_of_commonSolutionSet hF
  have hα01 : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨ha.le.trans (hα n).1, (hα n).2.trans hb.le⟩
  have hT_quasi : ∀ i, IsTotalAsymptoticallyQuasiNonexpansiveOn C (lam i) (mu i) (ξ i) (T i) := by
    obtain ⟨p₀, hp₀⟩ := hF
    obtain ⟨hp₀C, hp₀_fix, _⟩ := mem_commonSolutionSet_iff.1 hp₀
    exact fun i ↦ (hT i).isTotalAsymptoticallyQuasiNonexpansiveOn
      ⟨p₀, mem_fixedPointsOn_iff.2 ⟨hp₀C, hp₀_fix i⟩⟩
  obtain ⟨-, -, hT_disp⟩ :=
    lemma_3_1_asymptotic_regularity hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT_unif hT
      hC1_lam hC1_mu hC2 ha hb hα hk_pos hx₁ hF
  have hJ_disp := tendsto_dist_hadamardResolventOn_zero hCcl hCconv hf_prop hf_conv hf_lsc hMaps
    hT_quasi hC1_lam hC1_mu hC2 ha hb hα hk_pos x₁ hF hk₀ (Eventually.of_forall hk)
  set x_seq := multiStepProxSeq C f T α k x₁
  have hxC (n : ℕ) : x_seq n ∈ C :=
    multiStepProxSeq_mem hCcl hCconv hf_prop hdom hf_conv hf_lsc hMaps hα01 hk_pos hx₁ n
  have haug_eq := fixedPoints_augmentedFamily_eq_commonSolutionSet (T := T) hCcl hCconv hf_prop
    hdom hf_conv hf_lsc hk₀
  obtain ⟨-, g, hg, hpt⟩ := satisfiesFamilyConditionIOn_iff.1 hCondI
  rw [haug_eq] at hpt
  let disp (n : ℕ) : ℝ :=
    dist (x_seq n) (Metric.hadamardResolventOn C f k₀ (x_seq n)) +
      ∑ i : Fin m, dist (x_seq n) (T i (x_seq n))
  have hdisp_lim : Tendsto disp atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ dist (x_seq n) (Metric.hadamardResolventOn C f k₀ (x_seq n)))
        atTop (𝓝 0) := hJ_disp.congr fun n ↦ dist_comm _ _
    have hsum : Tendsto (fun n ↦ ∑ i : Fin m, dist (x_seq n) (T i (x_seq n))) atTop (𝓝 0) := by
      refine Finset.induction_on (Finset.univ : Finset (Fin m)) (by simp) fun i s hi ih ↦ ?_
      simpa only [Finset.sum_insert hi, add_zero] using
        ((hT_disp i).congr fun n ↦ dist_comm _ _).add ih
    simpa [disp] using h0.add hsum
  have hg_lim :
      Tendsto (fun n ↦ g (Metric.infDist (x_seq n) (commonSolutionSet C f T))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdisp_lim
      (fun n ↦ ?_) (fun n ↦ ?_)
    · obtain ⟨hmono, hg0, _⟩ := isConditionIGauge_iff.1 hg
      exact hg0 ▸ hmono (mem_Ici.2 le_rfl) (mem_Ici.2 Metric.infDist_nonneg) Metric.infDist_nonneg
    · obtain ⟨o, ho⟩ := hpt (x_seq n) (hxC n)
      refine ho.trans ?_
      cases o with
      | none =>
        rw [augmentedFamily_none]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
      | some i =>
        rw [augmentedFamily_some]
        exact le_trans
          (Finset.single_le_sum (fun j _ ↦ dist_nonneg (x := x_seq n) (y := T j (x_seq n)))
            (Finset.mem_univ i))
          (le_add_of_nonneg_left dist_nonneg)
  have hinf_lim :
      Tendsto (fun n ↦ Metric.infDist (x_seq n) (commonSolutionSet C f T)) atTop (𝓝 0) :=
    hg.tendsto_zero_of_tendsto_comp (fun _ ↦ Metric.infDist_nonneg) hg_lim
  exact (theorem_3_4_strong_convergence_iff_of_nonexpansive hCcl hCconv hf_prop hf_conv hf_lsc
    hMaps hT_unif hT hC1_lam hC1_mu hC2 ha hb hα hk_pos x₁ hF).2 hinf_lim.liminf_eq

/-- **Theorem 3.5 (single-member Condition `(I)` corollary):** strong convergence when a single
member `o : Option (Fin m)` of `augmentedFamily C f T k₀` uniformly satisfies Condition `(I)` on
`C` relative to `commonSolutionSet C f T`. -/
theorem theorem_3_5_strong_convergence_of_member_condition_I
    (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf_prop : TauCeti.IsProper f) (hf_conv : TauCeti.GeodesicallyConvex 0 f)
    (hf_lsc : LowerSemicontinuous f) (hMaps : ∀ i, Set.MapsTo (T i) C C)
    (hT_unif : ∀ i, UniformContinuousOn (T i) C)
    {lam mu : Fin m → ℕ → ℝ} {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hC1_lam : ∀ i, Summable (lam i)) (hC1_mu : ∀ i, Summable (mu i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) {α k : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc a b) {k₀ : ℝ} (hk₀ : 0 < k₀) (hk : ∀ n, k₀ ≤ k n)
    {x₁ : X} (hx₁ : x₁ ∈ C) (hF : (commonSolutionSet C f T).Nonempty)
    (hMemI : ∃ g : ℝ → ℝ, IsConditionIGauge g ∧ ∃ o : Option (Fin m),
      ∀ x ∈ C, g (Metric.infDist x (commonSolutionSet C f T)) ≤
        dist x (augmentedFamily C f T k₀ o x)) :
    ∃ p ∈ commonSolutionSet C f T, Tendsto (multiStepProxSeq C f T α k x₁) atTop (𝓝 p) := by
  have hdom := exists_mem_ne_top_of_commonSolutionSet hF
  have haug_eq := fixedPoints_augmentedFamily_eq_commonSolutionSet (T := T) hCcl hCconv hf_prop
    hdom hf_conv hf_lsc hk₀
  obtain ⟨g, hg, o, ho⟩ := hMemI
  refine theorem_3_5_strong_convergence_of_condition_I hCcl hCconv hf_prop hf_conv hf_lsc hMaps
    hT_unif hT hC1_lam hC1_mu hC2 ha hb hα hk₀ hk hx₁ hF ?_
  refine satisfiesFamilyConditionIOn_of_exists_member (haug_eq.symm ▸ hF) hg ⟨o, fun x hx ↦ ?_⟩
  rw [haug_eq]
  exact ho x hx

/-- **Remark 3.6 (semi-compactness strong convergence):** if `0 < k₀ ≤ k_n` for all `n` and at
least one member of `augmentedFamily C f T k₀` is semi-compact on `C`, then
`(multiStepProxSeq C f T α k x₁)` converges strongly to a point of `commonSolutionSet C f T`. -/
theorem remark_3_6_strong_convergence_of_isSemiCompactOn
    (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf_prop : TauCeti.IsProper f) (hf_conv : TauCeti.GeodesicallyConvex 0 f)
    (hf_lsc : LowerSemicontinuous f) (hMaps : ∀ i, Set.MapsTo (T i) C C)
    (hT_unif : ∀ i, UniformContinuousOn (T i) C)
    {lam mu : Fin m → ℕ → ℝ} {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hC1_lam : ∀ i, Summable (lam i)) (hC1_mu : ∀ i, Summable (mu i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) {α k : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc a b) {k₀ : ℝ} (hk₀ : 0 < k₀) (hk : ∀ n, k₀ ≤ k n)
    {x₁ : X} (hx₁ : x₁ ∈ C) (hF : (commonSolutionSet C f T).Nonempty)
    (hSemi : ∃ o : Option (Fin m), IsSemiCompactOn C (augmentedFamily C f T k₀ o)) :
    ∃ p ∈ commonSolutionSet C f T, Tendsto (multiStepProxSeq C f T α k x₁) atTop (𝓝 p) := by
  have hk_pos (n : ℕ) : 0 < k n := hk₀.trans_le (hk n)
  have hdom := exists_mem_ne_top_of_commonSolutionSet hF
  have hα01 : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨ha.le.trans (hα n).1, (hα n).2.trans hb.le⟩
  obtain ⟨p, hp_sol, hΔ⟩ :=
    theorem_3_2_delta_convergence hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT_unif hT
      hC1_lam hC1_mu hC2 ha hb hα ⟨k₀, hk₀, hk⟩ hx₁ hF
  obtain ⟨hlim_ex, -, hT_disp⟩ :=
    lemma_3_1_asymptotic_regularity hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT_unif hT
      hC1_lam hC1_mu hC2 ha hb hα hk_pos hx₁ hF
  have hT_quasi : ∀ i, IsTotalAsymptoticallyQuasiNonexpansiveOn C (lam i) (mu i) (ξ i) (T i) := by
    obtain ⟨hpC, hp_fix, _⟩ := mem_commonSolutionSet_iff.1 hp_sol
    exact fun i ↦ (hT i).isTotalAsymptoticallyQuasiNonexpansiveOn
      ⟨p, mem_fixedPointsOn_iff.2 ⟨hpC, hp_fix i⟩⟩
  have hJ_disp := tendsto_dist_hadamardResolventOn_zero hCcl hCconv hf_prop hf_conv hf_lsc hMaps
    hT_quasi hC1_lam hC1_mu hC2 ha hb hα hk_pos x₁ hF hk₀ (Eventually.of_forall hk)
  set x_seq := multiStepProxSeq C f T α k x₁
  have hxC (n : ℕ) : x_seq n ∈ C :=
    multiStepProxSeq_mem hCcl hCconv hf_prop hdom hf_conv hf_lsc hMaps hα01 hk_pos hx₁ n
  obtain ⟨o, hsc⟩ := hSemi
  have ho_disp : Tendsto (fun n ↦ dist (x_seq n) (augmentedFamily C f T k₀ o (x_seq n)))
      atTop (𝓝 0) := by
    cases o with
    | none =>
      rw [augmentedFamily_none]
      exact hJ_disp.congr fun n ↦ dist_comm _ _
    | some i =>
      rw [augmentedFamily_some]
      exact (hT_disp i).congr fun n ↦ dist_comm _ _
  obtain ⟨q, φ, hφ, hq_lim⟩ := isSemiCompactOn_iff.1 hsc hxC hΔ.isBounded_range ho_disp
  have hqp : q = p := (DeltaConverges.of_tendsto hq_lim).unique (hΔ.subseq hφ)
  rw [hqp] at hq_lim
  obtain ⟨r, _, hr⟩ := hlim_ex p hp_sol
  have hr_sub : Tendsto (fun n ↦ dist (x_seq (φ n)) p) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hq_lim
  have hr0 : r = 0 := tendsto_nhds_unique (hr.comp hφ.tendsto_atTop) hr_sub
  subst hr0
  exact ⟨p, hp_sol, tendsto_iff_dist_tendsto_zero.2 hr⟩

/-- **Remark 3.6 (compactness strong convergence):** if `C` is compact and `0 < k₀ ≤ k_n` for all
`n`, then `(multiStepProxSeq C f T α k x₁)` converges strongly to a point of
`commonSolutionSet C f T`. -/
theorem remark_3_6_strong_convergence_of_isCompact
    (hCcomp : IsCompact C) (hCconv : IsGeodesicallyConvex C)
    (hf_prop : TauCeti.IsProper f) (hf_conv : TauCeti.GeodesicallyConvex 0 f)
    (hf_lsc : LowerSemicontinuous f) (hMaps : ∀ i, Set.MapsTo (T i) C C)
    (hT_unif : ∀ i, UniformContinuousOn (T i) C)
    {lam mu : Fin m → ℕ → ℝ} {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hC1_lam : ∀ i, Summable (lam i)) (hC1_mu : ∀ i, Summable (mu i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) {α k : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc a b) {k₀ : ℝ} (hk₀ : 0 < k₀) (hk : ∀ n, k₀ ≤ k n)
    {x₁ : X} (hx₁ : x₁ ∈ C) (hF : (commonSolutionSet C f T).Nonempty) :
    ∃ p ∈ commonSolutionSet C f T, Tendsto (multiStepProxSeq C f T α k x₁) atTop (𝓝 p) :=
  remark_3_6_strong_convergence_of_isSemiCompactOn hCcomp.isClosed hCconv hf_prop hf_conv hf_lsc
    hMaps hT_unif hT hC1_lam hC1_mu hC2 ha hb hα hk₀ hk hx₁ hF
    ⟨none, isSemiCompactOn_of_isCompact hCcomp _⟩

end StrongConvergence

end Papers.arxiv_1802_09717
