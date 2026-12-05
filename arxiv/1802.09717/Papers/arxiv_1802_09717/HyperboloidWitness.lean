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

public import PaperLib.Geometry.Hyperbolic.Horoconvex
public import PaperLib.Geometry.Metric.CATNegOne
public import Papers.arxiv_1802_09717.Defs

/-!
# Curved Hadamard Manifold Joint Non-Vacuity Witness on $\mathbb{H}^2$ (`arXiv:1802.09717v1`)

This module constructs an explicit non-degenerate intended-domain witness on the negatively curved,
non-flat hyperbolic plane $\mathbb{H}^2 = \text{`TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin
2))`}$ satisfying every repaired hypothesis of Section 3 of `arXiv:1802.09717v1` simultaneously
under standard Lean axioms:

- Closed geodesically convex ball $C = \overline{B}(p_0, 2) \subseteq \mathbb{H}^2$ and
  non-constant convex energy $f(y) = d(y, p_0)^2$.
- Two distinct non-identity geodesic contractions $T_0, T_1 : \mathbb{H}^2 \to \mathbb{H}^2$
  equipped with strictly positive summable error sequences $\lambda_{in}, \mu_{in} > 0$,
  nonlinear growth moduli $\xi_i(t) = \max(t, 0)^2 / (1 + \max(t, 0)) + t$ (equal to
  $t^2 / (1 + t) + t$ on $[0, \infty)$), and non-constant step schedules $\alpha_n, k_n$.
- Joint verification of Condition `(I)` for `augmentedFamily C f T 1` together with strong
  and $\Delta$-convergence of `(multiStepProxSeq C f T α k x₁)` to the unique common solution
  $p_0 \in \mathbb{F}$.

## Main declarations

- `Papers.arxiv_1802_09717.hyperboloid_intended_domain_joint_witness`: joint non-vacuity and
  convergence witness on the curved Hadamard manifold $\mathbb{H}^2$.

## Source correspondence

In `arXiv:1802.09717v1`, Section 3 (Main results, Theorems 3.2, 3.4, and 3.5):
- `Papers.arxiv_1802_09717.hyperboloid_intended_domain_joint_witness`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology ENNReal

namespace Papers.arxiv_1802_09717

open Metric

/-! ### Part 2. Joint intended-domain witness on the curved Hadamard manifold $\mathbb{H}^2$ -/

section HyperboloidJointWitness

open PaperLib.Geometry.Hyperbolic

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "H₂" => HyperboloidSpace (EuclideanSpace ℝ (Fin 2))

private lemma summable_inv_add_one_sq : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
  refine summable_of_sum_range_le (c := 2) (fun n ↦ by positivity) fun N ↦ ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    clear hN
    suffices htel : (∑ k ∈ Finset.range (m + 1), 1 / ((k : ℝ) + 1) ^ 2) ≤ 2 - 1 / ((m : ℝ) + 1) by
      have : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
      linarith
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hstep : 1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
          1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
        push_cast
        have hdiff : 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) =
            1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by field_simp [hm1.ne', hm2.ne']; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (mul_pos hm1 hm2) (by nlinarith)
      push_cast at ih hstep ⊢
      rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring] at hstep ⊢
      linarith

private lemma summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  refine summable_of_sum_range_le (c := 1) (fun n ↦ by positivity) fun N ↦ ?_
  suffices hsum : (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1)) = 1 - (1 / 2 : ℝ) ^ N by
    have : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
    linarith
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

private lemma tendsto_two_thirds_pow : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
  have hber (n : ℕ) : 1 + (n : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hpow_ge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hbound (n : ℕ) : (2 / 3 : ℝ) ^ n ≤ 2 * (1 / ((n : ℝ) + 1)) := by
    have hn : (0 : ℝ) < 1 + (n : ℝ) / 2 := by positivity
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv : ((3 / 2 : ℝ) ^ n)⁻¹ ≤ (1 + (n : ℝ) / 2)⁻¹ := inv_anti₀ hn (hber n)
    have heq1 : (2 / 3 : ℝ) ^ n = ((3 / 2 : ℝ) ^ n)⁻¹ := by rw [← inv_pow]; norm_num
    have hle2 : (1 + (n : ℝ) / 2)⁻¹ ≤ 2 * (1 / ((n : ℝ) + 1)) := by
      rw [← one_div, mul_one_div, div_le_div_iff₀ hn hn1]; linarith
    exact heq1 ▸ hinv.trans hle2
  refine squeeze_zero (fun n ↦ by positivity) hbound ?_
  simpa using tendsto_const_nhds (x := (2 : ℝ)).mul tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Joint intended-domain non-vacuity and convergence witness on the curved Hadamard manifold
$\mathbb{H}^2$.** On `H₂ = TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` (complete,
$\mathrm{CAT}(-1)$, non-flat), with $C = \overline{B}(p_0, 2)$, $f(y) = d(y, p_0)^2$, two distinct
non-identity geodesic contractions $T_0, T_1$, strictly positive summable error sequences,
nonlinear moduli $\xi_i(t) = \max(t, 0)^2 / (1 + \max(t, 0)) + t$, non-constant parameters
$\alpha_n, k_n$, and $x_1 \in C \setminus \{p_0\}$, all hypotheses of the repaired convergence
theorems hold simultaneously and `multiStepProxSeq` converges both strongly and in the
$\Delta$-sense to $p_0 \in \mathbb{F}$. -/
theorem hyperboloid_intended_domain_joint_witness :
    ∃ (p₀ x₁ : H₂) (C : Set H₂) (f : H₂ → EReal) (T : Fin 2 → H₂ → H₂)
      (lam mu : Fin 2 → ℕ → ℝ) (ξ : Fin 2 → ℝ → ℝ) (α k : ℕ → ℝ),
      IsCATNegOneSpace H₂ ∧ ¬ IsCATNegOneSpace E₂ ∧
        C.Nonempty ∧ IsClosed C ∧ IsGeodesicallyConvex C ∧
        TauCeti.IsProper f ∧ TauCeti.GeodesicallyConvex 0 f ∧ LowerSemicontinuous f ∧
        (∀ i, MapsTo (T i) C C ∧ UniformContinuousOn (T i) C ∧
          IsTotalAsymptoticallyNonexpansiveOn C (lam i) (mu i) (ξ i) (T i) ∧
          IsTotalAsymptoticallyQuasiNonexpansiveOn C (lam i) (mu i) (ξ i) (T i) ∧
          Summable (lam i) ∧ Summable (mu i) ∧ HasLinearGrowthFrom 1 2 (ξ i)) ∧
        (∀ i n, 0 < lam i n ∧ 0 < mu i n) ∧
        (∀ n, α n ∈ Icc (1 / 2 : ℝ) (5 / 8) ∧ 1 ≤ k n) ∧
        x₁ ∈ C ∧ x₁ ≠ p₀ ∧ T 0 x₁ ≠ T 1 x₁ ∧ T 0 x₁ ≠ x₁ ∧
        commonSolutionSet C f T = {p₀} ∧
        SatisfiesFamilyConditionIOn C (augmentedFamily C f T 1) ∧
        Tendsto (multiStepProxSeq C f T α k x₁) atTop (𝓝 p₀) ∧
        DeltaConverges (multiStepProxSeq C f T α k x₁) p₀ := by
  let p₀ : H₂ := HyperboloidSpace.origin
  let v₀ : TauCeti.Hyperboloid.tangent p₀.toHyperboloid :=
    ⟨(0, WithLp.toLp 2 ![1, 0]), by
      rw [TauCeti.Hyperboloid.mem_tangent, HyperboloidSpace.val_origin]; simp⟩
  have hv₀ : TauCeti.lorentzForm (v₀ : ℝ × E₂) v₀ = 1 := by
    rw [TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [v₀]
  let x₁ : H₂ := HyperboloidSpace.geodesicLine p₀ v₀ hv₀ 1
  have hdx₁ : dist x₁ p₀ = 1 := by
    have hp₀_eq : p₀ = HyperboloidSpace.geodesicLine p₀ v₀ hv₀ 0 :=
      (HyperboloidSpace.geodesicLine_zero p₀ v₀ hv₀).symm
    conv_lhs => rw [hp₀_eq]
    rw [HyperboloidSpace.dist_geodesicLine]; norm_num
  let C : Set H₂ := closedBall p₀ 2
  let f : H₂ → EReal := fun y ↦ ((dist y p₀ ^ 2 : ℝ) : EReal)
  let T : Fin 2 → H₂ → H₂ :=
    ![fun x ↦ TauCeti.catZeroGeodesic p₀ x (1 / 2), fun x ↦ TauCeti.catZeroGeodesic p₀ x (1 / 3)]
  let lam : Fin 2 → ℕ → ℝ := fun _ n ↦ 1 / ((n : ℝ) + 1) ^ 2
  let mu : Fin 2 → ℕ → ℝ := fun _ n ↦ (1 / 2 : ℝ) ^ (n + 1)
  let ξ₀ : ℝ → ℝ := fun t ↦ max t 0 ^ 2 / (1 + max t 0) + t
  let ξ : Fin 2 → ℝ → ℝ := fun _ ↦ ξ₀
  let α : ℕ → ℝ := fun n ↦ 1 / 2 + 1 / (4 * ((n : ℝ) + 2))
  let k : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  refine ⟨p₀, x₁, C, f, T, lam, mu, ξ, α, k, inferInstance,
    not_isCATNegOneSpace_euclideanSpace_fin_two, ⟨p₀, mem_closedBall_self (by norm_num)⟩,
    isClosed_closedBall, isGeodesicallyConvex_closedBall p₀ 2, TauCeti.isProper_coe _,
    (TauCeti.convexAlongGeodesics_dist_sq p₀).geodesicallyConvex.mono zero_le_two,
    (continuous_coe_real_ereal.comp
      ((continuous_id.dist continuous_const).pow 2)).lowerSemicontinuous, ?_⟩
  have hfp : TauCeti.IsProper f := TauCeti.isProper_coe _
  have hfc : TauCeti.GeodesicallyConvex 0 f :=
    (TauCeti.convexAlongGeodesics_dist_sq p₀).geodesicallyConvex.mono zero_le_two
  have hfl : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp
      ((continuous_id.dist continuous_const).pow 2)).lowerSemicontinuous
  have hdom : ∃ y ∈ C, f y ≠ ⊤ := ⟨p₀, mem_closedBall_self (by norm_num), EReal.coe_ne_top _⟩
  have hT_lip (i : Fin 2) :
      (∃ c ∈ Ioo (0 : ℝ) 1, ∀ x, T i x = TauCeti.catZeroGeodesic p₀ x c) ∧
        (∀ x y, dist (T i x) (T i y) ≤ dist x y) ∧
        (∀ x, dist (T i x) p₀ < dist x p₀ ∨ x = p₀) ∧
        MapsTo (T i) C C := by
    have hc : ∃ c ∈ Ioo (0 : ℝ) 1, ∀ x, T i x = TauCeti.catZeroGeodesic p₀ x c := by
      fin_cases i
      · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ ↦ rfl⟩
      · exact ⟨1 / 3, ⟨by norm_num, by norm_num⟩, fun _ ↦ rfl⟩
    obtain ⟨c, hc_mem, hTi⟩ := hc
    have hc_Icc : c ∈ Icc (0 : ℝ) 1 := ⟨hc_mem.1.le, hc_mem.2.le⟩
    have hdist_le (x y : H₂) : dist (T i x) (T i y) ≤ dist x y := by
      rw [hTi x, hTi y]
      have h := (TauCeti.isGeodesicSegment_catZeroGeodesic p₀ x).dist_le_add
        (TauCeti.isGeodesicSegment_catZeroGeodesic p₀ y) hc_Icc
      rw [dist_self, mul_zero, zero_add] at h
      exact h.trans (mul_le_of_le_one_left dist_nonneg hc_mem.2.le)
    have hdist_p₀ (x : H₂) : dist (T i x) p₀ = c * dist x p₀ := by
      rw [hTi x, dist_comm,
        (TauCeti.isGeodesicSegment_catZeroGeodesic p₀ x).dist_source_apply hc_Icc, dist_comm]
    refine ⟨⟨c, hc_mem, hTi⟩, hdist_le, fun x ↦ ?_, fun x hx ↦ ?_⟩
    · rcases eq_or_ne x p₀ with rfl | hne
      · exact Or.inr rfl
      · left; rw [hdist_p₀]; nlinarith [dist_pos.2 hne, hc_mem.2]
    · rw [mem_closedBall] at hx ⊢
      rw [hdist_p₀]; nlinarith [dist_nonneg (x := x) (y := p₀), hc_mem.1, hc_mem.2]
  have hξ_mono : StrictMonoOn ξ₀ (Ici 0) := by
    intro a ha b hb hab
    rw [mem_Ici] at ha hb
    dsimp [ξ₀]; rw [max_eq_left ha, max_eq_left hb]
    have ha1 : 0 < 1 + a := by linarith
    have hb1 : 0 < 1 + b := by linarith
    have hfrac : a ^ 2 / (1 + a) ≤ b ^ 2 / (1 + b) := by
      rw [div_le_div_iff₀ ha1 hb1]
      have hid : b ^ 2 * (1 + a) - a ^ 2 * (1 + b) = (b - a) * (a + b + a * b) := by ring
      have hprod : 0 ≤ (b - a) * (a + b + a * b) :=
        mul_nonneg (sub_nonneg.2 hab.le) (by positivity)
      linarith
    linarith
  have hξ_cont : ContinuousOn ξ₀ (Ici 0) := by
    refine Continuous.continuousOn ?_
    unfold ξ₀
    exact (((continuous_id.max continuous_const).pow 2).div
      (continuous_const.add (continuous_id.max continuous_const))
      fun t ↦ by dsimp; linarith [le_max_right t 0]).add continuous_id
  have hξ_lin : HasLinearGrowthFrom 1 2 ξ₀ := by
    refine hasLinearGrowthFrom_iff.2 ⟨zero_lt_one, zero_lt_two, fun θ hθ ↦ ?_⟩
    have hθ0 : 0 ≤ θ := zero_le_one.trans hθ
    dsimp [ξ₀]; rw [max_eq_left hθ0]
    have h1 : θ ^ 2 / (1 + θ) ≤ θ := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hlam_sum : Summable (lam 0) := summable_inv_add_one_sq
  have hmu_sum : Summable (mu 0) := summable_half_pow_succ
  have hmin_f : Metric.minimizersOn C f = {p₀} := by
    ext y; rw [Metric.mem_minimizersOn_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, _, hmin⟩
      have hle := hmin p₀ (mem_closedBall_self (by norm_num))
      dsimp [f] at hle; rw [dist_self, zero_pow two_ne_zero, EReal.coe_le_coe_iff] at hle
      exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := y) (y := p₀)])
    · rintro rfl
      refine ⟨mem_closedBall_self (by norm_num), EReal.coe_ne_top _, fun z _ ↦ ?_⟩
      dsimp [f]; rw [dist_self, zero_pow two_ne_zero, EReal.coe_le_coe_iff]
      exact sq_nonneg _
  have hsol : commonSolutionSet C f T = {p₀} := by
    ext y; rw [mem_commonSolutionSet_iff, hmin_f, mem_singleton_iff]
    refine ⟨fun ⟨_, _, hy⟩ ↦ hy, ?_⟩
    rintro rfl
    refine ⟨mem_closedBall_self (by norm_num), fun i ↦ ?_, rfl⟩
    obtain ⟨⟨c, _, hTi⟩, -, -, -⟩ := hT_lip i
    rw [Function.IsFixedPt, hTi p₀, TauCeti.catZeroGeodesic_self]
  have hres_contract {κ : ℝ} (hκ : 1 ≤ κ) (x : H₂) :
      dist (Metric.hadamardResolventOn C f κ x) p₀ ≤ (2 / 3 : ℝ) * dist x p₀ ∧
        (1 / 3 : ℝ) * dist x p₀ ≤ dist x (Metric.hadamardResolventOn C f κ x) := by
    have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
    set z := Metric.hadamardResolventOn C f κ x
    have hsub := Metric.dist_hadamardResolventOn_sq_sub_le isClosed_closedBall
      (isGeodesicallyConvex_closedBall p₀ 2) hfp hdom hfc hfl hκ_pos x
      (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2)) (EReal.coe_ne_top _)
    change dist z p₀ ^ 2 - dist x p₀ ^ 2 + dist z x ^ 2 ≤
      2 * κ * ((((dist p₀ p₀ ^ 2 : ℝ) : EReal)).toReal - (((dist z p₀ ^ 2 : ℝ) : EReal)).toReal)
      at hsub
    simp only [dist_self, zero_pow two_ne_zero, EReal.toReal_coe] at hsub
    have h3 : 3 * dist z p₀ ^ 2 ≤ dist x p₀ ^ 2 := by
      nlinarith [sq_nonneg (dist z p₀), sq_nonneg (dist z x)]
    have hle23 : dist z p₀ ≤ (2 / 3 : ℝ) * dist x p₀ := by
      have hsq : dist z p₀ ^ 2 ≤ ((2 / 3 : ℝ) * dist x p₀) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hsq
    have htri := dist_triangle x z p₀
    exact ⟨hle23, by linarith⟩
  have haug_fix : (C ∩ ⋂ o : Option (Fin 2),
      Function.fixedPoints (augmentedFamily C f T 1 o)) = {p₀} := by
    rw [fixedPoints_augmentedFamily_eq_commonSolutionSet isClosed_closedBall
      (isGeodesicallyConvex_closedBall p₀ 2) hfp hdom hfc hfl zero_lt_one, hsol]
  have hcondI : SatisfiesFamilyConditionIOn C (augmentedFamily C f T 1) := by
    refine satisfiesFamilyConditionIOn_of_exists_member (haug_fix ▸ singleton_nonempty p₀)
      (g := fun t ↦ t / 3)
      (isConditionIGauge_iff.2 ⟨fun _ _ _ _ hab ↦ by linarith, by norm_num, fun _ ht ↦ by linarith⟩)
      ⟨none, fun x _ ↦ ?_⟩
    rw [haug_fix, infDist_singleton, augmentedFamily_none]
    linarith [(hres_contract le_rfl x).2]
  have hseq_bound (n : ℕ) :
      dist (multiStepProxSeq C f T α k x₁ n) p₀ ≤ (2 / 3 : ℝ) ^ n := by
    induction n with
    | zero => rw [multiStepProxSeq_zero, pow_zero, hdx₁]
    | succ n ih =>
      rw [multiStepProxSeq_succ, multiStepProxStep_def, multiStepStage_def]
      set zn := multiStepProxZ C f k n (multiStepProxSeq C f T α k x₁ n)
      have hk_ge1 : 1 ≤ k n := by
        dsimp [k]; linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
      have hzn : dist zn p₀ ≤ (2 / 3 : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        dsimp [zn]; rw [multiStepProxZ_apply]
        exact ((hres_contract hk_ge1 _).1).trans (mul_le_mul_of_nonneg_left ih (by positivity))
      have hα_Icc : α n ∈ Icc (0 : ℝ) 1 := by
        have hpos : 0 < 1 / (4 * ((n : ℝ) + 2)) := by positivity
        have hle8 : 1 / (4 * ((n : ℝ) + 2)) ≤ 1 / 8 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        dsimp [α]; exact ⟨by linarith, by linarith⟩
      have hiter_le (i : Fin 2) (m : ℕ) (u : H₂) : dist ((T i)^[m] u) p₀ ≤ dist u p₀ := by
        induction m with
        | zero => exact le_rfl
        | succ m ihm =>
          rw [Function.iterate_succ_apply']
          have hp₀_fix : T i p₀ = p₀ := by
            obtain ⟨⟨c, _, hTi⟩, -, -, -⟩ := hT_lip i
            rw [hTi p₀, TauCeti.catZeroGeodesic_self]
          conv_lhs => rw [← hp₀_fix]
          exact ((hT_lip i).2.1 ((T i)^[m] u) p₀).trans ihm
      have hchain_le {r : ℕ} (S : Fin r → H₂ → H₂)
          (hS : ∀ j u, dist ((S j)^[n + 1] u) p₀ ≤ dist u p₀) (j : Fin (r + 1)) :
          dist (multiStepChain S (α n) (n + 1) zn j) p₀ ≤ (2 / 3 : ℝ) ^ (n + 1) := by
        induction r with
        | zero => simpa [multiStepChain_zero] using hzn
        | succ r ihr =>
          refine Fin.cases ?_ (fun j' ↦ ?_) j
          · rw [multiStepChain_succ_zero]
            set u := multiStepChain (S ∘ Fin.succ) (α n) (n + 1) zn 0
            have hu : dist u p₀ ≤ (2 / 3 : ℝ) ^ (n + 1) := ihr (S ∘ Fin.succ) (fun q ↦ hS q.succ) 0
            have hconv_d := (TauCeti.isGeodesicSegment_const p₀).dist_le_add
              (TauCeti.isGeodesicSegment_catZeroGeodesic u ((S 0)^[n + 1] u)) hα_Icc
            rw [dist_comm p₀] at hconv_d
            rw [dist_comm p₀ u, dist_comm p₀ ((S 0)^[n + 1] u)] at hconv_d
            have hSu : dist ((S 0)^[n + 1] u) p₀ ≤ (2 / 3 : ℝ) ^ (n + 1) := (hS 0 u).trans hu
            nlinarith [hα_Icc.1, sub_nonneg.2 hα_Icc.2]
          · rw [multiStepChain_succ_succ]
            exact ihr (S ∘ Fin.succ) (fun q ↦ hS q.succ) j'
      exact hchain_le T (fun i u ↦ hiter_le i (n + 1) u) 0
  have hlim_p₀ : Tendsto (multiStepProxSeq C f T α k x₁) atTop (𝓝 p₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) hseq_bound tendsto_two_thirds_pow
  refine ⟨?_, ?_, ?_, mem_closedBall.2 (hdx₁.trans_le (by norm_num)),
    fun h ↦ by rw [h, dist_self] at hdx₁; norm_num at hdx₁, ?_, ?_, hsol, hcondI,
    hlim_p₀, DeltaConverges.of_tendsto hlim_p₀⟩
  · intro i
    obtain ⟨_, hdist_le, _, hmaps⟩ := hT_lip i
    have huc : UniformContinuousOn (T i) C :=
      (LipschitzWith.mk_one (hdist_le · ·)).uniformContinuous.uniformContinuousOn
    have htan : IsTotalAsymptoticallyNonexpansiveOn C (lam i) (mu i) (ξ i) (T i) :=
      isTotalAsymptoticallyNonexpansiveOn_of_dist_le hmaps (fun _ _ _ _ ↦ hdist_le _ _)
        (fun _ ↦ by dsimp [lam]; positivity) (fun _ ↦ by dsimp [mu]; positivity)
        hlam_sum.tendsto_atTop_zero hmu_sum.tendsto_atTop_zero hξ_mono hξ_cont (by simp [ξ, ξ₀])
    have hp₀_fix : p₀ ∈ fixedPointsOn C (T i) := by
      obtain ⟨⟨c, _, hTi⟩, -, -, -⟩ := hT_lip i
      exact mem_fixedPointsOn_iff.2 ⟨mem_closedBall_self (by norm_num),
        by rw [Function.IsFixedPt, hTi p₀, TauCeti.catZeroGeodesic_self]⟩
    exact ⟨hmaps, huc, htan, htan.isTotalAsymptoticallyQuasiNonexpansiveOn ⟨p₀, hp₀_fix⟩,
      hlam_sum, hmu_sum, hξ_lin⟩
  · exact fun _ _ ↦ ⟨by dsimp [lam]; positivity, by dsimp [mu]; positivity⟩
  · intro n
    have hpos : 0 < 1 / (4 * ((n : ℝ) + 2)) := by positivity
    have hle8 : 1 / (4 * ((n : ℝ) + 2)) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩,
      by dsimp [k]; linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]⟩
  · intro heq
    have hd0 : dist p₀ (T 0 x₁) = (1 / 2 : ℝ) * dist p₀ x₁ :=
      (TauCeti.isGeodesicSegment_catZeroGeodesic p₀ x₁).dist_source_apply ⟨by norm_num, by norm_num⟩
    have hd1 : dist p₀ (T 1 x₁) = (1 / 3 : ℝ) * dist p₀ x₁ :=
      (TauCeti.isGeodesicSegment_catZeroGeodesic p₀ x₁).dist_source_apply ⟨by norm_num, by norm_num⟩
    rw [heq, dist_comm p₀ x₁, hdx₁] at hd0
    rw [dist_comm p₀ x₁, hdx₁] at hd1
    linarith
  · intro heq
    have hd0 : dist p₀ (T 0 x₁) = (1 / 2 : ℝ) * dist p₀ x₁ :=
      (TauCeti.isGeodesicSegment_catZeroGeodesic p₀ x₁).dist_source_apply ⟨by norm_num, by norm_num⟩
    rw [heq, dist_comm p₀ x₁, hdx₁] at hd0
    linarith

end HyperboloidJointWitness

end Papers.arxiv_1802_09717

end

end
