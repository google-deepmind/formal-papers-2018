module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo J. Díaz, Sebastián A. Pérez,
   "Hénon-like families and blender-horseshoes at non-transverse heterodimensional cycles",
   arXiv:1806.06409v1, https://arxiv.org/abs/1806.06409, DOI:
   https://doi.org/10.1142/S0218127419300064. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1806_06409.Reduction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of the Renormalised Sequence and Theorem 1 (Section 8)

Completes Section 8 (`l.hot`, `p.teo1`) and proves Theorem 1 (`t.teo1`) for every `C^r` (`r ≥ 2`)
non-transverse heterodimensional cycle.

## Main declarations

* `RenormScheme.lemma_hot`: Lemma 8.3 (`l.hot`), `C^r` vanishing of `hotMap k μ` on compact sets.
* `RenormScheme.proposition_teo1`, `proposition_teo1_onCompacts`: Proposition 8.1 (`p.teo1`),
  `C^r` convergence of `breveMap k μ` to `E_{ξ, μ, ς̄(ξ, f)}` on compact sets.
* `theorem_one`: Theorem 1 (`t.teo1`) for every `C^r` (`r ≥ 2`) non-transverse heterodimensional
  cycle, using the radially scaled 8-parameter unfolding family.
* `theorem_one_irrational`: unscaled Theorem 1 using the exact Section 5 unfolding family when
  the spectral exponent `η = log(λ_Q⁻¹) / log(σ_P)` is irrational.

## Source correspondence

* Section 8 (Lemma 8.3, Proposition 8.1) and Section 2.2 (Theorem 1) of Díaz–Pérez
  (`arXiv:1806.06409v1`).
-/

public section

open Set Function Filter Metric
open scoped ContDiff Manifold Topology TauCeti.DiffeomorphWeakWhitney

namespace Papers.arxiv_1806_06409

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E8" => EuclideanSpace ℝ (Fin 8)

namespace RenormScheme

section Convergence

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace E3 M]
  {r : ℕ} [IsManifold modelE3 (r : ℕ∞) M] {f : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M}
  {c : NonTransverseCycle f} {s : UnfoldingSetup c} {ξ : ℝ} (R : RenormScheme c s ξ)

private lemma contDiffOn_hotMap (hr : 2 ≤ r) (B : ℝ) (μ : ℝ) :
    ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (R.hotMap k μ) (ball (0 : E3) B) := by
  filter_upwards [R.contDiffOn_Htilde_stepA B 0, R.contDiffOn_hatH B 1, R.contDiffOn_hatH B 2,
    R.contDiffOn_Hmap_stepC hr B 0, R.contDiffOn_Hmap_stepC hr B 1,
    R.contDiffOn_Hmap_stepC hr B 2] with k hA0 hh1 hh2 hC0 hC1 hC2
  rw [R.hotMap_def]
  have c0 := (contDiff_coord (r := r) 0).contDiffOn (s := ball (0 : E3) B)
  have c1 := (contDiff_coord (r := r) 1).contDiffOn (s := ball (0 : E3) B)
  have c2 := (contDiff_coord (r := r) 2).contDiffOn (s := ball (0 : E3) B)
  have hh1_cd : ContDiffOn ℝ (r : ℕ∞)
      (fun p ↦ R.cTilde k * R.hatH k 1 p - R.sTilde k * R.hatH k 2 p) (ball (0 : E3) B) :=
    (contDiffOn_const.mul hh1).sub (contDiffOn_const.mul hh2)
  have hh2_cd : ContDiffOn ℝ (r : ℕ∞)
      (fun p ↦ R.sTilde k * R.hatH k 1 p + R.cTilde k * R.hatH k 2 p) (ball (0 : E3) B) :=
    (contDiffOn_const.mul hh1).add (contDiffOn_const.mul hh2)
  refine contDiffOn_vec3 ?_ ?_ ?_
  · simp only [hotMap_apply_zero, R.hotStar_def]
    exact contDiffOn_const.add (contDiffOn_const.mul ((((contDiffOn_const.mul hA0).add
      (contDiffOn_const.mul hh1_cd)).add (contDiffOn_const.mul hh2_cd)).add hC0))
  · simp only [hotMap_apply_one, R.hotStar2_def]
    have hL1 : ContDiffOn ℝ (r : ℕ∞) (fun p ↦
        (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * R.cTilde k * c.qCoeffs.β₂ * p 1 -
          c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * R.sTilde k * c.qCoeffs.γ₃ *
            (R.sQ k * p 0 + R.cQ k * p 2)) (ball (0 : E3) B) :=
      (contDiffOn_const.mul c1).sub
        (contDiffOn_const.mul ((contDiffOn_const.mul c0).add (contDiffOn_const.mul c2)))
    have hL2 : ContDiffOn ℝ (r : ℕ∞) (fun p ↦
        (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * R.sTilde k * c.qCoeffs.β₂ * p 1 +
          c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * R.cTilde k * c.qCoeffs.γ₃ *
            (R.sQ k * p 0 + R.cQ k * p 2)) (ball (0 : E3) B) :=
      (contDiffOn_const.mul c1).add
        (contDiffOn_const.mul ((contDiffOn_const.mul c0).add (contDiffOn_const.mul c2)))
    exact contDiffOn_const.mul (((((contDiffOn_const.mul hA0).add
      (contDiffOn_const.mul (((contDiffOn_const.mul (hh1_cd.pow 2)).add
        ((contDiffOn_const.mul hh1_cd).mul hL1))))).add
      (contDiffOn_const.mul (((contDiffOn_const.mul (hh2_cd.pow 2)).add
        ((contDiffOn_const.mul hh2_cd).mul hL2))))).add
      (contDiffOn_const.mul (((((contDiffOn_const.mul hh1_cd).mul hh2_cd).add
        ((contDiffOn_const.mul hh1_cd).mul hL2)).add
        ((contDiffOn_const.mul hh2_cd).mul hL1))))).add hC1)
  · simp only [hotMap_apply_two, R.hotStar3_def]
    exact contDiffOn_const.mul ((((contDiffOn_const.mul hA0).add
      (contDiffOn_const.mul hh1_cd)).add (contDiffOn_const.mul hh2_cd)).add hC2)

private lemma tendstoCr_add_zero_pair {f g : ℕ → E3 → ℝ} {K W : Set E3}
    (hW : IsOpen W) (hKW : K ⊆ W)
    (hf_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (f k) W)
    (hg_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (g k) W)
    (hf : TendstoCrOnCompact r f (fun _ ↦ 0) K) (hg : TendstoCrOnCompact r g (fun _ ↦ 0) K) :
    TendstoCrOnCompact r (fun k x ↦ f k x + g k x) (fun _ ↦ 0) K := by
  simpa only [add_zero] using hf.add hW hKW hf_cd hg_cd contDiffOn_const contDiffOn_const hg

private lemma tendstoCr_sub_zero_pair {f g : ℕ → E3 → ℝ} {K W : Set E3}
    (hW : IsOpen W) (hKW : K ⊆ W)
    (hf_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (f k) W)
    (hg_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (g k) W)
    (hf : TendstoCrOnCompact r f (fun _ ↦ 0) K) (hg : TendstoCrOnCompact r g (fun _ ↦ 0) K) :
    TendstoCrOnCompact r (fun k x ↦ f k x - g k x) (fun _ ↦ 0) K := by
  simpa only [sub_zero] using hf.sub hW hKW hf_cd hg_cd contDiffOn_const contDiffOn_const hg

private lemma tendstoCr_zero_bdd {f : ℕ → E3 → ℝ} {K : Set E3}
    (hf : TendstoCrOnCompact r f (fun _ ↦ 0) K) :
    ∀ j ≤ r, ∃ M > 0, ∀ᶠ k in atTop, ∀ p ∈ K, ‖iteratedFDeriv ℝ j (f k) p‖ ≤ M := fun j hj ↦ by
  refine ⟨1, zero_lt_one,
    (((tendstoCrOnCompact_iff _ _ _ _).mp hf).2 j hj 1 zero_lt_one).mono fun k hk p hp ↦ ?_⟩
  have hsub : (fun x ↦ f k x - 0) = f k := funext fun x ↦ sub_zero _
  have hlt := hk p hp
  rw [hsub] at hlt
  exact hlt.le

/-- **Lemma 8.3 (`l.hot`)**: the rescaled higher-order remainder `hotMap k μ` converges to `0`
in `C^r` on every compact set `K ⊆ ℝ³`. -/
theorem lemma_hot (hr : 2 ≤ r) (μ : ℝ) {K : Set E3} (hK : IsCompact K) :
    TendstoCrOnCompact r (fun k p ↦ R.hotMap k μ p) (fun _ ↦ 0) K := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : E3)
  let B' := max B 0 + 1
  have hKW : K ⊆ ball (0 : E3) B' := fun p hp ↦
    mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (hB hp), le_max_left B 0])
  have hW : IsOpen (ball (0 : E3) B') := isOpen_ball
  rw [TendstoCrOnCompact.vec3_iff hW hKW (R.contDiffOn_hotMap hr B' μ) contDiffOn_const]
  have hH0_cd := R.contDiffOn_Htilde_stepA B' 0
  have hh1_cd := R.contDiffOn_hatH B' 1
  have hh2_cd := R.contDiffOn_hatH B' 2
  have hC0_cd := R.contDiffOn_Hmap_stepC hr B' 0
  have hC1_cd := R.contDiffOn_Hmap_stepC hr B' 1
  have hC2_cd := R.contDiffOn_Hmap_stepC hr B' 2
  -- Common scaled building blocks converging to `0` in `C^r` on `K`.
  let U1 : ℕ → E3 → ℝ := fun k p ↦ (R.σPk k) ^ (2 * R.m k) * c.σQ ^ R.n k * R.hatH k 1 p
  let U2 : ℕ → E3 → ℝ := fun k p ↦ (R.σPk k) ^ (2 * R.m k) * c.σQ ^ R.n k * R.hatH k 2 p
  have hU1_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (U1 k) (ball (0 : E3) B') :=
    hh1_cd.mono fun k hk ↦ contDiffOn_const.mul hk
  have hU2_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (U2 k) (ball (0 : E3) B') :=
    hh2_cd.mono fun k hk ↦ contDiffOn_const.mul hk
  have hU1_0 : TendstoCrOnCompact r U1 (fun _ ↦ 0) K := R.claim_reduction_b hr hK 1
  have hU2_0 : TendstoCrOnCompact r U2 (fun _ ↦ 0) K := R.claim_reduction_b hr hK 2
  let H1 : ℕ → E3 → ℝ := fun k p ↦ R.cTilde k * U1 k p - R.sTilde k * U2 k p
  let H2 : ℕ → E3 → ℝ := fun k p ↦ R.sTilde k * U1 k p + R.cTilde k * U2 k p
  have hH1_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (H1 k) (ball (0 : E3) B') := by
    filter_upwards [hU1_cd, hU2_cd] with k h1 h2
    exact (contDiffOn_const.mul h1).sub (contDiffOn_const.mul h2)
  have hH2_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (H2 k) (ball (0 : E3) B') := by
    filter_upwards [hU1_cd, hU2_cd] with k h1 h2
    exact (contDiffOn_const.mul h1).add (contDiffOn_const.mul h2)
  have hH1_0 : TendstoCrOnCompact r H1 (fun _ ↦ 0) K :=
    tendstoCr_sub_zero_pair hW hKW (hU1_cd.mono fun _ h ↦ contDiffOn_const.mul h)
      (hU2_cd.mono fun _ h ↦ contDiffOn_const.mul h)
      (tendstoCr_bdd_mul_zero hW hKW zero_lt_one (Eventually.of_forall R.abs_cTilde_le_one)
        hU1_cd hU1_0)
      (tendstoCr_bdd_mul_zero hW hKW zero_lt_one (Eventually.of_forall R.abs_sTilde_le_one)
        hU2_cd hU2_0)
  have hH2_0 : TendstoCrOnCompact r H2 (fun _ ↦ 0) K :=
    tendstoCr_add_zero_pair hW hKW (hU1_cd.mono fun _ h ↦ contDiffOn_const.mul h)
      (hU2_cd.mono fun _ h ↦ contDiffOn_const.mul h)
      (tendstoCr_bdd_mul_zero hW hKW zero_lt_one (Eventually.of_forall R.abs_sTilde_le_one)
        hU1_cd hU1_0)
      (tendstoCr_bdd_mul_zero hW hKW zero_lt_one (Eventually.of_forall R.abs_cTilde_le_one)
        hU2_cd hU2_0)
  have hHtilde0_deg1 : TendstoCrOnCompact r
      (fun k p ↦ c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k * c.Htilde 0 (R.stepA k p))
      (fun _ ↦ 0) K := by
    refine tendstoCr_scale_of_tendsto_zero hW hKW
      R.lamP_σPk_σQ_tendsto_zero_deg1 hH0_cd fun j hj ↦ ?_
    obtain ⟨C, hC, hev⟩ := (R.stepA_bounds_for_orderTwo hr B' 0).1 j hj
    refine ⟨C, hC, hev.mono fun k hk p hp ↦ (hk p (ball_subset_closedBall (hKW hp))).trans ?_⟩
    exact mul_le_of_le_one_right hC.le (pow_le_one₀ c.lamQ_pos.le c.lamQ_lt_one.le)
  have hHtilde0_deg1_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞)
      (fun p ↦ c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k * c.Htilde 0 (R.stepA k p))
      (ball (0 : E3) B') := hH0_cd.mono fun _ h ↦ contDiffOn_const.mul h
  have hlin_zero (α₁ α₂ α₃ : ℝ) (iC : Fin 3)
      (hCi_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun p ↦ c.Hmap iC (R.stepC k p))
        (ball (0 : E3) B'))
      (hCi_0 : TendstoCrOnCompact r
        (fun k p ↦ (R.σPk k) ^ R.m k * c.σQ ^ R.n k * c.Hmap iC (R.stepC k p)) (fun _ ↦ 0) K) :
      TendstoCrOnCompact r (fun k p ↦
        α₁ * (c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k * c.Htilde 0 (R.stepA k p)) +
        α₂ * H1 k p + α₃ * H2 k p +
        (R.σPk k) ^ R.m k * c.σQ ^ R.n k * c.Hmap iC (R.stepC k p)) (fun _ ↦ 0) K := by
    have t1 : TendstoCrOnCompact r (fun k p ↦ α₁ *
        (c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k * c.Htilde 0 (R.stepA k p)))
        (fun _ ↦ 0) K := by
      simpa using hHtilde0_deg1.const_smul hW hKW hHtilde0_deg1_cd contDiffOn_const α₁
    have t2 : TendstoCrOnCompact r (fun k p ↦ α₂ * H1 k p) (fun _ ↦ 0) K := by
      simpa using hH1_0.const_smul hW hKW hH1_cd contDiffOn_const α₂
    have t3 : TendstoCrOnCompact r (fun k p ↦ α₃ * H2 k p) (fun _ ↦ 0) K := by
      simpa using hH2_0.const_smul hW hKW hH2_cd contDiffOn_const α₃
    have s12 := tendstoCr_add_zero_pair hW hKW
      (hHtilde0_deg1_cd.mono fun _ h ↦ contDiffOn_const.mul h)
      (hH1_cd.mono fun _ h ↦ contDiffOn_const.mul h) t1 t2
    have s12_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun p ↦ α₁ *
        (c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k * c.Htilde 0 (R.stepA k p)) +
        α₂ * H1 k p) (ball (0 : E3) B') := by
      filter_upwards [hHtilde0_deg1_cd, hH1_cd] with k h1 h2
      exact (contDiffOn_const.mul h1).add (contDiffOn_const.mul h2)
    have s123 := tendstoCr_add_zero_pair hW hKW s12_cd
      (hH2_cd.mono fun _ h ↦ contDiffOn_const.mul h) s12 t3
    have s123_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun p ↦ α₁ *
        (c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k * c.Htilde 0 (R.stepA k p)) +
        α₂ * H1 k p + α₃ * H2 k p) (ball (0 : E3) B') := by
      filter_upwards [s12_cd, hH2_cd] with k h1 h2; exact h1.add (contDiffOn_const.mul h2)
    exact tendstoCr_add_zero_pair hW hKW s123_cd
      (hCi_cd.mono fun _ h ↦ contDiffOn_const.mul h) s123 hCi_0
  refine ⟨?_, ?_, ?_⟩
  · -- Coordinate 0
    have hconst : TendstoCrOnCompact r (fun k (_ : E3) ↦
        if R.scaled then c.pCoeffs.a₁ * c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k else 0)
        (fun _ ↦ 0) K := by
      cases hsc : R.scaled
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact TendstoCrOnCompact.zero K
      · simp only [↓reduceIte]
        have hlim : Tendsto (fun k ↦ c.pCoeffs.a₁ *
            (c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k)) atTop (𝓝 0) := by
          simpa using R.lamP_σPk_σQ_tendsto_zero_deg1.const_mul c.pCoeffs.a₁
        simpa only [mul_assoc, smul_eq_mul, mul_one] using
          TendstoCrOnCompact.smul_tendsto_zero (r := r) hlim (g := fun _ : E3 ↦ (1 : ℝ))
            contDiff_const hK
    have hbody := hlin_zero c.pCoeffs.a₁ c.pCoeffs.a₂ c.pCoeffs.a₃ 0 hC0_cd
      (R.claim_reduction_c hr hK c.hHmap_ord0)
    have hbody_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun p ↦
        c.pCoeffs.a₁ * (c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k *
          c.Htilde 0 (R.stepA k p)) + c.pCoeffs.a₂ * H1 k p + c.pCoeffs.a₃ * H2 k p +
        (R.σPk k) ^ R.m k * c.σQ ^ R.n k * c.Hmap 0 (R.stepC k p)) (ball (0 : E3) B') := by
      filter_upwards [hHtilde0_deg1_cd, hH1_cd, hH2_cd, hC0_cd] with k ha h1 h2 hc0
      exact (((contDiffOn_const.mul ha).add (contDiffOn_const.mul h1)).add
        (contDiffOn_const.mul h2)).add (contDiffOn_const.mul hc0)
    have hsum := tendstoCr_add_zero_pair hW hKW
      (Eventually.of_forall fun _ ↦ contDiffOn_const) hbody_cd hconst hbody
    have heq : (fun k p ↦ R.hotMap k μ p 0) = fun k p ↦
        (if R.scaled then c.pCoeffs.a₁ * c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k else 0) +
        (c.pCoeffs.a₁ * (c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k *
          c.Htilde 0 (R.stepA k p)) + c.pCoeffs.a₂ * H1 k p + c.pCoeffs.a₃ * H2 k p +
        (R.σPk k) ^ R.m k * c.σQ ^ R.n k * c.Hmap 0 (R.stepC k p)) := by
      funext k p
      simp only [hotMap_apply_zero, R.hotStar_def, H1, H2, U1, U2, two_mul, pow_add]; ring
    rwa [heq]
  · -- Coordinate 1
    let M1 : ℕ → E3 → ℝ := fun k p ↦ R.cTilde k * c.qCoeffs.β₂ * p 1 -
      (R.σPk k) ^ R.m k * c.lamQ ^ R.n k * R.sTilde k * c.qCoeffs.γ₃ * (R.sQ k * p 0 + R.cQ k * p 2)
    let M2 : ℕ → E3 → ℝ := fun k p ↦ R.sTilde k * c.qCoeffs.β₂ * p 1 +
      (R.σPk k) ^ R.m k * c.lamQ ^ R.n k * R.cTilde k * c.qCoeffs.γ₃ * (R.sQ k * p 0 + R.cQ k * p 2)
    have hM1_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (M1 k) (ball (0 : E3) B') :=
      Eventually.of_forall fun k ↦ by
        have c0 := (contDiff_coord (r := r) 0).contDiffOn (s := ball (0 : E3) B')
        have c1 := (contDiff_coord (r := r) 1).contDiffOn (s := ball (0 : E3) B')
        have c2 := (contDiff_coord (r := r) 2).contDiffOn (s := ball (0 : E3) B')
        exact (contDiffOn_const.mul c1).sub
          (contDiffOn_const.mul ((contDiffOn_const.mul c0).add (contDiffOn_const.mul c2)))
    have hM2_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (M2 k) (ball (0 : E3) B') :=
      Eventually.of_forall fun k ↦ by
        have c0 := (contDiff_coord (r := r) 0).contDiffOn (s := ball (0 : E3) B')
        have c1 := (contDiff_coord (r := r) 1).contDiffOn (s := ball (0 : E3) B')
        have c2 := (contDiff_coord (r := r) 2).contDiffOn (s := ball (0 : E3) B')
        exact (contDiffOn_const.mul c1).add
          (contDiffOn_const.mul ((contDiffOn_const.mul c0).add (contDiffOn_const.mul c2)))
    obtain ⟨K₀, hK₀, hprod_bd⟩ := R.exists_prod_bounds
    have hM_bdd (a b : ℕ → ℝ) (ha : ∀ k, |a k| ≤ 1) (hb : ∀ k, |b k| ≤ 1)
        (sgn : ℝ) (hsgn : |sgn| = 1) :
        ∀ j ≤ r, ∃ M > 0, ∀ᶠ k in atTop, ∀ p ∈ K,
          ‖iteratedFDeriv ℝ j (fun p ↦ a k * c.qCoeffs.β₂ * p 1 +
            sgn * ((R.σPk k) ^ R.m k * c.lamQ ^ R.n k * b k * c.qCoeffs.γ₃ * R.sQ k) * p 0 +
            sgn * ((R.σPk k) ^ R.m k * c.lamQ ^ R.n k * b k * c.qCoeffs.γ₃ * R.cQ k) * p 2) p‖ ≤
            M := by
      have ht1 := norm_iteratedFDeriv_const_mul_scale (fun _ ↦ zero_le_one)
        (contDiff_coord (r := r) 1) (B := B') (a := fun k ↦ a k * c.qCoeffs.β₂)
        (Ca := |c.qCoeffs.β₂| + 1) (by positivity) (Eventually.of_forall fun k ↦ by
          rw [abs_mul, mul_one]; have := ha k; nlinarith [abs_nonneg c.qCoeffs.β₂])
      have ht0 := norm_iteratedFDeriv_const_mul_scale (fun _ ↦ zero_le_one)
        (contDiff_coord (r := r) 0) (B := B')
        (a := fun k ↦ sgn * ((R.σPk k) ^ R.m k * c.lamQ ^ R.n k * b k * c.qCoeffs.γ₃ * R.sQ k))
        (Ca := K₀ * (|c.qCoeffs.γ₃| + 1)) (by positivity) (hprod_bd.mono fun k ⟨_, hub, _⟩ ↦ by
          simp only [abs_mul, hsgn, one_mul, mul_one,
            abs_of_pos (mul_pos (pow_pos (R.σPk_pos k) _) (pow_pos c.lamQ_pos _))]
          have h1 : |b k| * |c.qCoeffs.γ₃| * |R.sQ k| ≤ |c.qCoeffs.γ₃| + 1 := by
            have := hb k; have := R.abs_sQ_le_one k
            calc |b k| * |c.qCoeffs.γ₃| * |R.sQ k| ≤ 1 * |c.qCoeffs.γ₃| * 1 := by gcongr
              _ ≤ |c.qCoeffs.γ₃| + 1 := by linarith
          calc (R.σPk k) ^ R.m k * c.lamQ ^ R.n k * |b k| * |c.qCoeffs.γ₃| * |R.sQ k|
              = ((R.σPk k) ^ R.m k * c.lamQ ^ R.n k) * (|b k| * |c.qCoeffs.γ₃| * |R.sQ k|) := by
                ring
            _ ≤ K₀ * (|c.qCoeffs.γ₃| + 1) := mul_le_mul hub h1 (by positivity) hK₀.le)
      have ht2 := norm_iteratedFDeriv_const_mul_scale (fun _ ↦ zero_le_one)
        (contDiff_coord (r := r) 2) (B := B')
        (a := fun k ↦ sgn * ((R.σPk k) ^ R.m k * c.lamQ ^ R.n k * b k * c.qCoeffs.γ₃ * R.cQ k))
        (Ca := K₀ * (|c.qCoeffs.γ₃| + 1)) (by positivity) (hprod_bd.mono fun k ⟨_, hub, _⟩ ↦ by
          simp only [abs_mul, hsgn, one_mul, mul_one,
            abs_of_pos (mul_pos (pow_pos (R.σPk_pos k) _) (pow_pos c.lamQ_pos _))]
          have h1 : |b k| * |c.qCoeffs.γ₃| * |R.cQ k| ≤ |c.qCoeffs.γ₃| + 1 := by
            have := hb k; have := R.abs_cQ_le_one k
            calc |b k| * |c.qCoeffs.γ₃| * |R.cQ k| ≤ 1 * |c.qCoeffs.γ₃| * 1 := by gcongr
              _ ≤ |c.qCoeffs.γ₃| + 1 := by linarith
          calc (R.σPk k) ^ R.m k * c.lamQ ^ R.n k * |b k| * |c.qCoeffs.γ₃| * |R.cQ k|
              = ((R.σPk k) ^ R.m k * c.lamQ ^ R.n k) * (|b k| * |c.qCoeffs.γ₃| * |R.cQ k|) := by
                ring
            _ ≤ K₀ * (|c.qCoeffs.γ₃| + 1) := mul_le_mul hub h1 (by positivity) hK₀.le)
      have h12 := norm_iteratedFDeriv_add_scale hW
        (Eventually.of_forall fun _ ↦ (contDiff_const.mul (contDiff_coord 1)).contDiffOn)
        (Eventually.of_forall fun _ ↦ (contDiff_const.mul (contDiff_coord 0)).contDiffOn) ht1 ht0
      have h123 := norm_iteratedFDeriv_add_scale hW
        (Eventually.of_forall fun _ ↦ ((contDiff_const.mul (contDiff_coord 1)).add
          (contDiff_const.mul (contDiff_coord 0))).contDiffOn)
        (Eventually.of_forall fun _ ↦ (contDiff_const.mul (contDiff_coord 2)).contDiffOn) h12 ht2
      intro j hj; obtain ⟨M, hM, hev⟩ := h123 j hj
      exact ⟨M, hM, hev.mono fun k hk p hp ↦ by simpa only [mul_one] using hk p (hKW hp)⟩
    have hM1_bdd : ∀ j ≤ r, ∃ M > 0, ∀ᶠ k in atTop, ∀ p ∈ K,
        ‖iteratedFDeriv ℝ j (M1 k) p‖ ≤ M := by
      have h := hM_bdd R.cTilde R.sTilde R.abs_cTilde_le_one R.abs_sTilde_le_one (-1) (by norm_num)
      intro j hj; obtain ⟨M, hM, hev⟩ := h j hj
      refine ⟨M, hM, hev.mono fun k hk p hp ↦ ?_⟩
      have heq : M1 k = fun p ↦ R.cTilde k * c.qCoeffs.β₂ * p 1 +
          -1 * ((R.σPk k) ^ R.m k * c.lamQ ^ R.n k * R.sTilde k * c.qCoeffs.γ₃ * R.sQ k) * p 0 +
          -1 * ((R.σPk k) ^ R.m k * c.lamQ ^ R.n k * R.sTilde k * c.qCoeffs.γ₃ * R.cQ k) * p 2 :=
        funext fun x ↦ by dsimp [M1]; ring
      rw [heq]; exact hk p hp
    have hM2_bdd : ∀ j ≤ r, ∃ M > 0, ∀ᶠ k in atTop, ∀ p ∈ K,
        ‖iteratedFDeriv ℝ j (M2 k) p‖ ≤ M := by
      have h := hM_bdd R.sTilde R.cTilde R.abs_sTilde_le_one R.abs_cTilde_le_one 1 (by norm_num)
      intro j hj; obtain ⟨M, hM, hev⟩ := h j hj
      refine ⟨M, hM, hev.mono fun k hk p hp ↦ ?_⟩
      have heq : M2 k = fun p ↦ R.sTilde k * c.qCoeffs.β₂ * p 1 +
          1 * ((R.σPk k) ^ R.m k * c.lamQ ^ R.n k * R.cTilde k * c.qCoeffs.γ₃ * R.sQ k) * p 0 +
          1 * ((R.σPk k) ^ R.m k * c.lamQ ^ R.n k * R.cTilde k * c.qCoeffs.γ₃ * R.cQ k) * p 2 :=
        funext fun x ↦ by dsimp [M2]; ring
      rw [heq]; exact hk p hp
    -- Every quadratic/cross term in `hotMap k μ p 1` tends to `0` in `C^r` on `K`.
    have hH1_sq : TendstoCrOnCompact r (fun k p ↦ H1 k p * H1 k p) (fun _ ↦ 0) K :=
      TendstoCrOnCompact.mul_zero_of_bdd hW hKW hH1_cd hH1_cd (tendstoCr_zero_bdd hH1_0) hH1_0
    have hH2_sq : TendstoCrOnCompact r (fun k p ↦ H2 k p * H2 k p) (fun _ ↦ 0) K :=
      TendstoCrOnCompact.mul_zero_of_bdd hW hKW hH2_cd hH2_cd (tendstoCr_zero_bdd hH2_0) hH2_0
    have hH12 : TendstoCrOnCompact r (fun k p ↦ H1 k p * H2 k p) (fun _ ↦ 0) K :=
      TendstoCrOnCompact.mul_zero_of_bdd hW hKW hH1_cd hH2_cd (tendstoCr_zero_bdd hH1_0) hH2_0
    have hM1H1 : TendstoCrOnCompact r (fun k p ↦ M1 k p * H1 k p) (fun _ ↦ 0) K :=
      TendstoCrOnCompact.mul_zero_of_bdd hW hKW hM1_cd hH1_cd hM1_bdd hH1_0
    have hM2H2 : TendstoCrOnCompact r (fun k p ↦ M2 k p * H2 k p) (fun _ ↦ 0) K :=
      TendstoCrOnCompact.mul_zero_of_bdd hW hKW hM2_cd hH2_cd hM2_bdd hH2_0
    have hM2H1 : TendstoCrOnCompact r (fun k p ↦ M2 k p * H1 k p) (fun _ ↦ 0) K :=
      TendstoCrOnCompact.mul_zero_of_bdd hW hKW hM2_cd hH1_cd hM2_bdd hH1_0
    have hM1H2 : TendstoCrOnCompact r (fun k p ↦ M1 k p * H2 k p) (fun _ ↦ 0) K :=
      TendstoCrOnCompact.mul_zero_of_bdd hW hKW hM1_cd hH2_cd hM1_bdd hH2_0
    have hA_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun p ↦
        c.lamP ^ R.m k * (R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) * c.Htilde 0 (R.stepA k p))
        (ball (0 : E3) B') := hH0_cd.mono fun _ h ↦ contDiffOn_const.mul h
    have t_a : TendstoCrOnCompact r (fun k p ↦ c.pCoeffs.b₁ *
        (c.lamP ^ R.m k * (R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) * c.Htilde 0 (R.stepA k p)))
        (fun _ ↦ 0) K := by
      simpa using (R.claim_reduction_a hr hK 0).const_smul
        hW hKW hA_cd contDiffOn_const c.pCoeffs.b₁
    have t_b2_1 : TendstoCrOnCompact r (fun k p ↦ c.pCoeffs.b₂ * (H1 k p * H1 k p))
        (fun _ ↦ 0) K := by
      simpa using hH1_sq.const_smul hW hKW
        (hH1_cd.mono fun _ h ↦ h.mul h) contDiffOn_const c.pCoeffs.b₂
    have t_b2_2 : TendstoCrOnCompact r (fun k p ↦ (2 * c.pCoeffs.b₂) * (M1 k p * H1 k p))
        (fun _ ↦ 0) K := by
      simpa using hM1H1.const_smul hW hKW
        (by filter_upwards [hM1_cd, hH1_cd] with k h1 h2; exact h1.mul h2)
        contDiffOn_const (2 * c.pCoeffs.b₂)
    have t_b3_1 : TendstoCrOnCompact r (fun k p ↦ c.pCoeffs.b₃ * (H2 k p * H2 k p))
        (fun _ ↦ 0) K := by
      simpa using hH2_sq.const_smul hW hKW
        (hH2_cd.mono fun _ h ↦ h.mul h) contDiffOn_const c.pCoeffs.b₃
    have t_b3_2 : TendstoCrOnCompact r (fun k p ↦ (2 * c.pCoeffs.b₃) * (M2 k p * H2 k p))
        (fun _ ↦ 0) K := by
      simpa using hM2H2.const_smul hW hKW
        (by filter_upwards [hM2_cd, hH2_cd] with k h1 h2; exact h1.mul h2)
        contDiffOn_const (2 * c.pCoeffs.b₃)
    have t_b4_1 : TendstoCrOnCompact r (fun k p ↦ c.pCoeffs.b₄ * (H1 k p * H2 k p))
        (fun _ ↦ 0) K := by
      simpa using hH12.const_smul hW hKW
        (by filter_upwards [hH1_cd, hH2_cd] with k h1 h2; exact h1.mul h2)
        contDiffOn_const c.pCoeffs.b₄
    have t_b4_2 : TendstoCrOnCompact r (fun k p ↦ c.pCoeffs.b₄ * (M2 k p * H1 k p))
        (fun _ ↦ 0) K := by
      simpa using hM2H1.const_smul hW hKW
        (by filter_upwards [hM2_cd, hH1_cd] with k h1 h2; exact h1.mul h2)
        contDiffOn_const c.pCoeffs.b₄
    have t_b4_3 : TendstoCrOnCompact r (fun k p ↦ c.pCoeffs.b₄ * (M1 k p * H2 k p))
        (fun _ ↦ 0) K := by
      simpa using hM1H2.const_smul hW hKW
        (by filter_upwards [hM1_cd, hH2_cd] with k h1 h2; exact h1.mul h2)
        contDiffOn_const c.pCoeffs.b₄
    have t_d := R.claim_reduction_d hr hK
    -- Combine the 9 terms cleanly.
    have cd1 : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun p ↦ c.pCoeffs.b₁ *
        (c.lamP ^ R.m k * (R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) * c.Htilde 0 (R.stepA k p)))
        (ball (0 : E3) B') := hA_cd.mono fun _ h ↦ contDiffOn_const.mul h
    have cd2 : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun p ↦ c.pCoeffs.b₂ * (H1 k p * H1 k p))
        (ball (0 : E3) B') := hH1_cd.mono fun _ h ↦ contDiffOn_const.mul (h.mul h)
    have cd3 : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun p ↦ (2 * c.pCoeffs.b₂) * (M1 k p * H1 k p))
        (ball (0 : E3) B') := by
      filter_upwards [hM1_cd, hH1_cd] with k h1 h2; exact contDiffOn_const.mul (h1.mul h2)
    have cd4 : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun p ↦ c.pCoeffs.b₃ * (H2 k p * H2 k p))
        (ball (0 : E3) B') := hH2_cd.mono fun _ h ↦ contDiffOn_const.mul (h.mul h)
    have cd5 : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun p ↦ (2 * c.pCoeffs.b₃) * (M2 k p * H2 k p))
        (ball (0 : E3) B') := by
      filter_upwards [hM2_cd, hH2_cd] with k h1 h2; exact contDiffOn_const.mul (h1.mul h2)
    have cd6 : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun p ↦ c.pCoeffs.b₄ * (H1 k p * H2 k p))
        (ball (0 : E3) B') := by
      filter_upwards [hH1_cd, hH2_cd] with k h1 h2; exact contDiffOn_const.mul (h1.mul h2)
    have cd7 : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun p ↦ c.pCoeffs.b₄ * (M2 k p * H1 k p))
        (ball (0 : E3) B') := by
      filter_upwards [hM2_cd, hH1_cd] with k h1 h2; exact contDiffOn_const.mul (h1.mul h2)
    have cd8 : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun p ↦ c.pCoeffs.b₄ * (M1 k p * H2 k p))
        (ball (0 : E3) B') := by
      filter_upwards [hM1_cd, hH2_cd] with k h1 h2; exact contDiffOn_const.mul (h1.mul h2)
    have cd9 : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞)
        (fun p ↦ (R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) * c.Hmap 1 (R.stepC k p))
        (ball (0 : E3) B') := hC1_cd.mono fun _ h ↦ contDiffOn_const.mul h
    have s12 := tendstoCr_add_zero_pair hW hKW cd1 cd2 t_a t_b2_1
    have cd12 := (cd1.and cd2).mono fun _ ⟨h1, h2⟩ ↦ h1.add h2
    have s13 := tendstoCr_add_zero_pair hW hKW cd12 cd3 s12 t_b2_2
    have cd13 := (cd12.and cd3).mono fun _ ⟨h1, h2⟩ ↦ h1.add h2
    have s14 := tendstoCr_add_zero_pair hW hKW cd13 cd4 s13 t_b3_1
    have cd14 := (cd13.and cd4).mono fun _ ⟨h1, h2⟩ ↦ h1.add h2
    have s15 := tendstoCr_add_zero_pair hW hKW cd14 cd5 s14 t_b3_2
    have cd15 := (cd14.and cd5).mono fun _ ⟨h1, h2⟩ ↦ h1.add h2
    have s16 := tendstoCr_add_zero_pair hW hKW cd15 cd6 s15 t_b4_1
    have cd16 := (cd15.and cd6).mono fun _ ⟨h1, h2⟩ ↦ h1.add h2
    have s17 := tendstoCr_add_zero_pair hW hKW cd16 cd7 s16 t_b4_2
    have cd17 := (cd16.and cd7).mono fun _ ⟨h1, h2⟩ ↦ h1.add h2
    have s18 := tendstoCr_add_zero_pair hW hKW cd17 cd8 s17 t_b4_3
    have cd18 := (cd17.and cd8).mono fun _ ⟨h1, h2⟩ ↦ h1.add h2
    have s19 := tendstoCr_add_zero_pair hW hKW cd18 cd9 s18 t_d
    have heq : (fun k p ↦ R.hotMap k μ p 1) = fun k p ↦
        c.pCoeffs.b₁ * (c.lamP ^ R.m k * (R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) *
          c.Htilde 0 (R.stepA k p)) +
        c.pCoeffs.b₂ * (H1 k p * H1 k p) + (2 * c.pCoeffs.b₂) * (M1 k p * H1 k p) +
        c.pCoeffs.b₃ * (H2 k p * H2 k p) + (2 * c.pCoeffs.b₃) * (M2 k p * H2 k p) +
        c.pCoeffs.b₄ * (H1 k p * H2 k p) + c.pCoeffs.b₄ * (M2 k p * H1 k p) +
        c.pCoeffs.b₄ * (M1 k p * H2 k p) +
        (R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) * c.Hmap 1 (R.stepC k p) := by
      funext k p
      have hPne : (R.σPk k) ^ R.m k ≠ 0 := pow_ne_zero _ (R.σPk_pos k).ne'
      have hQne : c.σQ ^ R.n k ≠ 0 := pow_ne_zero _ (zero_lt_one.trans c.σQ_gt_one).ne'
      simp only [hotMap_apply_one, R.hotStar2_def, H1, H2, U1, U2, M1, M2, two_mul, pow_add,
        inv_pow]
      field_simp [hPne, hQne]; ring
    rwa [heq]
  · -- Coordinate 2
    have hbody := hlin_zero c.pCoeffs.c₁ c.pCoeffs.c₂ c.pCoeffs.c₃ 2 hC2_cd
      (R.claim_reduction_c hr hK c.hHmap_ord2)
    have heq : (fun k p ↦ R.hotMap k μ p 2) = fun k p ↦
        c.pCoeffs.c₁ * (c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k *
          c.Htilde 0 (R.stepA k p)) + c.pCoeffs.c₂ * H1 k p + c.pCoeffs.c₃ * H2 k p +
        (R.σPk k) ^ R.m k * c.σQ ^ R.n k * c.Hmap 2 (R.stepC k p) := by
      funext k p
      simp only [hotMap_apply_two, R.hotStar3_def, H1, H2, U1, U2, two_mul, pow_add]; ring
    rwa [heq]

/-- **Proposition 8.1 (`p.teo1`)**: for every `μ : ℝ` and every compact set `K ⊆ ℝ³`, the
renormalised sequence `breveMap k μ` converges in `C^r` on `K` (`r ≥ 2`) to the limit
endomorphism `E_{ξ, μ, ς̄(ξ, f)}`. -/
theorem proposition_teo1 (hr : 2 ≤ r) (μ : ℝ) {K : Set E3} (hK : IsCompact K) :
    TendstoCrOnCompact r (fun k p ↦ R.breveMap k μ p)
      (endomorphismE ξ μ (limitCoeffs ξ c.qCoeffs c.pCoeffs)) K := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : E3)
  let B' := max B 0 + 1
  have hKW : K ⊆ ball (0 : E3) B' := fun p hp ↦
    mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (hB hp), le_max_left B 0])
  have h := (R.lemma_buenaventura μ hK).add_zero isOpen_ball hKW
    (Eventually.of_forall fun k ↦ (R.contDiff_leadingMap k μ).contDiffOn)
    (R.contDiffOn_hotMap hr B' μ) (contDiff_endomorphismE (r := r) (ξ := ξ) μ _).contDiffOn
    (R.lemma_hot hr μ hK)
  have heq : (fun k p ↦ R.leadingMap k μ p + R.hotMap k μ p) = fun k p ↦ R.breveMap k μ p :=
    funext fun k ↦ funext fun p ↦ (R.breveMap_eq_leading_add_hot k μ p).symm
  rwa [heq] at h

/-- **Proposition 8.1 (`p.teo1`) on all compact subsets of `ℝ³`**. -/
theorem proposition_teo1_onCompacts (hr : 2 ≤ r) (μ : ℝ) :
    TendstoCrOnCompacts r (fun k p ↦ R.breveMap k μ p)
      (endomorphismE ξ μ (limitCoeffs ξ c.qCoeffs c.pCoeffs)) := by
  rw [tendstoCrOnCompacts_iff]
  exact fun _ hK ↦ R.proposition_teo1 hr μ hK

end Convergence

end RenormScheme

/-! ### Part 4: Theorem 1 (`t.teo1`) -/

section TheoremOne

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace E3 M]
  {r : ℕ} [IsManifold modelE3 (r : ℕ∞) M] {f : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M}

/-- **Theorem 1 (`t.teo1`)**: for every `C^r`-diffeomorphism `f` (`r ≥ 2`) on a compact 3-manifold
having a non-transverse heterodimensional cycle satisfying Conditions **(A)**–**(C)**, there
exists an 8-parameter `C^r`-continuous unfolding family `F : ℝ⁸ → Diff^r(M)` with `F 0 = f` such
that for every `ξ > 0` there is a renormalisation scheme `(m_k, n_k, Ψ_k, ῡ_k)` whose
rescaled return maps `Ψ_k⁻¹ ∘ (F (ῡ_k(μ, φ_P, φ_Q)))^{N₂ + m_k + N₁ + n_k} ∘ Ψ_k` converge in
`C^r` on compact subsets of `ℝ³` to `E_{ξ, μ, ς̄(ξ, f)}`, with `Ψ_k(Δ) → {Ỹ}` and
`ῡ_k(L) → {0}` uniformly on compacts. -/
theorem theorem_one (hr : 2 ≤ r) (c : NonTransverseCycle f) :
    ∃ (F : E8 → (M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M)) (N₁ N₂ : ℕ),
      Continuous F ∧ F 0 = f ∧
      ∀ ξ : ℝ, 0 < ξ →
        ∃ (m n : ℕ → ℕ) (Ψ : ℕ → E3 → M) (υ : ℕ → ℝ × ℝ × ℝ → E8)
          (Rmap : ℕ → ℝ → E3 → E3),
          Tendsto m atTop atTop ∧ Tendsto n atTop atTop ∧
          (∀ k, ContMDiff modelE3 modelE3 (r : ℕ∞) (Ψ k)) ∧
          (∀ k, IsLocalDiffeomorph modelE3 modelE3 (r : ℕ∞) (Ψ k)) ∧
          (∀ k, Injective (Ψ k)) ∧
          (∀ k, ContDiff ℝ ∞ (υ k)) ∧
          (∀ Δ : Set E3, IsCompact Δ → ∀ U ∈ 𝓝 c.pointYTilde, ∀ᶠ k in atTop, Ψ k '' Δ ⊆ U) ∧
          (∀ L : Set (ℝ × ℝ × ℝ), IsCompact L → ∀ V ∈ 𝓝 (0 : E8),
            ∀ᶠ k in atTop, ∀ p ∈ L, υ k p ∈ V) ∧
          ∀ μ : ℝ,
            (∀ K : Set E3, IsCompact K → ∃ W : Set E3, IsOpen W ∧ K ⊆ W ∧
              ∀ᶠ k in atTop, ∀ p ∈ W,
                (F (υ k (μ, c.φP, c.φQ)))^[N₂ + m k + N₁ + n k] (Ψ k p) = Ψ k (Rmap k μ p)) ∧
            TendstoCrOnCompacts r (fun k p ↦ Rmap k μ p)
              (endomorphismE ξ μ (limitCoeffs ξ c.qCoeffs c.pCoeffs)) := by
  obtain ⟨s⟩ := exists_unfoldingSetup c
  refine ⟨s.unfoldingFamilyScaled, c.N₁, c.N₂, s.continuous_unfoldingFamilyScaled,
    s.unfoldingFamilyScaled_zero, fun ξ hξ ↦ ?_⟩
  let R := RenormScheme.ofAny c s hξ
  refine ⟨R.m, R.n, R.psiM, R.upsilon, R.breveMap, R.hm_top, R.hn_top, R.contMDiff_psiM,
    R.isLocalDiffeomorph_psiM, R.psiM_injective, R.contDiff_upsilon,
    fun Δ hΔ U hU ↦ R.psiM_image_eventually_subset hΔ hU,
    fun L hL V hV ↦ R.upsilon_tendsto_uniform_on_compact hL hV,
    fun μ ↦ ⟨fun K hK ↦ ?_, R.proposition_teo1_onCompacts hr μ⟩⟩
  obtain ⟨W, hW, hKW, hev⟩ := R.returnDiffeo_psiM_eq hr hK μ
  refine ⟨W, hW, hKW, hev.mono fun k hk p hp ↦ ?_⟩
  have hret := (hk p hp).2.2
  rw [congrFun (R.returnDiffeo_coe k μ) (R.psiM k p)] at hret
  have hfam : R.family (R.upsilon k (μ, c.φP, c.φQ)) =
      s.unfoldingFamilyScaled (R.upsilon k (μ, c.φP, c.φQ)) := by
    rw [R.family_def, show R.scaled = true from RenormScheme.ofAny_scaled c s hξ]; simp
  rwa [hfam] at hret

/-- **Theorem 1 (`t.teo1`, unscaled irrational-exponent case)**: when the spectral exponent
`η = log(λ_Q⁻¹) / log(σ_P)` is irrational, Theorem 1 holds for the exact unscaled Section 5
unfolding family `s.unfoldingFamily` (`scaled = false`) without radial scaling perturbations. -/
theorem theorem_one_irrational (hr : 2 ≤ r) (c : NonTransverseCycle f)
    (hIrr : Irrational (spectralExponent c.σP c.lamQ)) :
    ∃ (F : E8 → (M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M)) (N₁ N₂ : ℕ),
      Continuous F ∧ F 0 = f ∧
      ∀ ξ : ℝ, 0 < ξ →
        ∃ (m n : ℕ → ℕ) (Ψ : ℕ → E3 → M) (υ : ℕ → ℝ × ℝ × ℝ → E8)
          (Rmap : ℕ → ℝ → E3 → E3),
          Tendsto m atTop atTop ∧ Tendsto n atTop atTop ∧
          (∀ k, ContMDiff modelE3 modelE3 (r : ℕ∞) (Ψ k)) ∧
          (∀ k, IsLocalDiffeomorph modelE3 modelE3 (r : ℕ∞) (Ψ k)) ∧
          (∀ k, Injective (Ψ k)) ∧
          (∀ k, ContDiff ℝ ∞ (υ k)) ∧
          (∀ Δ : Set E3, IsCompact Δ → ∀ U ∈ 𝓝 c.pointYTilde, ∀ᶠ k in atTop, Ψ k '' Δ ⊆ U) ∧
          (∀ L : Set (ℝ × ℝ × ℝ), IsCompact L → ∀ V ∈ 𝓝 (0 : E8),
            ∀ᶠ k in atTop, ∀ p ∈ L, υ k p ∈ V) ∧
          ∀ μ : ℝ,
            (∀ K : Set E3, IsCompact K → ∃ W : Set E3, IsOpen W ∧ K ⊆ W ∧
              ∀ᶠ k in atTop, ∀ p ∈ W,
                (F (υ k (μ, c.φP, c.φQ)))^[N₂ + m k + N₁ + n k] (Ψ k p) = Ψ k (Rmap k μ p)) ∧
            TendstoCrOnCompacts r (fun k p ↦ Rmap k μ p)
              (endomorphismE ξ μ (limitCoeffs ξ c.qCoeffs c.pCoeffs)) := by
  obtain ⟨s⟩ := exists_unfoldingSetup c
  refine ⟨s.unfoldingFamily, c.N₁, c.N₂, s.continuous_unfoldingFamily,
    s.unfoldingFamily_zero, fun ξ hξ ↦ ?_⟩
  let R := RenormScheme.ofIrrational c s hIrr hξ
  refine ⟨R.m, R.n, R.psiM, R.upsilon, R.breveMap, R.hm_top, R.hn_top, R.contMDiff_psiM,
    R.isLocalDiffeomorph_psiM, R.psiM_injective, R.contDiff_upsilon,
    fun Δ hΔ U hU ↦ R.psiM_image_eventually_subset hΔ hU,
    fun L hL V hV ↦ R.upsilon_tendsto_uniform_on_compact hL hV,
    fun μ ↦ ⟨fun K hK ↦ ?_, R.proposition_teo1_onCompacts hr μ⟩⟩
  obtain ⟨W, hW, hKW, hev⟩ := R.returnDiffeo_psiM_eq hr hK μ
  refine ⟨W, hW, hKW, hev.mono fun k hk p hp ↦ ?_⟩
  have hret := (hk p hp).2.2
  rw [congrFun (R.returnDiffeo_coe k μ) (R.psiM k p)] at hret
  have hfam : R.family (R.upsilon k (μ, c.φP, c.φQ)) =
      s.unfoldingFamily (R.upsilon k (μ, c.φP, c.φQ)) := by
    rw [R.family_def, show R.scaled = false from RenormScheme.ofIrrational_scaled c s hIrr hξ]
    simp
  rwa [hfam] at hret

end TheoremOne

end Papers.arxiv_1806_06409
