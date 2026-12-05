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

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.GDelta.Basic
public import Papers.arxiv_1806_06409.Defs
public import Papers.arxiv_1806_06409.Perturbations
public import Papers.arxiv_1806_06409.Unfolding

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Sojourn Times, Saturation Embedding, and the Renormalisation Scheme

Formalization of Section 6 of Díaz–Pérez, *Hénon-like families and blender-horseshoes at
non-transverse heterodimensional cycles* (`arXiv:1806.06409v1`): residuality of irrational spectral
exponents, Diophantine sojourn-time sequences, adapted arguments, global `C^r` parameterisations
`Ψ_k`, bifurcation parameter maps `ῡ_k`, and return maps `ℛ_k`.

## Main declarations

* `sojournDomain`, `residualSojournSet`, `residualSojournSet_mem_residual`,
  `dense_residualSojournSet`, `lemma_neutralDynamics`, `exists_sojournTimes_irrational`,
  `exists_sojournTimes_scaled`: Section 6.1 residuality and Diophantine sojourn sequences.
* `sat1`, `sat3`: smooth strictly monotone saturation embedding agreeing with `id` on `[-4, 4]³`
  and mapping `ℝ³` into `(-9, 9)³ ⊆ chartCube`.
* `RenormScheme`, `RenormScheme.ofIrrational`, `RenormScheme.ofAny`, `RenormScheme.alphaP`,
  `RenormScheme.betaQ`, `RenormScheme.nuBar`, `RenormScheme.muBar`, `RenormScheme.upsilon`,
  `RenormScheme.psiE3`, `RenormScheme.psiM`, `RenormScheme.returnDiffeo`: Sections 6.2–6.3
  renormalisation scheme, `ν̄_k → 0`, smooth `ῡ_k → 0`, `Ψ_k(K) → Ỹ`, and `f_{ῡ_k} → f`.

## Source correspondence

* `sojournDomain`, `residualSojournSet`, `lemma_neutralDynamics`, `exists_sojournTimes_irrational`:
  Section 6.1 (Lemma 6.1, Remark 6.2, Eq. (6.2)).
* `RenormScheme`, `alphaP`, `betaQ`, `cTilde`, `sTilde`, `cQ`, `sQ`, `nuBar`, `nuBar_tendsto`,
  `muBar`, `upsilon`, `psiE3`, `psiM`, `psiM_image_eventually_subset`, `family_upsilon_tendsto`,
  `returnDiffeo`: Sections 6.2–6.3 (Eqs. (6.3)–(6.9), Remark 6.3, Claim 6.4, Remarks 6.5–6.7).

## Implementation notes

* Lemma 6.1: uses the sign convention `+ log(τ ξ⁻¹) / log σ` in `lemma_neutralDynamics` (Note 3).
* Eq. (6.7): exact subtraction of `H̃_i(x_k(0))` in `RenormScheme.nuBar` (Note 2).
* Section 6.2, Eq. (6.3): smooth constant-in-`(θ, ψ)` parameter map `RenormScheme.upsilon` (Note 4).
-/

public section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology NNReal TauCeti.DiffeomorphWeakWhitney

namespace Papers.arxiv_1806_06409

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E8" => EuclideanSpace ℝ (Fin 8)

private lemma coord_abs_le_norm3 (p : E3) (i : Fin 3) : |p i| ≤ ‖p‖ :=
  Real.norm_eq_abs (p i) ▸ PiLp.norm_apply_le p i


private lemma contDiff_vec3_loc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₀ g₁ g₂ : E → ℝ} {n : WithTop ℕ∞}
    (h₀ : ContDiff ℝ n g₀) (h₁ : ContDiff ℝ n g₁) (h₂ : ContDiff ℝ n g₂) :
    ContDiff ℝ n (fun x ↦ vec3 (g₀ x) (g₁ x) (g₂ x)) := by
  have heq : (fun x ↦ vec3 (g₀ x) (g₁ x) (g₂ x)) =
      fun x ↦ g₀ x • vec3 1 0 0 + g₁ x • vec3 0 1 0 + g₂ x • vec3 0 0 1 := by
    funext x; apply vec3_ext <;> simp
  rw [heq]
  exact ((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add (h₂.smul contDiff_const)

private lemma mkParam8_coord (μ ν : E3) (α β : ℝ) (i : Fin 8) :
    mkParam8 μ ν α β i = match i with
      | 0 => μ 0 | 1 => μ 1 | 2 => μ 2 | 3 => ν 0 | 4 => ν 1 | 5 => ν 2 | 6 => α | 7 => β := by
  fin_cases i
  · simpa [paramMu_apply] using congrArg (fun u : E3 ↦ u 0) (paramMu_mkParam8 μ ν α β)
  · simpa [paramMu_apply] using congrArg (fun u : E3 ↦ u 1) (paramMu_mkParam8 μ ν α β)
  · simpa [paramMu_apply] using congrArg (fun u : E3 ↦ u 2) (paramMu_mkParam8 μ ν α β)
  · simpa [paramNu_apply] using congrArg (fun u : E3 ↦ u 0) (paramNu_mkParam8 μ ν α β)
  · simpa [paramNu_apply] using congrArg (fun u : E3 ↦ u 1) (paramNu_mkParam8 μ ν α β)
  · simpa [paramNu_apply] using congrArg (fun u : E3 ↦ u 2) (paramNu_mkParam8 μ ν α β)
  · exact (paramAlpha_apply _).symm.trans (paramAlpha_mkParam8 μ ν α β)
  · exact (paramBeta_apply _).symm.trans (paramBeta_mkParam8 μ ν α β)

private lemma contDiff_mkParam8_loc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : E → E3} {α β : E → ℝ} {n : WithTop ℕ∞}
    (hμ : ContDiff ℝ n μ) (hν : ContDiff ℝ n ν) (hα : ContDiff ℝ n α) (hβ : ContDiff ℝ n β) :
    ContDiff ℝ n (fun x ↦ mkParam8 (μ x) (ν x) (α x) (β x)) := by
  let e : Fin 8 → E8 := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have heq : (fun x ↦ mkParam8 (μ x) (ν x) (α x) (β x)) =
      fun x ↦ μ x 0 • e 0 + μ x 1 • e 1 + μ x 2 • e 2 + ν x 0 • e 3 +
        ν x 1 • e 4 + ν x 2 • e 5 + α x • e 6 + β x • e 7 := by
    funext x; ext i; fin_cases i <;> simp [e, mkParam8_coord]
  rw [heq]
  have hc (g : E → E3) (i : Fin 3) (hg : ContDiff ℝ n g) : ContDiff ℝ n (fun x ↦ g x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg
  exact (((((((hc μ 0 hμ).smul contDiff_const).add ((hc μ 1 hμ).smul contDiff_const)).add
    ((hc μ 2 hμ).smul contDiff_const)).add ((hc ν 0 hν).smul contDiff_const)).add
    ((hc ν 1 hν).smul contDiff_const)).add ((hc ν 2 hν).smul contDiff_const)).add
    (hα.smul contDiff_const) |>.add (hβ.smul contDiff_const)

private lemma tendsto_vec3_iff {ι : Type*} {l : Filter ι} {u : ι → E3} {v : E3} :
    Tendsto u l (𝓝 v) ↔ Tendsto (fun k ↦ u k 0) l (𝓝 (v 0)) ∧
      Tendsto (fun k ↦ u k 1) l (𝓝 (v 1)) ∧ Tendsto (fun k ↦ u k 2) l (𝓝 (v 2)) := by
  refine ⟨fun h ↦ ⟨((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.tendsto v).comp h,
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.tendsto v).comp h,
    ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.tendsto v).comp h⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  have hu : u = fun k ↦ u k 0 • vec3 1 0 0 + u k 1 • vec3 0 1 0 + u k 2 • vec3 0 0 1 := by
    funext k; apply vec3_ext <;> simp
  have hv : v = v 0 • vec3 1 0 0 + v 1 • vec3 0 1 0 + v 2 • vec3 0 0 1 := by
    apply vec3_ext <;> simp
  rw [hu, hv]; exact ((h0.smul_const _).add (h1.smul_const _)).add (h2.smul_const _)


/-! ### Part 2: Section 6.1 — Lemma 6.1 (`l.neutraldynamics`) & Sojourn Times -/

/-- Sojourn domain `𝒵 = {(σ, λ) ∈ ℝ² | 1 < σ ∧ 0 < λ < 1}` (Section 6.1). -/
def sojournDomain : Set (ℝ × ℝ) := {p | 1 < p.1 ∧ 0 < p.2 ∧ p.2 < 1}

@[simp] lemma mem_sojournDomain {p : ℝ × ℝ} :
    p ∈ sojournDomain ↔ 1 < p.1 ∧ 0 < p.2 ∧ p.2 < 1 := Iff.rfl

lemma isOpen_sojournDomain : IsOpen sojournDomain :=
  (isOpen_Ioi.preimage continuous_fst).inter
    ((isOpen_Ioi.preimage continuous_snd).inter (isOpen_Iio.preimage continuous_snd))

/-- Residual subset `ℛ ⊆ 𝒵` of pairs `(σ, λ)` with irrational spectral exponent `η` (Lemma 6.1). -/
def residualSojournSet : Set (ℝ × ℝ) :=
  {p ∈ sojournDomain | Irrational (spectralExponent p.1 p.2)}

@[simp] lemma mem_residualSojournSet {p : ℝ × ℝ} :
    p ∈ residualSojournSet ↔ p ∈ sojournDomain ∧ Irrational (spectralExponent p.1 p.2) := Iff.rfl

/-- `ℛ` is a residual (comeagre) subset of `𝒵` (Lemma 6.1 `l.neutraldynamics`). -/
theorem residualSojournSet_mem_residual :
    (Subtype.val ⁻¹' residualSojournSet : Set sojournDomain) ∈ residual sojournDomain := by
  have hcont : Continuous (fun p : sojournDomain ↦ spectralExponent p.1.1 p.1.2) :=
    Continuous.div (Continuous.log (Continuous.inv₀ (continuous_snd.comp continuous_subtype_val)
      (fun p ↦ p.2.2.1.ne')) (fun p ↦ inv_ne_zero p.2.2.1.ne'))
      (Continuous.log (continuous_fst.comp continuous_subtype_val)
        (fun p ↦ (zero_lt_one.trans p.2.1).ne')) (fun p ↦ (Real.log_pos p.2.1).ne')
  let U : ℚ → Set sojournDomain := fun q ↦ {p | spectralExponent p.1.1 p.1.2 ≠ (q : ℝ)}
  rw [mem_residual_iff]
  refine ⟨Set.range U, ?_, ?_, Set.countable_range U, fun p hp ↦ ⟨p.2, ?_⟩⟩
  · rintro _ ⟨q, rfl⟩; exact (isClosed_singleton (x := (q : ℝ))).isOpen_compl.preimage hcont
  · rintro _ ⟨q, rfl⟩
    rw [Metric.dense_iff]; intro p r hr
    by_cases hne : spectralExponent p.1.1 p.1.2 ≠ (q : ℝ)
    · exact ⟨p, mem_ball_self hr, hne⟩
    · push Not at hne
      let δ := min (r / 2) ((1 - p.1.2) / 2)
      have hδ : 0 < δ := lt_min (by positivity) (by linarith [p.2.2.2])
      refine ⟨⟨(p.1.1, p.1.2 + δ), p.2.1, by linarith [p.2.2.1],
        by linarith [min_le_right (r / 2) ((1 - p.1.2) / 2), p.2.2.2]⟩, ?_, fun heq ↦ ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
          Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · have hlt : spectralExponent p.1.1 (p.1.2 + δ) < spectralExponent p.1.1 p.1.2 :=
          div_lt_div_of_pos_right (Real.log_lt_log (inv_pos.mpr (by linarith [p.2.2.1]))
            (inv_strictAnti₀ p.2.2.1 (by linarith))) (Real.log_pos p.2.1)
        linarith
  · rw [irrational_iff_ne_rational]; intro a b _
    simpa [U] using hp (U ((a : ℚ) / (b : ℚ))) ⟨(a : ℚ) / (b : ℚ), rfl⟩

/-- `ℛ` is dense in `𝒵`. -/
theorem dense_residualSojournSet :
    Dense (Subtype.val ⁻¹' residualSojournSet : Set sojournDomain) := by
  have : BaireSpace sojournDomain := isOpen_sojournDomain.baireSpace
  exact dense_of_mem_residual residualSojournSet_mem_residual

private lemma kronecker_approx {η ηTilde δ : ℝ} (hIrr : Irrational η) (hη : 0 < η)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (N₀ : ℕ) :
    ∃ m n : ℕ, N₀ < m ∧ N₀ < n ∧ |(m : ℝ) - n * η + ηTilde| < δ := by
  let M : ℕ := ⌈1 / δ⌉₊ + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hM_inv : 1 / (M : ℝ) < δ := by
    rw [div_lt_iff₀ hM_pos]
    have hlt : 1 / δ < (M : ℝ) := by dsimp [M]; push_cast; linarith [Nat.le_ceil (1 / δ)]
    exact ((div_lt_iff₀ hδ0).mp hlt).trans_eq (mul_comm _ _)
  let bucket : Fin (M + 1) → Fin M := fun i ↦
    ⟨⌊(M : ℝ) * Int.fract ((i : ℕ) * η)⌋₊, (Nat.floor_lt (mul_nonneg hM_pos.le
      (Int.fract_nonneg _))).mpr (by nlinarith [Int.fract_lt_one ((i : ℕ) * η)])⟩
  obtain ⟨i, j, hij, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket (by simp)
  have hclose : ∀ x y : Fin (M + 1), bucket x = bucket y →
      |Int.fract ((y : ℕ) * η) - Int.fract ((x : ℕ) * η)| < δ := fun x y hxy ↦ by
    have hfl : ⌊(M : ℝ) * Int.fract ((x : ℕ) * η)⌋₊ = ⌊(M : ℝ) * Int.fract ((y : ℕ) * η)⌋₊ :=
      congrArg Fin.val hxy
    have hx1 := Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg ((x : ℕ) * η)))
    have hx2 := Nat.lt_floor_add_one ((M : ℝ) * Int.fract ((x : ℕ) * η))
    have hy1 := hfl ▸ Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg ((y : ℕ) * η)))
    have hy2 := hfl ▸ Nat.lt_floor_add_one ((M : ℝ) * Int.fract ((y : ℕ) * η))
    have habs : |(M : ℝ) * (Int.fract ((y : ℕ) * η) - Int.fract ((x : ℕ) * η))| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hM_pos] at habs
    exact ((lt_div_iff₀ hM_pos).mpr (by linarith)).trans hM_inv
  obtain ⟨a, b, hab, hfr⟩ : ∃ a b : ℕ, a < b ∧ |Int.fract (b * η) - Int.fract (a * η)| < δ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact ⟨i, j, h, hclose i j hbeq⟩
    · exact ⟨j, i, h, hclose j i hbeq.symm⟩
  let d : ℕ := b - a; have hd_pos : 0 < d := Nat.sub_pos_of_lt hab
  let cZ : ℤ := ⌊(b : ℝ) * η⌋ - ⌊(a : ℝ) * η⌋; let α : ℝ := (d : ℝ) * η - (cZ : ℝ)
  have hα_abs : |α| < δ := by
    have hdb : (d : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab.le
    have : α = Int.fract ((b : ℝ) * η) - Int.fract ((a : ℝ) * η) := by
      simp only [α, cZ, hdb, Int.fract, Int.cast_sub]; ring
    exact this ▸ hfr
  have hα_ne : α ≠ 0 := fun h0 ↦ (irrational_iff_ne_rational η).mp hIrr cZ (d : ℤ)
    (Int.natCast_ne_zero.mpr hd_pos.ne') <| by
      have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have : η = (cZ : ℝ) / (d : ℝ) := (eq_div_iff hdne).mpr (by dsimp [α] at h0; linarith)
      simpa using this
  let n₀ : ℕ := max (N₀ + 1) (⌈(|ηTilde| + (N₀ : ℝ) + 2) / η⌉₊ + 1)
  have hn₀_big : (N₀ : ℝ) + 2 ≤ (n₀ : ℝ) * η - ηTilde := by
    have hle : (⌈(|ηTilde| + (N₀ : ℝ) + 2) / η⌉₊ : ℝ) + 1 ≤ (n₀ : ℝ) := by
      exact_mod_cast le_max_right (N₀ + 1) (⌈(|ηTilde| + (N₀ : ℝ) + 2) / η⌉₊ + 1)
    have h2 : |ηTilde| + (N₀ : ℝ) + 2 ≤ (n₀ : ℝ) * η :=
      (div_le_iff₀ hη).mp (by linarith [Nat.le_ceil ((|ηTilde| + (N₀ : ℝ) + 2) / η)])
    linarith [le_abs_self ηTilde]
  let x₀ : ℝ := Int.fract ((n₀ : ℝ) * η - ηTilde)
  have hstep_int : ∃ (k : ℕ) (mZ : ℤ), |(mZ : ℝ) - ((n₀ + k * d : ℕ) : ℝ) * η + ηTilde| < δ := by
    rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
    · let β := -α; have hβ_pos : 0 < β := by dsimp [β]; linarith
      have hβ_lt : β < δ := by dsimp [β]; rwa [abs_of_neg hα_neg] at hα_abs
      let k := ⌊x₀ / β⌋₊
      refine ⟨k, ⌊(n₀ : ℝ) * η - ηTilde⌋ + (k : ℤ) * cZ, ?_⟩
      have hdiff : ((⌊(n₀ : ℝ) * η - ηTilde⌋ + (k : ℤ) * cZ : ℤ) : ℝ) -
          ((n₀ + k * d : ℕ) : ℝ) * η + ηTilde = (k : ℝ) * β - x₀ := by
        have hx0def : x₀ = (n₀ : ℝ) * η - ηTilde - ⌊(n₀ : ℝ) * η - ηTilde⌋ := rfl
        dsimp [β, α]; push_cast; linarith
      rw [hdiff, abs_lt]
      have hk1 := (le_div_iff₀ hβ_pos).mp
        (Nat.floor_le (div_nonneg (Int.fract_nonneg ((n₀ : ℝ) * η - ηTilde)) hβ_pos.le))
      have hk2 := (div_lt_iff₀ hβ_pos).mp (Nat.lt_floor_add_one (x₀ / β))
      exact ⟨by linarith, by linarith⟩
    · have hα_lt : α < δ := by rwa [abs_of_pos hα_pos] at hα_abs
      let k := ⌈(1 - x₀) / α⌉₊
      refine ⟨k, ⌊(n₀ : ℝ) * η - ηTilde⌋ + (k : ℤ) * cZ + 1, ?_⟩
      have hdiff : ((⌊(n₀ : ℝ) * η - ηTilde⌋ + (k : ℤ) * cZ + 1 : ℤ) : ℝ) -
          ((n₀ + k * d : ℕ) : ℝ) * η + ηTilde = 1 - x₀ - (k : ℝ) * α := by
        have hx0def : x₀ = (n₀ : ℝ) * η - ηTilde - ⌊(n₀ : ℝ) * η - ηTilde⌋ := rfl
        dsimp [α]; push_cast; linarith
      rw [hdiff, abs_lt]
      have h1x : 0 ≤ (1 - x₀) / α :=
        div_nonneg (by linarith [Int.fract_lt_one ((n₀ : ℝ) * η - ηTilde)])
        hα_pos.le
      have hk1 := (div_le_iff₀ hα_pos).mp (Nat.le_ceil ((1 - x₀) / α))
      have hk2 := (lt_div_iff₀ hα_pos).mp (by linarith [Nat.ceil_lt_add_one h1x] :
        (k : ℝ) - 1 < (1 - x₀) / α)
      exact ⟨by linarith, by linarith⟩
  obtain ⟨k, mZ, hmZ⟩ := hstep_int
  let n := n₀ + k * d
  have hmZ_big : (N₀ : ℝ) + 1 < (mZ : ℝ) := by
    have : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_add_right n₀ (k * d)
    nlinarith [(abs_lt.mp hmZ).1]
  have hmZ_nn : 0 ≤ mZ := by
    by_contra hlt; push Not at hlt
    have hlt' : (mZ : ℝ) < 0 := Int.cast_lt_zero.mpr hlt
    linarith [Nat.cast_nonneg (α := ℝ) N₀]
  have hm_cast : (mZ.toNat : ℝ) = (mZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hmZ_nn
  exact ⟨mZ.toNat, n, by exact_mod_cast (by linarith : (N₀ : ℝ) < mZ.toNat),
    lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self N₀) (le_max_left _ _)) (Nat.le_add_right _ _),
    hm_cast.symm ▸ hmZ⟩

/-- **Lemma 6.1** (with sign convention `+ log(τ ξ⁻¹) / log σ`; see Formalization Notes, Note 3). -/
theorem lemma_neutralDynamics {σ lam ε ξ τ : ℝ} (hR : (σ, lam) ∈ residualSojournSet)
    (hε : 0 < ε) (hξ : 0 < ξ) (hτ : 0 < τ) (hεξ : ε < ξ) (N₀ : ℕ) :
    ∃ m n : ℕ, N₀ < m ∧ N₀ < n ∧ |τ * σ ^ m * lam ^ n - ξ| < ε ∧
      |(m : ℝ) - n * spectralExponent σ lam + Real.log (τ * ξ⁻¹) / Real.log σ| < 1 := by
  rcases hR with ⟨⟨hσ, hlam0, hlam1⟩, hIrr⟩
  have hlogσ : 0 < Real.log σ := Real.log_pos hσ
  have h1sub_pos : 0 < 1 - ε / ξ := by linarith [(div_lt_one hξ).mpr hεξ]
  let δ₁ := Real.log (1 + ε / ξ) / Real.log σ
  let δ₂ := -Real.log (1 - ε / ξ) / Real.log σ
  have hδ₁ : 0 < δ₁ := div_pos (Real.log_pos (by linarith [div_pos hε hξ])) hlogσ
  have hδ₂ : 0 < δ₂ :=
    div_pos (neg_pos.mpr (Real.log_neg h1sub_pos (by linarith [div_pos hε hξ]))) hlogσ
  obtain ⟨m, n, hm, hn, hΔ⟩ := kronecker_approx hIrr (spectralExponent_pos hσ hlam0 hlam1)
    (lt_min (by norm_num) (lt_min hδ₁ hδ₂)) (min_le_left _ _) N₀
  let Δ := (m : ℝ) - n * spectralExponent σ lam + Real.log (τ * ξ⁻¹) / Real.log σ
  have hprod : τ * σ ^ m * lam ^ n = ξ * Real.exp (Real.log σ * Δ) := by
    have harg : Real.log σ * Δ = Real.log (τ * ξ⁻¹) + m * Real.log σ + n * Real.log lam := by
      simp only [Δ, spectralExponent_def, Real.log_inv]; field_simp [hlogσ.ne']; ring
    rw [harg, Real.exp_add, Real.exp_add, Real.exp_log (mul_pos hτ (inv_pos.mpr hξ)),
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hσ), Real.exp_log hlam0]
    field_simp [hξ.ne']
  have hlo : 1 - ε / ξ < Real.exp (Real.log σ * Δ) := by
    rw [← Real.exp_log h1sub_pos, Real.exp_lt_exp]
    have h1 : -δ₂ < Δ := lt_of_le_of_lt
      (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))) (abs_lt.mp hΔ).1
    have h2 : Real.log σ * (-δ₂) = Real.log (1 - ε / ξ) := by dsimp [δ₂]; field_simp [hlogσ.ne']
    exact h2 ▸ mul_lt_mul_of_pos_left h1 hlogσ
  have hhi : Real.exp (Real.log σ * Δ) < 1 + ε / ξ := by
    rw [← Real.exp_log (by linarith [div_pos hε hξ] : 0 < 1 + ε / ξ), Real.exp_lt_exp]
    have h1 : Δ < δ₁ := lt_of_lt_of_le (abs_lt.mp hΔ).2 ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : Real.log σ * δ₁ = Real.log (1 + ε / ξ) := by dsimp [δ₁]; field_simp [hlogσ.ne']
    exact h2 ▸ mul_lt_mul_of_pos_left h1 hlogσ
  refine ⟨m, n, hm, hn, ?_, lt_of_lt_of_le hΔ (by linarith [min_le_left (1 / 2) (min δ₁ δ₂)])⟩
  rw [hprod, abs_lt]
  have h1 : ξ * (1 - ε / ξ) = ξ - ε := by field_simp [hξ.ne']
  have h2 : ξ * (1 + ε / ξ) = ξ + ε := by field_simp [hξ.ne']
  constructor <;> nlinarith

/-- Sequence of sojourn times `(m_k, n_k)` adapted to `(σ, λ, τ, ξ)` for `(σ, λ) ∈ ℛ`
(Remark 6.2). -/
theorem exists_sojournTimes_irrational {σ lam ξ τ : ℝ} (hR : (σ, lam) ∈ residualSojournSet)
    (hξ : 0 < ξ) (hτ : 0 < τ) :
    ∃ m n : ℕ → ℕ, (∀ k, 0 < m k ∧ 0 < n k) ∧
      Tendsto m atTop atTop ∧ Tendsto n atTop atTop ∧
      Tendsto (fun k ↦ σ ^ (m k) * lam ^ (n k)) atTop (𝓝 (τ⁻¹ * ξ)) ∧
      ∀ k, |(m k : ℝ) - (n k : ℝ) * spectralExponent σ lam +
        Real.log (τ * ξ⁻¹) / Real.log σ| < 1 := by
  have hex : ∀ k : ℕ, ∃ mn : ℕ × ℕ, k < mn.1 ∧ k < mn.2 ∧
      |τ * σ ^ mn.1 * lam ^ mn.2 - ξ| < ξ / (k + 2 : ℝ) ∧
      |(mn.1 : ℝ) - (mn.2 : ℝ) * spectralExponent σ lam + Real.log (τ * ξ⁻¹) / Real.log σ| < 1 :=
    fun k ↦ by
      have hε : 0 < ξ / (k + 2 : ℝ) := div_pos hξ (by positivity)
      have hεξ : ξ / (k + 2 : ℝ) < ξ :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < k + 2)).mpr (by nlinarith)
      obtain ⟨m, n, hm, hn, h1, h2⟩ := lemma_neutralDynamics hR hε hξ hτ hεξ k
      exact ⟨(m, n), hm, hn, h1, h2⟩
  choose mn hmn using hex
  refine ⟨fun k ↦ (mn k).1, fun k ↦ (mn k).2,
    fun k ↦ ⟨Nat.zero_lt_of_lt (hmn k).1, Nat.zero_lt_of_lt (hmn k).2.1⟩,
    tendsto_atTop_mono (fun k ↦ (hmn k).1.le) tendsto_id,
    tendsto_atTop_mono (fun k ↦ (hmn k).2.1.le) tendsto_id, ?_, fun k ↦ (hmn k).2.2.2⟩
  have h1 : Tendsto (fun k ↦ τ * σ ^ (mn k).1 * lam ^ (mn k).2) atTop (𝓝 ξ) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (ξ / ε)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have hK' : ξ / ε < (k + 2 : ℝ) := by
      have hle : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    exact (hmn k).2.2.1.trans ((div_lt_iff₀ (by positivity)).mpr
      (((div_lt_iff₀ hε).mp hK').trans_eq (mul_comm _ _)))
  exact (h1.const_mul τ⁻¹).congr fun k ↦ by field_simp [hτ.ne']

/-- Unconditional scaled sojourn sequence `(m_k, n_k, δ_k)` valid for every `(σ, λ) ∈ 𝒵`. -/
theorem exists_sojournTimes_scaled {σ lam ξ τ : ℝ} (hσ : 1 < σ) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hξ : 0 < ξ) (hτ : 0 < τ) :
    ∃ (m n : ℕ → ℕ) (δ : ℕ → ℝ), (∀ k, 0 < m k ∧ 0 < n k) ∧
      Tendsto m atTop atTop ∧ Tendsto n atTop atTop ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ k, |(m k : ℝ) - (n k : ℝ) * spectralExponent σ lam +
        Real.log (τ * ξ⁻¹) / Real.log σ| < 1) ∧
      (∀ k, (σ * Real.exp (δ k)) ^ (m k) * lam ^ (n k) = τ⁻¹ * ξ) ∧
      (∀ k, |(m k : ℝ) * δ k| ≤ Real.log σ) := by
  have hlogσ : 0 < Real.log σ := Real.log_pos hσ
  let η := spectralExponent σ lam; have hη : 0 < η := spectralExponent_pos hσ hlam0 hlam1
  let ηTilde := Real.log (τ * ξ⁻¹) / Real.log σ
  let N0 : ℕ := ⌈(|ηTilde| + 2) / η⌉₊ + 1
  let n : ℕ → ℕ := fun k ↦ N0 + k
  let m : ℕ → ℕ := fun k ↦ ⌊(n k : ℝ) * η - ηTilde⌋₊
  have hn_big : ∀ k, 2 ≤ (n k : ℝ) * η - ηTilde := fun k ↦ by
    have hle : (⌈(|ηTilde| + 2) / η⌉₊ : ℝ) ≤ (n k : ℝ) := by
      exact_mod_cast (Nat.le_add_right _ 1).trans (Nat.le_add_right N0 k)
    have h2 : |ηTilde| + 2 ≤ (n k : ℝ) * η := (div_le_iff₀ hη).mp (le_trans (Nat.le_ceil _) hle)
    linarith [le_abs_self ηTilde]
  have hm_pos : ∀ k, 0 < m k := fun k ↦ Nat.floor_pos.mpr (by linarith [hn_big k])
  let r : ℕ → ℝ := fun k ↦ (n k : ℝ) * η - ηTilde - (m k : ℝ)
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ by
    have hfl := Nat.floor_le (by linarith [hn_big k] : 0 ≤ (n k : ℝ) * η - ηTilde)
    dsimp [r]; linarith
  have hr_lt : ∀ k, r k < 1 := fun k ↦ by
    have hlt := Nat.lt_floor_add_one ((n k : ℝ) * η - ηTilde); dsimp [r]; linarith
  let δ : ℕ → ℝ := fun k ↦ (r k / (m k : ℝ)) * Real.log σ
  have hm_top : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨K, hK⟩ := exists_nat_gt (((b : ℝ) + 1 + ηTilde) / η)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hle : (K : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hk.trans (Nat.le_add_left k N0)
    have hgt : (b : ℝ) < (m k : ℝ) := by
      linarith [(div_lt_iff₀ hη).mp (lt_of_lt_of_le hK hle),
        Nat.lt_floor_add_one ((n k : ℝ) * η - ηTilde)]
    exact Nat.le_of_lt (by exact_mod_cast hgt)
  have hδ_top : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ mul_nonneg (div_nonneg (hr_nn k) (Nat.cast_nonneg _)) hlogσ.le)
      (fun k ↦ by
        calc r k / (m k : ℝ) * Real.log σ ≤ 1 / (m k : ℝ) * Real.log σ :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (hr_lt k).le (Nat.cast_nonneg _)) hlogσ.le
          _ = Real.log σ * (m k : ℝ)⁻¹ := by ring)
      (by simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp hm_top)).const_mul (Real.log σ))
  refine ⟨m, n, δ, fun k ↦ ⟨hm_pos k, by dsimp [n, N0]; omega⟩, hm_top,
    tendsto_atTop_mono (fun k ↦ Nat.le_add_left k N0) tendsto_id, hδ_top, ?_, ?_, ?_⟩
  · intro k
    have : (m k : ℝ) - (n k : ℝ) * η + ηTilde = -r k := by dsimp [r]; ring
    rw [this, abs_neg, abs_of_nonneg (hr_nn k)]; exact hr_lt k
  · intro k
    have hm_ne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_pos k).ne'
    have hmul : (m k : ℝ) * δ k = r k * Real.log σ := by dsimp [δ]; field_simp [hm_ne]
    rw [mul_pow, ← Real.exp_nat_mul, hmul,
      show σ ^ m k = Real.exp ((m k : ℝ) * Real.log σ) by
        rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hσ)],
      show lam ^ n k = Real.exp ((n k : ℝ) * Real.log lam) by
        rw [Real.exp_nat_mul, Real.exp_log hlam0], ← Real.exp_add, ← Real.exp_add]
    have harg : (m k : ℝ) * Real.log σ + r k * Real.log σ + (n k : ℝ) * Real.log lam =
        -Real.log (τ * ξ⁻¹) := by
      have hsum : (m k : ℝ) + r k = (n k : ℝ) * η - ηTilde := by dsimp [r]; ring
      have hstep : ((m k : ℝ) + r k) * Real.log σ + (n k : ℝ) * Real.log lam =
          -Real.log (τ * ξ⁻¹) := by
        rw [hsum]; simp only [η, ηTilde, spectralExponent_def, Real.log_inv]
        field_simp [hlogσ.ne']; ring
      linarith
    rw [harg, Real.exp_neg, Real.exp_log (mul_pos hτ (inv_pos.mpr hξ)), mul_inv, inv_inv]
  · intro k
    have hmul : (m k : ℝ) * δ k = r k * Real.log σ := by
      dsimp [δ]; field_simp [Nat.cast_ne_zero.mpr (hm_pos k).ne']
    rw [hmul, abs_of_nonneg (mul_nonneg (hr_nn k) hlogσ.le)]; nlinarith [hr_lt k]

/-! ### Smooth Global Saturation Map `sat3 : ℝ³ → (-9, 9)³` -/

private noncomputable def satPos (x : ℝ) : ℝ :=
  x + Real.smoothTransition (x - 4) * (9 - 4 * Real.exp (-(x - 4)) - x)

private lemma satPos_eq_self {x : ℝ} (hx : x ≤ 4) : satPos x = x := by
  simp [satPos, Real.smoothTransition.zero_of_nonpos (by linarith : x - 4 ≤ 0)]

private lemma satPos_eq_exp {x : ℝ} (hx : 5 ≤ x) : satPos x = 9 - 4 * Real.exp (-(x - 4)) := by
  simp [satPos, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x - 4)]

private lemma satPos_lt_nine (x : ℝ) : satPos x < 9 := by
  by_cases h5 : 5 ≤ x
  · rw [satPos_eq_exp h5]; linarith [Real.exp_pos (-(x - 4))]
  · push Not at h5; dsimp [satPos]
    have h1 := Real.smoothTransition.nonneg (x - 4)
    have h2 := Real.smoothTransition.le_one (x - 4)
    have h3 := Real.exp_pos (-(x - 4))
    rcases eq_or_lt_of_le h1 with h0 | hpos
    · rw [← h0]; linarith
    · have hlt : 9 - 4 * Real.exp (-(x - 4)) - x < 9 - x := by linarith
      nlinarith [mul_lt_mul_of_pos_left hlt hpos]

private lemma satPos_strictMonoOn_Ici : StrictMonoOn satPos (Ici 4) := by
  have hg : ∀ {a b : ℝ}, 4 ≤ a → a ≤ b → b ≤ 5 →
      9 - 4 * Real.exp (-(a - 4)) - a ≤ 9 - 4 * Real.exp (-(b - 4)) - b := by
    intro a b _ hab hb5
    have he_inv : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have hEb : (1 / 3 : ℝ) < Real.exp (-(b - 4)) :=
      lt_of_lt_of_le he_inv (Real.exp_le_exp.mpr (by linarith))
    have hdiff : Real.exp (-(a - 4)) - Real.exp (-(b - 4)) =
        Real.exp (-(b - 4)) * (Real.exp (b - a) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hmul : b - a ≤ 4 * (Real.exp (-(a - 4)) - Real.exp (-(b - 4))) := by
      rw [hdiff]; nlinarith [Real.add_one_le_exp (b - a), sub_nonneg.mpr hab]
    linarith
  have h45 : StrictMonoOn satPos (Icc 4 5) := fun a ha b hb hab ↦ by
    have hgnn : 0 ≤ 9 - 4 * Real.exp (-(a - 4)) - a := by
      have h0 := hg le_rfl ha.1 ha.2
      have h4 : 9 - 4 * Real.exp (-(4 - 4 : ℝ)) - 4 = 1 := by norm_num
      linarith
    dsimp [satPos]
    linarith [mul_le_mul (Real.smoothTransition.monotone (by linarith : a - 4 ≤ b - 4))
      (hg ha.1 hab.le hb.2) hgnn (Real.smoothTransition.nonneg _)]
  have h5inf : StrictMonoOn satPos (Ici 5) := fun a ha b hb hab ↦ by
    rw [satPos_eq_exp ha, satPos_eq_exp hb]
    linarith [Real.exp_lt_exp.mpr (by linarith : -(b - 4) < -(a - 4))]
  intro a ha b hb hab
  by_cases ha5 : a ≤ 5
  · by_cases hb5 : b ≤ 5
    · exact h45 ⟨ha, ha5⟩ ⟨hb, hb5⟩ hab
    · push Not at hb5
      rcases eq_or_lt_of_le ha5 with rfl | hlt
      · exact h5inf le_rfl hb5.le hab
      · exact (h45 ⟨ha, ha5⟩ ⟨by norm_num, le_rfl⟩ hlt).trans (h5inf le_rfl hb5.le hb5)
  · exact h5inf (le_of_not_ge ha5) ((le_of_not_ge ha5).trans hab.le) hab

/-- Smooth strictly monotone saturation map `sat1 : ℝ → (-9, 9)` equal to `id` on `[-4, 4]`. -/
noncomputable def sat1 (x : ℝ) : ℝ := satPos x - satPos (-x) - x

lemma contDiff_sat1 : ContDiff ℝ ∞ sat1 := by
  have hpos : ContDiff ℝ ∞ satPos :=
    contDiff_id.add ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      ((contDiff_const.sub (contDiff_const.mul
        (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const).neg))).sub contDiff_id))
  exact (hpos.sub (hpos.comp contDiff_neg)).sub contDiff_id

lemma sat1_eq_self {x : ℝ} (hx : x ∈ Icc (-4 : ℝ) 4) : sat1 x = x := by
  simp only [sat1, satPos_eq_self hx.2, satPos_eq_self (by linarith [hx.1] : -x ≤ 4)]; ring

private lemma sat1_eq_satPos {x : ℝ} (hx : 4 ≤ x) : sat1 x = satPos x := by
  simp only [sat1, satPos_eq_self (by linarith : -x ≤ 4)]; ring

private lemma sat1_eq_neg_satPos {x : ℝ} (hx : x ≤ -4) : sat1 x = -satPos (-x) := by
  simp only [sat1, satPos_eq_self (by linarith : x ≤ 4)]; ring

lemma sat1_strictMono : StrictMono sat1 := by
  have hneg : StrictMonoOn sat1 (Iic (-4)) := fun a ha b hb hab ↦ by
    rw [mem_Iic] at ha hb; rw [sat1_eq_neg_satPos ha, sat1_eq_neg_satPos hb]
    linarith [satPos_strictMonoOn_Ici (by linarith : 4 ≤ -b) (by linarith : 4 ≤ -a) (by linarith)]
  have hmid : StrictMonoOn sat1 (Icc (-4) 4) := fun a ha b hb hab ↦ by
    rw [sat1_eq_self ha, sat1_eq_self hb]; exact hab
  have hpos : StrictMonoOn sat1 (Ici 4) := fun a ha b hb hab ↦ by
    rw [sat1_eq_satPos ha, sat1_eq_satPos hb]; exact satPos_strictMonoOn_Ici ha hb hab
  intro a b hab
  by_cases ha1 : a ≤ -4
  · by_cases hb1 : b ≤ -4
    · exact hneg ha1 hb1 hab
    · push Not at hb1
      have h1 : sat1 a ≤ sat1 (-4) := by
        rcases eq_or_lt_of_le ha1 with rfl | h
        · exact le_rfl
        · exact (hneg ha1 le_rfl h).le
      by_cases hb2 : b ≤ 4
      · exact h1.trans_lt (hmid ⟨le_rfl, by norm_num⟩ ⟨hb1.le, hb2⟩ hb1)
      · exact (h1.trans_lt (hmid ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num))).trans
          (hpos le_rfl (le_of_not_ge hb2) (lt_of_not_ge hb2))
  · push Not at ha1
    by_cases ha2 : a ≤ 4
    · by_cases hb2 : b ≤ 4
      · exact hmid ⟨ha1.le, ha2⟩ ⟨(ha1.trans hab).le, hb2⟩ hab
      · have h1 : sat1 a ≤ sat1 4 := by
          rcases eq_or_lt_of_le ha2 with rfl | h
          · exact le_rfl
          · exact (hmid ⟨ha1.le, ha2⟩ ⟨by norm_num, le_rfl⟩ h).le
        exact h1.trans_lt (hpos le_rfl (le_of_not_ge hb2) (lt_of_not_ge hb2))
    · exact hpos (le_of_not_ge ha2) ((le_of_not_ge ha2).trans hab.le) hab

lemma sat1_mem_Ioo (x : ℝ) : sat1 x ∈ Ioo (-9 : ℝ) 9 := by
  by_cases h1 : x ≤ -4
  · rw [sat1_eq_neg_satPos h1]
    have hge := satPos_strictMonoOn_Ici.monotoneOn (by norm_num : (4 : ℝ) ∈ Ici 4)
      (show (-x : ℝ) ∈ Ici 4 by change 4 ≤ -x; linarith) (by linarith)
    rw [satPos_eq_self le_rfl] at hge; exact ⟨by linarith [satPos_lt_nine (-x)], by linarith⟩
  · push Not at h1
    by_cases h2 : x ≤ 4
    · rw [sat1_eq_self ⟨h1.le, h2⟩]; exact ⟨by linarith, by linarith⟩
    · push Not at h2; rw [sat1_eq_satPos h2.le]
      have hge := satPos_strictMonoOn_Ici.monotoneOn (by norm_num : (4 : ℝ) ∈ Ici 4) h2.le h2.le
      rw [satPos_eq_self le_rfl] at hge; exact ⟨by linarith, satPos_lt_nine x⟩

/-- Coordinatewise `C^∞` saturation embedding `sat3 : ℝ³ → (-9, 9)³ ⊆ chartCube` equal to `id` on
`[-4, 4]³`. -/
noncomputable def sat3 (p : E3) : E3 := vec3 (sat1 (p 0)) (sat1 (p 1)) (sat1 (p 2))

lemma sat3_def : sat3 = fun p ↦ vec3 (sat1 (p 0)) (sat1 (p 1)) (sat1 (p 2)) := by rfl
@[simp] lemma sat3_apply_zero (p : E3) : sat3 p 0 = sat1 (p 0) := by rfl
@[simp] lemma sat3_apply_one (p : E3) : sat3 p 1 = sat1 (p 1) := by rfl
@[simp] lemma sat3_apply_two (p : E3) : sat3 p 2 = sat1 (p 2) := by rfl

lemma contDiff_sat3 : ContDiff ℝ ∞ sat3 :=
  contDiff_vec3_loc (contDiff_sat1.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
    (contDiff_sat1.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)
    (contDiff_sat1.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)

lemma sat3_injective : Injective sat3 := fun _ _ h ↦ vec3_ext
  (sat1_strictMono.injective (congrArg (fun v : E3 ↦ v 0) h))
  (sat1_strictMono.injective (congrArg (fun v : E3 ↦ v 1) h))
  (sat1_strictMono.injective (congrArg (fun v : E3 ↦ v 2) h))

lemma sat3_eq_self {p : E3} (hp : ∀ i : Fin 3, p i ∈ Icc (-4 : ℝ) 4) : sat3 p = p :=
  vec3_ext (sat1_eq_self (hp 0)) (sat1_eq_self (hp 1)) (sat1_eq_self (hp 2))

lemma sat3_mem_chartCube (p : E3) : sat3 p ∈ chartCube := fun i ↦ by
  fin_cases i <;> exact Ioo_subset_Ioo (by norm_num) (by norm_num) (sat1_mem_Ioo _)

private lemma deriv_satPos_pos (x : ℝ) : 0 < deriv satPos x := by
  by_cases h4 : x < 4
  · have heq : satPos =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem (Iio_mem_nhds h4) fun t ht ↦ satPos_eq_self (le_of_lt ht)
    rw [heq.deriv_eq, deriv_id']; norm_num
  · by_cases h5 : 5 < x
    · have heq : satPos =ᶠ[𝓝 x] fun t ↦ 9 - 4 * Real.exp (-(t - 4)) :=
        Filter.eventually_of_mem (Ioi_mem_nhds h5) fun t ht ↦ satPos_eq_exp (le_of_lt ht)
      have hd : HasDerivAt (fun t : ℝ ↦ 9 - 4 * Real.exp (-(t - 4)))
          (4 * Real.exp (-(x - 4))) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -(t - 4)) (-1) x := ((hasDerivAt_id x).sub_const 4).neg
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t - 4))) (Real.exp (-(x - 4)) * (-1)) x :=
          h1.exp
        have h3 : HasDerivAt (fun t : ℝ ↦ 9 - 4 * Real.exp (-(t - 4)))
            (-(4 * (Real.exp (-(x - 4)) * (-1)))) x := (h2.const_mul 4).const_sub 9
        convert h3 using 1; ring
      rw [heq.deriv_eq, hd.deriv]; positivity
    · push Not at h4 h5
      let u : ℝ → ℝ := fun t ↦ Real.smoothTransition (t - 4)
      let g : ℝ → ℝ := fun t ↦ 9 - 4 * Real.exp (-(t - 4)) - t
      have hu_diff : DifferentiableAt ℝ u x :=
        ((Real.smoothTransition.contDiff.comp
          (contDiff_id.sub contDiff_const)).differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) x
      have hu_mono : Monotone u := fun a b hab ↦ Real.smoothTransition.monotone (by linarith)
      have hu_deriv_nn : 0 ≤ deriv u x := hu_mono.deriv_nonneg
      have hg_deriv : HasDerivAt g (4 * Real.exp (-(x - 4)) - 1) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -(t - 4)) (-1) x := ((hasDerivAt_id x).sub_const 4).neg
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t - 4))) (Real.exp (-(x - 4)) * (-1)) x :=
          h1.exp
        have h3 : HasDerivAt (fun t : ℝ ↦ 9 - 4 * Real.exp (-(t - 4)) - t)
            (-(4 * (Real.exp (-(x - 4)) * (-1))) - 1) x :=
          ((h2.const_mul 4).const_sub 9).sub (hasDerivAt_id x)
        convert h3 using 1; ring
      have hsat_deriv : HasDerivAt satPos
          (1 + (deriv u x * g x + u x * (4 * Real.exp (-(x - 4)) - 1))) x :=
        (hasDerivAt_id x).add (hu_diff.hasDerivAt.mul hg_deriv)
      rw [hsat_deriv.deriv]
      have hg_nn : 0 ≤ g x := by
        have hexp : Real.exp (-(x - 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        dsimp [g]; linarith
      have hg'_pos : 0 ≤ 4 * Real.exp (-(x - 4)) - 1 := by
        have he_inv : (1 / 3 : ℝ) < Real.exp (-1) := by
          rw [Real.exp_neg, one_div]
          exact inv_strictAnti₀ (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have hEb : (1 / 3 : ℝ) < Real.exp (-(x - 4)) :=
          lt_of_lt_of_le he_inv (Real.exp_le_exp.mpr (by linarith))
        linarith
      have hu_nn : 0 ≤ u x := Real.smoothTransition.nonneg _
      nlinarith

private lemma deriv_sat1_pos (x : ℝ) : 0 < deriv sat1 x := by
  by_cases hx : -4 < x
  · have heq : sat1 =ᶠ[𝓝 x] satPos :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
        simp only [sat1, satPos_eq_self (by linarith [mem_Ioi.mp ht] : -t ≤ 4)]; ring
    rw [heq.deriv_eq]; exact deriv_satPos_pos x
  · have hx4 : x < 4 := by linarith
    have heq : sat1 =ᶠ[𝓝 x] fun t ↦ -satPos (-t) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx4) fun t ht ↦ by
        simp only [sat1, satPos_eq_self (by linarith [mem_Iio.mp ht] : t ≤ 4)]; ring
    have hpos_cd : ContDiff ℝ ∞ satPos :=
      contDiff_id.add ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
        ((contDiff_const.sub (contDiff_const.mul
          (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const).neg))).sub contDiff_id))
    have hdiff : HasDerivAt satPos (deriv satPos (-x)) (-x) :=
      (hpos_cd.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0) (-x)).hasDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ -satPos (-t)) (deriv satPos (-x)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ satPos (-t)) (deriv satPos (-x) * (-1)) x :=
        hdiff.comp x (hasDerivAt_id x).neg
      have h2 : HasDerivAt (fun t : ℝ ↦ -satPos (-t)) (-(deriv satPos (-x) * (-1))) x := h1.neg
      convert h2 using 1; ring
    rw [heq.deriv_eq, hd.deriv]; exact deriv_satPos_pos (-x)

private lemma isLocalDiffeomorph_sat3 (r : ℕ) :
    IsLocalDiffeomorph modelE3 modelE3 (r : ℕ∞) sat3 := by
  have hinf : IsLocalDiffeomorph modelE3 modelE3 ∞ sat3 := by
    refine TauCeti.isLocalDiffeomorph_of_mfderiv_eq contDiff_sat3.contMDiff (by simp) fun p ↦ ?_
    let d : Fin 3 → ℝ := fun i ↦ deriv sat1 (p i)
    have hd_pos : ∀ i : Fin 3, 0 < d i := fun i ↦ deriv_sat1_pos (p i)
    have hd_ne : ∀ i : Fin 3, d i ≠ 0 := fun i ↦ (hd_pos i).ne'
    let L : E3 ≃L[ℝ] E3 :=
      (LinearEquiv.ofLinearMap
        { toFun := fun v ↦ vec3 (d 0 * v 0) (d 1 * v 1) (d 2 * v 2)
          map_add' := fun u v ↦ by apply vec3_ext <;> simp [mul_add]
          map_smul' := fun c v ↦ by apply vec3_ext <;> simp [mul_left_comm] }
        { toFun := fun v ↦ vec3 ((d 0)⁻¹ * v 0) ((d 1)⁻¹ * v 1) ((d 2)⁻¹ * v 2)
          map_add' := fun u v ↦ by apply vec3_ext <;> simp [mul_add]
          map_smul' := fun c v ↦ by apply vec3_ext <;> simp [mul_left_comm] }
        (by ext v i; fin_cases i <;> simp [hd_ne 0, hd_ne 1, hd_ne 2])
        (by ext v i; fin_cases i <;> simp [hd_ne 0, hd_ne 1, hd_ne 2])).toContinuousLinearEquiv
    refine ⟨L, ?_⟩
    rw [mfderiv_eq_fderiv]
    have hfd : HasFDerivAt sat3 (L : E3 →L[ℝ] E3) p := by
      have hcoord : ∀ i : Fin 3, HasFDerivAt (fun q : E3 ↦ sat1 (q i))
          ((d i) • (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ)) p := fun i ↦ by
        have h1 : HasDerivAt sat1 (d i) (p i) :=
          (contDiff_sat1.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0) (p i)).hasDerivAt
        have h2 := h1.hasFDerivAt.comp p (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).hasFDerivAt
        exact h2.congr_fderiv (by ext v; simp [mul_comm])
      have hsum : sat3 = fun q ↦ sat1 (q 0) • vec3 1 0 0 +
          sat1 (q 1) • vec3 0 1 0 + sat1 (q 2) • vec3 0 0 1 := by
        funext q; apply vec3_ext <;> simp
      rw [hsum]
      exact (((hcoord 0).smul_const (vec3 1 0 0)).add ((hcoord 1).smul_const (vec3 0 1 0))).add
        ((hcoord 2).smul_const (vec3 0 0 1)) |>.congr_fderiv (by
          ext v i; fin_cases i <;> simp [L])
    exact hfd.fderiv.symm
  intro p
  let φ := (hinf p).localInverse.symm
  let φr : PartialDiffeomorph modelE3 modelE3 E3 E3 (r : ℕ∞) :=
    { toPartialEquiv := φ.toPartialEquiv
      open_source := φ.open_source
      open_target := φ.open_target
      contMDiffOn_toFun := φ.contMDiffOn_toFun.of_le (by simp)
      contMDiffOn_invFun := φ.contMDiffOn_invFun.of_le (by simp) }
  exact TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := φr)
    (hinf p).localInverse_mem_target fun q hq ↦ by
    have h1 : (hinf p).localInverse (φ q) = q := (hinf p).localInverse.right_inv hq
    have h2 : sat3 ((hinf p).localInverse (φ q)) = φ q :=
      (hinf p).localInverse_right_inv ((hinf p).localInverse.map_target hq)
    rwa [h1] at h2

/-! ### Part 3: Sections 6.2 & 6.3 — Renormalisation Scheme `RenormScheme` -/

/-- Unified renormalisation scheme data `ℛ(ξ, 𝔉)` (Sections 6.2–6.3). -/
structure RenormScheme {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace E3 M] {r : ℕ} [IsManifold modelE3 (r : ℕ∞) M]
    {f : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M}
    (c : NonTransverseCycle f) (s : UnfoldingSetup c) (ξ : ℝ) where
  hξ : 0 < ξ
  /-- Whether the radially scaled unfolding family (`true`) or unscaled family (`false`) is used. -/
  scaled : Bool
  /-- Sojourn-time sequence `m_k` near the saddle-focus `P`. -/
  m : ℕ → ℕ
  /-- Sojourn-time sequence `n_k` near the saddle-focus `Q`. -/
  n : ℕ → ℕ
  hm_pos : ∀ k, 0 < m k
  hn_pos : ∀ k, 0 < n k
  hm_top : Tendsto m atTop atTop
  hn_top : Tendsto n atTop atTop
  /-- Radial log-scaling sequence `δ_k → 0` near `P` (zero when `scaled = false`). -/
  δ : ℕ → ℝ
  hδ_zero_of_false : scaled = false → ∀ k, δ k = 0
  hδ_tendsto : Tendsto δ atTop (𝓝 0)
  hδ_mul_bound : ∀ k, |(m k : ℝ) * δ k| ≤ Real.log c.σP
  /-- Associated angle perturbation `ζ_k → 0` near `P`. -/
  ζ : ℕ → ℝ
  /-- Associated angle perturbation `ϑ_k → 0` near `Q`. -/
  ϑ : ℕ → ℝ
  hζ_tendsto : Tendsto ζ atTop (𝓝 0)
  hϑ_tendsto : Tendsto ϑ atTop (𝓝 0)
  hDioph : ∀ k, |(m k : ℝ) - (n k : ℝ) * spectralExponent c.σP c.lamQ +
    Real.log (tauConst c.qCoeffs c.pCoeffs * ξ⁻¹) / Real.log c.σP| < 1
  hProd : Tendsto (fun k ↦ (c.σP * Real.exp (δ k)) ^ (m k) * c.lamQ ^ (n k)) atTop
    (𝓝 ((tauConst c.qCoeffs c.pCoeffs)⁻¹ * ξ))

namespace RenormScheme

section Constructors

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace E3 M]
  {r : ℕ} [IsManifold modelE3 (r : ℕ∞) M] {f : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M}

/-- Unscaled `RenormScheme` (`scaled = false`) for irrational spectral exponent `η`. -/
noncomputable def ofIrrational (c : NonTransverseCycle f) (s : UnfoldingSetup c)
    (hIrr : Irrational (spectralExponent c.σP c.lamQ)) {ξ : ℝ} (hξ : 0 < ξ) :
    RenormScheme c s ξ :=
  have hex := exists_sojournTimes_irrational ⟨⟨c.σP_gt_one, c.lamQ_pos, c.lamQ_lt_one⟩, hIrr⟩
    hξ c.tauConst_pos
  { hξ, scaled := false, m := hex.choose, n := hex.choose_spec.choose
    hm_pos := fun k ↦ (hex.choose_spec.choose_spec.1 k).1
    hn_pos := fun k ↦ (hex.choose_spec.choose_spec.1 k).2
    hm_top := hex.choose_spec.choose_spec.2.1
    hn_top := hex.choose_spec.choose_spec.2.2.1
    δ := fun _ ↦ 0, hδ_zero_of_false := fun _ _ ↦ rfl, hδ_tendsto := tendsto_const_nhds
    hδ_mul_bound := fun _ ↦ by simpa using (Real.log_pos c.σP_gt_one).le
    ζ := fun _ ↦ 0, ϑ := fun _ ↦ 0, hζ_tendsto := tendsto_const_nhds,
    hϑ_tendsto := tendsto_const_nhds, hDioph := hex.choose_spec.choose_spec.2.2.2.2
    hProd := by simpa using hex.choose_spec.choose_spec.2.2.2.1 }

/-- Radially scaled `RenormScheme` (`scaled = true`) valid unconditionally for any cycle `c`. -/
noncomputable def ofAny (c : NonTransverseCycle f) (s : UnfoldingSetup c)
    {ξ : ℝ} (hξ : 0 < ξ) : RenormScheme c s ξ :=
  have hex := exists_sojournTimes_scaled c.σP_gt_one c.lamQ_pos c.lamQ_lt_one hξ c.tauConst_pos
  { hξ, scaled := true, m := hex.choose, n := hex.choose_spec.choose
    hm_pos := fun k ↦ (hex.choose_spec.choose_spec.choose_spec.1 k).1
    hn_pos := fun k ↦ (hex.choose_spec.choose_spec.choose_spec.1 k).2
    hm_top := hex.choose_spec.choose_spec.choose_spec.2.1
    hn_top := hex.choose_spec.choose_spec.choose_spec.2.2.1
    δ := hex.choose_spec.choose_spec.choose
    hδ_zero_of_false := fun h ↦ by cases h
    hδ_tendsto := hex.choose_spec.choose_spec.choose_spec.2.2.2.1
    hδ_mul_bound := hex.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2
    ζ := fun _ ↦ 0, ϑ := fun _ ↦ 0, hζ_tendsto := tendsto_const_nhds,
    hϑ_tendsto := tendsto_const_nhds
    hDioph := hex.choose_spec.choose_spec.choose_spec.2.2.2.2.1
    hProd := tendsto_const_nhds.congr
      (fun k ↦ (hex.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1 k).symm) }

@[simp] lemma ofIrrational_scaled (c : NonTransverseCycle f) (s : UnfoldingSetup c)
    (hIrr : Irrational (spectralExponent c.σP c.lamQ)) {ξ : ℝ} (hξ : 0 < ξ) :
    (ofIrrational c s hIrr hξ).scaled = false := by rw [ofIrrational]

@[simp] lemma ofAny_scaled (c : NonTransverseCycle f) (s : UnfoldingSetup c)
    {ξ : ℝ} (hξ : 0 < ξ) : (ofAny c s hξ).scaled = true := by rw [ofAny]

end Constructors

section SchemeAPI

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace E3 M]
  {r : ℕ} [IsManifold modelE3 (r : ℕ∞) M] {f : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M}
  {c : NonTransverseCycle f} {s : UnfoldingSetup c} {ξ : ℝ} (R : RenormScheme c s ξ)

/-- Selected unfolding family (`unfoldingFamily` when `scaled = false`, else scaled). -/
noncomputable def family (v : E8) : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M :=
  if R.scaled then s.unfoldingFamilyScaled v else s.unfoldingFamily v

lemma family_def :
    R.family = fun v ↦ if R.scaled then s.unfoldingFamilyScaled v else s.unfoldingFamily v := by rfl
@[simp] lemma family_zero : R.family 0 = f := by dsimp [family]; split_ifs <;> simp
lemma continuous_family : Continuous R.family := by
  cases h : R.scaled
  · have heq : R.family = s.unfoldingFamily := funext fun v ↦ by simp [family, h]
    rw [heq]; exact s.continuous_unfoldingFamily
  · have heq : R.family = s.unfoldingFamilyScaled := funext fun v ↦ by simp [family, h]
    rw [heq]; exact s.continuous_unfoldingFamilyScaled

/-- Effective expanding multiplier `σ_{P,k} = σ_P exp(δ_k)` near `P`. -/
noncomputable def σPk (k : ℕ) : ℝ := c.σP * Real.exp (R.δ k)
lemma σPk_def : R.σPk = fun k ↦ c.σP * Real.exp (R.δ k) := by rfl
lemma σPk_pos (k : ℕ) : 0 < R.σPk k := mul_pos (zero_lt_one.trans c.σP_gt_one) (Real.exp_pos _)
lemma σPk_eq_of_false (h : R.scaled = false) (k : ℕ) : R.σPk k = c.σP := by
  simp [σPk, R.hδ_zero_of_false h k]
lemma σPk_tendsto : Tendsto R.σPk atTop (𝓝 c.σP) :=
  show Tendsto (fun k ↦ c.σP * Real.exp (R.δ k)) atTop (𝓝 c.σP) by
    simpa using (Real.continuous_exp.tendsto 0 |>.comp R.hδ_tendsto).const_mul c.σP
lemma eventually_one_lt_σPk : ∀ᶠ k in atTop, 1 < R.σPk k :=
  R.σPk_tendsto.eventually (Ioi_mem_nhds c.σP_gt_one)

lemma σPk_inv_pow_tendsto : Tendsto (fun k ↦ (R.σPk k)⁻¹ ^ R.m k) atTop (𝓝 0) := by
  let a := (1 + c.σP) / 2
  have ha1 : 1 < a := by dsimp [a]; linarith [c.σP_gt_one]
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun k ↦ pow_nonneg (inv_nonneg.mpr (R.σPk_pos k).le) _) ?_
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans ha1).le)
      ((inv_lt_one₀ (zero_lt_one.trans ha1)).mpr ha1)).comp R.hm_top)
  filter_upwards [R.σPk_tendsto.eventually
    (Ioi_mem_nhds (by dsimp [a]; linarith [c.σP_gt_one] : a < c.σP))] with k hk
  exact pow_le_pow_left₀ (inv_nonneg.mpr (R.σPk_pos k).le)
    (inv_anti₀ (zero_lt_one.trans ha1) hk.le) (R.m k)

/-- Argument adjustment `α^P_k(φ_P)` near `P` (Section 6.2 `e.alphakbetak`). -/
noncomputable def alphaP (k : ℕ) : ℝ :=
  (Real.pi / 4 - 2 * Real.pi * R.m k * c.φP + 2 * Real.pi * ⌊(R.m k : ℝ) * c.φP⌋ + R.ζ k) /
    (2 * Real.pi * R.m k)

/-- Argument adjustment `β^Q_k(φ_Q)` near `Q` (Section 6.2 `e.alphakbetak`). -/
noncomputable def betaQ (k : ℕ) : ℝ :=
  (Real.pi / 2 - 2 * Real.pi * R.n k * c.φQ + 2 * Real.pi * ⌊(R.n k : ℝ) * c.φQ⌋ + R.ϑ k) /
    (2 * Real.pi * R.n k)

private lemma angle_adj_tendsto {N : ℕ → ℕ} {e : ℕ → ℝ} {φ c0 : ℝ}
    (hN_pos : ∀ k, 0 < N k) (hN_top : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝 0))
    (hc0 : |c0| ≤ Real.pi) :
    Tendsto (fun k ↦ (c0 - 2 * Real.pi * N k * φ + 2 * Real.pi * ⌊(N k : ℝ) * φ⌋ + e k) /
      (2 * Real.pi * N k)) atTop (𝓝 0) := by
  have hden : Tendsto (fun k ↦ (2 * Real.pi * N k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by positivity)
      (tendsto_natCast_atTop_atTop.comp hN_top))
  have he_bdd : ∀ᶠ k in atTop, |e k| ≤ 1 :=
    (he.eventually (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)).mono
      fun k hk ↦ by simpa [Real.dist_eq] using hk
  refine squeeze_zero_norm' ?_ (by simpa only [zero_mul] using hden.mul_const (3 * Real.pi + 1))
  filter_upwards [he_bdd] with k hk
  have hden_pos : 0 < 2 * Real.pi * (N k : ℝ) :=
    mul_pos (by positivity) (Nat.cast_pos.mpr (hN_pos k))
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_eq_mul_inv, mul_comm _ (3 * Real.pi + 1)]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hden_pos.le)
  have hnum : c0 - 2 * Real.pi * N k * φ + 2 * Real.pi * ⌊(N k : ℝ) * φ⌋ + e k =
      c0 - 2 * Real.pi * Int.fract ((N k : ℝ) * φ) + e k := by simp only [Int.fract]; ring
  rw [hnum, abs_le]
  rcases abs_le.mp hc0 with ⟨h1, h2⟩; rcases abs_le.mp hk with ⟨h3, h4⟩
  have hfr0 := Int.fract_nonneg ((N k : ℝ) * φ); have hfr1 := Int.fract_lt_one ((N k : ℝ) * φ)
  constructor <;> nlinarith [Real.pi_pos]

lemma alphaP_tendsto : Tendsto R.alphaP atTop (𝓝 0) :=
  angle_adj_tendsto R.hm_pos R.hm_top R.hζ_tendsto
    (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])

lemma betaQ_tendsto : Tendsto R.betaQ atTop (𝓝 0) :=
  angle_adj_tendsto R.hn_pos R.hn_top R.hϑ_tendsto
    (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])

/-- Adapted cosine sequence `c̃_k = cos(2π m_k (φ_P + α^P_k))` (`e.fraksequences`). -/
noncomputable def cTilde (k : ℕ) : ℝ := Real.cos (2 * Real.pi * R.m k * (c.φP + R.alphaP k))

/-- Adapted sine sequence `s̃_k = sin(2π m_k (φ_P + α^P_k))` (`e.fraksequences`). -/
noncomputable def sTilde (k : ℕ) : ℝ := Real.sin (2 * Real.pi * R.m k * (c.φP + R.alphaP k))

/-- Adapted cosine sequence `c_k = cos(2π n_k (φ_Q + β^Q_k))` (`e.fraksequences`). -/
noncomputable def cQ (k : ℕ) : ℝ := Real.cos (2 * Real.pi * R.n k * (c.φQ + R.betaQ k))

/-- Adapted sine sequence `s_k = sin(2π n_k (φ_Q + β^Q_k))` (`e.fraksequences`). -/
noncomputable def sQ (k : ℕ) : ℝ := Real.sin (2 * Real.pi * R.n k * (c.φQ + R.betaQ k))

lemma cTilde_def (k : ℕ) : R.cTilde k = Real.cos (2 * Real.pi * R.m k * (c.φP + R.alphaP k)) := by
  rw [cTilde]
lemma sTilde_def (k : ℕ) : R.sTilde k = Real.sin (2 * Real.pi * R.m k * (c.φP + R.alphaP k)) := by
  rw [sTilde]
lemma cQ_def (k : ℕ) : R.cQ k = Real.cos (2 * Real.pi * R.n k * (c.φQ + R.betaQ k)) := by
  rw [cQ]
lemma sQ_def (k : ℕ) : R.sQ k = Real.sin (2 * Real.pi * R.n k * (c.φQ + R.betaQ k)) := by
  rw [sQ]

private lemma angle_mul_eq {N : ℕ} {φ c0 e : ℝ} (hN : 0 < N) :
    2 * Real.pi * N * (φ + (c0 - 2 * Real.pi * N * φ + 2 * Real.pi * ⌊(N : ℝ) * φ⌋ + e) /
      (2 * Real.pi * N)) = (c0 + e) + (⌊(N : ℝ) * φ⌋ : ℤ) * (2 * Real.pi) := by
  have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp; ring

lemma cTilde_eq (k : ℕ) : R.cTilde k = Real.cos (Real.pi / 4 + R.ζ k) := by
  rw [cTilde, alphaP, angle_mul_eq (R.hm_pos k), Real.cos_add_int_mul_two_pi]
lemma sTilde_eq (k : ℕ) : R.sTilde k = Real.sin (Real.pi / 4 + R.ζ k) := by
  rw [sTilde, alphaP, angle_mul_eq (R.hm_pos k), Real.sin_add_int_mul_two_pi]
lemma cQ_eq (k : ℕ) : R.cQ k = Real.cos (Real.pi / 2 + R.ϑ k) := by
  rw [cQ, betaQ, angle_mul_eq (R.hn_pos k), Real.cos_add_int_mul_two_pi]
lemma sQ_eq (k : ℕ) : R.sQ k = Real.sin (Real.pi / 2 + R.ϑ k) := by
  rw [sQ, betaQ, angle_mul_eq (R.hn_pos k), Real.sin_add_int_mul_two_pi]

private lemma sqrt2_div_two : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
  rw [div_eq_div_iff (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne']
  simp [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma cTilde_tendsto : Tendsto R.cTilde atTop (𝓝 (1 / Real.sqrt 2)) :=
  (Real.cos_pi_div_four.trans sqrt2_div_two) ▸ ((Real.continuous_cos.tendsto (Real.pi / 4)).comp
    (by simpa using R.hζ_tendsto.const_add (Real.pi / 4))).congr (fun k ↦ (R.cTilde_eq k).symm)

lemma sTilde_tendsto : Tendsto R.sTilde atTop (𝓝 (1 / Real.sqrt 2)) :=
  (Real.sin_pi_div_four.trans sqrt2_div_two) ▸ ((Real.continuous_sin.tendsto (Real.pi / 4)).comp
    (by simpa using R.hζ_tendsto.const_add (Real.pi / 4))).congr (fun k ↦ (R.sTilde_eq k).symm)

lemma cQ_tendsto : Tendsto R.cQ atTop (𝓝 0) := by
  simpa [Real.cos_pi_div_two] using ((Real.continuous_cos.tendsto (Real.pi / 2)).comp
    (by simpa using R.hϑ_tendsto.const_add (Real.pi / 2))).congr (fun k ↦ (R.cQ_eq k).symm)

lemma sQ_tendsto : Tendsto R.sQ atTop (𝓝 1) := by
  simpa [Real.sin_pi_div_two] using ((Real.continuous_sin.tendsto (Real.pi / 2)).comp
    (by simpa using R.hϑ_tendsto.const_add (Real.pi / 2))).congr (fun k ↦ (R.sQ_eq k).symm)

/-- Reference point `x_k(0) = (λ_Q^{n_k}(c_k - s_k), 0, λ_Q^{n_k}(c_k + s_k))` after Step A. -/
noncomputable def x0 (k : ℕ) : E3 :=
  vec3 (c.lamQ ^ R.n k * (R.cQ k - R.sQ k)) 0 (c.lamQ ^ R.n k * (R.cQ k + R.sQ k))

lemma x0_def : R.x0 = fun k ↦
    vec3 (c.lamQ ^ R.n k * (R.cQ k - R.sQ k)) 0 (c.lamQ ^ R.n k * (R.cQ k + R.sQ k)) := by rfl

lemma x0_tendsto : Tendsto R.x0 atTop (𝓝 0) := by
  have hlam := (tendsto_pow_atTop_nhds_zero_of_lt_one c.lamQ_pos.le c.lamQ_lt_one).comp R.hn_top
  rw [tendsto_vec3_iff]
  refine ⟨?_, ?_, ?_⟩
  · simpa [x0] using hlam.mul (R.cQ_tendsto.sub R.sQ_tendsto)
  · simp [x0]
  · simpa [x0] using hlam.mul (R.cQ_tendsto.add R.sQ_tendsto)

/-- Bifurcation translation parameter `ν̄_k` (Eq. (6.7), with exact subtraction of `H̃_i(x_k(0))`;
see Formalization Notes, Note 2). -/
noncomputable def nuBar (k : ℕ) : E3 :=
  vec3
    (-c.lamQ ^ R.n k * (c.qCoeffs.α₁ * (R.cQ k - R.sQ k) + c.qCoeffs.α₃ * (R.sQ k + R.cQ k)))
    ((R.σPk k)⁻¹ ^ R.m k * (R.cTilde k + R.sTilde k) - c.Htilde 1 (R.x0 k))
    ((R.σPk k)⁻¹ ^ R.m k * (R.cTilde k - R.sTilde k) -
      c.lamQ ^ R.n k * c.qCoeffs.γ₃ * (R.cQ k + R.sQ k) - c.Htilde 2 (R.x0 k))

lemma nuBar_def : R.nuBar = fun k ↦
    vec3
      (-c.lamQ ^ R.n k * (c.qCoeffs.α₁ * (R.cQ k - R.sQ k) + c.qCoeffs.α₃ * (R.sQ k + R.cQ k)))
      ((R.σPk k)⁻¹ ^ R.m k * (R.cTilde k + R.sTilde k) - c.Htilde 1 (R.x0 k))
      ((R.σPk k)⁻¹ ^ R.m k * (R.cTilde k - R.sTilde k) -
        c.lamQ ^ R.n k * c.qCoeffs.γ₃ * (R.cQ k + R.sQ k) - c.Htilde 2 (R.x0 k)) := by rfl

/-- **Claim 6.4 (Section 6.3)**: `ν̄_k → (0, 0, 0)` as `k → +∞`. -/
theorem nuBar_tendsto : Tendsto R.nuBar atTop (𝓝 0) := by
  have hlam := (tendsto_pow_atTop_nhds_zero_of_lt_one c.lamQ_pos.le c.lamQ_lt_one).comp R.hn_top
  have hH : ∀ i : Fin 3, Tendsto (fun k ↦ c.Htilde i (R.x0 k)) atTop (𝓝 0) := fun i ↦ by
    have hc := (c.hHtilde_smooth i).continuousOn.continuousAt (c.hUX_open.mem_nhds c.hUX_zero)
    have hcomp : Tendsto (c.Htilde i ∘ R.x0) atTop (𝓝 0) := by
      simpa [(c.hHtilde_ord i).1] using hc.tendsto.comp R.x0_tendsto
    exact hcomp
  rw [tendsto_vec3_iff]
  refine ⟨?_, ?_, ?_⟩
  · simpa [nuBar] using hlam.neg.mul
      (((R.cQ_tendsto.sub R.sQ_tendsto).const_mul c.qCoeffs.α₁).add
        ((R.sQ_tendsto.add R.cQ_tendsto).const_mul c.qCoeffs.α₃))
  · simpa [nuBar] using
      (R.σPk_inv_pow_tendsto.mul (R.cTilde_tendsto.add R.sTilde_tendsto)).sub (hH 1)
  · simpa [nuBar] using ((R.σPk_inv_pow_tendsto.mul (R.cTilde_tendsto.sub R.sTilde_tendsto)).sub
      ((hlam.mul_const c.qCoeffs.γ₃).mul (R.cQ_tendsto.add R.sQ_tendsto))).sub (hH 2)

/-- Bifurcation translation/scaling block `μ̄_k(μ)` (`e.muremu`). -/
noncomputable def muBar (k : ℕ) (μ : ℝ) : E3 :=
  vec3 (if R.scaled then R.δ k else -c.lamP ^ R.m k * c.pCoeffs.a₁)
    (c.σQ⁻¹ ^ R.n k + (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ (2 * R.n k) * μ -
      c.lamP ^ R.m k * c.pCoeffs.b₁)
    (-c.lamP ^ R.m k * c.pCoeffs.c₁)

lemma muBar_def : R.muBar = fun k μ ↦
    vec3 (if R.scaled then R.δ k else -c.lamP ^ R.m k * c.pCoeffs.a₁)
      (c.σQ⁻¹ ^ R.n k + (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ (2 * R.n k) * μ -
        c.lamP ^ R.m k * c.pCoeffs.b₁)
      (-c.lamP ^ R.m k * c.pCoeffs.c₁) := by rfl

private lemma σQ_inv_pow_tendsto : Tendsto (fun k ↦ c.σQ⁻¹ ^ R.n k) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le)
    ((inv_lt_one₀ (zero_lt_one.trans c.σQ_gt_one)).mpr c.σQ_gt_one)).comp R.hn_top

lemma muBar_tendsto (μ : ℝ) : Tendsto (fun k ↦ R.muBar k μ) atTop (𝓝 0) := by
  have hlamP := (tendsto_pow_atTop_nhds_zero_of_lt_one c.lamP_pos.le c.lamP_lt_one).comp R.hm_top
  have hσPk2 : Tendsto (fun k ↦ (R.σPk k)⁻¹ ^ (2 * R.m k)) atTop (𝓝 0) := by
    simpa [two_mul, pow_add] using R.σPk_inv_pow_tendsto.mul R.σPk_inv_pow_tendsto
  have hσQ2 : Tendsto (fun k ↦ c.σQ⁻¹ ^ (2 * R.n k)) atTop (𝓝 0) := by
    simpa [two_mul, pow_add] using R.σQ_inv_pow_tendsto.mul R.σQ_inv_pow_tendsto
  rw [tendsto_vec3_iff]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [muBar]; split_ifs
    · exact R.hδ_tendsto
    · simpa using hlamP.neg.mul_const c.pCoeffs.a₁
  · simpa [muBar] using (R.σQ_inv_pow_tendsto.add ((hσPk2.mul hσQ2).mul_const μ)).sub
      (hlamP.mul_const c.pCoeffs.b₁)
  · simpa [muBar] using hlamP.neg.mul_const c.pCoeffs.c₁

/-- Bifurcation parameter map `ῡ_k : ℝ³ → ℝ⁸` (smooth affine in `μ`, constant in `(θ, ψ)`;
Eq. (6.3), see Formalization Notes, Note 4). -/
noncomputable def upsilon (k : ℕ) (p : ℝ × ℝ × ℝ) : E8 :=
  mkParam8 (R.muBar k p.1) (R.nuBar k) (R.alphaP k) (R.betaQ k)

lemma upsilon_def (k : ℕ) :
    R.upsilon k = fun p ↦ mkParam8 (R.muBar k p.1) (R.nuBar k) (R.alphaP k) (R.betaQ k) := by rfl
@[simp] lemma paramMu_upsilon (k : ℕ) (p : ℝ × ℝ × ℝ) :
    paramMu (R.upsilon k p) = R.muBar k p.1 := paramMu_mkParam8 _ _ _ _
@[simp] lemma paramNu_upsilon (k : ℕ) (p : ℝ × ℝ × ℝ) :
    paramNu (R.upsilon k p) = R.nuBar k := paramNu_mkParam8 _ _ _ _
@[simp] lemma paramAlpha_upsilon (k : ℕ) (p : ℝ × ℝ × ℝ) :
    paramAlpha (R.upsilon k p) = R.alphaP k := paramAlpha_mkParam8 _ _ _ _
@[simp] lemma paramBeta_upsilon (k : ℕ) (p : ℝ × ℝ × ℝ) :
    paramBeta (R.upsilon k p) = R.betaQ k := paramBeta_mkParam8 _ _ _ _
lemma paramScale_upsilon_of_true (h : R.scaled = true) (k : ℕ) (p : ℝ × ℝ × ℝ) :
    paramScale (R.upsilon k p) = R.δ k := by simp [upsilon, muBar, h]
@[simp] lemma paramMuYZ_upsilon (k : ℕ) (p : ℝ × ℝ × ℝ) :
    paramMuYZ (R.upsilon k p) = vec3 0 (R.muBar k p.1 1) (R.muBar k p.1 2) :=
  paramMuYZ_mkParam8 _ _ _ _

/-- Each bifurcation parameter map `ῡ_k : ℝ³ → ℝ⁸` is `C^∞`. -/
theorem contDiff_upsilon (k : ℕ) : ContDiff ℝ ∞ (R.upsilon k) :=
  contDiff_mkParam8_loc (contDiff_vec3_loc contDiff_const
    ((contDiff_const.add (contDiff_const.mul contDiff_fst)).sub contDiff_const) contDiff_const)
    contDiff_const contDiff_const contDiff_const

lemma upsilon_tendsto (p : ℝ × ℝ × ℝ) : Tendsto (fun k ↦ R.upsilon k p) atTop (𝓝 0) := by
  have hc : Continuous (fun q : (E3 × E3) × (ℝ × ℝ) ↦ mkParam8 q.1.1 q.1.2 q.2.1 q.2.2) :=
    (contDiff_mkParam8_loc (n := ∞)
      (contDiff_fst.comp contDiff_fst) (contDiff_snd.comp contDiff_fst)
      (contDiff_fst.comp contDiff_snd) (contDiff_snd.comp contDiff_snd)).continuous
  have hcomp := (hc.tendsto ((0, 0), (0, 0))).comp
    (((R.muBar_tendsto p.1).prodMk_nhds R.nuBar_tendsto).prodMk_nhds
      (R.alphaP_tendsto.prodMk_nhds R.betaQ_tendsto))
  rw [mkParam8_zero] at hcomp
  exact hcomp

/-- Uniform convergence `ῡ_k(L) → {0}` on every compact parameter set `L ⊆ ℝ³`. -/
theorem upsilon_tendsto_uniform_on_compact {L : Set (ℝ × ℝ × ℝ)} (hL : IsCompact L)
    {U : Set E8} (hU : U ∈ 𝓝 (0 : E8)) : ∀ᶠ k in atTop, ∀ p ∈ L, R.upsilon k p ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨B, hB⟩ := (hL.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  have h0 : Tendsto (fun k ↦ ‖R.upsilon k (0, 0, 0)‖) atTop (𝓝 0) := by
    simpa using (R.upsilon_tendsto (0, 0, 0)).norm
  have hcoeff : Tendsto (fun k ↦ (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ (2 * R.n k) * max B 1)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (R.σPk k)⁻¹ ^ (2 * R.m k)) atTop (𝓝 0) := by
      simpa [two_mul, pow_add] using R.σPk_inv_pow_tendsto.mul R.σPk_inv_pow_tendsto
    have h2 : Tendsto (fun k ↦ c.σQ⁻¹ ^ (2 * R.n k)) atTop (𝓝 0) := by
      simpa [two_mul, pow_add] using R.σQ_inv_pow_tendsto.mul R.σQ_inv_pow_tendsto
    simpa using (h1.mul h2).mul_const (max B 1)
  filter_upwards [h0.eventually (Iio_mem_nhds (half_pos hε)),
    hcoeff.eventually (Iio_mem_nhds (half_pos hε))] with k hk0 hkc p hp
  have hpB : |p.1| ≤ max B 1 :=
    (Real.norm_eq_abs p.1 ▸ mem_closedBall_zero_iff.mp (hB ⟨p, hp, rfl⟩)).trans (le_max_left B 1)
  have hnn : 0 ≤ (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ (2 * R.n k) :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr (R.σPk_pos k).le) _)
      (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le) _)
  have hdiff : ‖R.upsilon k p - R.upsilon k (0, 0, 0)‖ =
      (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ (2 * R.n k) * |p.1| := by
    have hsq : ‖R.upsilon k p - R.upsilon k (0, 0, 0)‖ ^ 2 =
        ((R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ (2 * R.n k) * |p.1|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_eight, upsilon, PiLp.sub_apply, mkParam8_coord, muBar,
        vec3_apply_zero, vec3_apply_one, vec3_apply_two, sub_self, Real.norm_eq_abs, sq_abs]
      rw [mul_pow, sq_abs]; ring
    nlinarith [norm_nonneg (R.upsilon k p - R.upsilon k (0, 0, 0)), mul_nonneg hnn (abs_nonneg p.1)]
  refine hball (mem_ball_zero_iff.mpr ?_)
  have htri : ‖R.upsilon k p‖ ≤
      ‖R.upsilon k (0, 0, 0)‖ + ‖R.upsilon k p - R.upsilon k (0, 0, 0)‖ := by
    simpa [add_sub_cancel] using
      norm_add_le (R.upsilon k (0, 0, 0)) (R.upsilon k p - R.upsilon k (0, 0, 0))
  linarith [mul_le_mul_of_nonneg_left hpB hnn]

/-- **Remark 6.7 (Convergence to `f`)**: `f_{ῡ_k(μ, θ, ψ)} → f` in `DiffeomorphWeakWhitney`. -/
theorem family_upsilon_tendsto (μ θ ψ : ℝ) :
    Tendsto (fun k ↦ R.family (R.upsilon k (μ, θ, ψ))) atTop (𝓝 f) := by
  have h := (R.continuous_family.tendsto 0).comp (R.upsilon_tendsto (μ, θ, ψ))
  rw [R.family_zero] at h
  exact h

/-- Affine chart parameterisation `Ψ_k : ℝ³ → ℝ³`. -/
noncomputable def psiE3 (k : ℕ) (p : E3) : E3 :=
  vec3 (1 + (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * p 0)
    (c.σQ⁻¹ ^ R.n k + (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ (2 * R.n k) * p 1)
    (1 + (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * p 2)

/-- Exact inverse `Ψ_k⁻¹ : ℝ³ → ℝ³` of the affine chart parameterisation `psiE3`. -/
noncomputable def psiE3Inv (k : ℕ) (q : E3) : E3 :=
  vec3 ((R.σPk k) ^ R.m k * c.σQ ^ R.n k * (q 0 - 1))
    ((R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) * (q 1 - c.σQ⁻¹ ^ R.n k))
    ((R.σPk k) ^ R.m k * c.σQ ^ R.n k * (q 2 - 1))

lemma psiE3_def (k : ℕ) : R.psiE3 k = fun p ↦
    vec3 (1 + (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * p 0)
      (c.σQ⁻¹ ^ R.n k + (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ (2 * R.n k) * p 1)
      (1 + (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * p 2) := by rfl

lemma psiE3Inv_def (k : ℕ) : R.psiE3Inv k = fun q ↦
    vec3 ((R.σPk k) ^ R.m k * c.σQ ^ R.n k * (q 0 - 1))
      ((R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) * (q 1 - c.σQ⁻¹ ^ R.n k))
      ((R.σPk k) ^ R.m k * c.σQ ^ R.n k * (q 2 - 1)) := by rfl

@[simp] lemma psiE3Inv_psiE3 (k : ℕ) (p : E3) : R.psiE3Inv k (R.psiE3 k p) = p := by
  have hP := (R.σPk_pos k).ne'; have hQ := (zero_lt_one.trans c.σQ_gt_one).ne'
  apply vec3_ext <;> simp only [psiE3Inv, psiE3, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    add_sub_cancel_left, inv_pow] <;> field_simp [pow_ne_zero _ hP, pow_ne_zero _ hQ]

@[simp] lemma psiE3_psiE3Inv (k : ℕ) (q : E3) : R.psiE3 k (R.psiE3Inv k q) = q := by
  have hP := (R.σPk_pos k).ne'; have hQ := (zero_lt_one.trans c.σQ_gt_one).ne'
  apply vec3_ext <;> simp only [psiE3Inv, psiE3, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    inv_pow] <;> field_simp [pow_ne_zero _ hP, pow_ne_zero _ hQ] <;> ring

lemma contDiff_psiE3 (k : ℕ) : ContDiff ℝ ∞ (R.psiE3 k) :=
  contDiff_vec3_loc
    (contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff))
    (contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff))
    (contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))

/-- Global `C^r` parameterisation `Ψ_k : ℝ³ → M`. -/
noncomputable def psiM (k : ℕ) (p : E3) : M := c.chartQ.symm (sat3 (R.psiE3 k p))
lemma psiM_def (k : ℕ) : R.psiM k = fun p ↦ c.chartQ.symm (sat3 (R.psiE3 k p)) := by rfl

theorem contMDiff_psiM (k : ℕ) : ContMDiff modelE3 modelE3 (r : ℕ∞) (R.psiM k) := fun p ↦
  (contMDiffAt_symm_of_mem_maximalAtlas c.chartQ_mem
    (c.chartQ_target.symm ▸ sat3_mem_chartCube (R.psiE3 k p))).comp p
    (((contDiff_sat3.comp (R.contDiff_psiE3 k)).of_le (by simp)).contMDiff p)

theorem psiM_injective (k : ℕ) : Injective (R.psiM k) := fun p q h ↦ by
  have h2 := sat3_injective (c.chartQ.symm.injOn
    (by simpa [c.chartQ_target] using sat3_mem_chartCube (R.psiE3 k p))
    (by simpa [c.chartQ_target] using sat3_mem_chartCube (R.psiE3 k q)) h)
  simpa using congrArg (R.psiE3Inv k) h2

private lemma contDiff_psiE3Inv (k : ℕ) : ContDiff ℝ ∞ (R.psiE3Inv k) :=
  contDiff_vec3_loc
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub contDiff_const))
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.sub contDiff_const))
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.sub contDiff_const))

/-- `Ψ_k : ℝ³ → M` is a global `C^r` local diffeomorphism (in fact, a smooth embedding onto an
open subset of the local chart at `Q`). -/
theorem isLocalDiffeomorph_psiM (k : ℕ) :
    IsLocalDiffeomorph modelE3 modelE3 (r : ℕ∞) (R.psiM k) := by
  let ePsi : E3 ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ E3 :=
    { toFun := R.psiE3 k
      invFun := R.psiE3Inv k
      left_inv := R.psiE3Inv_psiE3 k
      right_inv := R.psiE3_psiE3Inv k
      contMDiff_toFun := ((R.contDiff_psiE3 k).of_le (by simp)).contMDiff
      contMDiff_invFun := ((R.contDiff_psiE3Inv k).of_le (by simp)).contMDiff }
  intro p
  have h1 : IsLocalDiffeomorphAt modelE3 modelE3 (r : ℕ∞) (R.psiE3 k) p := ePsi.isLocalDiffeomorph p
  have h2 : IsLocalDiffeomorphAt modelE3 modelE3 (r : ℕ∞) sat3 (R.psiE3 k p) :=
    isLocalDiffeomorph_sat3 r (R.psiE3 k p)
  have h3 : IsLocalDiffeomorphAt modelE3 modelE3 (r : ℕ∞) c.chartQ.symm (sat3 (R.psiE3 k p)) :=
    c.chartQ.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas c.chartQ_mem
      (c.chartQ_target.symm ▸ sat3_mem_chartCube (R.psiE3 k p))
  exact IsLocalDiffeomorphAt.comp
    (hf := IsLocalDiffeomorphAt.comp (hf := h1) (hg := h2)) (hg := h3)

private lemma psiE3_tendsto_ptYTilde_uniform (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ p : E3, ‖p‖ ≤ B → dist (R.psiE3 k p) ptYTilde < ε := by
  let B' := max B 1
  have hc1 : Tendsto (fun k ↦ (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * B') atTop (𝓝 0) := by
    simpa using (R.σPk_inv_pow_tendsto.mul R.σQ_inv_pow_tendsto).mul_const B'
  have hc2 : Tendsto (fun k ↦ (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ (2 * R.n k) * B')
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (R.σPk k)⁻¹ ^ (2 * R.m k)) atTop (𝓝 0) := by
      simpa [two_mul, pow_add] using R.σPk_inv_pow_tendsto.mul R.σPk_inv_pow_tendsto
    have h2 : Tendsto (fun k ↦ c.σQ⁻¹ ^ (2 * R.n k)) atTop (𝓝 0) := by
      simpa [two_mul, pow_add] using R.σQ_inv_pow_tendsto.mul R.σQ_inv_pow_tendsto
    simpa using (h1.mul h2).mul_const B'
  filter_upwards [R.σQ_inv_pow_tendsto.eventually (Iio_mem_nhds (by positivity : 0 < ε / 6)),
    hc1.eventually (Iio_mem_nhds (by positivity : 0 < ε / 6)),
    hc2.eventually (Iio_mem_nhds (by positivity : 0 < ε / 6))] with k hkQ hk1 hk2 p hp
  rw [dist_eq_norm]
  have hpB : ‖p‖ ≤ B' := hp.trans (le_max_left B 1)
  have hnn1 : 0 ≤ (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr (R.σPk_pos k).le) _)
      (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le) _)
  have hnn2 : 0 ≤ (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ (2 * R.n k) :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr (R.σPk_pos k).le) _)
      (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le) _)
  have hd0 : |(R.psiE3 k p - ptYTilde) 0| < ε / 6 := by
    simp only [PiLp.sub_apply, psiE3, vec3_apply_zero, ptYTilde_zero, add_sub_cancel_left]
    rw [abs_mul, abs_of_nonneg hnn1]
    exact (mul_le_mul_of_nonneg_left ((coord_abs_le_norm3 p 0).trans hpB) hnn1).trans_lt hk1
  have hd1 : |(R.psiE3 k p - ptYTilde) 1| < ε / 3 := by
    simp only [PiLp.sub_apply, psiE3, vec3_apply_one, ptYTilde_one, sub_zero]
    have h2 : |(R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ (2 * R.n k) * p 1| < ε / 6 := by
      rw [abs_mul, abs_of_nonneg hnn2]
      exact (mul_le_mul_of_nonneg_left ((coord_abs_le_norm3 p 1).trans hpB) hnn2).trans_lt hk2
    have htri := abs_add_le (c.σQ⁻¹ ^ R.n k)
      ((R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ (2 * R.n k) * p 1)
    rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le) _)] at htri
    linarith
  have hd2 : |(R.psiE3 k p - ptYTilde) 2| < ε / 6 := by
    simp only [PiLp.sub_apply, psiE3, vec3_apply_two, ptYTilde_two, add_sub_cancel_left]
    rw [abs_mul, abs_of_nonneg hnn1]
    exact (mul_le_mul_of_nonneg_left ((coord_abs_le_norm3 p 2).trans hpB) hnn1).trans_lt hk1
  have hnsq : ‖R.psiE3 k p - ptYTilde‖ ^ 2 = (R.psiE3 k p - ptYTilde) 0 ^ 2 +
      (R.psiE3 k p - ptYTilde) 1 ^ 2 + (R.psiE3 k p - ptYTilde) 2 ^ 2 := by
    rw [← vec3_eta (R.psiE3 k p - ptYTilde), norm_vec3_sq]; rfl
  nlinarith [norm_nonneg (R.psiE3 k p - ptYTilde), sq_abs ((R.psiE3 k p - ptYTilde) 0),
    sq_abs ((R.psiE3 k p - ptYTilde) 1), sq_abs ((R.psiE3 k p - ptYTilde) 2),
    pow_le_pow_left₀ (abs_nonneg _) hd0.le 2, pow_le_pow_left₀ (abs_nonneg _) hd1.le 2,
    pow_le_pow_left₀ (abs_nonneg _) hd2.le 2]

/-- On any compact `K ⊆ ℝ³`, eventually `Ψ_k = chartQ.symm ∘ psiE3 k` on an open neighborhood of
`K`. -/
theorem eventually_psiM_eq_on_nhds_compact {K : Set E3} (hK : IsCompact K) :
    ∃ W : Set E3, IsOpen W ∧ K ⊆ W ∧ ∀ᶠ k in atTop, ∀ p ∈ W,
      (∀ i : Fin 3, R.psiE3 k p i ∈ Icc (-4 : ℝ) 4) ∧
      R.psiM k p = c.chartQ.symm (R.psiE3 k p) := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : E3)
  let B' := max B 0 + 1
  refine ⟨ball 0 B', isOpen_ball, fun p hp ↦
    mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (hB hp), le_max_left B 0]), ?_⟩
  filter_upwards [R.psiE3_tendsto_ptYTilde_uniform B' (by norm_num : (0 : ℝ) < 1)] with k hk p hp
  have hdist : ‖R.psiE3 k p - ptYTilde‖ < 1 :=
    dist_eq_norm (R.psiE3 k p) ptYTilde ▸ hk p (mem_ball_zero_iff.mp hp).le
  have hbox : ∀ i : Fin 3, R.psiE3 k p i ∈ Icc (-4 : ℝ) 4 := fun i ↦ by
    have hi : |R.psiE3 k p i - ptYTilde i| < 1 :=
      (coord_abs_le_norm3 (R.psiE3 k p - ptYTilde) i).trans_lt hdist
    have h0 : |ptYTilde i| ≤ 1 := by fin_cases i <;> simp
    rcases abs_lt.mp hi with ⟨h1, h2⟩; rcases abs_le.mp h0 with ⟨h3, h4⟩
    exact ⟨by linarith, by linarith⟩
  exact ⟨hbox, by rw [psiM, sat3_eq_self hbox]⟩

/-- **Remark 6.3**: for compact `K ⊆ ℝ³` and `U ∈ 𝓝 Ỹ`, eventually `Ψ_k(K) ⊆ U`. -/
theorem psiM_image_eventually_subset {K : Set E3} (hK : IsCompact K)
    {U : Set M} (hU : U ∈ 𝓝 c.pointYTilde) : ∀ᶠ k in atTop, R.psiM k '' K ⊆ U := by
  have hcont : ContinuousAt c.chartQ.symm ptYTilde :=
    c.chartQ.continuousOn_symm.continuousAt
      (c.chartQ_target.symm ▸ isOpen_chartCube.mem_nhds ptYTilde_mem_chartCube)
  have hYT : c.chartQ.symm ptYTilde = c.pointYTilde := by
    rw [← c.chartQ_pointYTilde, c.chartQ.left_inv c.pointYTilde_mem]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds (hYT.symm ▸ hU))
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : E3)
  obtain ⟨W, _, hKW, hev_eq⟩ := R.eventually_psiM_eq_on_nhds_compact hK
  filter_upwards [hev_eq, R.psiE3_tendsto_ptYTilde_uniform B hε] with k hk_eq hk_dist
  rintro _ ⟨p, hp, rfl⟩
  rw [(hk_eq p (hKW hp)).2]
  exact hball (Metric.mem_ball.mpr (hk_dist p (mem_closedBall_zero_iff.mp (hB hp))))

/-- Unified `m_k`- and `n_k`-iterate lemmas near `P` and `Q` (Remarks 6.5–6.6). -/
lemma family_iterate_chartP (k : ℕ) (μ θ ψ : ℝ) (hδ : |R.δ k| < s.δScale) {w : E3}
    (hstay : ∀ j < R.m k,
      (localLinearP c.lamP (R.σPk k) (c.φP + R.alphaP k))^[j] w ∈ chartCube ∧
      |(localLinearP c.lamP c.σP c.φP
        ((localLinearP c.lamP (R.σPk k) (c.φP + R.alphaP k))^[j] w)) 0| ≤ s.r₁InP ∧
      ‖vec2 ((localLinearP c.lamP c.σP c.φP
        ((localLinearP c.lamP (R.σPk k) (c.φP + R.alphaP k))^[j] w)) 1)
        ((localLinearP c.lamP c.σP c.φP
          ((localLinearP c.lamP (R.σPk k) (c.φP + R.alphaP k))^[j] w)) 2)‖ ≤ s.r₂InP) :
    (R.family (R.upsilon k (μ, θ, ψ)))^[R.m k] (c.chartP.symm w) =
      c.chartP.symm ((localLinearP c.lamP (R.σPk k) (c.φP + R.alphaP k))^[R.m k] w) := by
  cases hsc : R.scaled
  · have hσ := R.σPk_eq_of_false hsc k
    simp only [family, hsc, Bool.false_eq_true, ↓reduceIte, hσ] at hstay ⊢
    simpa only [paramAlpha_upsilon] using s.unfoldingFamily_iterate_chartP (R.upsilon k (μ, θ, ψ))
      (R.m k) (by simpa only [paramAlpha_upsilon] using hstay)
  · simp only [family, hsc, ↓reduceIte]
    have hps := R.paramScale_upsilon_of_true hsc k (μ, θ, ψ)
    simpa only [σPk, hps, paramAlpha_upsilon] using s.unfoldingFamilyScaled_iterate_chartP
      (R.upsilon k (μ, θ, ψ)) (hps.symm ▸ hδ) (R.m k)
      (by simpa only [σPk, hps, paramAlpha_upsilon] using hstay)

lemma family_iterate_chartQ (k : ℕ) (μ θ ψ : ℝ) {w : E3}
    (hstay : ∀ j < R.n k,
      (localLinearQ c.lamQ c.σQ (c.φQ + R.betaQ k))^[j] w ∈ chartCube ∧
      |(localLinearQ c.lamQ c.σQ c.φQ
        ((localLinearQ c.lamQ c.σQ (c.φQ + R.betaQ k))^[j] w)) 1| ≤ s.r₁InQ ∧
      ‖vec2 ((localLinearQ c.lamQ c.σQ c.φQ
        ((localLinearQ c.lamQ c.σQ (c.φQ + R.betaQ k))^[j] w)) 0)
        ((localLinearQ c.lamQ c.σQ c.φQ
          ((localLinearQ c.lamQ c.σQ (c.φQ + R.betaQ k))^[j] w)) 2)‖ ≤ s.r₂InQ) :
    (R.family (R.upsilon k (μ, θ, ψ)))^[R.n k] (c.chartQ.symm w) =
      c.chartQ.symm ((localLinearQ c.lamQ c.σQ (c.φQ + R.betaQ k))^[R.n k] w) := by
  cases hsc : R.scaled
  · simp only [family, hsc, Bool.false_eq_true, ↓reduceIte]
    simpa only [paramBeta_upsilon] using s.unfoldingFamily_iterate_chartQ (R.upsilon k (μ, θ, ψ))
      (R.n k) (by simpa only [paramBeta_upsilon] using hstay)
  · simp only [family, hsc, ↓reduceIte]
    simpa only [paramBeta_upsilon] using s.unfoldingFamilyScaled_iterate_chartQ
      (R.upsilon k (μ, θ, ψ)) (R.n k) (by simpa only [paramBeta_upsilon] using hstay)

/-- Renormalised return diffeomorphism `ℛ_k(f) = f_{ῡ_k}^{N₂ + m_k + N₁ + n_k}`
(Section 6.3 `ss.elements` (iii)). -/
noncomputable def returnDiffeo (k : ℕ) (μ : ℝ) : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M :=
  R.family (R.upsilon k (μ, c.φP, c.φQ)) ^ (c.N₂ + R.m k + c.N₁ + R.n k)

lemma returnDiffeo_def (k : ℕ) (μ : ℝ) :
    R.returnDiffeo k μ =
      R.family (R.upsilon k (μ, c.φP, c.φQ)) ^ (c.N₂ + R.m k + c.N₁ + R.n k) := by rfl

lemma returnDiffeo_coe (k : ℕ) (μ : ℝ) :
    (R.returnDiffeo k μ : M → M) =
      (R.family (R.upsilon k (μ, c.φP, c.φQ)))^[c.N₂ + R.m k + c.N₁ + R.n k] :=
  Diffeomorph.coe_pow _ _

end SchemeAPI

end RenormScheme

end Papers.arxiv_1806_06409
