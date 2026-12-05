module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom, Olof Sisask, "Logarithmic
   bounds for Roth's theorem via almost-periodicity", arXiv:1810.12791,
   https://arxiv.org/abs/1810.12791, DOI: https://doi.org/10.19086/da.7884. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.Bohr
public import Papers.arxiv_1810_12791.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bohr Sets, Size Estimates, Regularity, and Dilation

Formalizes Section 4 (Definitions 4.1, 4.3, 4.5 and Lemmas 4.2, 4.4, 4.6) of Thomas F. Bloom and
Olof Sisask, *"Logarithmic bounds for Roth's theorem via almost-periodicity"* (`arXiv:1810.12791`,
Discrete Analysis 2019:4):

- Bohr sets `BohrSet G` with defining frequency set `freq`, non-negative radius `radius`, rank
  `BohrSet.rk`, radius-narrowing `BohrSet.narrow`, and sub-Bohr partial order `SubBohrSet`.
- Size estimates `BohrSet.card_ge_radius_div_two_pi_pow` and `BohrSet.card_narrow_ge` bounding
  $|B| \geq (\rho / 2\pi)^d |G|$ and $|B_\tau| \geq (\tau / 2)^{3d} |B|$ for $\rho \leq 2$ and
  $\tau \in [0, 1]$.
- Regularity `BohrSet.IsRegular`, sumset-doubling consequences, and Bourgain's existence theorem
  `BohrSet.exists_regular_narrow` finding $\tau \in [1/2, 1]$ such that $B_\tau$ is regular.
- Set-dilation `BohrSet.dilateTwo` by $2$ in odd-order finite abelian groups, commuting with
  radius-narrowing and preserving regularity (`BohrSet.IsRegular.dilateTwo`).

## Main declarations

- `Papers.arxiv_1810_12791.BohrSet`, `Papers.arxiv_1810_12791.BohrSet.toFinset`,
  `Papers.arxiv_1810_12791.BohrSet.rk`, `Papers.arxiv_1810_12791.BohrSet.narrow`,
  `Papers.arxiv_1810_12791.SubBohrSet`.
- `Papers.arxiv_1810_12791.BohrSet.card_ge_radius_div_two_pi_pow`,
  `Papers.arxiv_1810_12791.BohrSet.card_narrow_ge`.
- `Papers.arxiv_1810_12791.BohrSet.IsRegular`,
  `Papers.arxiv_1810_12791.BohrSet.IsRegular.card_narrow_one_sub_ge`,
  `Papers.arxiv_1810_12791.BohrSet.IsRegular.card_narrow_one_add_le`,
  `Papers.arxiv_1810_12791.BohrSet.IsRegular.card_add_narrow_le_two_mul`,
  `Papers.arxiv_1810_12791.BohrSet.exists_regular_narrow`.
- `Papers.arxiv_1810_12791.BohrSet.dilateTwo`,
  `Papers.arxiv_1810_12791.BohrSet.dilateTwo_narrow_eq`,
  `Papers.arxiv_1810_12791.BohrSet.dilateTwo_toFinset_eq_setDilationTwo`,
  `Papers.arxiv_1810_12791.BohrSet.IsRegular.dilateTwo`.

## Source correspondence

Source: `bloomsisask2019.tex` (`arXiv:1810.12791`):
- Section 4, Definition 4.1 (lines 289–294): `BohrSet`, `BohrSet.toFinset`, `BohrSet.rk`,
  `BohrSet.narrow`, `SubBohrSet`.
- Section 4, Lemma 4.2 (`\label{lemma:bohrDilateGrowth}`, lines 296–302):
  `BohrSet.card_ge_radius_div_two_pi_pow`, `BohrSet.card_narrow_ge`.
- Section 4, Definition 4.3 & Lemma 4.4 (`\label{lemma:bohrReg}`, lines 306–316):
  `BohrSet.IsRegular`, `BohrSet.IsRegular.card_narrow_one_sub_ge`,
  `BohrSet.IsRegular.card_narrow_one_add_le`, `BohrSet.IsRegular.card_add_narrow_le_two_mul`,
  `BohrSet.exists_regular_narrow`.
- Section 4, Definition 4.5 & Lemma 4.6 (`\label{lemma:bohrDilates}`, lines 319–330):
  `BohrSet.dilateTwo`, `BohrSet.dilateTwo_narrow_eq`,
  `BohrSet.dilateTwo_toFinset_eq_setDilationTwo`, `BohrSet.IsRegular.dilateTwo`.

## Formalization notes

None.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_1810_12791

/-! ### Bohr Sets, Radius-Narrowing, and Sub-Bohr Order (Definition 4.1) -/

section BohrSetDefs

/-- A Bohr set $\mathrm{Bohr}(\Gamma, \rho)$ on an abelian group $G$, carrying its defining
frequency set `freq` of complex additive characters and non-negative `radius`. -/
@[ext]
structure BohrSet (G : Type*) [AddCommGroup G] where
  /-- Defining finite set of complex additive characters. -/
  freq : Finset (AddChar G ℂ)
  /-- Non-negative chordal radius threshold. -/
  radius : ℝ
  /-- Non-negativity of the radius. -/
  radius_nonneg : 0 ≤ radius

variable {G : Type*} [AddCommGroup G]

/-- Underlying set $\{x \in G : \forall \gamma \in \Gamma,\, \|\gamma(x) - 1\| \leq \rho\}$. -/
def BohrSet.toSet (B : BohrSet G) : Set G := AddChar.bohrSet B.freq B.radius

theorem BohrSet.toSet_def (B : BohrSet G) : B.toSet = AddChar.bohrSet B.freq B.radius := rfl

@[simp, grind =]
theorem BohrSet.mem_toSet_iff {B : BohrSet G} {x : G} :
    x ∈ B.toSet ↔ ∀ ψ ∈ B.freq, ‖ψ x - 1‖ ≤ B.radius := Iff.rfl

/-- Rank $\mathrm{rk}(B) = |\Gamma|$ of a Bohr set. -/
def BohrSet.rk (B : BohrSet G) : ℕ := #B.freq

theorem BohrSet.rk_def (B : BohrSet G) : B.rk = #B.freq := rfl

/-- Radius-narrowed Bohr set $B_\tau = \mathrm{Bohr}(\Gamma, \max(0, \tau \rho))$. -/
def BohrSet.narrow (B : BohrSet G) (τ : ℝ) : BohrSet G where
  freq := B.freq
  radius := max 0 (τ * B.radius)
  radius_nonneg := le_max_left 0 _

theorem BohrSet.narrow_def (B : BohrSet G) (τ : ℝ) :
    B.narrow τ = ⟨B.freq, max 0 (τ * B.radius), le_max_left 0 _⟩ := rfl

@[simp, grind =]
theorem BohrSet.narrow_freq (B : BohrSet G) (τ : ℝ) : (B.narrow τ).freq = B.freq := rfl

@[simp, grind =]
theorem BohrSet.narrow_rk (B : BohrSet G) (τ : ℝ) : (B.narrow τ).rk = B.rk := rfl

@[simp, grind =]
theorem BohrSet.narrow_radius_of_nonneg (B : BohrSet G) {τ : ℝ} (hτ : 0 ≤ τ) :
    (B.narrow τ).radius = τ * B.radius :=
  max_eq_right (mul_nonneg hτ B.radius_nonneg)

@[simp]
theorem BohrSet.narrow_one (B : BohrSet G) : B.narrow 1 = B := by ext <;> simp

theorem BohrSet.narrow_narrow (B : BohrSet G) {τ₁ τ₂ : ℝ} (h₁ : 0 ≤ τ₁) (h₂ : 0 ≤ τ₂) :
    (B.narrow τ₁).narrow τ₂ = B.narrow (τ₂ * τ₁) := by
  ext
  · rfl
  · simp [h₁, h₂, mul_nonneg h₂ h₁, mul_assoc]

/-- Sub-Bohr relation $B' \leq B$: `B.freq ⊆ B'.freq ∧ B'.radius ≤ B.radius`. -/
def SubBohrSet (B' B : BohrSet G) : Prop :=
  B.freq ⊆ B'.freq ∧ B'.radius ≤ B.radius

theorem subBohrSet_def (B' B : BohrSet G) :
    SubBohrSet B' B = (B.freq ⊆ B'.freq ∧ B'.radius ≤ B.radius) := rfl

instance : PartialOrder (BohrSet G) where
  le := SubBohrSet
  le_refl _ := ⟨Subset.rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₂₃.1.trans h₁₂.1, h₁₂.2.trans h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := BohrSet.ext (Subset.antisymm h₂₁.1 h₁₂.1) (le_antisymm h₁₂.2 h₂₁.2)

@[simp, grind =]
theorem BohrSet.le_iff {B' B : BohrSet G} :
    B' ≤ B ↔ B.freq ⊆ B'.freq ∧ B'.radius ≤ B.radius := Iff.rfl

theorem subBohrSet_iff_le {B' B : BohrSet G} : SubBohrSet B' B ↔ B' ≤ B := Iff.rfl

theorem BohrSet.narrow_le_self (B : BohrSet G) {τ : ℝ} (hτ : τ ≤ 1) : B.narrow τ ≤ B :=
  ⟨Subset.rfl, max_le B.radius_nonneg (by nlinarith [B.radius_nonneg])⟩

theorem BohrSet.narrow_mono (B : BohrSet G) {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) :
    B.narrow τ₁ ≤ B.narrow τ₂ :=
  ⟨Subset.rfl, max_le_max_left 0 (mul_le_mul_of_nonneg_right h B.radius_nonneg)⟩

end BohrSetDefs

section BohrSetFinset

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Underlying finite subset `AddChar.bohrFinset B.freq B.radius` on a finite abelian group. -/
noncomputable def BohrSet.toFinset (B : BohrSet G) : Finset G :=
  AddChar.bohrFinset B.freq B.radius

theorem BohrSet.toFinset_def (B : BohrSet G) :
    B.toFinset = AddChar.bohrFinset B.freq B.radius := rfl

@[simp, grind =]
theorem BohrSet.mem_toFinset_iff {B : BohrSet G} {x : G} :
    x ∈ B.toFinset ↔ ∀ ψ ∈ B.freq, ‖ψ x - 1‖ ≤ B.radius :=
  AddChar.mem_bohrFinset_iff

@[simp]
theorem BohrSet.coe_toFinset (B : BohrSet G) : (B.toFinset : Set G) = B.toSet :=
  AddChar.coe_bohrFinset B.freq B.radius

theorem BohrSet.zero_mem_toFinset (B : BohrSet G) : 0 ∈ B.toFinset :=
  AddChar.zero_mem_bohrFinset B.radius_nonneg

theorem BohrSet.toFinset_nonempty (B : BohrSet G) : B.toFinset.Nonempty :=
  ⟨0, B.zero_mem_toFinset⟩

theorem BohrSet.card_toFinset_pos (B : BohrSet G) : 0 < #B.toFinset :=
  B.toFinset_nonempty.card_pos

theorem BohrSet.toFinset_mono {B' B : BohrSet G} (h : B' ≤ B) : B'.toFinset ⊆ B.toFinset :=
  AddChar.bohrFinset_mono h.1 h.2

@[simp]
theorem BohrSet.neg_toFinset [DecidableEq G] (B : BohrSet G) : -B.toFinset = B.toFinset :=
  AddChar.neg_bohrFinset B.freq B.radius

theorem BohrSet.add_narrow_toFinset_subset [DecidableEq G] (B : BohrSet G) {τ₁ τ₂ : ℝ}
    (h₁ : 0 ≤ τ₁) (h₂ : 0 ≤ τ₂) :
    (B.narrow τ₁).toFinset + (B.narrow τ₂).toFinset ⊆ (B.narrow (τ₁ + τ₂)).toFinset := by
  intro x hx
  have hsub := AddChar.add_bohrFinset_subset B.freq (τ₁ * B.radius) (τ₂ * B.radius)
  have hx' : x ∈ AddChar.bohrFinset B.freq (τ₁ * B.radius) +
      AddChar.bohrFinset B.freq (τ₂ * B.radius) := by
    simpa [BohrSet.toFinset, h₁, h₂] using hx
  have hmem := hsub hx'
  rw [← add_mul] at hmem
  simpa [BohrSet.toFinset, add_nonneg h₁ h₂] using hmem

theorem BohrSet.add_narrow_self_toFinset_subset [DecidableEq G] (B : BohrSet G) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    B.toFinset + (B.narrow τ).toFinset ⊆ (B.narrow (1 + τ)).toFinset := by
  have h := B.add_narrow_toFinset_subset zero_le_one hτ
  rwa [B.narrow_one] at h

end BohrSetFinset

/-! ### Size Estimates for Bohr Sets (Lemma 4.2) -/

private lemma cexp_arg_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul] at h

private lemma norm_cexp_I_mul_sub_one_sq (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, ← Complex.sq_norm,
    Complex.norm_exp_ofReal_mul_I]
  simp only [map_one, mul_one, Complex.exp_ofReal_mul_I_re]
  have h1 := Real.cos_two_mul (θ / 2)
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  have h3 : 2 * (θ / 2) = θ := by ring
  rw [h3] at h1
  linarith

private lemma norm_cexp_I_mul_sub_one_le_abs (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [norm_cexp_I_mul_sub_one_sq, sq_abs]
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (θ / 2)), abs_nonneg (θ / 2)])
        Real.abs_sin_le_abs
    linarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

private lemma norm_sub_one_le_abs_arg_sub {z₁ z₂ : ℂ} (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1) :
    ‖z₁ * star z₂ - 1‖ ≤ |z₁.arg - z₂.arg| := by
  have hprod : z₁ * star z₂ = Complex.exp (((z₁.arg - z₂.arg : ℝ) : ℂ) * Complex.I) := by
    calc
      z₁ * star z₂ = Complex.exp ((z₁.arg : ℂ) * Complex.I) *
          (starRingEnd ℂ) (Complex.exp ((z₂.arg : ℂ) * Complex.I)) := by
        rw [cexp_arg_of_norm_one h₁, cexp_arg_of_norm_one h₂, RCLike.star_def]
      _ = Complex.exp (((z₁.arg - z₂.arg : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
        congr 1; push_cast; ring
  rw [hprod]
  exact norm_cexp_I_mul_sub_one_le_abs (z₁.arg - z₂.arg)

private lemma abs_arg_le_pi_div_two_mul_norm_sub_one {z : ℂ} (hz : ‖z‖ = 1) :
    |z.arg| ≤ (Real.pi / 2) * ‖z - 1‖ := by
  have harg := Complex.arg_mem_Ioc z
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhalf : |z.arg / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨harg.1.le, harg.2⟩) (by norm_num)
  have hjordan : (2 / Real.pi) * |z.arg / 2| ≤ |Real.sin (z.arg / 2)| := by
    rcases le_total 0 (z.arg / 2) with hpos | hneg
    · rw [abs_of_nonneg hpos,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos (by linarith [harg.2]))]
      exact Real.mul_le_sin hpos (by rwa [abs_of_nonneg hpos] at hhalf)
    · have hpos : 0 ≤ -(z.arg / 2) := neg_nonneg.mpr hneg
      have h1 := Real.mul_le_sin hpos (by rwa [abs_of_nonpos hneg] at hhalf)
      rw [Real.sin_neg] at h1
      rw [abs_of_nonpos hneg,
        abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hneg (by linarith [harg.1]))]
      exact h1
  have hsin_bound : 2 * |Real.sin (z.arg / 2)| ≤ ‖z - 1‖ := by
    have hsq : (2 * |Real.sin (z.arg / 2)|) ^ 2 ≤ ‖z - 1‖ ^ 2 := by
      conv_rhs => rw [← cexp_arg_of_norm_one hz]
      rw [norm_cexp_I_mul_sub_one_sq, mul_pow, sq_abs]
      linarith
    nlinarith [abs_nonneg (Real.sin (z.arg / 2)), norm_nonneg (z - 1)]
  have h2 : |z.arg| = 2 * |z.arg / 2| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  rw [h2]
  calc
    2 * |z.arg / 2| = (Real.pi / 2) * (2 * ((2 / Real.pi) * |z.arg / 2|)) := by field_simp
    _ ≤ (Real.pi / 2) * (2 * |Real.sin (z.arg / 2)|) := by gcongr
    _ ≤ (Real.pi / 2) * ‖z - 1‖ := by gcongr

private noncomputable def torusBall1D (c ρ : ℝ) : Set ℝ :=
  if c ≤ -Real.pi + ρ / 2 then
    Set.Ioc (-Real.pi) (c + ρ / 2) ∪ Set.Icc (c + 2 * Real.pi - ρ / 2) Real.pi
  else if Real.pi - ρ / 2 < c then
    Set.Ioc (-Real.pi) (c - 2 * Real.pi + ρ / 2) ∪ Set.Icc (c - ρ / 2) Real.pi
  else
    Set.Icc (c - ρ / 2) (c + ρ / 2)

private lemma measurableSet_torusBall1D (c ρ : ℝ) : MeasurableSet (torusBall1D c ρ) := by
  unfold torusBall1D; split_ifs <;> measurability

private lemma torusBall1D_subset_Ioc {c ρ : ℝ} (hc : c ∈ Set.Ioc (-Real.pi) Real.pi)
    (_hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) : torusBall1D c ρ ⊆ Set.Ioc (-Real.pi) Real.pi := by
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  unfold torusBall1D
  split_ifs with h1 h2
  · exact Set.union_subset (Set.Ioc_subset_Ioc_right (by linarith [hc.2]))
      (Set.Icc_subset_Ioc_left (by linarith [hc.1]))
  · exact Set.union_subset (Set.Ioc_subset_Ioc_right (by linarith [hc.2]))
      (Set.Icc_subset_Ioc_left (by linarith [hc.1]))
  · push Not at h1 h2
    exact (Set.Icc_subset_Ioc_left (by linarith)).trans (Set.Ioc_subset_Ioc_right (by linarith))

private lemma volume_torusBall1D {c ρ : ℝ} (hc : c ∈ Set.Ioc (-Real.pi) Real.pi)
    (_hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) :
    MeasureTheory.volume (torusBall1D c ρ) = ENNReal.ofReal ρ := by
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  unfold torusBall1D
  split_ifs with h1 h2
  · have hdisj : Disjoint (Set.Ioc (-Real.pi) (c + ρ / 2))
        (Set.Icc (c + 2 * Real.pi - ρ / 2) Real.pi) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.2, ht2.1]
    rw [MeasureTheory.measure_union hdisj measurableSet_Icc, Real.volume_Ioc, Real.volume_Icc,
      ← ENNReal.ofReal_add (by linarith [hc.1]) (by linarith [hc.2])]
    congr 1; ring
  · have hdisj : Disjoint (Set.Ioc (-Real.pi) (c - 2 * Real.pi + ρ / 2))
        (Set.Icc (c - ρ / 2) Real.pi) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.2, ht2.1]
    rw [MeasureTheory.measure_union hdisj measurableSet_Icc, Real.volume_Ioc, Real.volume_Icc,
      ← ENNReal.ofReal_add (by linarith [hc.1]) (by linarith [hc.2])]
    congr 1; ring
  · rw [Real.volume_Icc]; congr 1; ring

private lemma norm_sub_one_le_of_mem_torusBall1D {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1)
    {t ρ : ℝ} (ht₁ : t ∈ torusBall1D z₁.arg ρ) (ht₂ : t ∈ torusBall1D z₂.arg ρ) :
    ‖z₁ * star z₂ - 1‖ ≤ ρ := by
  have hclose : ∀ {c : ℝ}, c ∈ Set.Ioc (-Real.pi) Real.pi → t ∈ torusBall1D c ρ →
      ∃ k : ℤ, |t - c - k * (2 * Real.pi)| ≤ ρ / 2 := by
    intro c hc ht
    unfold torusBall1D at ht
    split_ifs at ht with h1 h2
    · rcases ht with h | h
      · exact ⟨0, by push_cast; rw [abs_le]; constructor <;> linarith [h.1, h.2]⟩
      · exact ⟨1, by push_cast; rw [abs_le]; constructor <;> linarith [h.1, h.2, hc.1]⟩
    · rcases ht with h | h
      · exact ⟨-1, by push_cast; rw [abs_le]; constructor <;> linarith [h.1, h.2, hc.2]⟩
      · exact ⟨0, by push_cast; rw [abs_le]; constructor <;> linarith [h.1, h.2]⟩
    · exact ⟨0, by push_cast; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]⟩
  obtain ⟨k₁, hk₁⟩ := hclose (Complex.arg_mem_Ioc z₁) ht₁
  obtain ⟨k₂, hk₂⟩ := hclose (Complex.arg_mem_Ioc z₂) ht₂
  set θ := z₁.arg - z₂.arg + ((k₁ - k₂ : ℤ) : ℝ) * (2 * Real.pi)
  have hθ_abs : |θ| ≤ ρ := by
    have hdiff : θ = (t - z₂.arg - (k₂ : ℝ) * (2 * Real.pi)) -
        (t - z₁.arg - (k₁ : ℝ) * (2 * Real.pi)) := by dsimp [θ]; push_cast; ring
    rw [hdiff]
    exact (abs_sub _ _).trans (by linarith)
  have hprod : z₁ * star z₂ = Complex.exp ((θ : ℂ) * Complex.I) := by
    calc
      z₁ * star z₂ = Complex.exp ((z₁.arg : ℂ) * Complex.I) *
          (starRingEnd ℂ) (Complex.exp ((z₂.arg : ℂ) * Complex.I)) := by
        rw [cexp_arg_of_norm_one hz₁, cexp_arg_of_norm_one hz₂, RCLike.star_def]
      _ = Complex.exp ((θ : ℂ) * Complex.I + ((k₂ - k₁ : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
        congr 1; dsimp [θ]; push_cast; ring
      _ = Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hprod]
  exact (norm_cexp_I_mul_sub_one_le_abs θ).trans hθ_abs

private noncomputable def intervalBin (a b : ℝ) (K : ℕ) (hK : 0 < K) (t : ℝ) : Fin K :=
  ⟨min (K - 1) ⌊(t - a) * (K : ℝ) / (b - a)⌋₊,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hK Nat.zero_lt_one)⟩

private lemma abs_sub_le_of_intervalBin_eq {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b)
    (heq : intervalBin a b K hK t₁ = intervalBin a b K hK t₂) :
    |t₁ - t₂| ≤ (b - a) / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hba : 0 < b - a := sub_pos.mpr hab
  set i := (intervalBin a b K hK t₁).1
  have hbin : ∀ t ∈ Set.Icc a b, (intervalBin a b K hK t).1 = i →
      (i : ℝ) ≤ (t - a) * K / (b - a) ∧ (t - a) * K / (b - a) ≤ (i : ℝ) + 1 := by
    intro t ht hti
    have hnn : 0 ≤ (t - a) * K / (b - a) := by
      have : 0 ≤ t - a := sub_nonneg.mpr ht.1
      positivity
    have htop : (t - a) * K / (b - a) ≤ K := by
      have : t - a ≤ b - a := sub_le_sub_right ht.2 a
      rw [div_le_iff₀ hba]; nlinarith
    dsimp [intervalBin] at hti
    set n := ⌊(t - a) * (K : ℝ) / (b - a)⌋₊
    rcases le_total (K - 1) n with hkn | hnk
    · have hi_eq : K - 1 = i := by simpa [min_eq_left hkn] using hti
      have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK, Nat.cast_one]
      refine ⟨?_, by rw [← hi_eq, hcast]; linarith⟩
      have hle : ((K - 1 : ℕ) : ℝ) ≤ (t - a) * K / (b - a) :=
        (Nat.cast_le.mpr hkn).trans (Nat.floor_le hnn)
      rwa [hi_eq] at hle
    · have hi_eq : n = i := by simpa [min_eq_right hnk] using hti
      rw [← hi_eq]; exact ⟨Nat.floor_le hnn, (Nat.lt_floor_add_one _).le⟩
  obtain ⟨hl₁, hu₁⟩ := hbin t₁ ht₁ rfl
  obtain ⟨hl₂, hu₂⟩ := hbin t₂ ht₂ (congr_arg Fin.val heq.symm)
  have hdiff : |(t₁ - t₂) * K / (b - a)| ≤ 1 := by
    have heq' : (t₁ - t₂) * K / (b - a) =
        (t₁ - a) * K / (b - a) - (t₂ - a) * K / (b - a) := by ring
    rw [heq']; exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_div, abs_mul, abs_of_pos hKpos, abs_of_pos hba, div_le_one hba] at hdiff
  rwa [le_div_iff₀ hKpos]

private lemma card_le_ceil_pi_div_pow_mul_card_narrow {G : Type*} [AddCommGroup G] [Fintype G]
    (B : BohrSet G) {τ : ℝ} (hτpos : 0 < τ) :
    (#B.toFinset : ℝ) ≤ (⌈Real.pi / τ⌉₊ : ℝ) ^ B.rk * #(B.narrow τ).toFinset := by
  classical
  rcases eq_or_lt_of_le B.radius_nonneg with hρ0 | hρpos
  · have heq : B.narrow τ = B := by
      ext
      · rfl
      · simp [BohrSet.narrow, ← hρ0]
    rw [heq]
    have hceil_pos : 1 ≤ ⌈Real.pi / τ⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hpow_ge : (1 : ℝ) ≤ (⌈Real.pi / τ⌉₊ : ℝ) ^ B.rk :=
      one_le_pow₀ (by exact_mod_cast hceil_pos)
    nlinarith [Nat.cast_nonneg (α := ℝ) #B.toFinset]
  · set K : ℕ := ⌈Real.pi / τ⌉₊
    have hK_ge : Real.pi / τ ≤ K := Nat.le_ceil _
    have hK_pos : 0 < K := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hK_ge)
    have hKpos_r : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
    set L : ℝ := (Real.pi / 2) * B.radius
    have hLpos : 0 < L := by positivity
    let f : G → (B.freq → Fin K) := fun x ψ ↦ intervalBin (-L) L K hK_pos (ψ.1 x).arg
    have hfiber : ∀ c : B.freq → Fin K,
        #{x ∈ B.toFinset | f x = c} ≤ #(B.narrow τ).toFinset := by
      intro c
      rcases ({x ∈ B.toFinset | f x = c} : Finset G).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
      · simp [hemp]
      · have hx₀_mem : x₀ ∈ B.toFinset := (mem_filter.mp hx₀).1
        have hx₀_eq : f x₀ = c := (mem_filter.mp hx₀).2
        refine card_le_card_of_injOn (fun x ↦ x - x₀) (fun x hx ↦ ?_)
          (fun x₁ _ x₂ _ hsub ↦ sub_left_injective hsub)
        simp only [mem_coe, mem_filter, BohrSet.mem_toFinset_iff, BohrSet.narrow_freq,
          BohrSet.narrow_radius_of_nonneg B hτpos.le] at hx hx₀_mem ⊢
        intro ψ hψ
        have harg_mem : ∀ y ∈ B.toFinset, (ψ y).arg ∈ Set.Icc (-L) L := fun y hy ↦ abs_le.mp
          ((abs_arg_le_pi_div_two_mul_norm_sub_one (ψ.norm_apply y)).trans
            (mul_le_mul_of_nonneg_left ((BohrSet.mem_toFinset_iff.mp hy) ψ hψ) (by positivity)))
        have hdiff := abs_sub_le_of_intervalBin_eq (by linarith) hK_pos
          (harg_mem x (BohrSet.mem_toFinset_iff.mpr hx.1))
          (harg_mem x₀ (BohrSet.mem_toFinset_iff.mpr hx₀_mem))
          (congr_fun (hx.2.trans hx₀_eq.symm) ⟨ψ, hψ⟩)
        have hsub_eq : ψ (x - x₀) = ψ x * star (ψ x₀) := by
          rw [sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_neg_eq_conj, RCLike.star_def]
        rw [hsub_eq]
        refine (norm_sub_one_le_abs_arg_sub (ψ.norm_apply _) (ψ.norm_apply _)).trans
          (hdiff.trans ?_)
        have hnum : L - -L = Real.pi * B.radius := by dsimp [L]; ring
        rw [hnum, div_le_iff₀ hKpos_r]
        have h1 : Real.pi ≤ τ * K := (div_le_iff₀' hτpos).mp hK_ge
        nlinarith [B.radius_nonneg]
    have hnat : #B.toFinset ≤ K ^ B.rk * #(B.narrow τ).toFinset := by
      rw [card_eq_sum_card_fiberwise (f := f) (s := B.toFinset) (t := univ)
        (fun _ _ ↦ mem_univ _)]
      exact (sum_le_sum fun c _ ↦ hfiber c).trans_eq (by simp [BohrSet.rk])
    exact_mod_cast hnat

private lemma card_narrow_ge_uncond {G : Type*} [AddCommGroup G] [Fintype G]
    (B : BohrSet G) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (τ / 2) ^ (3 * B.rk) * (#B.toFinset : ℝ) ≤ #(B.narrow τ).toFinset := by
  classical
  rcases eq_or_lt_of_le hτ.1 with rfl | hτpos
  · rcases Nat.eq_zero_or_pos B.rk with hrk0 | hrkpos
    · have hfreq : B.freq = ∅ := Finset.card_eq_zero.mp hrk0
      have hb : B.toFinset = univ := by ext x; simp [BohrSet.toFinset, hfreq]
      have hn : (B.narrow 0).toFinset = univ := by ext x; simp [BohrSet.toFinset, hfreq]
      simp [hrk0, hb, hn]
    · simp [zero_div, zero_pow (by omega : 3 * B.rk ≠ 0)]
  · set K : ℕ := ⌈Real.pi / τ⌉₊
    have hK_ge : Real.pi / τ ≤ K := Nat.le_ceil _
    have hK_pos : 0 < K := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hK_ge)
    have hKpos_r : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
    have hK_lt : (K : ℝ) < Real.pi / τ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hcard_le : (#B.toFinset : ℝ) ≤ (K : ℝ) ^ B.rk * #(B.narrow τ).toFinset :=
      card_le_ceil_pi_div_pow_mul_card_narrow B hτpos
    have hK_cubed : (K : ℝ) ≤ (2 / τ) ^ 3 := by
      have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
      have h1 : (K : ℝ) ≤ 8 / τ := by
        have : (K : ℝ) ≤ (Real.pi + 1) / τ := by
          rw [le_div_iff₀ hτpos]
          have hmul := (mul_lt_mul_of_pos_right hK_lt hτpos).le
          rw [add_mul, div_mul_cancel₀ _ hτpos.ne', one_mul] at hmul
          linarith [hτ.2]
        exact this.trans (div_le_div_of_nonneg_right (by linarith) hτpos.le)
      have hτ_cubed : τ ^ 3 ≤ τ := by
        have hsq : τ ^ 2 ≤ τ := by nlinarith [hτ.1, hτ.2]
        nlinarith [hτ.1, hτ.2]
      calc
        (K : ℝ) ≤ 8 / τ := h1
        _ ≤ 8 / τ ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hτ_cubed
        _ = (2 / τ) ^ 3 := by ring
    have hpow_le : (K : ℝ) ^ B.rk ≤ (2 / τ) ^ (3 * B.rk) := by
      rw [pow_mul]; exact pow_le_pow_left₀ hKpos_r.le hK_cubed B.rk
    have h1 : (#B.toFinset : ℝ) ≤ (2 / τ) ^ (3 * B.rk) * #(B.narrow τ).toFinset :=
      hcard_le.trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _))
    have hinv : (τ / 2) ^ (3 * B.rk) * (2 / τ) ^ (3 * B.rk) = 1 := by
      rw [← mul_pow, show τ / 2 * (2 / τ) = 1 by field_simp, one_pow]
    calc
      (τ / 2) ^ (3 * B.rk) * (#B.toFinset : ℝ)
        ≤ (τ / 2) ^ (3 * B.rk) * ((2 / τ) ^ (3 * B.rk) * #(B.narrow τ).toFinset) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = #(B.narrow τ).toFinset := by rw [← mul_assoc, hinv, one_mul]

section SizeEstimates

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Lemma 4.2(i)** (`\label{lemma:bohrDilateGrowth}`): a Bohr set $B$ of rank $d$ and radius
$\rho \leq 2$ satisfies $|B| \geq (\rho / 2\pi)^d |G|$. -/
theorem BohrSet.card_ge_radius_div_two_pi_pow (B : BohrSet G) (hρ : B.radius ≤ 2) :
    (B.radius / (2 * Real.pi)) ^ B.rk * (Fintype.card G : ℝ) ≤ #B.toFinset := by
  classical
  rcases eq_or_lt_of_le B.radius_nonneg with hρ0 | hρpos
  · rcases Nat.eq_zero_or_pos B.rk with hrk0 | hrkpos
    · have hfreq : B.freq = ∅ := Finset.card_eq_zero.mp hrk0
      have huniv : B.toFinset = univ := by ext x; simp [BohrSet.toFinset, hfreq]
      simp [← hρ0, hrk0, huniv]
    · rw [← hρ0, zero_div, zero_pow hrkpos.ne', zero_mul]; exact Nat.cast_nonneg _
  · let Q : Set (B.freq → ℝ) := Set.univ.pi fun _ ↦ Set.Ioc (-Real.pi) Real.pi
    let U : G → Set (B.freq → ℝ) := fun x ↦
      Set.univ.pi fun ψ ↦ torusBall1D (ψ.1 x).arg B.radius
    have hU_sub : ∀ x : G, U x ⊆ Q := fun x ↦
      Set.pi_mono fun ψ _ ↦ torusBall1D_subset_Ioc (Complex.arg_mem_Ioc _) hρpos hρ
    have hU_meas : ∀ x : G, MeasurableSet (U x) := fun x ↦
      MeasurableSet.univ_pi fun ψ ↦ measurableSet_torusBall1D _ _
    have hU_vol : ∀ x : G, MeasureTheory.volume (U x) = ENNReal.ofReal (B.radius ^ B.rk) := by
      intro x
      rw [MeasureTheory.volume_pi_pi]
      simp only [volume_torusBall1D (Complex.arg_mem_Ioc _) hρpos hρ, Finset.prod_const,
        Finset.card_univ, Fintype.card_coe, ← ENNReal.ofReal_pow B.radius_nonneg]
      rfl
    have hQ_vol : MeasureTheory.volume Q = ENNReal.ofReal ((2 * Real.pi) ^ B.rk) := by
      rw [MeasureTheory.volume_pi_pi, Real.volume_Ioc]
      simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * Real.pi)]
      rfl
    have hfiber : ∀ α : B.freq → ℝ, (#(univ.filter fun x : G ↦ α ∈ U x) : ℝ) ≤ #B.toFinset := by
      intro α
      rcases (univ.filter fun x : G ↦ α ∈ U x).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
      · simp [hemp]
      · have hx₀' : α ∈ U x₀ := (mem_filter.mp hx₀).2
        suffices hcard : #{x : G | α ∈ U x} ≤ #B.toFinset by exact_mod_cast hcard
        refine card_le_card_of_injOn (fun x ↦ x - x₀) (fun x hx ↦ ?_)
          (fun x₁ _ x₂ _ hsub ↦ sub_left_injective hsub)
        simp only [mem_coe, mem_filter, mem_univ, true_and, BohrSet.mem_toFinset_iff] at hx ⊢
        intro ψ hψ
        have hsub_eq : ψ (x - x₀) = ψ x * star (ψ x₀) := by
          rw [sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_neg_eq_conj, RCLike.star_def]
        rw [hsub_eq]
        exact norm_sub_one_le_of_mem_torusBall1D (ψ.norm_apply _) (ψ.norm_apply _)
          (hx ⟨ψ, hψ⟩ trivial) (hx₀' ⟨ψ, hψ⟩ trivial)
    have hlint : ∑ x : G, MeasureTheory.volume (U x) ≤
        ENNReal.ofReal (#B.toFinset : ℝ) * MeasureTheory.volume Q := by
      have hind : ∀ α ∈ Q,
          (∑ x : G, (U x).indicator (1 : (B.freq → ℝ) → ENNReal) α) ≤
            ENNReal.ofReal (#B.toFinset : ℝ) := by
        intro α _
        have hsum_eq : (∑ x : G, (U x).indicator (1 : (B.freq → ℝ) → ENNReal) α) =
            (#(univ.filter fun x : G ↦ α ∈ U x) : ENNReal) := by simp [Set.indicator_apply]
        rw [hsum_eq, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (hfiber α)
      have hsum_int : ∀ s : Finset G,
          ∑ x ∈ s, ∫⁻ α in Q, (U x).indicator (1 : (B.freq → ℝ) → ENNReal) α =
            ∫⁻ α in Q, ∑ x ∈ s, (U x).indicator (1 : (B.freq → ℝ) → ENNReal) α := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, ih]
          have h1 := MeasureTheory.lintegral_add_left (μ := MeasureTheory.volume.restrict Q)
            ((measurable_const : Measurable (fun _ : B.freq → ℝ ↦ (1 : ENNReal))).indicator
              (hU_meas a))
            (fun α ↦ ∑ x ∈ s, (U x).indicator (1 : (B.freq → ℝ) → ENNReal) α)
          simp only [Finset.sum_insert ha]
          exact h1.symm
      calc
        ∑ x : G, MeasureTheory.volume (U x)
          = ∑ x : G, ∫⁻ α in Q, (U x).indicator (1 : (B.freq → ℝ) → ENNReal) α := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [MeasureTheory.lintegral_indicator (hU_meas x)]
            simp only [Pi.one_apply]
            rw [MeasureTheory.setLIntegral_const (U x) (1 : ENNReal),
              MeasureTheory.Measure.restrict_apply (hU_meas x),
              Set.inter_eq_left.mpr (hU_sub x), one_mul]
        _ = ∫⁻ α in Q, ∑ x : G, (U x).indicator (1 : (B.freq → ℝ) → ENNReal) α := hsum_int univ
        _ ≤ ∫⁻ _ in Q, ENNReal.ofReal (#B.toFinset : ℝ) :=
            MeasureTheory.setLIntegral_mono' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hind
        _ = ENNReal.ofReal (#B.toFinset : ℝ) * MeasureTheory.volume Q :=
            MeasureTheory.setLIntegral_const Q (ENNReal.ofReal (#B.toFinset : ℝ))
    simp only [hU_vol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hQ_vol] at hlint
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlint
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

/-- **Lemma 4.2(ii)** (`\label{lemma:bohrDilateGrowth}`): for a Bohr set $B$ of rank $d$ and
radius $\rho \leq 2$, and for $\tau \in [0, 1]$, $|B_\tau| \geq (\tau / 2)^{3d} |B|$. -/
theorem BohrSet.card_narrow_ge (B : BohrSet G) (_hρ : B.radius ≤ 2)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (τ / 2) ^ (3 * B.rk) * (#B.toFinset : ℝ) ≤ #(B.narrow τ).toFinset :=
  card_narrow_ge_uncond B hτ

end SizeEstimates

/-! ### Regular Bohr Sets and Existence of Regular Narrowings (Definition 4.3 & Lemma 4.4) -/

section Regularity

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Definition 4.3**: a Bohr set $B$ of rank $d$ is *regular* if
$(1 - 12 d |\tau|) |B| \leq |B_{1+\tau}| \leq (1 + 12 d |\tau|) |B|$
whenever $12 d |\tau| \leq 1$. -/
def BohrSet.IsRegular (B : BohrSet G) : Prop :=
  ∀ τ : ℝ, 12 * (B.rk : ℝ) * |τ| ≤ 1 →
    (1 - 12 * (B.rk : ℝ) * |τ|) * (#B.toFinset : ℝ) ≤ #(B.narrow (1 + τ)).toFinset ∧
      (#(B.narrow (1 + τ)).toFinset : ℝ) ≤ (1 + 12 * (B.rk : ℝ) * |τ|) * (#B.toFinset : ℝ)

theorem BohrSet.isRegular_def (B : BohrSet G) :
    B.IsRegular = ∀ τ : ℝ, 12 * (B.rk : ℝ) * |τ| ≤ 1 →
      (1 - 12 * (B.rk : ℝ) * |τ|) * (#B.toFinset : ℝ) ≤ #(B.narrow (1 + τ)).toFinset ∧
        (#(B.narrow (1 + τ)).toFinset : ℝ) ≤ (1 + 12 * (B.rk : ℝ) * |τ|) * (#B.toFinset : ℝ) :=
  rfl

theorem BohrSet.isRegular_of_rk_eq_zero {B : BohrSet G} (h : B.rk = 0) : B.IsRegular := by
  intro τ _
  have hfreq : B.freq = ∅ := Finset.card_eq_zero.mp h
  have hb : B.toFinset = univ := by ext x; simp [BohrSet.toFinset, hfreq]
  have hn : (B.narrow (1 + τ)).toFinset = univ := by ext x; simp [BohrSet.toFinset, hfreq]
  simp [h, hb, hn]

theorem BohrSet.IsRegular.card_narrow_div_ge {B : BohrSet G} (hB : B.IsRegular)
    {τ : ℝ} (hτ : 12 * (B.rk : ℝ) * |τ| ≤ 1) :
    1 - 12 * (B.rk : ℝ) * |τ| ≤ (#(B.narrow (1 + τ)).toFinset : ℝ) / #B.toFinset := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr B.card_toFinset_pos)]; exact (hB τ hτ).1

theorem BohrSet.IsRegular.card_narrow_div_le {B : BohrSet G} (hB : B.IsRegular)
    {τ : ℝ} (hτ : 12 * (B.rk : ℝ) * |τ| ≤ 1) :
    (#(B.narrow (1 + τ)).toFinset : ℝ) / #B.toFinset ≤ 1 + 12 * (B.rk : ℝ) * |τ| := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr B.card_toFinset_pos)]; exact (hB τ hτ).2

theorem BohrSet.isRegular_iff_div (B : BohrSet G) :
    B.IsRegular ↔ ∀ τ : ℝ, 12 * (B.rk : ℝ) * |τ| ≤ 1 →
      1 - 12 * (B.rk : ℝ) * |τ| ≤ (#(B.narrow (1 + τ)).toFinset : ℝ) / #B.toFinset ∧
        (#(B.narrow (1 + τ)).toFinset : ℝ) / #B.toFinset ≤ 1 + 12 * (B.rk : ℝ) * |τ| := by
  have hpos : (0 : ℝ) < #B.toFinset := Nat.cast_pos.mpr B.card_toFinset_pos
  exact forall₂_congr fun τ _ ↦ by rw [le_div_iff₀ hpos, div_le_iff₀ hpos]

/-- Lower cardinality bound $|B_{1-\tau}| \geq (1 - 12\,\mathrm{rk}(B)\,\tau)|B|$ for a regular
Bohr set $B$ and $0 \leq \tau \leq 1 / (12\,\mathrm{rk}(B))$. -/
theorem BohrSet.IsRegular.card_narrow_one_sub_ge {B : BohrSet G} (hB : B.IsRegular)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτ_le : 12 * (B.rk : ℝ) * τ ≤ 1) :
    (1 - 12 * (B.rk : ℝ) * τ) * (#B.toFinset : ℝ) ≤ #(B.narrow (1 - τ)).toFinset := by
  have h1 := (hB (-τ) (by rwa [abs_neg, abs_of_nonneg hτ])).1
  rwa [abs_neg, abs_of_nonneg hτ, ← sub_eq_add_neg] at h1

/-- Upper cardinality bound $|B_{1+\tau}| \leq (1 + 12\,\mathrm{rk}(B)\,\tau)|B|$ for a regular
Bohr set $B$ and $0 \leq \tau \leq 1 / (12\,\mathrm{rk}(B))$. -/
theorem BohrSet.IsRegular.card_narrow_one_add_le {B : BohrSet G} (hB : B.IsRegular)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτ_le : 12 * (B.rk : ℝ) * τ ≤ 1) :
    (#(B.narrow (1 + τ)).toFinset : ℝ) ≤ (1 + 12 * (B.rk : ℝ) * τ) * (#B.toFinset : ℝ) := by
  have h1 := (hB τ (by rwa [abs_of_nonneg hτ])).2
  rwa [abs_of_nonneg hτ] at h1

/-- Sumset doubling bound $|B + B_\tau| \leq 2|B|$ for a regular Bohr set $B$ and
$0 \leq \tau \leq 1 / (12\,\mathrm{rk}(B))$. -/
theorem BohrSet.IsRegular.card_add_narrow_le_two_mul [DecidableEq G] {B : BohrSet G}
    (hB : B.IsRegular) {τ : ℝ} (hτ : 0 ≤ τ) (hτ_le : 12 * (B.rk : ℝ) * τ ≤ 1) :
    #(B.toFinset + (B.narrow τ).toFinset) ≤ 2 * #B.toFinset := by
  have hsub : (#(B.toFinset + (B.narrow τ).toFinset) : ℝ) ≤ #(B.narrow (1 + τ)).toFinset :=
    Nat.cast_le.mpr (card_le_card (B.add_narrow_self_toFinset_subset hτ))
  have hreg := hB.card_narrow_one_add_le hτ hτ_le
  have htwo : (1 + 12 * (B.rk : ℝ) * τ) * (#B.toFinset : ℝ) ≤ 2 * #B.toFinset := by
    nlinarith [Nat.cast_nonneg (α := ℝ) #B.toFinset]
  exact_mod_cast hsub.trans (hreg.trans htwo)

end Regularity

private def sumIntervalLen (L : List (ℝ × ℝ)) : ℝ :=
  (L.map fun p ↦ p.2 - p.1).sum

private lemma greedyTwoLists (b : ℝ) :
    ∀ (n : ℕ) (S : Finset (ℝ × ℝ)) (a : ℝ), #S ≤ n →
      (∀ p ∈ S, p.1 < p.2) →
      (∀ x ∈ Set.Icc a b, ∃ p ∈ S, p.1 < x ∧ x < p.2) →
      ∃ L₁ L₂ : List (ℝ × ℝ),
        (∀ p ∈ L₁, p ∈ S ∧ p.1 < p.2) ∧ L₁.Pairwise (fun p q ↦ p.2 ≤ q.1) ∧
        (∀ p ∈ L₂, p ∈ S ∧ p.1 < p.2) ∧ L₂.Pairwise (fun p q ↦ p.2 ≤ q.1) ∧
        (∀ p ∈ L₂, a ≤ p.1) ∧
        b - a ≤ sumIntervalLen L₁ + sumIntervalLen L₂
  | 0, S, a, hn, _, hcov => by
    have hemp : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    rcases le_or_gt b a with hba | hab
    · exact ⟨[], [], by simp, List.Pairwise.nil, by simp, List.Pairwise.nil, by simp,
        by simp [sumIntervalLen]; linarith⟩
    · exfalso; obtain ⟨p, hp, _⟩ := hcov a ⟨le_rfl, hab.le⟩; simp [hemp] at hp
  | n + 1, S, a, hn, hlt, hcov => by
    rcases le_or_gt b a with hba | hab
    · exact ⟨[], [], by simp, List.Pairwise.nil, by simp, List.Pairwise.nil, by simp,
        by simp [sumIntervalLen]; linarith⟩
    · let Sa := S.filter fun p ↦ p.1 < a
      have hSa_ne : Sa.Nonempty := by
        obtain ⟨p, hpS, hp1, _⟩ := hcov a ⟨le_rfl, hab.le⟩
        exact ⟨p, mem_filter.mpr ⟨hpS, hp1⟩⟩
      obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := exists_max_image Sa Prod.snd hSa_ne
      have hp₀S : p₀ ∈ S := (mem_filter.mp hp₀_mem).1
      have hp₀1 : p₀.1 < a := (mem_filter.mp hp₀_mem).2
      have hp₀12 : p₀.1 < p₀.2 := hlt p₀ hp₀S
      have ha_lt_p₀2 : a < p₀.2 := by
        obtain ⟨q, hqS, hq1, hq2⟩ := hcov a ⟨le_rfl, hab.le⟩
        exact lt_of_lt_of_le hq2 (hp₀_max q (mem_filter.mpr ⟨hqS, hq1⟩))
      rcases le_or_gt b p₀.2 with hbp₀ | hp₀b
      · exact ⟨[p₀], [], by simp [hp₀S, hp₀12], List.pairwise_singleton _ _,
          by simp, List.Pairwise.nil, by simp, by simp [sumIntervalLen]; linarith⟩
      · let Sb := S.filter fun p ↦ p.1 < p₀.2
        have hSb_ne : Sb.Nonempty := by
          obtain ⟨p, hpS, hp1, _⟩ := hcov p₀.2 ⟨by linarith, hp₀b.le⟩
          exact ⟨p, mem_filter.mpr ⟨hpS, hp1⟩⟩
        obtain ⟨p₁, hp₁_mem, hp₁_max⟩ := exists_max_image Sb Prod.snd hSb_ne
        have hp₁S : p₁ ∈ S := (mem_filter.mp hp₁_mem).1
        have hp₁1 : p₁.1 < p₀.2 := (mem_filter.mp hp₁_mem).2
        have hp₁12 : p₁.1 < p₁.2 := hlt p₁ hp₁S
        have hp₀2_lt : p₀.2 < p₁.2 := by
          obtain ⟨q, hqS, hq1, hq2⟩ := hcov p₀.2 ⟨by linarith, hp₀b.le⟩
          exact lt_of_lt_of_le hq2 (hp₁_max q (mem_filter.mpr ⟨hqS, hq1⟩))
        have ha_le_p₁1 : a ≤ p₁.1 := by
          by_contra hlt_a
          push Not at hlt_a
          have := hp₀_max p₁ (mem_filter.mpr ⟨hp₁S, hlt_a⟩)
          linarith
        rcases le_or_gt b p₁.2 with hbp₁ | hp₁b
        · exact ⟨[p₀], [p₁], by simp [hp₀S, hp₀12], List.pairwise_singleton _ _,
            by simp [hp₁S, hp₁12], List.pairwise_singleton _ _, by simp [ha_le_p₁1],
            by simp [sumIntervalLen]; linarith⟩
        · let S' := S.filter fun q ↦ p₁.2 < q.2
          have hS'_sub : S' ⊆ S := filter_subset _ _
          have hS'_lt : #S' ≤ n := by
            have hp₁_not : p₁ ∉ S' := by simp [S']
            have hss : S' ⊂ S := ⟨hS'_sub, fun hsub ↦ hp₁_not (hsub hp₁S)⟩
            exact Nat.lt_succ_iff.mp ((card_lt_card hss).trans_le hn)
          have hcov' : ∀ x ∈ Set.Icc p₁.2 b, ∃ q ∈ S', q.1 < x ∧ x < q.2 := by
            intro x hx
            obtain ⟨q, hqS, hq1, hq2⟩ := hcov x ⟨by linarith [hx.1], hx.2⟩
            exact ⟨q, mem_filter.mpr ⟨hqS, lt_of_le_of_lt hx.1 hq2⟩, hq1, hq2⟩
          obtain ⟨L₁', L₂', h1m, h1p, h2m, h2p, h2a, hsum⟩ :=
            greedyTwoLists b n S' p₁.2 hS'_lt (fun q hq ↦ hlt q (hS'_sub hq)) hcov'
          have hq_ge : ∀ q ∈ S', p₀.2 ≤ q.1 := by
            intro q hq
            have hqS : q ∈ S := hS'_sub hq
            have hq2 : p₁.2 < q.2 := (mem_filter.mp hq).2
            by_contra hlt_p₀
            push Not at hlt_p₀
            have := hp₁_max q (mem_filter.mpr ⟨hqS, hlt_p₀⟩)
            linarith
          refine ⟨p₀ :: L₁', p₁ :: L₂', ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨hp₀S, hp₀12⟩
            · exact ⟨hS'_sub (h1m p hp').1, (h1m p hp').2⟩
          · exact List.Pairwise.cons (fun q hq ↦ hq_ge q (h1m q hq).1) h1p
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨hp₁S, hp₁12⟩
            · exact ⟨hS'_sub (h2m p hp').1, (h2m p hp').2⟩
          · exact List.Pairwise.cons h2a h2p
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ha_le_p₁1
            · exact le_trans (by linarith) (h2a p hp')
          · simp only [sumIntervalLen, List.map_cons, List.sum_cons] at hsum ⊢
            linarith

private lemma exp_eight_mul_le_one_add_twelve_mul {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 12) :
    Real.exp (8 * y) ≤ 1 + 12 * y := by
  have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ ((2 : ℝ) / 3))
    (by linarith : 0 ≤ 1 - 12 * y) (by linarith : 0 ≤ 12 * y) (by ring : (1 - 12 * y) + 12 * y = 1)
  have harg : (1 - 12 * y) * 0 + 12 * y * ((2 : ℝ) / 3) = 8 * y := by ring
  simp only [smul_eq_mul] at hconv
  rw [harg, Real.exp_zero, mul_one] at hconv
  have hexp : Real.exp ((2 : ℝ) / 3) ≤ 2 :=
    (Real.exp_le_exp.mpr hlog2).trans_eq (Real.exp_log (by norm_num))
  nlinarith

private lemma neg_log_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 12) :
    -Real.log (1 - t) ≤ (12 / 11 : ℝ) * t := by
  have hpos : 0 < 1 - t := by linarith
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h1
  have h2 : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp; ring
  rw [h2] at h1
  exact h1.trans ((div_le_iff₀ hpos).mpr (by nlinarith))

private lemma exp_sub_log_card_le {G : Type*} [AddCommGroup G] [Fintype G]
    (B₁ B₂ : BohrSet G) {c : ℝ}
    (hlog : Real.log (#B₂.toFinset : ℝ) - Real.log (#B₁.toFinset : ℝ) ≤ c) :
    (#B₂.toFinset : ℝ) ≤ Real.exp c * #B₁.toFinset := by
  have hpos1 : (0 : ℝ) < #B₁.toFinset := Nat.cast_pos.mpr B₁.card_toFinset_pos
  have hpos2 : (0 : ℝ) < #B₂.toFinset := Nat.cast_pos.mpr B₂.card_toFinset_pos
  calc
    (#B₂.toFinset : ℝ) = Real.exp (Real.log (#B₂.toFinset : ℝ)) := (Real.exp_log hpos2).symm
    _ ≤ Real.exp (Real.log (#B₁.toFinset : ℝ) + c) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp c * #B₁.toFinset := by rw [Real.exp_add, Real.exp_log hpos1, mul_comm]

section ExistsRegular

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Lemma 4.4** (`\label{lemma:bohrReg}`): for every Bohr set $B$, there exists
$\tau \in [1/2, 1]$ such that $B_\tau$ is regular. -/
theorem BohrSet.exists_regular_narrow (B : BohrSet G) :
    ∃ τ ∈ Set.Icc (1 / 2 : ℝ) 1, (B.narrow τ).IsRegular := by
  rcases Nat.eq_zero_or_pos B.rk with hrk0 | hrkpos
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [B.narrow_one]; exact B.isRegular_of_rk_eq_zero hrk0
  · let d : ℝ := (B.rk : ℝ)
    have hd : 0 < d := Nat.cast_pos.mpr hrkpos
    have hd1 : 1 ≤ d := Nat.one_le_cast.mpr hrkpos
    let f : ℝ → ℝ := fun u ↦ Real.log (#(B.narrow (Real.exp (-u))).toFinset : ℝ) / d
    have hf_anti : ∀ {u v : ℝ}, u ≤ v → f v ≤ f u := fun huv ↦
      div_le_div_of_nonneg_right (Real.log_le_log
        (Nat.cast_pos.mpr (B.narrow _).card_toFinset_pos)
        (Nat.cast_le.mpr (card_le_card ((B.narrow _).toFinset_mono
          (B.narrow_mono (Real.exp_le_exp.mpr (neg_le_neg huv))))))) hd.le
    have hf_var : f (-1 / 10) - f (Real.log 2 + 1 / 10) ≤ (10 / 3 : ℝ) * Real.log 2 := by
      let B₀ := B.narrow (Real.exp (-(-1 / 10 : ℝ)))
      set τ := Real.exp (-(Real.log 2 + 1 / 5))
      have hnarrow_id : B₀.narrow τ = B.narrow (Real.exp (-(Real.log 2 + 1 / 10))) := by
        rw [B.narrow_narrow (Real.exp_nonneg _) (Real.exp_nonneg _), ← Real.exp_add]
        congr 2; ring
      have h := card_le_ceil_pi_div_pow_mul_card_narrow B₀ (show 0 < τ by positivity)
      rw [hnarrow_id, BohrSet.narrow_rk] at h
      have hceil_le : (⌈Real.pi / τ⌉₊ : ℝ) ≤ 10 := by
        have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
        have hexp_inv : (4 / 5 : ℝ) ≤ Real.exp (-1 / 5) := by
          linarith [Real.add_one_le_exp (-1 / 5 : ℝ)]
        have hexp_le : Real.exp (1 / 5) ≤ 5 / 4 := by
          rw [show (1 / 5 : ℝ) = -(-1 / 5) by ring, Real.exp_neg, inv_le_comm₀ (by positivity)
            (by norm_num)]
          linarith
        have hdiv_le : Real.pi / τ ≤ 10 := by
          have hτ_eq : τ = (1 / 2 : ℝ) * (Real.exp (1 / 5))⁻¹ := by
            dsimp [τ]
            rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num), Real.exp_neg]
            norm_num
          rw [hτ_eq, div_eq_mul_inv, mul_inv, inv_inv, one_div, inv_inv]
          nlinarith [Real.pi_pos, Real.exp_pos (1 / 5 : ℝ)]
        exact_mod_cast Nat.ceil_le.mpr hdiv_le
      have hpow_le : (⌈Real.pi / τ⌉₊ : ℝ) ^ B.rk ≤ (10 : ℝ) ^ B.rk :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hceil_le _
      have hcard_le : (#B₀.toFinset : ℝ) ≤
          (10 : ℝ) ^ B.rk * #(B.narrow (Real.exp (-(Real.log 2 + 1 / 10)))).toFinset :=
        h.trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _))
      have hlog_bound := Real.log_le_log (Nat.cast_pos.mpr B₀.card_toFinset_pos) hcard_le
      rw [Real.log_mul (by positivity) (Nat.cast_pos.mpr (B.narrow _).card_toFinset_pos).ne',
        Real.log_pow] at hlog_bound
      have hlog10 : 3 * Real.log 10 ≤ 10 * Real.log 2 := by
        have h1 : Real.log ((10 : ℝ) ^ (3 : ℕ)) ≤ Real.log ((2 : ℝ) ^ (10 : ℕ)) :=
          Real.log_le_log (by norm_num) (by norm_num)
        simpa [Real.log_pow] using h1
      change Real.log (#B₀.toFinset : ℝ) / d -
        Real.log (#(B.narrow (Real.exp (-(Real.log 2 + 1 / 10)))).toFinset : ℝ) / d ≤
        (10 / 3 : ℝ) * Real.log 2
      rw [← sub_div, div_le_iff₀ hd]
      have hd_eq : (B.rk : ℝ) = d := rfl
      rw [hd_eq] at hlog_bound
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10)]
    suffices hgood : ∃ u ∈ Set.Icc (0 : ℝ) (Real.log 2),
        ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / (11 * d)),
          f (u - δ) - f u ≤ 8 * δ ∧ f u - f (u + δ) ≤ 8 * δ by
      obtain ⟨u, hu, hslope⟩ := hgood
      refine ⟨Real.exp (-u), ⟨?_, ?_⟩, ?_⟩
      · calc
          (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
          _ ≤ Real.exp (-u) := Real.exp_le_exp.mpr (neg_le_neg hu.2)
      · exact (Real.exp_le_exp.mpr (neg_nonpos.mpr hu.1)).trans_eq Real.exp_zero
      · intro s hs
        rw [BohrSet.narrow_rk] at hs ⊢
        have hs_abs : |s| ≤ 1 / (12 * d) := (le_div_iff₀' (by positivity)).mpr hs
        rcases eq_or_lt_of_le (abs_nonneg s) with hs0 | hs_pos
        · simp [abs_eq_zero.mp hs0.symm]
        · rcases le_total 0 s with hs_nn | hs_np
          · have hs_gt : 0 < s := lt_of_le_of_ne hs_nn (abs_pos.mp hs_pos).symm
            have hs_le : s ≤ 1 / (12 * d) := by rwa [abs_of_pos hs_gt] at hs_abs
            let δ : ℝ := Real.log (1 + s)
            have hδ_pos : 0 < δ := Real.log_pos (by linarith)
            have hδ_le_s : δ ≤ s := (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)
            have hδ_mem : δ ∈ Set.Ioc (0 : ℝ) (1 / (11 * d)) :=
              ⟨hδ_pos, hδ_le_s.trans (hs_le.trans (div_le_div_of_nonneg_left zero_le_one
                (by positivity) (by linarith)))⟩
            have hnarrow_eq : (B.narrow (Real.exp (-u))).narrow (1 + s) =
                B.narrow (Real.exp (-(u - δ))) := by
              rw [B.narrow_narrow (Real.exp_nonneg _) (by linarith)]
              congr 1
              rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (by linarith), mul_comm]
            have hdiff := (hslope δ hδ_mem).1
            dsimp [f] at hdiff
            rw [← sub_div, div_le_iff₀ (show (0 : ℝ) < B.rk from hd)] at hdiff
            have hratio := exp_sub_log_card_le (c := 8 * (d * δ)) (B.narrow (Real.exp (-u)))
              (B.narrow (Real.exp (-(u - δ)))) (by dsimp [d] at *; linarith)
            have hds : d * s ≤ 1 / 12 := by
              have : s * (12 * d) ≤ 1 := (le_div_iff₀ (by positivity)).mp hs_le
              linarith
            have hexp_le := exp_eight_mul_le_one_add_twelve_mul (mul_nonneg hd.le hs_nn) hds
            have hmono : (#(B.narrow (Real.exp (-u))).toFinset : ℝ) ≤
                #(B.narrow (Real.exp (-(u - δ)))).toFinset :=
              Nat.cast_le.mpr (card_le_card ((B.narrow _).toFinset_mono
                (B.narrow_mono (Real.exp_le_exp.mpr (by linarith)))))
            rw [hnarrow_eq, abs_of_pos hs_gt]
            refine ⟨?_, hratio.trans ?_⟩
            · have hpos_prod :
                  0 ≤ 12 * (B.rk : ℝ) * s * (#(B.narrow (Real.exp (-u))).toFinset : ℝ) := by
                positivity
              linarith
            · have hexp_le' : Real.exp (8 * (d * δ)) ≤ 1 + 12 * (B.rk : ℝ) * s := by
                have hδs : 8 * (d * δ) ≤ 8 * (d * s) := by nlinarith
                have h1 := (Real.exp_le_exp.mpr hδs).trans hexp_le
                dsimp [d] at h1
                linarith
              exact mul_le_mul_of_nonneg_right hexp_le' (Nat.cast_nonneg _)
          · let t : ℝ := -s
            have ht_gt : 0 < t := neg_pos.mpr (lt_of_le_of_ne hs_np (abs_pos.mp hs_pos))
            have ht_le : t ≤ 1 / (12 * d) := by
              have : |s| = t := abs_of_neg (neg_pos.mp ht_gt)
              rwa [this] at hs_abs
            have ht12 : t ≤ 1 / 12 := ht_le.trans (div_le_div_of_nonneg_left zero_le_one
              (by norm_num) (by linarith : (12 : ℝ) ≤ 12 * d))
            let δ : ℝ := -Real.log (1 - t)
            have hδ_pos : 0 < δ := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
            have hδ_le_t : δ ≤ (12 / 11 : ℝ) * t := neg_log_one_sub_le ht_gt.le ht12
            have hδ_mem : δ ∈ Set.Ioc (0 : ℝ) (1 / (11 * d)) := ⟨hδ_pos, hδ_le_t.trans
              ((mul_le_mul_of_nonneg_left ht_le (by norm_num : (0 : ℝ) ≤ 12 / 11)).trans_eq
                (by field_simp))⟩
            have hnarrow_eq : (B.narrow (Real.exp (-u))).narrow (1 + s) =
                B.narrow (Real.exp (-(u + δ))) := by
              rw [B.narrow_narrow (Real.exp_nonneg _) (by linarith)]
              congr 1
              have h1s : 1 + s = 1 - t := by dsimp [t]; ring
              rw [h1s, neg_add, Real.exp_add, show -δ = Real.log (1 - t) by dsimp [δ]; ring,
                Real.exp_log (by linarith), mul_comm]
            have hdiff := (hslope δ hδ_mem).2
            dsimp [f] at hdiff
            rw [← sub_div, div_le_iff₀ (show (0 : ℝ) < B.rk from hd)] at hdiff
            have hratio := exp_sub_log_card_le (c := 8 * (d * δ))
              (B.narrow (Real.exp (-(u + δ)))) (B.narrow (Real.exp (-u)))
              (by dsimp [d] at *; linarith)
            have hexp_ge : 1 - 12 * (B.rk : ℝ) * t ≤ Real.exp (-(8 * (d * δ))) := by
              have h1 := Real.add_one_le_exp (-(8 * (d * δ)))
              have h2 : 8 * (d * δ) ≤ 12 * (d * t) := by nlinarith
              dsimp [d] at h1 h2
              linarith
            have hratio' : Real.exp (-(8 * (d * δ))) * (#(B.narrow (Real.exp (-u))).toFinset : ℝ) ≤
                #(B.narrow (Real.exp (-(u + δ)))).toFinset := by
              calc
                Real.exp (-(8 * (d * δ))) * (#(B.narrow (Real.exp (-u))).toFinset : ℝ)
                  ≤ Real.exp (-(8 * (d * δ))) *
                      (Real.exp (8 * (d * δ)) * #(B.narrow (Real.exp (-(u + δ)))).toFinset) :=
                    mul_le_mul_of_nonneg_left hratio (Real.exp_nonneg _)
                _ = (Real.exp (-(8 * (d * δ))) * Real.exp (8 * (d * δ))) *
                      #(B.narrow (Real.exp (-(u + δ)))).toFinset := by ring
                _ = #(B.narrow (Real.exp (-(u + δ)))).toFinset := by
                    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
            have hmono : (#(B.narrow (Real.exp (-(u + δ)))).toFinset : ℝ) ≤
                #(B.narrow (Real.exp (-u))).toFinset :=
              Nat.cast_le.mpr (card_le_card ((B.narrow _).toFinset_mono
                (B.narrow_mono (Real.exp_le_exp.mpr (by linarith)))))
            have habs_s : |s| = t := abs_of_neg (neg_pos.mp ht_gt)
            rw [hnarrow_eq, habs_s]
            refine ⟨(mul_le_mul_of_nonneg_right hexp_ge (Nat.cast_nonneg _)).trans hratio', ?_⟩
            dsimp [d] at *
            nlinarith [Nat.cast_nonneg (α := ℝ) #(B.narrow (Real.exp (-u))).toFinset]
    by_contra hbad
    push Not at hbad
    have hδ_bound : 1 / (11 * d) ≤ 1 / 11 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith : (11 : ℝ) ≤ 11 * d)
    have hex_int : ∀ u ∈ Set.Icc (0 : ℝ) (Real.log 2), ∃ p : ℝ × ℝ,
        p.1 < u ∧ u < p.2 ∧ -1 / 10 ≤ p.1 ∧ p.2 ≤ Real.log 2 + 1 / 10 ∧
          7 * (p.2 - p.1) < f p.1 - f p.2 := by
      intro u hu
      obtain ⟨δ, hδ, hfail⟩ := hbad u hu
      rcases le_or_gt (f (u - δ) - f u) (8 * δ) with h1 | h1
      · have h2 := hfail h1
        let η : ℝ := min (δ / 14) ((f u - f (u + δ) - 8 * δ) / 14)
        have hη_pos : 0 < η := lt_min (by linarith [hδ.1]) (by linarith)
        have hη_le1 : η ≤ δ / 14 := min_le_left _ _
        have hη_le2 : η ≤ (f u - f (u + δ) - 8 * δ) / 14 := min_le_right _ _
        refine ⟨(u - η, u + δ + η), ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; linarith
        · dsimp only; linarith [hδ.1]
        · dsimp only; linarith [hu.1, hδ.2]
        · dsimp only; linarith [hu.2, hδ.2]
        · dsimp only
          have hf1 : f u ≤ f (u - η) := hf_anti (by linarith)
          have hf2 : f (u + δ + η) ≤ f (u + δ) := hf_anti (by linarith)
          linarith [hδ.1]
      · let η : ℝ := min (δ / 14) ((f (u - δ) - f u - 8 * δ) / 14)
        have hη_pos : 0 < η := lt_min (by linarith [hδ.1]) (by linarith)
        have hη_le1 : η ≤ δ / 14 := min_le_left _ _
        have hη_le2 : η ≤ (f (u - δ) - f u - 8 * δ) / 14 := min_le_right _ _
        refine ⟨(u - δ - η, u + η), ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; linarith [hδ.1]
        · dsimp only; linarith
        · dsimp only; linarith [hu.1, hδ.2]
        · dsimp only; linarith [hu.2, hδ.2]
        · dsimp only
          have hf1 : f (u - δ) ≤ f (u - δ - η) := hf_anti (by linarith)
          have hf2 : f (u + η) ≤ f u := hf_anti (by linarith)
          linarith [hδ.1]
    choose Φ hΦ using hex_int
    obtain ⟨U, hU_cov⟩ := isCompact_Icc.elim_finite_subcover
      (fun u : Set.Icc (0 : ℝ) (Real.log 2) ↦ Set.Ioo (Φ u.1 u.2).1 (Φ u.1 u.2).2)
      (fun _ ↦ isOpen_Ioo)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ⟨(hΦ x hx).1, (hΦ x hx).2.1⟩⟩)
    let S : Finset (ℝ × ℝ) := U.image fun u ↦ Φ u.1 u.2
    obtain ⟨L₁, L₂, h1m, h1p, h2m, h2p, _, hsum⟩ := greedyTwoLists (Real.log 2) (#S) S 0 le_rfl
      (fun p hp ↦ by
        obtain ⟨u, _, rfl⟩ := mem_image.mp hp
        exact lt_trans (hΦ u.1 u.2).1 (hΦ u.1 u.2).2.1)
      (fun x hx ↦ by
        obtain ⟨u, huU, hxu⟩ := Set.mem_iUnion₂.mp (hU_cov hx)
        exact ⟨Φ u.1 u.2, mem_image_of_mem _ huU, hxu.1, hxu.2⟩)
    have htele : ∀ (M : List (ℝ × ℝ)) (c : ℝ),
        c ≤ Real.log 2 + 1 / 10 →
        (∀ p ∈ M, c ≤ p.1 ∧ p.2 ≤ Real.log 2 + 1 / 10 ∧ 7 * (p.2 - p.1) ≤ f p.1 - f p.2) →
        M.Pairwise (fun p q ↦ p.2 ≤ q.1) →
        7 * sumIntervalLen M ≤ f c - f (Real.log 2 + 1 / 10) := by
      intro M
      induction M with
      | nil =>
        intro c hc _ _
        simp only [sumIntervalLen, List.map_nil, List.sum_nil, mul_zero]
        exact sub_nonneg.mpr (hf_anti hc)
      | cons p M ih =>
        intro c _ hpM hpair
        obtain ⟨hc1, hp2, hstep⟩ := hpM p List.mem_cons_self
        have htail := ih p.2 hp2 (fun q hq ↦ ⟨List.rel_of_pairwise_cons hpair hq,
          (hpM q (List.mem_cons_of_mem p hq)).2.1, (hpM q (List.mem_cons_of_mem p hq)).2.2⟩)
          hpair.tail
        have hfc : f p.1 ≤ f c := hf_anti hc1
        simp only [sumIntervalLen, List.map_cons, List.sum_cons] at htail ⊢
        linarith
    have hprops : ∀ {L : List (ℝ × ℝ)}, (∀ p ∈ L, p ∈ S ∧ p.1 < p.2) →
        ∀ p ∈ L, -1 / 10 ≤ p.1 ∧ p.2 ≤ Real.log 2 + 1 / 10 ∧ 7 * (p.2 - p.1) ≤ f p.1 - f p.2 := by
      intro L hL p hp
      obtain ⟨u, _, rfl⟩ := mem_image.mp (hL p hp).1
      exact ⟨(hΦ u.1 u.2).2.2.1, (hΦ u.1 u.2).2.2.2.1, (hΦ u.1 u.2).2.2.2.2.le⟩
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have htot1 := htele L₁ (-1 / 10) (by linarith) (hprops h1m) h1p
    have htot2 := htele L₂ (-1 / 10) (by linarith) (hprops h2m) h2p
    linarith

end ExistsRegular

/-! ### Set-Dilation of Bohr Sets in Odd-Order Groups (Definition 4.5 & Lemma 4.6) -/

section SetDilation

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Half-character $\psi^{1/2} \in \widehat{G}$ defined by
$\psi^{1/2}(x) = \psi((( |G| + 1) / 2) \cdot x)$,
which satisfies $2 \cdot \psi^{1/2} = \psi$ when $|G|$ is odd. -/
def charHalf (ψ : AddChar G ℂ) : AddChar G ℂ :=
  ψ.compAddMonoidHom
    { toFun := fun x ↦ ((Fintype.card G + 1) / 2) • x
      map_zero' := nsmul_zero _
      map_add' := fun x y ↦ smul_add _ x y }

theorem charHalf_apply (ψ : AddChar G ℂ) (x : G) :
    charHalf ψ x = ψ (((Fintype.card G + 1) / 2) • x) := rfl

theorem charHalf_two_nsmul (hodd : Odd (Fintype.card G)) (ψ : AddChar G ℂ) (x : G) :
    charHalf ψ ((2 : ℕ) • x) = ψ x := by
  obtain ⟨k, hk⟩ := hodd
  have hdiv : (Fintype.card G + 1) / 2 = k + 1 := by omega
  rw [charHalf_apply, hdiv, ← mul_nsmul']
  have hord : (2 * k + 1) • x = 0 := hk ▸ card_nsmul_eq_zero
  have hstep : ((k + 1) * 2) • x = x := by
    rw [show (k + 1) * 2 = (2 * k + 1) + 1 by ring, add_nsmul, one_nsmul, hord, zero_add]
  rw [hstep]

theorem two_nsmul_half_eq (hodd : Odd (Fintype.card G)) (x : G) :
    (2 : ℕ) • (((Fintype.card G + 1) / 2) • x) = x := by
  obtain ⟨k, hk⟩ := hodd
  have hdiv : (Fintype.card G + 1) / 2 = k + 1 := by omega
  rw [hdiv, ← mul_nsmul']
  have hord : (2 * k + 1) • x = 0 := hk ▸ card_nsmul_eq_zero
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, add_nsmul, one_nsmul, hord, zero_add]

theorem charHalf_injective (hodd : Odd (Fintype.card G)) :
    Function.Injective (charHalf : AddChar G ℂ → AddChar G ℂ) := by
  intro ψ₁ ψ₂ h
  ext x
  have hx := DFunLike.congr_fun h ((2 : ℕ) • x)
  simpa [charHalf_two_nsmul hodd] using hx

/-- **Definition 4.5**: set-dilation $2 \cdot B = \mathrm{Bohr}(\Gamma^{1/2}, \rho)$ of a Bohr set
$B = \mathrm{Bohr}(\Gamma, \rho)$ in a finite abelian group $G$ of odd order. -/
noncomputable def BohrSet.dilateTwo (B : BohrSet G) (_hodd : Odd (Fintype.card G)) : BohrSet G where
  freq := by classical exact B.freq.image charHalf
  radius := B.radius
  radius_nonneg := B.radius_nonneg

theorem BohrSet.dilateTwo_def (B : BohrSet G) (hodd : Odd (Fintype.card G)) :
    B.dilateTwo hodd =
      ⟨by classical exact B.freq.image charHalf, B.radius, B.radius_nonneg⟩ := rfl

@[simp, grind =]
theorem BohrSet.radius_dilateTwo (B : BohrSet G) (hodd : Odd (Fintype.card G)) :
    (B.dilateTwo hodd).radius = B.radius := rfl

@[simp, grind =]
theorem BohrSet.rk_dilateTwo (B : BohrSet G) (hodd : Odd (Fintype.card G)) :
    (B.dilateTwo hodd).rk = B.rk := by
  classical
  exact Finset.card_image_of_injective B.freq (charHalf_injective hodd)

/-- **Lemma 4.6(i)** (`\label{lemma:bohrDilates}`): $(2 \cdot B)_\tau = 2 \cdot (B_\tau)$. -/
theorem BohrSet.dilateTwo_narrow_eq (B : BohrSet G) (hodd : Odd (Fintype.card G)) (τ : ℝ) :
    (B.dilateTwo hodd).narrow τ = (B.narrow τ).dilateTwo hodd := by
  ext <;> rfl

/-- Set-theoretic compatibility of `BohrSet.dilateTwo` with `setDilationTwo`:
$(2 \cdot B).\mathrm{toFinset} = 2 \cdot B.\mathrm{toFinset}$. -/
theorem BohrSet.dilateTwo_toFinset_eq_setDilationTwo (B : BohrSet G)
    (hodd : Odd (Fintype.card G)) :
    (B.dilateTwo hodd).toFinset = setDilationTwo B.toFinset := by
  classical
  ext y
  simp only [BohrSet.mem_toFinset_iff, BohrSet.dilateTwo, Finset.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mem_setDilationTwo_iff]
  constructor
  · intro hy
    exact ⟨((Fintype.card G + 1) / 2) • y, hy, two_nsmul_half_eq hodd y⟩
  · rintro ⟨x, hx, rfl⟩ ψ hψ
    rw [charHalf_two_nsmul hodd]
    exact hx ψ hψ

/-- **Lemma 4.6(ii)** (`\label{lemma:bohrDilates}`): if $B$ is regular and $|G|$ is odd, then
$2 \cdot B$ is regular. -/
theorem BohrSet.IsRegular.dilateTwo {B : BohrSet G} (hB : B.IsRegular)
    (hodd : Odd (Fintype.card G)) :
    (B.dilateTwo hodd).IsRegular := by
  intro τ hτ
  rw [B.rk_dilateTwo hodd] at hτ ⊢
  have hcard0 : (#(B.dilateTwo hodd).toFinset : ℝ) = #B.toFinset := by
    rw [B.dilateTwo_toFinset_eq_setDilationTwo hodd, card_setDilationTwo_of_odd hodd]
  have hcard1 : (#((B.dilateTwo hodd).narrow (1 + τ)).toFinset : ℝ) =
      #(B.narrow (1 + τ)).toFinset := by
    rw [B.dilateTwo_narrow_eq hodd (1 + τ),
      (B.narrow (1 + τ)).dilateTwo_toFinset_eq_setDilationTwo hodd,
      card_setDilationTwo_of_odd hodd]
  rw [hcard0, hcard1]
  exact hB τ hτ

end SetDilation

end Papers.arxiv_1810_12791
