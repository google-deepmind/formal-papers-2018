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

public import Papers.arxiv_1810_12791.DensityIncrement

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-$L^{2m}$ Bohr Density Increment

Formalizes Section 5 (Proposition 5.2) of Thomas F. Bloom and Olof Sisask, *"Logarithmic bounds
for Roth's theorem via almost-periodicity"* (`arXiv:1810.12791`, Discrete Analysis 2019:4):

- **Low-$L^{2m}$ Bohr density increment (`densityIncrement_bohr_lowNorm`)**: if $B$ and $B'$ are
  regular Bohr sets in an odd-order finite abelian group $G$ with
  $B' \le B_{c_b / \max(1, \mathrm{rk}(B))}$, $A \subseteq B$ and $2 \cdot A' \subseteq B'$ have
  relative densities $\ge \alpha > 0$, $m \ge C_m \log(2/\alpha)$, and
  $\|\mu_A * 1_A\|_{L^{2m}(B')} \le 10\alpha$, then either
  $T(A, A', A) \ge \frac{1}{4}\alpha |A| |A'|$ or there exists a regular sub-Bohr set $T \le B'$ of
  rank $\le \mathrm{rk}(B') + C_d m \alpha^{-1} \log(2/\alpha)^3$ and radius
  $\ge c_r \min(\rho', 2) \alpha^{C_e m} / \max(1, \mathrm{rk}(B'))^3$ such that
  $\|1_A * \mu_T\|_\infty \ge \frac{3}{2}\alpha$.

## Main declarations

- `Papers.arxiv_1810_12791.densityIncrement_bohr_lowNorm`

## Source correspondence

Source: `bloomsisask2019.tex` (`arXiv:1810.12791`, Section 5):
- Proposition 5.2 (lines 382–413): `densityIncrement_bohr_lowNorm`.

## Formalization notes

- In Proposition 5.2 (line 390), inheriting $\min(\rho', 2)$ and $\max(1, d)$ from Theorem 4.7
  replaces $\rho'$ by $\min(\rho', 2)$ and $d^3$ by $\max(1, d)^3$, which agrees with
  $\rho' \alpha^{C m} / d^3$ whenever $\rho' \le 2$ and $d \ge 1$.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_1810_12791

/-! ### Low-$L^{2m}$ Bohr Density Increment (Proposition 5.2) -/

section LowNorm

private lemma normLP_double_conv_sub_le {G : Type*} [AddCommGroup G] [Fintype G]
    {B : BohrSet G} (hB : B.IsRegular) {T : Finset G} (hT : T.Nonempty)
    (hnegT : ∀ t ∈ T, -t ∈ T) {τ δ err : ℝ} (hτ0 : 0 ≤ τ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (hτ_le : 12 * (B.rk : ℝ) * τ ≤ δ ^ (4 * m))
    (hT_sub : T ⊆ (B.narrow τ).toFinset) {g : G → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hpt : ∀ t ∈ T, normLP (fun x ↦ g (x + t) - g x) B.toFinset (4 * m) ≤ err) :
    normLP (addConv g (addConv (normMeasFn T) (normMeasFn T)) - g) B.toFinset (4 * m) ≤
      2 * err + δ := by
  classical
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
  have h4m0 : (0 : ℝ) < 4 * (m : ℝ) := by positivity
  have h4m1 : (1 : ℝ) ≤ 4 * (m : ℝ) := by linarith
  have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
  have hTpos : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hδ4m_le1 : δ ^ (4 * m) ≤ 1 := pow_le_one₀ hδ0 hδ1
  have h12dτ1 : 12 * (B.rk : ℝ) * τ ≤ 1 := hτ_le.trans hδ4m_le1
  let B₁ : Finset G := (B.narrow (1 + τ)).toFinset
  have hB_sub_B1 : B.toFinset ⊆ B₁ := by
    have h1 : B.toFinset = (B.narrow 1).toFinset := by rw [B.narrow_one]
    have hmono : B.narrow 1 ≤ B.narrow (1 + τ) := B.narrow_mono (le_add_of_nonneg_right hτ0)
    rw [h1]; exact BohrSet.toFinset_mono (B' := B.narrow 1) hmono
  have hsdiff_card : (#(B₁ \ B.toFinset) : ℝ) ≤ δ ^ (4 * m) * (#B.toFinset : ℝ) := by
    rw [Finset.card_sdiff_of_subset hB_sub_B1, Nat.cast_sub (Finset.card_le_card hB_sub_B1)]
    have hreg := hB.card_narrow_one_add_le hτ0 h12dτ1
    nlinarith [Nat.cast_nonneg (α := ℝ) #B.toFinset]
  have hshift_bound : ∀ t₁ ∈ T, ∀ t₂ ∈ T,
      normLP (fun x ↦ g (x - t₁ - t₂) - g x) B.toFinset (4 * m) ≤ 2 * err + δ := by
    intro t₁ ht₁ t₂ ht₂
    have htri : normLP (fun x ↦ g (x - t₁ - t₂) - g x) B.toFinset (4 * m) ≤
        normLP (fun x ↦ g ((x - t₁) - t₂) - g (x - t₁)) B.toFinset (4 * m) +
          normLP (fun x ↦ g (x - t₁) - g x) B.toFinset (4 * m) := by
      have heq : (fun x : G ↦ g (x - t₁ - t₂) - g x) =
          (fun x : G ↦ g ((x - t₁) - t₂) - g (x - t₁)) + (fun x : G ↦ g (x - t₁) - g x) := by
        ext x; simp only [Pi.add_apply]; ring
      rw [heq]; exact normLP_add_le _ _ B.toFinset h4m1
    have h2 : normLP (fun x ↦ g (x - t₁) - g x) B.toFinset (4 * m) ≤ err := by
      have heq : (fun x : G ↦ g (x - t₁) - g x) = fun x : G ↦ g (x + (-t₁)) - g x := by
        ext x; rw [sub_eq_add_neg x t₁]
      rw [heq]; exact hpt (-t₁) (hnegT t₁ ht₁)
    have h1 : normLP (fun x ↦ g ((x - t₁) - t₂) - g (x - t₁)) B.toFinset (4 * m) ≤ err + δ := by
      have hnt₁ : -t₁ ∈ (B.narrow τ).toFinset := hT_sub (hnegT t₁ ht₁)
      have himg_sub : B.toFinset.image (· - t₁) ⊆ B₁ := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have hx1 : x ∈ (B.narrow 1).toFinset := by rw [B.narrow_one]; exact hx
        rw [sub_eq_add_neg]
        exact B.add_narrow_toFinset_subset zero_le_one hτ0 (Finset.add_mem_add hx1 hnt₁)
      have hsum_le : ∑ x ∈ B.toFinset, ‖g ((x - t₁) - t₂) - g (x - t₁)‖ ^ (4 * (m : ℝ)) ≤
          ∑ y ∈ B₁, ‖g (y - t₂) - g y‖ ^ (4 * (m : ℝ)) := by
        rw [← Finset.sum_image (f := fun y ↦ ‖g (y - t₂) - g y‖ ^ (4 * (m : ℝ)))
          (g := fun x ↦ x - t₁) (fun _ _ _ _ h ↦ sub_left_injective h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub
          (fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      have hsplit : ∑ y ∈ B₁, ‖g (y - t₂) - g y‖ ^ (4 * (m : ℝ)) =
          (∑ y ∈ B.toFinset, ‖g (y - t₂) - g y‖ ^ (4 * (m : ℝ))) +
            ∑ y ∈ B₁ \ B.toFinset, ‖g (y - t₂) - g y‖ ^ (4 * (m : ℝ)) :=
        (Finset.sum_sdiff hB_sub_B1).symm.trans (add_comm _ _)
      have htail : ∑ y ∈ B₁ \ B.toFinset, ‖g (y - t₂) - g y‖ ^ (4 * (m : ℝ)) ≤
          δ ^ (4 * m) * (#B.toFinset : ℝ) := by
        calc ∑ y ∈ B₁ \ B.toFinset, ‖g (y - t₂) - g y‖ ^ (4 * (m : ℝ))
            ≤ ∑ _y ∈ B₁ \ B.toFinset, (1 : ℝ) := by
              refine Finset.sum_le_sum fun y _ ↦ ?_
              have habs1 : ‖g (y - t₂) - g y‖ ≤ 1 := by
                rw [Real.norm_eq_abs, abs_le]
                constructor <;> linarith [hg0 (y - t₂), hg1 (y - t₂), hg0 y, hg1 y]
              exact Real.rpow_le_one (norm_nonneg _) habs1 h4m0.le
          _ = (#(B₁ \ B.toFinset) : ℝ) := by simp
          _ ≤ δ ^ (4 * m) * (#B.toFinset : ℝ) := hsdiff_card
      have hexp_le : (𝔼 x ∈ B.toFinset, ‖g ((x - t₁) - t₂) - g (x - t₁)‖ ^ (4 * (m : ℝ))) ≤
          (𝔼 y ∈ B.toFinset, ‖g (y - t₂) - g y‖ ^ (4 * (m : ℝ))) + δ ^ (4 * (m : ℝ)) := by
        simp only [Finset.expect_eq_sum_div_card]
        rw [div_add' _ _ _ hBpos.ne', div_le_div_iff_of_pos_right hBpos]
        have hpow_eq :
            δ ^ (4 * (m : ℝ)) * (#B.toFinset : ℝ) = δ ^ (4 * m) * (#B.toFinset : ℝ) := by
          rw [show (4 * (m : ℝ)) = ((4 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        linarith
      have hrpow := Real.rpow_le_rpow
        (Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hexp_le
        (inv_nonneg.mpr h4m0.le)
      have hsub_add : normLP (fun y ↦ g (y - t₂) - g y) B.toFinset (4 * m) ≤ err := by
        have heq : (fun y : G ↦ g (y - t₂) - g y) = fun y : G ↦ g (y + (-t₂)) - g y := by
          ext y; rw [sub_eq_add_neg y t₂]
        rw [heq]; exact hpt (-t₂) (hnegT t₂ ht₂)
      have hδ_rpow : (δ ^ (4 * (m : ℝ))) ^ (4 * (m : ℝ))⁻¹ = δ := by
        rw [← Real.rpow_mul hδ0, mul_inv_cancel₀ h4m0.ne', Real.rpow_one]
      have hlp_nonneg : 0 ≤ 𝔼 y ∈ B.toFinset, ‖g (y - t₂) - g y‖ ^ (4 * (m : ℝ)) :=
        Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      have hlp_eq : (𝔼 y ∈ B.toFinset, ‖g (y - t₂) - g y‖ ^ (4 * (m : ℝ))) ^ (4 * (m : ℝ))⁻¹ =
          normLP (fun y ↦ g (y - t₂) - g y) B.toFinset (4 * m) := by
        simp [normLP_def]
      calc normLP (fun x ↦ g ((x - t₁) - t₂) - g (x - t₁)) B.toFinset (4 * m)
          ≤ ((𝔼 y ∈ B.toFinset, ‖g (y - t₂) - g y‖ ^ (4 * (m : ℝ))) + δ ^ (4 * (m : ℝ))) ^
              (4 * (m : ℝ))⁻¹ := hrpow
        _ ≤ (𝔼 y ∈ B.toFinset, ‖g (y - t₂) - g y‖ ^ (4 * (m : ℝ))) ^ (4 * (m : ℝ))⁻¹ +
              (δ ^ (4 * (m : ℝ))) ^ (4 * (m : ℝ))⁻¹ :=
            Real.rpow_add_le_add_rpow hlp_nonneg (Real.rpow_nonneg hδ0 _)
              (inv_nonneg.mpr h4m0.le) (inv_le_one_of_one_le₀ h4m1)
        _ = normLP (fun y ↦ g (y - t₂) - g y) B.toFinset (4 * m) + δ := by rw [hlp_eq, hδ_rpow]
        _ ≤ err + δ := by linarith
    linarith
  have hdiff_eq : addConv g (addConv (normMeasFn T) (normMeasFn T)) - g =
      ∑ p ∈ T ×ˢ T, fun x : G ↦ ((#T : ℝ)⁻¹ * (#T : ℝ)⁻¹) * (g (x - p.1 - p.2) - g x) := by
    ext x
    simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_product, addConv_def, normMeasFn_def,
      div_eq_inv_mul]
    have hconv2 : ∑ y : G, g y * ∑ z : G, ((#T : ℝ)⁻¹ * indFn T z) *
          ((#T : ℝ)⁻¹ * indFn T (x - y - z)) =
        ∑ t₁ ∈ T, ∑ t₂ ∈ T, ((#T : ℝ)⁻¹ * (#T : ℝ)⁻¹) * g (x - t₁ - t₂) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ T)
        (fun z _ hz ↦ Finset.sum_eq_zero fun y _ ↦ by simp [indFn_of_notMem hz])]
      refine Finset.sum_congr rfl fun t₁ ht₁ ↦ ?_
      simp only [indFn_of_mem ht₁, mul_one]
      rw [Fintype.sum_equiv (Equiv.subLeft (x - t₁)) _
        (fun y ↦ ((#T : ℝ)⁻¹ * (#T : ℝ)⁻¹) * g (x - t₁ - y) * indFn T y)
        (fun y ↦ by
          simp only [Equiv.subLeft_apply]
          rw [show x - t₁ - (x - t₁ - y) = y by abel, show x - y - t₁ = x - t₁ - y by abel]
          ring)]
      rw [← Finset.sum_subset (Finset.subset_univ T)
        (fun t₂ _ ht₂ ↦ by simp [indFn_of_notMem ht₂])]
      refine Finset.sum_congr rfl fun t₂ ht₂ ↦ ?_
      simp only [indFn_of_mem ht₂, mul_one]
    have hg_avg : g x = ∑ _t₁ ∈ T, ∑ _t₂ ∈ T, ((#T : ℝ)⁻¹ * (#T : ℝ)⁻¹) * g x := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      field_simp
    rw [hconv2]
    calc (∑ t₁ ∈ T, ∑ t₂ ∈ T, (#T : ℝ)⁻¹ * (#T : ℝ)⁻¹ * g (x - t₁ - t₂)) - g x
        = (∑ t₁ ∈ T, ∑ t₂ ∈ T, (#T : ℝ)⁻¹ * (#T : ℝ)⁻¹ * g (x - t₁ - t₂)) -
            (∑ _t₁ ∈ T, ∑ _t₂ ∈ T, (#T : ℝ)⁻¹ * (#T : ℝ)⁻¹ * g x) := by rw [← hg_avg]
      _ = ∑ t₁ ∈ T, ∑ t₂ ∈ T, ((#T : ℝ)⁻¹ * (#T : ℝ)⁻¹) * (g (x - t₁ - t₂) - g x) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun t₂ _ ↦ by ring
  have htri : ∀ (s : Finset (G × G)) (F : G × G → G → ℝ),
      normLP (∑ p ∈ s, F p) B.toFinset (4 * m) ≤ ∑ p ∈ s, normLP (F p) B.toFinset (4 * m) := by
    intro s F
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, normLP_def, Pi.zero_apply, norm_zero,
        Real.zero_rpow h4m0.ne', Finset.expect_const_zero]
      rw [Real.zero_rpow (inv_ne_zero h4m0.ne')]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (normLP_add_le _ _ B.toFinset h4m1).trans (add_le_add_right ih _)
  have hscale : ∀ (c : ℝ) (hc : 0 ≤ c) (u : G → ℝ),
      normLP (fun x ↦ c * u x) B.toFinset (4 * m) = c * normLP u B.toFinset (4 * m) := by
    intro c hc u
    simp only [normLP_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc,
      Real.mul_rpow hc (abs_nonneg _), ← Finset.mul_expect,
      Real.mul_rpow (Real.rpow_nonneg hc _)
        (Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hc, mul_inv_cancel₀ h4m0.ne', Real.rpow_one]
  rw [hdiff_eq]
  refine (htri (T ×ˢ T) _).trans ?_
  calc ∑ p ∈ T ×ˢ T, normLP (fun x ↦ ((#T : ℝ)⁻¹ * (#T : ℝ)⁻¹) * (g (x - p.1 - p.2) - g x))
          B.toFinset (4 * m)
      ≤ ∑ _p ∈ T ×ˢ T, ((#T : ℝ)⁻¹ * (#T : ℝ)⁻¹) * (2 * err + δ) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        rw [hscale _ (by positivity)]
        exact mul_le_mul_of_nonneg_left (hshift_bound p.1 hp1 p.2 hp2) (by positivity)
    _ = 2 * err + δ := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
        have hcancel : ((#T : ℝ) * (#T : ℝ)) * ((#T : ℝ)⁻¹ * (#T : ℝ)⁻¹) = 1 := by
          calc ((#T : ℝ) * (#T : ℝ)) * ((#T : ℝ)⁻¹ * (#T : ℝ)⁻¹)
              = ((#T : ℝ) * (#T : ℝ)⁻¹) * ((#T : ℝ) * (#T : ℝ)⁻¹) := by ring
            _ = 1 * 1 := by rw [mul_inv_cancel₀ hTpos.ne']
            _ = 1 := one_mul 1
        rw [← mul_assoc, hcancel, one_mul]

private lemma lowNorm_add_narrow_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B B' : BohrSet G} (hB : B.IsRegular) {c_b : ℝ} (hc_b0 : 0 ≤ c_b) (hc_b1 : c_b ≤ 1 / 24)
    (hB'B : B'.toFinset ⊆ (B.narrow (c_b / max 1 (B.rk : ℝ))).toFinset)
    {A : Finset G} (hAB : A ⊆ B.toFinset) {α τ : ℝ} (hα : 0 < α)
    (hA : α * (#B.toFinset : ℝ) ≤ (#A : ℝ)) (hτ1 : τ ≤ 1) :
    (#(A + (B'.narrow τ).toFinset) : ℝ) ≤ (2 / α) * (#A : ℝ) := by
  let S : Finset G := (B'.narrow τ).toFinset
  have hS_sub_B' : S ⊆ B'.toFinset :=
    BohrSet.toFinset_mono (B'.narrow_le_self hτ1)
  have hS_sub : S ⊆ (B.narrow (c_b / max 1 (B.rk : ℝ))).toFinset :=
    Finset.Subset.trans hS_sub_B' hB'B
  have hsub1 : A + S ⊆ B.toFinset + (B.narrow (c_b / max 1 (B.rk : ℝ))).toFinset :=
    Finset.add_subset_add hAB hS_sub
  have hmax : 0 < max 1 (B.rk : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have h12d : 12 * (B.rk : ℝ) * (c_b / max 1 (B.rk : ℝ)) ≤ 1 := by
    have hrk : (B.rk : ℝ) ≤ max 1 (B.rk : ℝ) := le_max_right 1 _
    have hnum : 12 * (B.rk : ℝ) * c_b ≤ (1 / 2 : ℝ) * max 1 (B.rk : ℝ) := by
      have h1 : 12 * (B.rk : ℝ) * c_b ≤ 12 * max 1 (B.rk : ℝ) * (1 / 24 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrk (by norm_num)) hc_b1 hc_b0 (by positivity)
      linarith only [h1]
    rw [mul_div_assoc', div_le_one hmax]
    linarith only [hnum, hmax]
  have hc_div_nn : 0 ≤ c_b / max 1 (B.rk : ℝ) := div_nonneg hc_b0 hmax.le
  have hcard_le : (#(A + S) : ℝ) ≤ 2 * (#B.toFinset : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub1)).trans
      (by exact_mod_cast hB.card_add_narrow_le_two_mul hc_div_nn h12d)
  calc (#(A + S) : ℝ) ≤ 2 * (#B.toFinset : ℝ) := hcard_le
    _ = (2 / α) * (α * (#B.toFinset : ℝ)) := by field_simp
    _ ≤ (2 / α) * (#A : ℝ) := mul_le_mul_of_nonneg_left hA (by positivity)

private lemma lowNorm_radius_bound {c₀ c_r C_d' α τ δ ρ' r_T : ℝ} {d' rk' : ℝ}
    {m : ℕ} (hc₀_pos : 0 < c₀) (hC_d' : 1 ≤ C_d')
    (hc_r_nn : 0 ≤ c_r) (hα : 0 < α) (hα_lt : α ≤ 2 / 3) (hρ' : 0 < ρ')
    (hm : 1 ≤ m) (hδ : δ = α / 1000) (hδ_pos : 0 < δ)
    (hτ_pos : 0 < τ) (hτ_le1 : τ ≤ 1)
    (hτ_low : c₀ * (δ / 2) ^ (4 * m) / (2 * (rk' * Real.log (2 / δ))) ≤ τ)
    (hrk' : 1 ≤ rk') (hlog_pos : 0 < Real.log (2 / α))
    (hlogδ_le : Real.log (2 / δ) ≤ 12 * Real.log (2 / α))
    (hd'_le : d' ≤ C_d' * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3)
    (hd'_pos : 0 < d')
    (hT_rad_ge : c_r * min (τ * ρ') 2 * δ / (rk' ^ 2 * d') ≤ r_T) :
    min 1 (c_r * (c₀ / 48) / (8 * C_d')) * min ρ' 2 * α ^ (107 * (m : ℝ)) / rk' ^ 3 ≤ r_T := by
  have hα1 : α ≤ 1 := hα_lt.trans (by norm_num)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
  have hmin_ge : τ * min ρ' 2 ≤ min (τ * ρ') 2 :=
    min_mul_radius_ge hτ_pos.le hτ_le1 hρ'
  have hδ_pow_ge : α ^ (100 * (m : ℝ)) ≤ (δ / 2) ^ (4 * m) * δ := by
    have hpow1 : (δ / 2) ^ (4 * m) * δ =
        (1 / 2000 : ℝ) ^ ((4 * m : ℕ) : ℝ) * (1 / 1000 : ℝ) * α ^ ((4 * m + 1 : ℕ) : ℝ) := by
      rw [hδ]; ring_nf; rw [Real.rpow_natCast, Real.rpow_natCast]; ring
    rw [hpow1]
    have hconst_ge : α ^ (95 * (m : ℝ)) ≤
        (1 / 2000 : ℝ) ^ ((4 * m : ℕ) : ℝ) * (1 / 1000 : ℝ) := by
      have hc1 : α ^ (95 : ℝ) ≤ (1 / 2000 : ℝ) ^ (5 : ℝ) := by
        have h1 : α ^ (95 : ℝ) ≤ (2 / 3 : ℝ) ^ (95 : ℝ) :=
          Real.rpow_le_rpow hα.le hα_lt (by norm_num)
        have h2 : (2 / 3 : ℝ) ^ (95 : ℝ) ≤ (1 / 2000 : ℝ) ^ (5 : ℝ) := by
          rw [show (95 : ℝ) = ((95 : ℕ) : ℝ) by norm_num,
            show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
          norm_num
        exact h1.trans h2
      have hm_pow : (α ^ (95 : ℝ)) ^ (m : ℝ) ≤ ((1 / 2000 : ℝ) ^ (5 : ℝ)) ^ (m : ℝ) :=
        Real.rpow_le_rpow (by positivity) hc1 (Nat.cast_nonneg _)
      rw [← Real.rpow_mul hα.le, ← Real.rpow_mul (by positivity)] at hm_pow
      have h5m_ge : ((4 * m + 1 : ℕ) : ℝ) ≤ 5 * (m : ℝ) := by push_cast; linarith only [hm1]
      have h2000_mono : (1 / 2000 : ℝ) ^ (5 * (m : ℝ)) ≤
          (1 / 2000 : ℝ) ^ ((4 * m + 1 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h5m_ge
      have hpow_split : (1 / 2000 : ℝ) ^ ((4 * m + 1 : ℕ) : ℝ) ≤
          (1 / 2000 : ℝ) ^ ((4 * m : ℕ) : ℝ) * (1 / 1000 : ℝ) := by
        rw [Real.rpow_natCast, Real.rpow_natCast, pow_succ]
        exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      exact hm_pow.trans (h2000_mono.trans hpow_split)
    calc α ^ (100 * (m : ℝ))
        = α ^ (95 * (m : ℝ)) * α ^ (5 * (m : ℝ)) := by rw [← Real.rpow_add hα]; congr 2; ring
      _ ≤ ((1 / 2000 : ℝ) ^ ((4 * m : ℕ) : ℝ) * (1 / 1000 : ℝ)) * α ^ ((4 * m + 1 : ℕ) : ℝ) := by
          refine mul_le_mul hconst_ge (Real.rpow_le_rpow_of_exponent_ge hα hα1 ?_)
            (by positivity) (by positivity)
          push_cast; linarith only [hm1]
      _ = (1 / 2000 : ℝ) ^ ((4 * m : ℕ) : ℝ) * (1 / 1000 : ℝ) * α ^ ((4 * m + 1 : ℕ) : ℝ) := by
          ring
  have hα101_le : α ^ (101 * (m : ℝ)) ≤ 2 * (α ^ (100 * (m : ℝ)) / Real.log (2 / α)) := by
    have hlog_le : Real.log (2 / α) ≤ 2 * α⁻¹ := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 / α by positivity)
      have h2 : 2 / α = 2 * α⁻¹ := div_eq_mul_inv 2 α
      have h3 : 1 ≤ α⁻¹ := (one_le_inv₀ hα).mpr hα1
      linarith only [h1, h2, h3]
    have hα_log : α * Real.log (2 / α) ≤ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hlog_le hα.le
      have h2 : α * (2 * α⁻¹) = 2 := by rw [mul_left_comm, mul_inv_cancel₀ hα.ne', mul_one]
      linarith only [h1, h2]
    have hαm_le : α ^ (101 * (m : ℝ)) ≤ α ^ (100 * (m : ℝ)) * α := by
      have h1 : α ^ (101 * (m : ℝ)) ≤ α ^ (100 * (m : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_ge hα hα1 (by linarith only [hm1])
      rwa [Real.rpow_add hα, Real.rpow_one] at h1
    rw [← mul_div_assoc, le_div_iff₀ hlog_pos]
    calc α ^ (101 * (m : ℝ)) * Real.log (2 / α)
        ≤ (α ^ (100 * (m : ℝ)) * α) * Real.log (2 / α) :=
          mul_le_mul_of_nonneg_right hαm_le hlog_pos.le
      _ = α ^ (100 * (m : ℝ)) * (α * Real.log (2 / α)) := by ring
      _ ≤ α ^ (100 * (m : ℝ)) * 2 := mul_le_mul_of_nonneg_left hα_log (by positivity)
      _ = 2 * α ^ (100 * (m : ℝ)) := by ring
  have hlogδ_pos : 0 < Real.log (2 / δ) :=
    Real.log_pos (by rw [hδ]; rw [lt_div_iff₀ (by positivity)]; linarith)
  have hτδ_ge : (c₀ / 48) * α ^ (101 * (m : ℝ)) / rk' ≤ τ * δ := by
    calc (c₀ / 48) * α ^ (101 * (m : ℝ)) / rk'
        ≤ (c₀ / 48) * (2 * (α ^ (100 * (m : ℝ)) / Real.log (2 / α))) / rk' := by gcongr
      _ = c₀ * α ^ (100 * (m : ℝ)) / (2 * (rk' * (12 * Real.log (2 / α)))) := by ring
      _ ≤ c₀ * ((δ / 2) ^ (4 * m) * δ) / (2 * (rk' * Real.log (2 / δ))) := by gcongr
      _ = (c₀ * (δ / 2) ^ (4 * m) / (2 * (rk' * Real.log (2 / δ)))) * δ := by ring
      _ ≤ τ * δ := mul_le_mul_of_nonneg_right hτ_low hδ_pos.le
  have hpoly := poly_inv_alpha_le_rpow hα hα_lt hm hC_d'
  have hα101_eq : α ^ (101 * (m : ℝ)) = α ^ (99 * (m : ℝ)) * α ^ (2 * (m : ℝ)) := by
    rw [← Real.rpow_add hα]; congr 2; ring
  have hα107_eq : α ^ (107 * (m : ℝ)) = α ^ (99 * (m : ℝ)) * α ^ (8 * (m : ℝ)) := by
    rw [← Real.rpow_add hα]; congr 2; ring
  have hcr_le : min 1 (c_r * (c₀ / 48) / (8 * C_d')) ≤ c_r * (c₀ / 48) / (8 * C_d') :=
    min_le_right _ _
  have hmin_nn : 0 ≤ min ρ' 2 := le_min hρ'.le zero_le_two
  calc min 1 (c_r * (c₀ / 48) / (8 * C_d')) * min ρ' 2 * α ^ (107 * (m : ℝ)) / rk' ^ 3
      ≤ (c_r * (c₀ / 48) / (8 * C_d')) * min ρ' 2 *
          (α ^ (99 * (m : ℝ)) * α ^ (8 * (m : ℝ))) / rk' ^ 3 := by
        rw [hα107_eq]; gcongr
    _ = c_r * min ρ' 2 *
          ((c₀ / 48) * α ^ (99 * (m : ℝ)) * ((1 / (8 * C_d')) * α ^ (8 * (m : ℝ)))) /
          rk' ^ 3 := by ring
    _ ≤ c_r * min ρ' 2 *
          ((c₀ / 48) * α ^ (99 * (m : ℝ)) *
            (α ^ (2 * (m : ℝ)) / (C_d' * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3))) /
          rk' ^ 3 := by gcongr
    _ = c_r * min ρ' 2 * ((c₀ / 48) * α ^ (101 * (m : ℝ)) / rk') /
          (rk' ^ 2 * (C_d' * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3)) := by
        rw [hα101_eq]; field_simp
    _ ≤ c_r * min ρ' 2 * (τ * δ) / (rk' ^ 2 * d') := by gcongr
    _ = c_r * (τ * min ρ' 2) * δ / (rk' ^ 2 * d') := by ring
    _ ≤ c_r * min (τ * ρ') 2 * δ / (rk' ^ 2 * d') := by gcongr
    _ ≤ r_T := hT_rad_ge

private lemma lowNorm_alpha_lt_two_thirds {G : Type*} [AddCommGroup G] [Fintype G]
    {B B' : BohrSet G} (hB : B.IsRegular) {c_b α : ℝ} (hc_b0 : 0 ≤ c_b) (hc_b96 : c_b ≤ 1 / 96)
    (hB'B : B'.toFinset ⊆ (B.narrow (c_b / max 1 (B.rk : ℝ))).toFinset)
    {A A' : Finset G} (hAB : A ⊆ B.toFinset) (hA'B' : setDilationTwo A' ⊆ B'.toFinset)
    (hA : α * (#B.toFinset : ℝ) ≤ (#A : ℝ))
    (h3ap : threeAPCount A A' A < (1 / 4) * α * (#A : ℝ) * (#A' : ℝ)) :
    α < 2 / 3 := by
  classical
  by_contra! hα_ge
  let τ_b : ℝ := c_b / max 1 (B.rk : ℝ)
  have hτ_b_nn : 0 ≤ τ_b := div_nonneg hc_b0 (le_trans zero_le_one (le_max_left 1 _))
  have h12d_le : 12 * (B.rk : ℝ) * τ_b ≤ 1 / 8 := by
    have hrk : (B.rk : ℝ) ≤ max 1 (B.rk : ℝ) := le_max_right 1 _
    have h1 : τ_b * max 1 (B.rk : ℝ) = c_b := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have h12d_le1 : 12 * (B.rk : ℝ) * τ_b ≤ 1 := by linarith
  have hB1_card : (#(B.narrow (1 + τ_b)).toFinset : ℝ) ≤ (9 / 8) * (#B.toFinset : ℝ) := by
    have hreg := hB.card_narrow_one_add_le hτ_b_nn h12d_le1
    nlinarith [Nat.cast_nonneg (α := ℝ) #B.toFinset]
  have hterm_y : ∀ y ∈ A', (1 / 4) * α * (#A : ℝ) ≤
      ∑ a ∈ A, ∑ c ∈ A, if a + c = (2 : ℕ) • y then (1 : ℝ) else 0 := by
    intro y hy
    let z : G := (2 : ℕ) • y
    let A_y : Finset G := A.image (fun x ↦ z - x)
    have hz_mem : z ∈ (B.narrow τ_b).toFinset :=
      hB'B (hA'B' (Finset.mem_image_of_mem _ hy))
    have hA_sub_nar : A ⊆ (B.narrow (1 + τ_b)).toFinset := by
      have h1 : B.toFinset = (B.narrow 1).toFinset := by rw [B.narrow_one]
      have hmono : B.narrow 1 ≤ B.narrow (1 + τ_b) :=
        B.narrow_mono (le_add_of_nonneg_right hτ_b_nn)
      exact hAB.trans (by rw [h1]; exact BohrSet.toFinset_mono (B' := B.narrow 1) hmono)
    have hAy_sub_nar : A_y ⊆ (B.narrow (1 + τ_b)).toFinset := by
      intro w hw
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hw
      have hneg_x : -x ∈ (B.narrow 1).toFinset := by
        rw [B.narrow_one, ← B.neg_toFinset, Finset.mem_neg]
        exact ⟨x, hAB hxA, rfl⟩
      have hadd := B.add_narrow_toFinset_subset zero_le_one hτ_b_nn
        (Finset.add_mem_add hneg_x hz_mem)
      have heq : -x + z = z - x := by abel
      rwa [heq] at hadd
    have hAy_card : #A_y = #A :=
      Finset.card_image_of_injective A fun _ _ h ↦ sub_right_injective h
    have hunion_card : (#(A ∪ A_y) : ℝ) ≤ (9 / 8) * (#B.toFinset : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.union_subset hA_sub_nar hAy_sub_nar))).trans
        hB1_card
    have hcard_eq : (#(A ∪ A_y) : ℝ) + (#(A ∩ A_y) : ℝ) = (#A : ℝ) + (#A_y : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter A A_y
    have hinter_card : (1 / 4) * α * (#A : ℝ) ≤ (#(A ∩ A_y) : ℝ) := by
      have hAB_card : (#A : ℝ) ≤ (#B.toFinset : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hAB)
      have h2α : (1 / 4) * α ≤ 2 * α - 9 / 8 := by linarith
      calc (1 / 4) * α * (#A : ℝ) ≤ (2 * α - 9 / 8) * (#A : ℝ) := by gcongr
        _ ≤ (2 * α - 9 / 8) * (#B.toFinset : ℝ) := by gcongr; linarith
        _ = 2 * (α * (#B.toFinset : ℝ)) - (9 / 8) * (#B.toFinset : ℝ) := by ring
        _ ≤ (#A : ℝ) + (#A : ℝ) - (#(A ∪ A_y) : ℝ) := by linarith
        _ = (#(A ∩ A_y) : ℝ) := by rw [hAy_card] at hcard_eq; linarith
    have hsum_ge : (#(A ∩ A_y) : ℝ) ≤
        ∑ a ∈ A, ∑ c ∈ A, if a + c = z then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      calc (#(A ∩ A_y) : ℝ) = ∑ _c ∈ A ∩ A_y, (1 : ℝ) := by simp
        _ ≤ ∑ c ∈ A ∩ A_y, ∑ a ∈ A, if a + c = z then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun c hc ↦ ?_
            obtain ⟨_, hcAy⟩ := Finset.mem_inter.mp hc
            obtain ⟨a, haA, hac⟩ := Finset.mem_image.mp hcAy
            have hac_eq : a + c = z := by rw [← hac]; abel
            calc (1 : ℝ) = if a + c = z then (1 : ℝ) else 0 := by simp [hac_eq]
              _ ≤ ∑ a' ∈ A, (if a' + c = z then (1 : ℝ) else 0) :=
                  Finset.single_le_sum (f := fun a' ↦ if a' + c = z then (1 : ℝ) else 0)
                    (fun _ _ ↦ by positivity) haA
        _ ≤ ∑ c ∈ A, ∑ a ∈ A, if a + c = z then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
              (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    exact hinter_card.trans hsum_ge
  have h3ap_ge : (1 / 4) * α * (#A : ℝ) * (#A' : ℝ) ≤ threeAPCount A A' A := by
    rw [threeAPCount_def]
    have hswap : ∑ a ∈ A, ∑ y ∈ A', ∑ c ∈ A, (if a + c = (2 : ℕ) • y then (1 : ℝ) else 0) =
        ∑ y ∈ A', ∑ a ∈ A, ∑ c ∈ A, if a + c = (2 : ℕ) • y then (1 : ℝ) else 0 :=
      Finset.sum_comm
    rw [hswap]
    calc (1 / 4) * α * (#A : ℝ) * (#A' : ℝ)
        = ∑ _y ∈ A', ((1 / 4) * α * (#A : ℝ)) := by simp [nsmul_eq_mul]; ring
      _ ≤ ∑ y ∈ A', ∑ a ∈ A, ∑ c ∈ A, if a + c = (2 : ℕ) • y then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun y hy ↦ hterm_y y hy
  linarith

private lemma lowNorm_d'_bound {C_d α ε δ : ℝ} {m : ℕ} (hC_d : 0 < C_d) (hα : 0 < α)
    (hα1 : α ≤ 1) (hm1_r : (1 : ℝ) ≤ (m : ℝ)) (hlog_ge : 1 / 2 ≤ Real.log (2 / α))
    (hε_eq : ε = Real.sqrt α / 1000) (hδ_eq : δ = α / 1000)
    (hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (2 / δ) ≤ 12 * Real.log (2 / α) ∧
      C_d * (((2 * m : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / δ) ^ 2 *
        Real.log (2 * (2 / α)) + Real.log 2) ≤
        max 1 (2 * C_d * (2 * 10 ^ 12 + 4)) * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3 := by
  have hlog_pos : 0 < Real.log (2 / α) := by linarith only [hlog_ge]
  have hlogδ_le : Real.log (2 / δ) ≤ 12 * Real.log (2 / α) := by
    have heq : 2 / δ = 1000 * (2 / α) := by rw [hδ_eq]; field_simp
    rw [heq, Real.log_mul (by norm_num) (by positivity)]
    have h1000 : Real.log 1000 ≤ 11 * Real.log (2 / α) := by
      have hl := Real.log_le_log (by norm_num)
        (show (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) by norm_num)
      rw [Real.log_pow, Nat.cast_ofNat] at hl
      have hlog2_le : Real.log 2 ≤ Real.log (2 / α) :=
        Real.log_le_log zero_lt_two ((le_div_iff₀ hα).mpr (by linarith only [hα1]))
      linarith only [hl, hlog2_le, hlog_pos]
    linarith only [h1000]
  refine ⟨hlogδ_le, ?_⟩
  have h2_div : 2 * (2 / α) = 4 / α := by ring
  have hlog2_4 : Real.log (4 / α) ≤ 2 * Real.log (2 / α) := by
    have heq : 4 / α = 2 * (2 / α) := by ring
    rw [heq, Real.log_mul two_ne_zero (by positivity)]
    have h2 : Real.log 2 ≤ Real.log (2 / α) :=
      Real.log_le_log zero_lt_two ((le_div_iff₀ hα).mpr (by linarith only [hα1]))
    linarith only [h2]
  have hlogδ_nn : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ_mem.1).mpr (by linarith only [hδ_mem.2]))
  have hlog4_nn : 0 ≤ Real.log (4 / α) :=
    Real.log_nonneg ((one_le_div hα).mpr (by linarith only [hα1]))
  have heps : ε⁻¹ ^ 2 = 10 ^ 6 * α⁻¹ := by
    rw [hε_eq, inv_div, div_pow, Real.sq_sqrt hα.le]; norm_num; ring
  have hlf : ε⁻¹ ^ 2 * Real.log (2 / δ) ^ 2 * Real.log (4 / α) ≤
      2 * 10 ^ 12 * α⁻¹ * Real.log (2 / α) ^ 3 := by
    rw [heps]
    calc 10 ^ 6 * α⁻¹ * Real.log (2 / δ) ^ 2 * Real.log (4 / α)
        ≤ 10 ^ 6 * α⁻¹ * (12 * Real.log (2 / α)) ^ 2 * (2 * Real.log (2 / α)) := by gcongr
      _ = 288 * 10 ^ 6 * (α⁻¹ * Real.log (2 / α) ^ 3) := by ring
      _ ≤ 2 * 10 ^ 12 * (α⁻¹ * Real.log (2 / α) ^ 3) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 2 * 10 ^ 12 * α⁻¹ * Real.log (2 / α) ^ 3 := by ring
  have hlog2_le : Real.log 2 ≤ 4 * (2 * ((m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3)) := by
    have hinv1 : 1 ≤ α⁻¹ := (one_le_inv₀ hα).mpr hα1
    have hlog2 : Real.log 2 ≤ Real.log (2 / α) :=
      Real.log_le_log zero_lt_two ((le_div_iff₀ hα).mpr (by linarith only [hα1]))
    have hsq : (1 / 4 : ℝ) ≤ Real.log (2 / α) ^ 2 := by nlinarith only [hlog_ge]
    have hcube : (1 / 4 : ℝ) * Real.log (2 / α) ≤ Real.log (2 / α) ^ 3 := by
      calc (1 / 4 : ℝ) * Real.log (2 / α) ≤ Real.log (2 / α) ^ 2 * Real.log (2 / α) :=
            mul_le_mul_of_nonneg_right hsq hlog_pos.le
        _ = Real.log (2 / α) ^ 3 := by ring
    calc Real.log 2 ≤ Real.log (2 / α) := hlog2
      _ ≤ 4 * Real.log (2 / α) ^ 3 := by linarith only [hcube]
      _ = 4 * (2 * (1 / 2 * Real.log (2 / α) ^ 3)) := by ring
      _ ≤ 4 * (2 * ((m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3)) := by
          have h2m_ge : (1 / 2 : ℝ) ≤ (m : ℝ) * α⁻¹ := by nlinarith only [hm1_r, hinv1]
          gcongr
  have hCd_le : 2 * C_d * (2 * 10 ^ 12 + 4) ≤ max 1 (2 * C_d * (2 * 10 ^ 12 + 4)) :=
    le_max_right _ _
  rw [h2_div, Nat.cast_mul, Nat.cast_ofNat]
  calc C_d * (2 * (m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / δ) ^ 2 * Real.log (4 / α) + Real.log 2)
      = C_d * (2 * (m : ℝ) * (ε⁻¹ ^ 2 * Real.log (2 / δ) ^ 2 * Real.log (4 / α)) +
          Real.log 2) := by ring
    _ ≤ C_d * (2 * (m : ℝ) * (2 * 10 ^ 12 * α⁻¹ * Real.log (2 / α) ^ 3) +
          4 * (2 * ((m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3))) := by gcongr
    _ = (2 * C_d * (2 * 10 ^ 12 + 4)) * ((m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3) := by ring
    _ ≤ max 1 (2 * C_d * (2 * 10 ^ 12 + 4)) * ((m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3) :=
        mul_le_mul_of_nonneg_right hCd_le (by positivity)
    _ = max 1 (2 * C_d * (2 * 10 ^ 12 + 4)) * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3 := by ring

private lemma lowNorm_holder_diff_bound {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) {B' T : BohrSet G} {A A' : Finset G}
    (hA'B' : setDilationTwo A' ⊆ B'.toFinset) {α : ℝ} (hα : 0 < α)
    (hA' : α * (#B'.toFinset : ℝ) ≤ (#A' : ℝ)) {m : ℕ} (hm : 1 ≤ m)
    (hm_low : 2 * Real.log (2 / α) ≤ (m : ℝ))
    (hdbl : normLP (addConv (addConv (normMeasFn A) (indFn A))
      (addConv (normMeasFn T.toFinset) (normMeasFn T.toFinset)) -
        addConv (normMeasFn A) (indFn A)) B'.toFinset (4 * m) ≤ (1 / 32) * α) :
    let D := setDilationTwo A'
    let g := addConv (normMeasFn A) (indFn A)
    let F_diff := addConv g (addConv (normMeasFn T.toFinset) (normMeasFn T.toFinset)) - g
    |innerProd F_diff (normMeasFn D)| ≤ (1 / 16) * α := by
  classical
  dsimp only
  let D : Finset G := setDilationTwo A'
  let g : G → ℝ := addConv (normMeasFn A) (indFn A)
  let F_diff : G → ℝ := addConv g (addConv (normMeasFn T.toFinset) (normMeasFn T.toFinset)) - g
  have hB'pos : (0 : ℝ) < (#B'.toFinset : ℝ) := Nat.cast_pos.mpr B'.card_toFinset_pos
  have hD_card : #D = #A' := card_setDilationTwo_of_odd hodd A'
  have hA'pos : (0 : ℝ) < (#A' : ℝ) := lt_of_lt_of_le (mul_pos hα hB'pos) hA'
  have hD_pos : (0 : ℝ) < (#D : ℝ) := by rw [hD_card]; exact hA'pos
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
  have h4m0 : (0 : ℝ) < 4 * (m : ℝ) := by positivity
  have h4m_gt1 : (1 : ℝ) < 4 * (m : ℝ) := by linarith
  let q : ℝ := (4 * (m : ℝ)) / (4 * (m : ℝ) - 1)
  have hconj : (4 * (m : ℝ)).HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨h4m_gt1, ?_⟩
    dsimp [q]; field_simp; ring
  have hq_pos : 0 < q := hconj.symm.pos
  have hinner_eq : innerProd F_diff (normMeasFn D) =
      (#B'.toFinset : ℝ) * 𝔼 x ∈ B'.toFinset, F_diff x * normMeasFn D x := by
    simp only [innerProd_def, Finset.expect_eq_sum_div_card]
    rw [mul_div_cancel₀ _ hB'pos.ne']
    symm
    refine Finset.sum_subset (Finset.subset_univ B'.toFinset) fun x _ hxB' ↦ ?_
    have hxD : x ∉ D := fun hxD ↦ hxB' (hA'B' hxD)
    rw [normMeasFn_def, indFn_of_notMem hxD, zero_div, mul_zero]
  have hhold_lp := abs_expect_mul_le_normLP_mul F_diff (normMeasFn D) B'.toFinset hconj
  have hq_norm : (#B'.toFinset : ℝ) * normLP (normMeasFn D) B'.toFinset q =
      ((#B'.toFinset : ℝ) / (#D : ℝ)) ^ (4 * (m : ℝ))⁻¹ := by
    have hsum_D : ∑ x ∈ B'.toFinset, ‖normMeasFn D x‖ ^ q = (#D : ℝ) ^ (1 - q) := by
      have hsub_sum : ∑ x ∈ B'.toFinset, ‖normMeasFn D x‖ ^ q =
          ∑ _x ∈ D, (#D : ℝ) ^ (-q) := by
        rw [← Finset.sum_subset hA'B' (fun x _ hxD ↦ by
          have h0 : normMeasFn D x = 0 := by rw [normMeasFn_def, indFn_of_notMem hxD, zero_div]
          rw [h0, norm_zero, Real.zero_rpow hq_pos.ne'])]
        refine Finset.sum_congr rfl fun x hxD ↦ ?_
        have hval : normMeasFn D x = (#D : ℝ)⁻¹ := by
          simp [normMeasFn_def, indFn_of_mem hxD, div_eq_inv_mul]
        rw [hval, Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.inv_rpow hD_pos.le,
          Real.rpow_neg hD_pos.le]
      have hq_gt1 : 1 < q := hconj.symm.lt
      rw [hsub_sum, Finset.sum_const, nsmul_eq_mul,
        ← Real.rpow_one_add' hD_pos.le (by linarith : 1 + -q ≠ 0), sub_eq_add_neg]
    rw [normLP_def, Finset.expect_eq_sum_div_card,
      Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hB'pos.le,
      hsum_D, ← Real.rpow_mul hD_pos.le]
    have h1q : (4 * (m : ℝ))⁻¹ + q⁻¹ = 1 := hconj.inv_add_inv_eq_one
    have hq_exp : (1 - q) * q⁻¹ = -(4 * (m : ℝ))⁻¹ := by
      have hq_ne : q ≠ 0 := hq_pos.ne'
      rw [sub_mul, one_mul, mul_inv_cancel₀ hq_ne]
      linarith
    rw [hq_exp, Real.div_rpow hB'pos.le hD_pos.le]
    calc (#B'.toFinset : ℝ) * ((#D : ℝ) ^ (-(4 * (m : ℝ))⁻¹) / (#B'.toFinset : ℝ) ^ q⁻¹)
        = ((#B'.toFinset : ℝ) ^ (1 : ℝ) / (#B'.toFinset : ℝ) ^ q⁻¹) *
            (#D : ℝ) ^ (-(4 * (m : ℝ))⁻¹) := by rw [Real.rpow_one]; ring
      _ = (#B'.toFinset : ℝ) ^ ((1 : ℝ) - q⁻¹) * (#D : ℝ) ^ (-(4 * (m : ℝ))⁻¹) := by
          rw [← Real.rpow_sub hB'pos]
      _ = (#B'.toFinset : ℝ) ^ (4 * (m : ℝ))⁻¹ / (#D : ℝ) ^ (4 * (m : ℝ))⁻¹ := by
          rw [show (1 : ℝ) - q⁻¹ = (4 * (m : ℝ))⁻¹ by linarith,
            Real.rpow_neg hD_pos.le, div_eq_mul_inv]
  have hcard_ratio : ((#B'.toFinset : ℝ) / (#D : ℝ)) ^ (4 * (m : ℝ))⁻¹ ≤ 2 := by
    have hratio_le : (#B'.toFinset : ℝ) / (#D : ℝ) ≤ α⁻¹ := by
      rw [div_le_iff₀ hD_pos, hD_card, inv_mul_eq_div, le_div_iff₀ hα]
      linarith
    have halpha_bound : α⁻¹ ^ (4 * (m : ℝ))⁻¹ ≤ 2 := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_inv]
      have hlogα : -Real.log α ≤ Real.log (2 / α) := by
        rw [Real.log_div two_ne_zero hα.ne']
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hexp : -Real.log α * (4 * (m : ℝ))⁻¹ ≤ Real.log 2 := by
        have h2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        rw [← div_eq_mul_inv, div_le_iff₀ h4m0]
        nlinarith
      exact (Real.exp_le_exp.mpr hexp).trans_eq (Real.exp_log zero_lt_two)
    exact (Real.rpow_le_rpow (by positivity) hratio_le (by positivity)).trans halpha_bound
  have hdbl_r : normLP F_diff B'.toFinset (4 * (m : ℝ)) ≤ (1 / 32) * α := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hdbl
  calc |innerProd F_diff (normMeasFn D)|
      = (#B'.toFinset : ℝ) * |𝔼 x ∈ B'.toFinset, F_diff x * normMeasFn D x| := by
        rw [hinner_eq, abs_mul, abs_of_pos hB'pos]
    _ ≤ (#B'.toFinset : ℝ) * (normLP F_diff B'.toFinset (4 * (m : ℝ)) *
          normLP (normMeasFn D) B'.toFinset q) :=
        mul_le_mul_of_nonneg_left hhold_lp hB'pos.le
    _ = ((#B'.toFinset : ℝ) * normLP (normMeasFn D) B'.toFinset q) *
          normLP F_diff B'.toFinset (4 * (m : ℝ)) := by ring
    _ = ((#B'.toFinset : ℝ) / (#D : ℝ)) ^ (4 * (m : ℝ))⁻¹ *
          normLP F_diff B'.toFinset (4 * (m : ℝ)) := by rw [hq_norm]
    _ ≤ 2 * ((1 / 32) * α) :=
        mul_le_mul hcard_ratio hdbl_r (normLP_nonneg _ _ _) zero_le_two
    _ = (1 / 16) * α := by ring

private lemma lowNorm_tail_increment {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) {B B' T : BohrSet G} (_hB : B.IsRegular) (hB' : B'.IsRegular)
    {c_b c_dev : ℝ} (hc_b_pos : 0 < c_b) (hc_b : c_b ≤ c_dev * (1 / 2 : ℝ) ^ 2)
    (hB'B : B'.toFinset ⊆ (B.narrow (c_b / max 1 (B.rk : ℝ))).toFinset)
    (hdev_lemma : ∀ {A₀ T₀ : Finset G}, A₀ ⊆ B.toFinset → T₀.Nonempty →
      ∀ {α₀ : ℝ}, 0 < α₀ → α₀ * (#B.toFinset : ℝ) ≤ (#A₀ : ℝ) →
      ∀ {lam τ₀ : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ τ₀ →
      τ₀ ≤ c_dev * lam ^ 2 / max 1 (B.rk : ℝ) → T₀ ⊆ (B.narrow τ₀).toFinset →
      ∀ x ∈ (B.narrow τ₀).toFinset,
        addConv (normMeasFn A₀) (addConv (indFn A₀) (addConv (normMeasFn T₀) (normMeasFn T₀))) x ≤
          (1 - 2 * lam ^ 2) * α₀ →
        (1 + lam) * α₀ ≤ finSupNorm (addConv (indFn A₀) (normMeasFn T₀)))
    {A A' : Finset G} (hAB : A ⊆ B.toFinset) (hA'B' : setDilationTwo A' ⊆ B'.toFinset)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hA : α * (#B.toFinset : ℝ) ≤ (#A : ℝ)) (hA' : α * (#B'.toFinset : ℝ) ≤ (#A' : ℝ))
    {m : ℕ} (hm : 1 ≤ m) (hm_low : 2 * Real.log (2 / α) ≤ (m : ℝ))
    (hnorm : normLP (addConv (normMeasFn A) (indFn A)) B'.toFinset (2 * (m : ℝ)) ≤ 10 * α)
    (hl1 : normLP (addConv (normMeasFn A) (indFn A)) B'.toFinset 1 < (3 / 2) * α)
    (h3ap : threeAPCount A A' A < (1 / 4) * α * (#A : ℝ) * (#A' : ℝ))
    {ε δ τ : ℝ} (hε : ε = Real.sqrt α / 1000) (hδ : δ = α / 1000)
    (hτ_pos : 0 < τ) (hτ_le1 : τ ≤ 1)
    (h12d'τ : 12 * max 1 (B'.rk : ℝ) * τ ≤ δ ^ (4 * m))
    (hT_le : T ≤ B'.narrow τ)
    (hT_ap : ∀ t ∈ T.toFinset,
      normLP (fun x ↦ addConv (normMeasFn A) (indFn A) (x + t) -
          addConv (normMeasFn A) (indFn A) x) B'.toFinset (2 * ((2 * m : ℕ) : ℝ)) ≤
        ε * normLP (fun x ↦ addConv (normMeasFn A) (indFn A) x *
            (1 - addConv (normMeasFn A) (indFn A) x)) B'.toFinset ((2 * m : ℕ) : ℝ) ^ (1 / 2 : ℝ) +
          ε ^ (2 - 1 / ((2 * m : ℕ) : ℝ)) *
            normLP (fun x ↦ addConv (normMeasFn A) (indFn A) x *
              (1 - addConv (normMeasFn A) (indFn A) x)) B'.toFinset 1 ^
              (1 / (2 * ((2 * m : ℕ) : ℝ))) +
          δ) :
    (3 / 2) * α ≤ finSupNorm (addConv (indFn A) (normMeasFn T.toFinset)) := by
  classical
  let g : G → ℝ := addConv (normMeasFn A) (indFn A)
  let f : G → ℝ := fun x ↦ g x * (1 - g x)
  have hg_nonneg : ∀ x, 0 ≤ g x := addConv_nonneg (normMeasFn_nonneg A) (indFn_nonneg A)
  have hg_le1 : ∀ x, g x ≤ 1 := addConv_normMeasFn_le_one A A
  have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
  have hB'pos : (0 : ℝ) < (#B'.toFinset : ℝ) := Nat.cast_pos.mpr B'.card_toFinset_pos
  have hApos : (0 : ℝ) < (#A : ℝ) := lt_of_lt_of_le (mul_pos hα hBpos) hA
  have hA'pos : (0 : ℝ) < (#A' : ℝ) := lt_of_lt_of_le (mul_pos hα hB'pos) hA'
  have hA'ne : A'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hA'pos)
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  have hf_le_g : ∀ x, ‖f x‖ ≤ ‖g x‖ := fun x ↦ by
    have hfx0 : 0 ≤ f x := mul_nonneg (hg_nonneg x) (sub_nonneg.mpr (hg_le1 x))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hfx0, abs_of_nonneg (hg_nonneg x)]
    exact mul_le_of_le_one_right (hg_nonneg x) (by linarith [hg_nonneg x])
  have hfm_le : normLP f B'.toFinset (2 * (m : ℝ)) ≤ 10 * α := by
    have h1 : normLP f B'.toFinset (2 * (m : ℝ)) ≤ normLP g B'.toFinset (2 * (m : ℝ)) := by
      simp only [normLP_def]
      refine Real.rpow_le_rpow
        (Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.expect_le_expect fun x _ ↦
          Real.rpow_le_rpow (norm_nonneg _) (hf_le_g x) (by positivity))
        (by positivity)
    exact h1.trans hnorm
  have hf1_le : normLP f B'.toFinset 1 ≤ 5 * α := by
    have h1 : normLP f B'.toFinset 1 ≤ normLP g B'.toFinset 1 := by
      simp only [normLP_def]
      refine Real.rpow_le_rpow
        (Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.expect_le_expect fun x _ ↦
          Real.rpow_le_rpow (norm_nonneg _) (hf_le_g x) zero_le_one)
        (inv_nonneg.mpr zero_le_one)
    exact h1.trans (by linarith)
  have herr_le : ε * normLP f B'.toFinset ((2 * m : ℕ) : ℝ) ^ (1 / 2 : ℝ) +
      ε ^ (2 - 1 / ((2 * m : ℕ) : ℝ)) *
        normLP f B'.toFinset 1 ^ (1 / (2 * ((2 * m : ℕ) : ℝ))) +
      δ ≤ (15 / 1000) * α := by
    have ht1 : ε * normLP f B'.toFinset ((2 * m : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (4 / 1000) * α := by
      have hsqrt_le : normLP f B'.toFinset ((2 * m : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
          4 * Real.sqrt α := by
        have hsq : (normLP f B'.toFinset ((2 * m : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤
            (4 * Real.sqrt α) ^ 2 := by
          rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (normLP_nonneg _ _ _), mul_pow,
            Real.sq_sqrt hα.le]
          norm_num
          linarith only [hfm_le, hα]
        nlinarith [Real.sqrt_nonneg α,
          Real.rpow_nonneg (normLP_nonneg f B'.toFinset ((2 * m : ℕ) : ℝ)) (1 / 2 : ℝ)]
      calc ε * normLP f B'.toFinset ((2 * m : ℕ) : ℝ) ^ (1 / 2 : ℝ)
          ≤ (Real.sqrt α / 1000) * (4 * Real.sqrt α) := by
            rw [hε]; exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = (4 / 1000) * (Real.sqrt α) ^ 2 := by ring
        _ = (4 / 1000) * α := by rw [Real.sq_sqrt hα.le]
    have ht2 := hε ▸ eps_rpow_l1_bound hα (hm.trans (Nat.le_mul_of_pos_left m zero_lt_two))
      (normLP_nonneg _ _ _) hf1_le
    rw [hδ]; linarith
  have hT_ap' : ∀ t ∈ T.toFinset,
      normLP (fun x ↦ g (x + t) - g x) B'.toFinset (4 * m) ≤
        ε * normLP f B'.toFinset ((2 * m : ℕ) : ℝ) ^ (1 / 2 : ℝ) +
          ε ^ (2 - 1 / ((2 * m : ℕ) : ℝ)) *
            normLP f B'.toFinset 1 ^ (1 / (2 * ((2 * m : ℕ) : ℝ))) +
          δ := fun t ht ↦ by
    have h1 := hT_ap t ht
    have h4m : (2 * ((2 * m : ℕ) : ℝ)) = 4 * (m : ℝ) := by push_cast; ring
    exact h4m ▸ h1
  have hnegT : ∀ t ∈ T.toFinset, -t ∈ T.toFinset := fun t ht ↦ by
    rw [BohrSet.mem_toFinset_iff] at ht ⊢
    intro ψ hψ
    have h1 := ht ψ hψ
    have hnorm_sub : ‖ψ (-t) - 1‖ = ‖ψ t - 1‖ := by
      have hmul : ψ (-t) - 1 = -(ψ (-t)) * (ψ t - 1) := by
        have hzero : ψ (-t) * ψ t = 1 := by
          rw [← ψ.map_add_eq_mul, neg_add_cancel, ψ.map_zero_eq_one]
        calc ψ (-t) - 1 = ψ (-t) - ψ (-t) * ψ t := by rw [hzero]
          _ = -(ψ (-t)) * (ψ t - 1) := by ring
      rw [hmul, norm_mul, norm_neg, ψ.norm_apply, one_mul]
    rwa [hnorm_sub]
  have hdbl := normLP_double_conv_sub_le hB' T.toFinset_nonempty
    hnegT hτ_pos.le hδ0 hδ1 hm
    (by nlinarith [le_max_right (1 : ℝ) (B'.rk : ℝ)])
    (BohrSet.toFinset_mono hT_le) hg_nonneg hg_le1 hT_ap'
  have hdbl_le :
      normLP (addConv g (addConv (normMeasFn T.toFinset) (normMeasFn T.toFinset)) - g)
        B'.toFinset (4 * m) ≤ (1 / 32) * α := by
    rw [hδ] at hdbl; linarith
  let D : Finset G := setDilationTwo A'
  have hD_card : #D = #A' := card_setDilationTwo_of_odd hodd A'
  have hD_pos : (0 : ℝ) < (#D : ℝ) := by rw [hD_card]; exact hA'pos
  let F_diff : G → ℝ :=
    addConv g (addConv (normMeasFn T.toFinset) (normMeasFn T.toFinset)) - g
  have hholder : |innerProd F_diff (normMeasFn D)| ≤ (1 / 16) * α :=
    lowNorm_holder_diff_bound hodd hA'B' hα hA' hm hm_low hdbl_le
  have h3ap_eq : innerProd g (normMeasFn D) = threeAPCount A A' A / ((#A : ℝ) * (#A' : ℝ)) := by
    have h1 : threeAPCount A A' A = innerProd (addConv (indFn A) (indFn A)) (indFn D) :=
      threeAPCount_eq_innerProd_addConv hodd A A' A
    rw [h1, ← hD_card]
    simp only [innerProd_def, g, addConv_def, normMeasFn_def, div_eq_inv_mul]
    calc ∑ x : G, (∑ y : G, (#A : ℝ)⁻¹ * indFn A y * indFn A (x - y)) * ((#D : ℝ)⁻¹ * indFn D x)
        = ∑ x : G, ((#A : ℝ) * (#D : ℝ))⁻¹ *
            ((∑ y : G, indFn A y * indFn A (x - y)) * indFn D x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [mul_inv]; ring
      _ = (#A : ℝ)⁻¹ * (#D : ℝ)⁻¹ *
            ∑ x : G, (∑ y : G, indFn A y * indFn A (x - y)) * indFn D x := by
          rw [← Finset.mul_sum, mul_inv]
      _ = ((#A : ℝ) * (#D : ℝ))⁻¹ *
            ∑ x : G, (∑ y : G, indFn A y * indFn A (x - y)) * indFn D x := by
          rw [mul_inv]
  have havg_lt : innerProd (addConv g (addConv (normMeasFn T.toFinset) (normMeasFn T.toFinset)))
      (normMeasFn D) < (5 / 16) * α := by
    have h1 : innerProd g (normMeasFn D) < (1 / 4) * α := by
      rw [h3ap_eq, div_lt_iff₀ (by positivity)]
      linarith
    have h2 : innerProd (addConv g (addConv (normMeasFn T.toFinset) (normMeasFn T.toFinset)))
        (normMeasFn D) - innerProd g (normMeasFn D) = innerProd F_diff (normMeasFn D) := by
      simp only [innerProd_def, F_diff, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have habs_u := (abs_le.mp hholder).2
    linarith
  have hex_x : ∃ x ∈ D,
      addConv g (addConv (normMeasFn T.toFinset) (normMeasFn T.toFinset)) x ≤ (1 / 2) * α := by
    by_contra! hall
    have hsum_gt : (5 / 16) * α < innerProd
        (addConv g (addConv (normMeasFn T.toFinset) (normMeasFn T.toFinset))) (normMeasFn D) := by
      have hD_ne : D.Nonempty := Finset.card_pos.mp (by rw [hD_card]; exact hA'ne.card_pos)
      have hsum : innerProd (addConv g (addConv (normMeasFn T.toFinset) (normMeasFn T.toFinset)))
          (normMeasFn D) =
          (#D : ℝ)⁻¹ * ∑ x ∈ D,
            addConv g (addConv (normMeasFn T.toFinset) (normMeasFn T.toFinset)) x := by
        simp only [innerProd_def, normMeasFn_def, div_eq_inv_mul, Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ D) (fun x _ hx ↦ by simp [indFn_of_notMem hx])]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [indFn_of_mem hx, mul_one, mul_comm]
      rw [hsum, lt_inv_mul_iff₀ hD_pos]
      calc (#D : ℝ) * ((5 / 16) * α) < (#D : ℝ) * ((1 / 2) * α) := by nlinarith
        _ = ∑ _x ∈ D, ((1 / 2) * α) := by simp [nsmul_eq_mul]
        _ < ∑ x ∈ D, addConv g (addConv (normMeasFn T.toFinset) (normMeasFn T.toFinset)) x :=
            Finset.sum_lt_sum_of_nonempty hD_ne hall
    linarith
  obtain ⟨x, hxD, hx_le⟩ := hex_x
  let τ_b : ℝ := c_b / max 1 (B.rk : ℝ)
  have hτ_b_pos : 0 < τ_b := div_pos hc_b_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
  have hx_mem : x ∈ (B.narrow τ_b).toFinset := hB'B (hA'B' hxD)
  have hT_sub_b : T.toFinset ⊆ (B.narrow τ_b).toFinset :=
    (BohrSet.toFinset_mono (hT_le.trans (B'.narrow_le_self hτ_le1))).trans hB'B
  have hdev_cond : addConv (normMeasFn A)
      (addConv (indFn A) (addConv (normMeasFn T.toFinset) (normMeasFn T.toFinset))) x ≤
      (1 - 2 * (1 / 2 : ℝ) ^ 2) * α := by
    have hident : addConv (normMeasFn A)
        (addConv (indFn A) (addConv (normMeasFn T.toFinset) (normMeasFn T.toFinset))) x =
        addConv g (addConv (normMeasFn T.toFinset) (normMeasFn T.toFinset)) x := by
      dsimp [g]; rw [addConv_assoc]
    rw [hident]; linarith
  have hτ_dev : τ_b ≤ c_dev * (1 / 2 : ℝ) ^ 2 / max 1 (B.rk : ℝ) :=
    div_le_div_of_nonneg_right hc_b (by positivity)
  have hlam : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdev_res := hdev_lemma hAB T.toFinset_nonempty hα hA hlam hτ_b_pos.le hτ_dev
    hT_sub_b x hx_mem hdev_cond
  exact (by linarith only [hα] : (3 / 2) * α ≤ (1 + (1 / 2 : ℝ)) * α).trans hdev_res

/-- **Proposition 5.2**: Small $L^{2m}(B')$ norm of convolution and few 3APs implies a density
increment. Given an odd-order finite abelian group $G$, regular Bohr sets $B$ and $B'$ with
$B' \le B_{c_b / \max(1, \mathrm{rk}(B))}$, $A \subseteq B$ and $2 \cdot A' \subseteq B'$ of
relative densities $\ge \alpha > 0$, and $\|\mu_A * 1_A\|_{L^{2m}(B')} \le 10\alpha$ for
$m \ge C_m \log(2/\alpha)$, either $T(A, A', A) \ge \frac{1}{4}\alpha |A| |A'|$ or there is a
regular sub-Bohr set $T \le B'$ of rank $\le d + C_d m \alpha^{-1} \log(2/\alpha)^3$ and radius
$\ge c_r \min(\rho', 2) \alpha^{C_e m} / \max(1, d)^3$ such that
$\|1_A * \mu_T\|_\infty \ge \frac{3}{2}\alpha$. -/
theorem densityIncrement_bohr_lowNorm :
    ∃ c_b > (0 : ℝ), ∃ C_m > (0 : ℝ), ∃ C_d > (0 : ℝ),
      ∃ c_r > (0 : ℝ), ∃ C_e > (0 : ℝ),
      ∀ {G : Type*} [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
        ∀ {B B' : BohrSet G}, B.IsRegular → B'.IsRegular → 0 < B'.radius →
        B'.toFinset ⊆ (B.narrow (c_b / max 1 (B.rk : ℝ))).toFinset →
        ∀ {A A' : Finset G}, A ⊆ B.toFinset → setDilationTwo A' ⊆ B'.toFinset →
        ∀ {α : ℝ}, 0 < α →
        α * (#B.toFinset : ℝ) ≤ (#A : ℝ) →
        α * (#B'.toFinset : ℝ) ≤ (#A' : ℝ) →
        ∀ {m : ℕ}, C_m * Real.log (2 / α) ≤ (m : ℝ) →
        normLP (addConv (normMeasFn A) (indFn A)) B'.toFinset (2 * m) ≤ 10 * α →
        (1 / 4) * α * (#A : ℝ) * (#A' : ℝ) ≤ threeAPCount A A' A ∨
        ∃ T : BohrSet G,
          T ≤ B' ∧ T.IsRegular ∧ 0 < T.radius ∧
          (T.rk : ℝ) ≤ (B'.rk : ℝ) + C_d * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3 ∧
          c_r * min B'.radius 2 * α ^ (C_e * (m : ℝ)) / (max 1 (B'.rk : ℝ)) ^ 3 ≤ T.radius ∧
          (3 / 2) * α ≤ finSupNorm (addConv (indFn A) (normMeasFn T.toFinset)) := by
  obtain ⟨c_τ, hc_τ, C_d, hC_d, c_r, hc_r, hbohr⟩ := almostPeriodicity_bohr
  obtain ⟨c_dev, hc_dev, hdev_lemma⟩ := deviation_to_densityIncrement
  let c_b : ℝ := min (1 / 96) (c_dev * (1 / 2) ^ 2)
  have hc_b : 0 < c_b := lt_min (by norm_num) (by positivity)
  let c₀ : ℝ := min (c_τ / 2) (1 / 48)
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by norm_num)
  let C_d' : ℝ := max 1 (2 * C_d * (2 * 10 ^ 12 + 4))
  let c_r' : ℝ := min 1 (c_r * (c₀ / 48) / (8 * C_d'))
  refine ⟨c_b, hc_b, 2, by norm_num, C_d', by positivity, c_r', by positivity, 107, by norm_num, ?_⟩
  intro G _ _ hodd B B' hB hB' hρ' hB'B A A' hAB hA'B' α hα hA hA' m hm_low hnorm
  classical
  by_cases h3ap : (1 / 4) * α * (#A : ℝ) * (#A' : ℝ) ≤ threeAPCount A A' A
  · exact Or.inl h3ap
  · push Not at h3ap
    right
    have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
    have hApos : (0 : ℝ) < (#A : ℝ) := lt_of_lt_of_le (mul_pos hα hBpos) hA
    have hAne : A.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hApos)
    have hα1 : α ≤ 1 := by
      have : (#A : ℝ) ≤ (#B.toFinset : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
      nlinarith
    have hα_lt : α < 2 / 3 :=
      lowNorm_alpha_lt_two_thirds hB hc_b.le (min_le_left _ _) hB'B hAB hA'B' hA h3ap
    have hlog_ge : 1 / 2 ≤ Real.log (2 / α) :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
        (Real.log_le_log zero_lt_two ((le_div_iff₀ hα).mpr (by linarith)))
    have hlog_pos : 0 < Real.log (2 / α) := by linarith
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by linarith
    have hm : 1 ≤ m := Nat.cast_le (α := ℝ).mp (by simpa using hm1_r)
    by_cases hl1 : (3 / 2) * α ≤ normLP (addConv (normMeasFn A) (indFn A)) B'.toFinset 1
    · refine ⟨B', le_rfl, hB', hρ', ?_, ?_,
        hl1.trans (normLP_addConv_one_le_finSupNorm A B'.toFinset fun x ↦
          ⟨fun hx ↦ by rw [← neg_neg x, ← B'.neg_toFinset, Finset.mem_neg]; exact ⟨-x, hx, rfl⟩,
           fun hx ↦ by rw [← B'.neg_toFinset, Finset.mem_neg]; exact ⟨x, hx, rfl⟩⟩)⟩
      · have : 0 ≤ C_d' * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3 := by positivity
        linarith
      · have hmin_le : min B'.radius 2 ≤ B'.radius := min_le_left _ _
        have hα_pow : α ^ (107 * (m : ℝ)) ≤ 1 :=
          Real.rpow_le_one hα.le hα1 (by positivity)
        have hden_ge1 : 1 ≤ (max 1 (B'.rk : ℝ)) ^ 3 := one_le_pow₀ (le_max_left 1 _)
        have hcr_le1 : c_r' ≤ 1 := min_le_left 1 _
        calc c_r' * min B'.radius 2 * α ^ (107 * (m : ℝ)) / (max 1 (B'.rk : ℝ)) ^ 3
            ≤ 1 * B'.radius * 1 / 1 := by
              refine div_le_div₀ (by positivity) ?_ zero_lt_one hden_ge1
              exact mul_le_mul (mul_le_mul hcr_le1 hmin_le (by positivity) zero_le_one)
                hα_pow (by positivity) (by positivity)
          _ = B'.radius := by ring
    · push Not at hl1
      let ε : ℝ := Real.sqrt α / 1000
      let δ : ℝ := α / 1000
      have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by
        have : Real.sqrt α ≤ 1 := Real.sqrt_le_one.mpr hα1
        dsimp [ε]; linarith⟩
      have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by dsimp [δ]; linarith⟩
      let τ₀ : ℝ := c₀ * (δ / 2) ^ (4 * m) / (max 1 (B'.rk : ℝ) * Real.log (2 / δ))
      have hlogδ_ge : 1 / 2 ≤ Real.log (2 / δ) :=
        (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
          (Real.log_le_log zero_lt_two ((le_div_iff₀ hδ_mem.1).mpr (by linarith [hδ_mem.2])))
      have hτ₀_pos : 0 < τ₀ := by dsimp [τ₀]; positivity
      obtain ⟨s, hs, hB'τ_reg⟩ := (B'.narrow τ₀).exists_regular_narrow
      let τ : ℝ := s * τ₀
      have hτ_pos : 0 < τ := mul_pos (by linarith [hs.1]) hτ₀_pos
      have hB'τ_eq : B'.narrow τ = (B'.narrow τ₀).narrow s :=
        (B'.narrow_narrow hτ₀_pos.le (by linarith [hs.1])).symm
      have hB'τ_reg' : (B'.narrow τ).IsRegular := by rwa [hB'τ_eq]
      have hτ_le_τ₀ : τ ≤ τ₀ := (mul_le_mul_of_nonneg_right hs.2 hτ₀_pos.le).trans_eq (one_mul _)
      have hτ_ge_half : τ₀ / 2 ≤ τ :=
        (mul_le_mul_of_nonneg_right hs.1 hτ₀_pos.le).trans_eq' (by ring)
      have hτ_le1 : τ ≤ 1 := by
        have h1 : (δ / 2) ^ (4 * m) ≤ 1 := pow_le_one₀ (by positivity) (by linarith [hδ_mem.2])
        have h2 : (1 : ℝ) ≤ max 1 (B'.rk : ℝ) := le_max_left 1 _
        have h3 : c₀ ≤ 1 / 48 := min_le_right _ _
        refine hτ_le_τ₀.trans ?_
        dsimp [τ₀]
        exact (div_le_one (by positivity)).mpr (by nlinarith)
      have h12d'τ : 12 * max 1 (B'.rk : ℝ) * τ ≤ δ ^ (4 * m) := by
        have h1 : max 1 (B'.rk : ℝ) * τ₀ ≤ c₀ * (δ / 2) ^ (4 * m) / Real.log (2 / δ) := by
          dsimp [τ₀]
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have hcomm : max 1 (B'.rk : ℝ) * (c₀ * (δ / 2) ^ (4 * m)) * Real.log (2 / δ) =
              c₀ * (δ / 2) ^ (4 * m) * (max 1 (B'.rk : ℝ) * Real.log (2 / δ)) := by ring
          rw [hcomm]
        have h2 : c₀ * (δ / 2) ^ (4 * m) / Real.log (2 / δ) ≤ (1 / 24) * δ ^ (4 * m) := by
          have hc₀2 : c₀ ≤ 1 / 48 := min_le_right _ _
          have hpow_le : (δ / 2) ^ (4 * m) ≤ δ ^ (4 * m) :=
            pow_le_pow_left₀ (by positivity) (by linarith [hδ_mem.1]) _
          rw [div_le_iff₀ (by linarith)]
          nlinarith [pow_nonneg hδ_mem.1.le (4 * m)]
        calc 12 * max 1 (B'.rk : ℝ) * τ = 12 * (max 1 (B'.rk : ℝ) * τ) := by ring
          _ ≤ 12 * (max 1 (B'.rk : ℝ) * τ₀) := by gcongr
          _ ≤ 12 * ((1 / 24) * δ ^ (4 * m)) := by linarith
          _ ≤ δ ^ (4 * m) := by nlinarith [pow_nonneg hδ_mem.1.le (4 * m)]
      have hτ_cond : τ ≤ c_τ * (δ / 2) ^ (2 * (2 * m)) /
          (max 1 (B'.rk : ℝ) * Real.log (2 / (δ * ((#A : ℝ) / (#A : ℝ))))) := by
        rw [div_self hApos.ne', mul_one, show 2 * (2 * m) = 4 * m by ring]
        refine hτ_le_τ₀.trans ?_
        have hc₀_le : c₀ ≤ c_τ := min_le_of_left_le (half_le_self hc_τ.le)
        have hnum : c₀ * (δ / 2) ^ (4 * m) ≤ c_τ * (δ / 2) ^ (4 * m) :=
          mul_le_mul_of_nonneg_right hc₀_le (pow_nonneg (by positivity) _)
        dsimp [τ₀]
        exact div_le_div_of_nonneg_right hnum
          (mul_nonneg (le_trans zero_le_one (le_max_left 1 _)) (le_trans (by norm_num) hlogδ_ge))
      have hK_add := lowNorm_add_narrow_card hB hc_b.le (min_le_of_left_le (by norm_num))
          hB'B hAB hα hA hτ_le1
      have ⟨T, hT_le, hT_reg, hT_rad, hT_rk, hT_rad_ge, hT_ap⟩ :=
        hbohr hAne hAne (B'.narrow τ).toFinset_nonempty (by rw [div_self hApos.ne'])
          hB' hρ' hε_mem hδ_mem hτ_pos hB'τ_reg' Finset.Subset.rfl
          (hm.trans (Nat.le_mul_of_pos_left m zero_lt_two)) hτ_cond (K := 2 / α) hK_add
      have hη1 : (#A : ℝ) / (#A : ℝ) = 1 := div_self hApos.ne'
      rw [hη1, mul_one] at hT_rk hT_rad_ge
      rw [Real.sqrt_one, mul_one] at hT_rad_ge
      have hS_ratio :
          2 * (#(B'.narrow τ).toFinset : ℝ) / (#(B'.narrow τ).toFinset : ℝ) = 2 :=
        mul_div_cancel_right₀ 2 (Nat.cast_pos.mpr (B'.narrow τ).card_toFinset_pos).ne'
      rw [hS_ratio] at hT_rk hT_rad_ge
      set d' : ℝ := C_d * (((2 * m : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / δ) ^ 2 *
        Real.log (2 * (2 / α)) + Real.log 2)
      obtain ⟨hlogδ_le, hd'_le⟩ := lowNorm_d'_bound hC_d hα hα1 hm1_r hlog_ge rfl rfl hδ_mem
      have hd'_le' : d' ≤ C_d' * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3 := hd'_le
      refine ⟨T, hT_le.trans (B'.narrow_le_self hτ_le1), hT_reg, hT_rad,
        hT_rk.trans (by linarith only [hd'_le']), ?_, ?_⟩
      · have hlog4_ge1 : (1 : ℝ) ≤ 2 * (2 / α) := by
          have : (1 : ℝ) ≤ 2 / α := (one_le_div hα).mpr (by linarith only [hα1])
          linarith only [this]
        have hd'_pos : 0 < d' :=
          mul_pos hC_d (add_pos_of_nonneg_of_pos
            (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
              (sq_nonneg _)) (Real.log_nonneg hlog4_ge1))
            (Real.log_pos one_lt_two))
        have hτ_low :
            c₀ * (δ / 2) ^ (4 * m) / (2 * (max 1 (B'.rk : ℝ) * Real.log (2 / δ))) ≤ τ := by
          have hτ₀_div : τ₀ / 2 =
              c₀ * (δ / 2) ^ (4 * m) / (2 * (max 1 (B'.rk : ℝ) * Real.log (2 / δ))) := by
            dsimp [τ₀]; ring
          exact hτ₀_div ▸ hτ_ge_half
        exact lowNorm_radius_bound hc₀ (le_max_left 1 _) hc_r.le hα hα_lt.le
          hρ' hm rfl hδ_mem.1 hτ_pos hτ_le1 hτ_low (le_max_left 1 _) hlog_pos hlogδ_le hd'_le'
          hd'_pos hT_rad_ge
      · exact lowNorm_tail_increment hodd hB hB' hc_b (min_le_right _ _) hB'B
          (hdev_lemma hB)
          hAB hA'B' hα hα1 hA hA' hm hm_low hnorm hl1 h3ap rfl rfl hτ_pos hτ_le1 h12d'τ hT_le
          hT_ap

end LowNorm

end Papers.arxiv_1810_12791
