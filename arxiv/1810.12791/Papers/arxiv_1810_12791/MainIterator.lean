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

public import Papers.arxiv_1810_12791.TwoSetIterator

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Bohr-Set Density-Increment Iterator

Formalizes Section 5 (Part 3: Proposition 5.7 `\label{prop:mainIterator}`) of Thomas F. Bloom and
Olof Sisask, *"Logarithmic bounds for Roth's theorem via almost-periodicity"* (`arXiv:1810.12791`,
Discrete Analysis 2019:4):

- **Main iterator (`mainIterator`)**: given a regular Bohr set $B$ of rank $d$ and radius
  $\rho > 0$ in an odd-order finite abelian group $G$ and $A \subseteq B$ of relative density
  $\ge \alpha > 0$, either
  $T(A) \ge \exp(-C \max(1, d) \log(2 \max(1, d) / \alpha)) |A|^2$ or there exists a regular
  Bohr set $T$ with $T \subseteq B$, $\rho(T) \le \rho$, $T \le B$ or $T \le 2 \cdot B_2$
  ($B_2 \le B$), $\mathrm{rk}(T) \le d + C \alpha^{-1} \log(2/\alpha)^4$, and
  $\rho(T) \ge c \min(\rho, 2) \alpha^{C \log(2/\alpha)} / \max(1, d)^5$ such that
  $\|1_A * \mu_T\|_\infty \ge \frac{9}{8}\alpha$.

## Main declarations

- `Papers.arxiv_1810_12791.mainIterator`

## Source correspondence

Source: `bloomsisask2019.tex` (`arXiv:1810.12791`):
- Section 5, Proposition 5.7 (`\label{prop:mainIterator}`, lines 471–486): `mainIterator`.

## Formalization notes

- In Proposition 5.7 (`\label{prop:mainIterator}`, line 474), replacing $d \log(d / \alpha)$ by
  $\max(1, d) \log(2 \max(1, d) / \alpha)$ avoids vanishing at $d = 0$ and $d = 1, \alpha = 1$
  (for instance $A = B = \{-1, 0, 1\} \subset \mathbb{Z}/5\mathbb{Z}$, where $T(A) = 5 < 9$).
  In the radius lower bound (line 475), combining Proposition 5.5's $\max(1, d)^3$ denominator with
  the $\max(1, d)^2$ narrowing factor of $B^{(2)}$ and normalizing `min B.radius 2` yields
  $\max(1, d)^5$ and $\min(\rho, 2)$; moreover, applying Proposition 5.5 on $2 \cdot B^{(2)}$
  produces $T \subseteq B$, $\rho(T) \le \rho$, and $T \le B$ or $T \le 2 \cdot B_2$ for a
  sub-Bohr set $B_2 \le B$.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_1810_12791

/-! ### Main Iterator (Proposition 5.7) -/

section MainIterator

/-- Relates $|(A - x) \cap B|$ to the convolution $(1_A * \mu_B)(x)$ when $B = -B$. -/
lemma card_sub_inter_eq_card_mul_addConv {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B : Finset G) (hnegB : -B = B) (x : G) :
    (#((A.image (· + (-x))) ∩ B) : ℝ) = (#B : ℝ) * addConv (indFn A) (normMeasFn B) x := by
  by_cases hB : B = ∅
  · simp [hB, addConv_def, normMeasFn_def]
  · have hBpos : (0 : ℝ) < (#B : ℝ) :=
      Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB).card_pos
    have hmul : (#B : ℝ) * addConv (indFn A) (normMeasFn B) x =
        ∑ y : G, indFn A y * indFn B (x - y) := by
      simp only [addConv_def, normMeasFn_def, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [mul_left_comm (indFn A y) ((#B : ℝ)⁻¹), ← mul_assoc,
        mul_inv_cancel₀ hBpos.ne', one_mul]
    rw [hmul]
    have hcard : #((A.image (· + (-x))) ∩ B) = #(A.filter (fun y ↦ x - y ∈ B)) := by
      refine Finset.card_bij (fun z _ ↦ z + x) ?_ ?_ ?_
      · intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
        obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hz1
        have hyx : y + (-x) + x = y := neg_add_cancel_right y x
        rw [hyx]
        refine Finset.mem_filter.mpr ⟨hyA, ?_⟩
        have hneg : -(y + (-x)) ∈ B := by
          rw [← hnegB]; exact Finset.mem_neg.mpr ⟨y + (-x), hz2, rfl⟩
        have heq : -(y + (-x)) = x - y := by abel
        rwa [heq] at hneg
      · intro z₁ _ z₂ _ h; exact add_right_cancel h
      · intro y hy
        obtain ⟨hyA, hxyB⟩ := Finset.mem_filter.mp hy
        refine ⟨y + (-x), Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hyA, ?_⟩,
          neg_add_cancel_right y x⟩
        have hneg : -(x - y) ∈ B := by
          rw [← hnegB]; exact Finset.mem_neg.mpr ⟨x - y, hxyB, rfl⟩
        have heq : -(x - y) = y + (-x) := by abel
        rwa [heq] at hneg
    rw [hcard, Finset.card_filter, Nat.cast_sum]
    rw [← Finset.sum_subset (Finset.subset_univ A) (fun y _ hyA ↦ by simp [indFn_of_notMem hyA])]
    refine Finset.sum_congr rfl fun y hyA ↦ ?_
    simp only [indFn_of_mem hyA, one_mul]
    by_cases hxy : x - y ∈ B <;> simp [hxy, indFn_of_mem, indFn_of_notMem]

private lemma finSupNorm_addConv_sub_inter_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B T : Finset G) (x : G) :
    finSupNorm (addConv (indFn ((A.image (· + (-x))) ∩ B)) (normMeasFn T)) ≤
      finSupNorm (addConv (indFn A) (normMeasFn T)) := by
  refine finSupNorm_le _ (finSupNorm_nonneg _) fun y ↦ ?_
  have hnn : 0 ≤ addConv (indFn ((A.image (· + (-x))) ∩ B)) (normMeasFn T) y :=
    addConv_nonneg (indFn_nonneg _) (normMeasFn_nonneg _) y
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hle : addConv (indFn ((A.image (· + (-x))) ∩ B)) (normMeasFn T) y ≤
      addConv (indFn A) (normMeasFn T) (y + x) := by
    simp only [addConv_def]
    calc ∑ z : G, indFn ((A.image (· + (-x))) ∩ B) z * normMeasFn T (y - z)
        ≤ ∑ z : G, indFn (A.image (· + (-x))) z * normMeasFn T (y - z) := by
          refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right ?_ (normMeasFn_nonneg T _)
          by_cases hz : z ∈ (A.image (· + (-x))) ∩ B
          · rw [indFn_of_mem hz, indFn_of_mem (Finset.mem_of_mem_inter_left hz)]
          · rw [indFn_of_notMem hz]; exact indFn_nonneg _ _
      _ = ∑ z : G, indFn A (z + x) * normMeasFn T ((y + x) - (z + x)) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          have hmem : z ∈ A.image (· + (-x)) ↔ z + x ∈ A := by
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨a, ha, rfl⟩; simpa using ha
            · intro h; exact ⟨z + x, h, add_neg_cancel_right z x⟩
          have hsub : y - z = (y + x) - (z + x) := by abel
          by_cases hz : z ∈ A.image (· + (-x))
          · have hzx : z + x ∈ A := hmem.mp hz
            rw [indFn_of_mem hz, indFn_of_mem hzx, hsub]
          · have hzx : z + x ∉ A := fun h ↦ hz (hmem.mpr h)
            rw [indFn_of_notMem hz, indFn_of_notMem hzx, zero_mul, zero_mul]
      _ = ∑ u : G, indFn A u * normMeasFn T ((y + x) - u) :=
          Fintype.sum_equiv (Equiv.addRight x) _ _ fun _ ↦ rfl
  exact hle.trans
    ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (norm_apply_le_finSupNorm _ _)))

/-- A non-negative function on a non-empty finite type attains its `finSupNorm`. -/
lemma exists_finSupNorm_attained {G : Type*} [Fintype G] [Nonempty G]
    (f : G → ℝ) (hf0 : ∀ x, 0 ≤ f x) :
    ∃ x : G, finSupNorm f ≤ f x := by
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨x, finSupNorm_le _ (hf0 x) fun y ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hf0 y)]
  exact hx y (Finset.mem_univ y)

private lemma card_narrow_ge_any_radius {G : Type*} [AddCommGroup G] [Fintype G]
    (B : BohrSet G) (hρ : 0 < B.radius) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (τ / 2) ^ (3 * B.rk) * (#B.toFinset : ℝ) ≤ #(B.narrow τ).toFinset := by
  by_cases hρ2 : B.radius ≤ 2
  · exact B.card_narrow_ge hρ2 hτ
  · push Not at hρ2
    have hB_univ : B.toFinset = Finset.univ := by
      ext x
      rw [BohrSet.mem_toFinset_iff]
      refine ⟨fun _ ↦ Finset.mem_univ x, fun _ ψ _ ↦ ?_⟩
      calc ‖ψ x - 1‖ ≤ ‖ψ x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [ψ.norm_apply, norm_one]; norm_num
        _ ≤ B.radius := hρ2.le
    by_cases hnar2 : 2 < τ * B.radius
    · have hnar_univ : (B.narrow τ).toFinset = Finset.univ := by
        ext x
        rw [BohrSet.mem_toFinset_iff]
        refine ⟨fun _ ↦ Finset.mem_univ x, fun _ ψ _ ↦ ?_⟩
        rw [B.narrow_radius_of_nonneg hτ.1]
        calc ‖ψ x - 1‖ ≤ ‖ψ x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [ψ.norm_apply, norm_one]; norm_num
          _ ≤ τ * B.radius := hnar2.le
      rw [hB_univ, hnar_univ]
      have hτ_pow : (τ / 2) ^ (3 * B.rk) ≤ 1 :=
        pow_le_one₀ (by linarith only [hτ.1]) (by linarith only [hτ.2])
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hτ_pow
    · push Not at hnar2
      let B₀ : BohrSet G := B.narrow (2 / B.radius)
      let τ₀ : ℝ := τ * B.radius / 2
      have hB₀_rad : B₀.radius = 2 := by
        dsimp [B₀]
        rw [B.narrow_radius_of_nonneg (by positivity)]
        field_simp
      have hB₀_eq : B₀.toFinset = B.toFinset := by
        rw [hB_univ]
        ext x
        rw [BohrSet.mem_toFinset_iff]
        refine ⟨fun _ ↦ Finset.mem_univ x, fun _ ψ _ ↦ ?_⟩
        rw [hB₀_rad]
        calc ‖ψ x - 1‖ ≤ ‖ψ x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [ψ.norm_apply, norm_one]; norm_num
      have hτ₀_mem : τ₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by dsimp [τ₀]; exact div_nonneg (mul_nonneg hτ.1 hρ.le) zero_le_two,
          by dsimp [τ₀]; linarith only [hnar2]⟩
      have hB₀_nar : B₀.narrow τ₀ = B.narrow τ := by
        ext
        · rfl
        · rw [B₀.narrow_radius_of_nonneg hτ₀_mem.1, B.narrow_radius_of_nonneg hτ.1, hB₀_rad]
          dsimp [τ₀]; ring
      have hτ_le_τ₀ : τ ≤ τ₀ := by
        dsimp [τ₀]
        have h1 : 1 ≤ B.radius / 2 := by linarith only [hρ2]
        calc τ = τ * 1 := (mul_one τ).symm
          _ ≤ τ * (B.radius / 2) := mul_le_mul_of_nonneg_left h1 hτ.1
          _ = τ * B.radius / 2 := by ring
      have hnar := B₀.card_narrow_ge hB₀_rad.le hτ₀_mem
      rw [hB₀_eq, hB₀_nar] at hnar
      have hrk : B₀.rk = B.rk := B.narrow_rk _
      rw [hrk] at hnar
      have hpow : (τ / 2) ^ (3 * B.rk) ≤ (τ₀ / 2) ^ (3 * B.rk) :=
        pow_le_pow_left₀ (by linarith only [hτ.1]) (by linarith only [hτ_le_τ₀]) _
      exact (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hnar

private lemma mainIterator_threeAP_bound (rk : ℕ)
    {α c₁ c₂ K_c C_3 cardA cardB₁ cardB₂ cardA₁ cardA₂ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hc₁ : 0 < c₁) (hc₁_le1 : c₁ ≤ 1) (hc₂ : 0 < c₂) (hc₂_le1 : c₂ ≤ 1)
    (hKc_ge10 : 10 ≤ K_c) (hKc_div : 16 / (c₁ * c₂) ≤ K_c)
    (hC_3 : C_3 = 12 * (2 * Real.log K_c + 2) + 1)
    (hB₁ : (c₁ * α / (4 * max 1 (rk : ℝ))) ^ (3 * rk) * cardA ≤ cardB₁)
    (hB₂ : (c₂ / (4 * max 1 (rk : ℝ))) ^ (3 * rk) *
      (c₁ * α / (4 * max 1 (rk : ℝ))) ^ (3 * rk) * cardA ≤ cardB₂)
    (hA₁ : (3 / 4 * α) * cardB₁ ≤ cardA₁) (hA₂ : (3 / 4 * α) * cardB₂ ≤ cardA₂)
    (hcardA : 0 ≤ cardA) (hcardB₁ : 0 ≤ cardB₁) (hcardB₂ : 0 ≤ cardB₂) :
    Real.exp (-C_3 * max 1 (rk : ℝ) * Real.log (2 * max 1 (rk : ℝ) / α)) * cardA ^ 2 ≤
      (1 / 4) * (3 / 4 * α) * cardA₁ * cardA₂ := by
  let d₁ : ℝ := max 1 (rk : ℝ)
  have hd₁_ge1 : 1 ≤ d₁ := le_max_left 1 _
  have hrk_le_d₁ : (rk : ℝ) ≤ d₁ := le_max_right 1 _
  have hKc_pos : 0 < K_c := by positivity
  have hKc_ge1 : 1 ≤ K_c := by linarith only [hKc_ge10]
  have hlog2 : 1 / 2 ≤ Real.log (2 / α) :=
    (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two ((le_div_iff₀ hα).mpr (by linarith only [hα1])))
  have hfactor1 : α / (K_c * d₁) ≤ c₁ * α / (4 * d₁) := by
    have h1 : 4 / c₁ ≤ K_c := by
      calc 4 / c₁ ≤ 16 / (c₁ * c₂) := by
            rw [div_le_div_iff₀ hc₁ (by positivity)]; nlinarith only [hc₁, hc₂, hc₂_le1]
        _ ≤ K_c := hKc_div
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc α * (4 * d₁) = (4 / c₁) * c₁ * α * d₁ := by field_simp
      _ ≤ K_c * c₁ * α * d₁ := by gcongr
      _ = c₁ * α * (K_c * d₁) := by ring
  have hfactor2 : α / (K_c * d₁) ≤ c₂ / (4 * d₁) := by
    have h1 : 4 / c₂ ≤ K_c := by
      calc 4 / c₂ ≤ 16 / (c₁ * c₂) := by
            rw [div_le_div_iff₀ hc₂ (by positivity)]; nlinarith only [hc₁, hc₂, hc₁_le1]
        _ ≤ K_c := hKc_div
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc α * (4 * d₁) ≤ 1 * (4 * d₁) := by nlinarith only [hα1, hd₁_ge1]
      _ = (4 / c₂) * c₂ * d₁ := by field_simp
      _ ≤ K_c * c₂ * d₁ := by gcongr
      _ = c₂ * (K_c * d₁) := by ring
  have hfactor3 : (α / (K_c * d₁)) ^ (3 : ℕ) ≤ (27 / 256 : ℝ) * α ^ 3 := by
    rw [div_pow]
    have hden : (256 : ℝ) ≤ (K_c * d₁) ^ (3 : ℕ) := by
      have : 10 ≤ K_c * d₁ := by nlinarith only [hKc_ge10, hd₁_ge1]
      calc (256 : ℝ) ≤ 10 ^ (3 : ℕ) := by norm_num
        _ ≤ (K_c * d₁) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) this 3
    calc α ^ (3 : ℕ) / (K_c * d₁) ^ (3 : ℕ) ≤ α ^ (3 : ℕ) / 256 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ ≤ (27 / 256 : ℝ) * α ^ (3 : ℕ) := by nlinarith only [pow_nonneg hα.le 3]
  have hexp_bound : Real.exp (-C_3 * d₁ * Real.log (2 * d₁ / α)) ≤
      (α / (K_c * d₁)) ^ (9 * rk + 3) := by
    have hlog_big : 1 / 2 ≤ Real.log (2 * d₁ / α) :=
      hlog2.trans (Real.log_le_log (by positivity) (by
        rw [div_le_div_iff₀ hα hα]; nlinarith only [hd₁_ge1, hα]))
    have hlog_ratio :
        Real.log (K_c * d₁ / α) ≤ (2 * Real.log K_c + 2) * Real.log (2 * d₁ / α) := by
      have heq : K_c * d₁ / α = (K_c / 2) * (2 * d₁ / α) := by ring
      rw [heq, Real.log_mul (by positivity) (by positivity)]
      have hlogKc : Real.log (K_c / 2) ≤ Real.log K_c :=
        Real.log_le_log (by positivity) (by linarith only [hKc_pos])
      have hlog_nn0 : 0 ≤ Real.log K_c := Real.log_nonneg hKc_ge1
      have h1_le : 1 ≤ 2 * Real.log (2 * d₁ / α) := by linarith only [hlog_big]
      calc Real.log (K_c / 2) + Real.log (2 * d₁ / α)
          ≤ Real.log K_c + Real.log (2 * d₁ / α) := by linarith only [hlogKc]
        _ ≤ Real.log K_c * (2 * Real.log (2 * d₁ / α)) + 2 * Real.log (2 * d₁ / α) := by
            have h1 : Real.log K_c * 1 ≤ Real.log K_c * (2 * Real.log (2 * d₁ / α)) :=
              mul_le_mul_of_nonneg_left h1_le hlog_nn0
            linarith only [h1, hlog_big]
        _ = (2 * Real.log K_c + 2) * Real.log (2 * d₁ / α) := by ring
    have hdeg : ((9 * rk + 3 : ℕ) : ℝ) ≤ 12 * d₁ := by
      push_cast; linarith only [hrk_le_d₁, hd₁_ge1]
    have hprod : ((9 * rk + 3 : ℕ) : ℝ) * Real.log (K_c * d₁ / α) ≤
        C_3 * d₁ * Real.log (2 * d₁ / α) := by
      have hlog_nn : 0 ≤ Real.log (K_c * d₁ / α) :=
        Real.log_nonneg ((one_le_div hα).mpr (by nlinarith only [hKc_ge10, hd₁_ge1, hα1]))
      calc ((9 * rk + 3 : ℕ) : ℝ) * Real.log (K_c * d₁ / α)
          ≤ (12 * d₁) * ((2 * Real.log K_c + 2) * Real.log (2 * d₁ / α)) :=
            mul_le_mul hdeg hlog_ratio hlog_nn (by positivity)
        _ ≤ C_3 * d₁ * Real.log (2 * d₁ / α) := by
            have hlog2d_nn : 0 ≤ d₁ * Real.log (2 * d₁ / α) :=
              mul_nonneg (by positivity) (by linarith only [hlog_big])
            rw [hC_3]; nlinarith only [hlog2d_nn]
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
    have hinv_log : Real.log (α / (K_c * d₁)) = -Real.log (K_c * d₁ / α) := by
      have : α / (K_c * d₁) = (K_c * d₁ / α)⁻¹ := by field_simp
      rw [this, Real.log_inv]
    rw [hinv_log]
    exact Real.exp_le_exp.mpr (by nlinarith only [hprod])
  have hcomb : (α / (K_c * d₁)) ^ (9 * rk + 3) * cardA ^ 2 ≤
      (1 / 4) * (3 / 4 * α) * cardA₁ * cardA₂ := by
    have hpow_split : (α / (K_c * d₁)) ^ (9 * rk + 3) =
        (α / (K_c * d₁)) ^ (3 : ℕ) * ((α / (K_c * d₁)) ^ (3 * rk)) ^ (3 : ℕ) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hpow_split]
    have h3ap_num : (27 / 256 : ℝ) * α ^ 3 * cardB₁ * cardB₂ ≤
        (1 / 4) * (3 / 4 * α) * cardA₁ * cardA₂ := by
      have hA₁_nn : 0 ≤ cardA₁ := (by positivity : 0 ≤ (3 / 4 * α) * cardB₁).trans hA₁
      calc (27 / 256 : ℝ) * α ^ 3 * cardB₁ * cardB₂
          = (1 / 4) * (3 / 4 * α) * ((3 / 4 * α) * cardB₁) * ((3 / 4 * α) * cardB₂) := by ring
        _ ≤ (1 / 4) * (3 / 4 * α) * cardA₁ * cardA₂ := by gcongr
    have h1 := pow_le_pow_left₀ (by positivity) hfactor1 (3 * rk)
    have h2 := pow_le_pow_left₀ (by positivity) hfactor2 (3 * rk)
    have hcube : ((α / (K_c * d₁)) ^ (3 * rk)) ^ (3 : ℕ) ≤
        (c₁ * α / (4 * d₁)) ^ (3 * rk) *
          ((c₂ / (4 * d₁)) ^ (3 * rk) * (c₁ * α / (4 * d₁)) ^ (3 * rk)) := by
      calc ((α / (K_c * d₁)) ^ (3 * rk)) ^ (3 : ℕ)
          = (α / (K_c * d₁)) ^ (3 * rk) *
              ((α / (K_c * d₁)) ^ (3 * rk) * (α / (K_c * d₁)) ^ (3 * rk)) := by ring
        _ ≤ (c₁ * α / (4 * d₁)) ^ (3 * rk) *
              ((c₂ / (4 * d₁)) ^ (3 * rk) * (c₁ * α / (4 * d₁)) ^ (3 * rk)) := by gcongr
    calc (α / (K_c * d₁)) ^ (3 : ℕ) * ((α / (K_c * d₁)) ^ (3 * rk)) ^ (3 : ℕ) * cardA ^ 2
        ≤ ((27 / 256 : ℝ) * α ^ 3) *
            ((c₁ * α / (4 * d₁)) ^ (3 * rk) *
              ((c₂ / (4 * d₁)) ^ (3 * rk) * (c₁ * α / (4 * d₁)) ^ (3 * rk))) * cardA ^ 2 := by
          gcongr
      _ = (27 / 256 : ℝ) * α ^ 3 * ((c₁ * α / (4 * d₁)) ^ (3 * rk) * cardA) *
            ((c₂ / (4 * d₁)) ^ (3 * rk) * (c₁ * α / (4 * d₁)) ^ (3 * rk) * cardA) := by ring
      _ ≤ (27 / 256 : ℝ) * α ^ 3 * cardB₁ * cardB₂ := by gcongr
      _ ≤ (1 / 4) * (3 / 4 * α) * cardA₁ * cardA₂ := h3ap_num
  exact (mul_le_mul_of_nonneg_right hexp_bound (sq_nonneg _)).trans hcomb

private lemma mainIterator_rad_bound {α α' c₁ c₂ c_r c_r₀ c_34 C_e C_e₀ ρ d₁ radB' radT : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hα' : 0 < α') (hα'_def : α' = 3 / 4 * α)
    (hc₁ : 0 < c₁) (hc₁_le1 : c₁ ≤ 1) (hc₂ : 0 < c₂) (hc₂_le1 : c₂ ≤ 1)
    (hc_r₀ : 0 < c_r₀) (hc_34 : 0 < c_34)
    (hc_34_def : c_34 = ((3 / 4 : ℝ) ^ 2) ^ (3 * C_e₀ * Real.log (8 / 3)))
    (hC_e₀ : 0 < C_e₀) (hC_e : 6 * C_e₀ + 2 ≤ C_e) (hc_r : c_r ≤ c_r₀ * (c₁ * c₂ / 4) * c_34)
    (hρ : 0 < ρ) (hd₁ : 1 ≤ d₁)
    (hB'_rad : (c₁ * c₂ / 4) * (α / d₁ ^ 2) * ρ ≤ radB')
    (hT_rad : c_r₀ * min radB' 2 * α' ^ (C_e₀ * Real.log (2 / α')) / d₁ ^ 3 ≤ radT) :
    c_r * min ρ 2 * α ^ (C_e * Real.log (2 / α)) / d₁ ^ 5 ≤ radT := by
  have hlog2 : 1 / 2 ≤ Real.log (2 / α) :=
    (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two ((le_div_iff₀ hα).mpr (by linarith only [hα1])))
  have hlog2_pos : 0 < Real.log (2 / α) := by linarith only [hlog2]
  have hlog_α' : Real.log (2 / α') ≤ 3 * Real.log (2 / α) := by
    have heq : 2 / α' = (4 / 3) * (2 / α) := by rw [hα'_def]; field_simp
    rw [heq, Real.log_mul (by norm_num) (by positivity)]
    have h43 : Real.log (4 / 3) ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log 2 ≤ 2 * Real.log (2 / α) := by
      linarith only [hlog2, Real.log_two_lt_d9]
    linarith only [h43, h2]
  have hmin_ge : (c₁ * c₂ / 4) * (α / d₁ ^ 2) * min ρ 2 ≤ min radB' 2 := by
    have hf_nn : 0 ≤ (c₁ * c₂ / 4) * (α / d₁ ^ 2) := by positivity
    have hf_le1 : (c₁ * c₂ / 4) * (α / d₁ ^ 2) ≤ 1 := by
      have h1 : c₁ * c₂ / 4 ≤ 1 := by nlinarith only [hc₁_le1, hc₂_le1, hc₁, hc₂]
      have h2 : α / d₁ ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hα1, hd₁]
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ((one_mul _).trans_le h2)
    refine le_min ?_ ?_
    · calc (c₁ * c₂ / 4) * (α / d₁ ^ 2) * min ρ 2
          ≤ (c₁ * c₂ / 4) * (α / d₁ ^ 2) * ρ :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hf_nn
        _ ≤ radB' := hB'_rad
    · calc (c₁ * c₂ / 4) * (α / d₁ ^ 2) * min ρ 2
          ≤ 1 * 2 := mul_le_mul hf_le1 (min_le_right _ _)
            (le_min hρ.le zero_le_two) zero_le_one
        _ = 2 := one_mul 2
  have hrpow_ge : c_34 * α ^ (6 * C_e₀ * Real.log (2 / α)) ≤
      α' ^ (C_e₀ * Real.log (2 / α')) := by
    have hα'1 : α' ≤ 1 := by rw [hα'_def]; linarith only [hα1, hα]
    have hstep1 : α' ^ (3 * C_e₀ * Real.log (2 / α)) ≤ α' ^ (C_e₀ * Real.log (2 / α')) :=
      Real.rpow_le_rpow_of_exponent_ge hα' hα'1 (by nlinarith only [hlog_α', hC_e₀])
    refine le_trans ?_ hstep1
    rcases le_or_gt α (3 / 4) with hle34 | hgt34
    · have hsq : α ^ (2 : ℝ) ≤ α' := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hα'_def]
        nlinarith only [hle34, hα]
      calc c_34 * α ^ (6 * C_e₀ * Real.log (2 / α))
          ≤ 1 * α ^ (6 * C_e₀ * Real.log (2 / α)) := by
            have hc34_le1 : c_34 ≤ 1 := by
              rw [hc_34_def]; exact Real.rpow_le_one (by positivity) (by norm_num) (by positivity)
            gcongr
        _ = (α ^ (2 : ℝ)) ^ (3 * C_e₀ * Real.log (2 / α)) := by
            rw [one_mul, ← Real.rpow_mul hα.le]; congr 1; ring
        _ ≤ α' ^ (3 * C_e₀ * Real.log (2 / α)) :=
            Real.rpow_le_rpow (by positivity) hsq (by positivity)
    · have hα_pow1 : α ^ (6 * C_e₀ * Real.log (2 / α)) ≤ 1 :=
        Real.rpow_le_one hα.le hα1 (by positivity)
      have hlog_le_83 : 3 * C_e₀ * Real.log (2 / α) ≤ 3 * C_e₀ * Real.log (8 / 3) := by
        have hdiv : 2 / α ≤ 8 / 3 := by
          rw [div_le_div_iff₀ hα (by norm_num)]; linarith only [hgt34]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hdiv) (by positivity)
      have hα'_ge : (3 / 4 : ℝ) ^ 2 ≤ α' := by rw [hα'_def]; nlinarith only [hgt34]
      calc c_34 * α ^ (6 * C_e₀ * Real.log (2 / α))
          ≤ c_34 * 1 := mul_le_mul_of_nonneg_left hα_pow1 hc_34.le
        _ = ((3 / 4 : ℝ) ^ 2) ^ (3 * C_e₀ * Real.log (8 / 3)) := by rw [hc_34_def, mul_one]
        _ ≤ ((3 / 4 : ℝ) ^ 2) ^ (3 * C_e₀ * Real.log (2 / α)) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hlog_le_83
        _ ≤ α' ^ (3 * C_e₀ * Real.log (2 / α)) :=
            Real.rpow_le_rpow (by norm_num) hα'_ge (by positivity)
  have hα_Ce : α ^ (C_e * Real.log (2 / α)) ≤ α * α ^ (6 * C_e₀ * Real.log (2 / α)) := by
    have hexp : 1 + 6 * C_e₀ * Real.log (2 / α) ≤ C_e * Real.log (2 / α) := by
      have h1 : 1 ≤ 2 * Real.log (2 / α) := by linarith only [hlog2]
      have h2 : (6 * C_e₀ + 2) * Real.log (2 / α) ≤ C_e * Real.log (2 / α) :=
        mul_le_mul_of_nonneg_right hC_e hlog2_pos.le
      linarith only [h1, h2]
    calc α ^ (C_e * Real.log (2 / α))
        ≤ α ^ (1 + 6 * C_e₀ * Real.log (2 / α)) :=
          Real.rpow_le_rpow_of_exponent_ge hα hα1 hexp
      _ = α * α ^ (6 * C_e₀ * Real.log (2 / α)) := by
          rw [Real.rpow_add hα, Real.rpow_one]
  have hmin_nn : 0 ≤ min ρ 2 := le_min hρ.le zero_le_two
  have hradB'_nn : 0 ≤ radB' :=
    (by positivity : 0 ≤ (c₁ * c₂ / 4) * (α / d₁ ^ 2) * ρ).trans hB'_rad
  have hminB'_nn : 0 ≤ min radB' 2 := le_min hradB'_nn zero_le_two
  calc c_r * min ρ 2 * α ^ (C_e * Real.log (2 / α)) / d₁ ^ 5
      ≤ (c_r₀ * (c₁ * c₂ / 4) * c_34) * min ρ 2 *
          (α * α ^ (6 * C_e₀ * Real.log (2 / α))) / d₁ ^ 5 := by
        gcongr
    _ = c_r₀ * ((c₁ * c₂ / 4) * (α / d₁ ^ 2) * min ρ 2) *
          (c_34 * α ^ (6 * C_e₀ * Real.log (2 / α))) / d₁ ^ 3 := by
        have hd_pow : d₁ ^ 5 = d₁ ^ 2 * d₁ ^ 3 := by ring
        rw [hd_pow, ← div_div]
        ring
    _ ≤ c_r₀ * min radB' 2 * α' ^ (C_e₀ * Real.log (2 / α')) / d₁ ^ 3 := by gcongr
    _ ≤ radT := hT_rad

/-- **Proposition 5.7 (`\label{prop:mainIterator}`, Main iterator)**: given a regular Bohr set
$B$ of rank $d$ and radius $\rho > 0$ in an odd-order finite abelian group $G$ and $A \subseteq B$
of relative density $\ge \alpha > 0$, either
$T(A) \ge \exp(-C \max(1, d) \log(2 \max(1, d) / \alpha)) |A|^2$ or there exists a regular
Bohr set $T$ with $T \subseteq B$, $\rho(T) \le \rho$ ($T \le B$ or $T \le 2 \cdot B_2$ for some
$B_2 \le B$), $\mathrm{rk}(T) \le d + C \alpha^{-1} \log(2/\alpha)^4$, and
$\rho(T) \ge c \min(\rho, 2) \alpha^{C \log(2/\alpha)} / \max(1, d)^5$ such that
$\|1_A * \mu_T\|_\infty \ge \frac{9}{8}\alpha$. -/
theorem mainIterator :
    ∃ C_d > (0 : ℝ), ∃ c_r > (0 : ℝ), ∃ C_e > (0 : ℝ), ∃ C_3 > (0 : ℝ),
      ∀ {G : Type*} [AddCommGroup G] [Fintype G] (hodd : Odd (Fintype.card G))
        {B : BohrSet G}, B.IsRegular → 0 < B.radius →
        ∀ {A : Finset G}, A ⊆ B.toFinset →
        ∀ {α : ℝ}, 0 < α → α * (#B.toFinset : ℝ) ≤ (#A : ℝ) →
        Real.exp (-C_3 * max 1 (B.rk : ℝ) * Real.log (2 * max 1 (B.rk : ℝ) / α)) * (#A : ℝ) ^ 2 ≤
            threeAPCountSelf A ∨
        ∃ T : BohrSet G,
          (T ≤ B ∨ ∃ B₂ : BohrSet G, B₂ ≤ B ∧ T ≤ B₂.dilateTwo hodd) ∧
          T.toFinset ⊆ B.toFinset ∧ T.radius ≤ B.radius ∧ T.IsRegular ∧ 0 < T.radius ∧
          (T.rk : ℝ) ≤ (B.rk : ℝ) + C_d * α⁻¹ * Real.log (2 / α) ^ 4 ∧
          c_r * min B.radius 2 * α ^ (C_e * Real.log (2 / α)) / (max 1 (B.rk : ℝ)) ^ 5 ≤
            T.radius ∧
          (9 / 8) * α ≤ finSupNorm (addConv (indFn A) (normMeasFn T.toFinset)) := by
  obtain ⟨c_ts, hc_ts, htwoscales⟩ := twoScales_bourgain
  obtain ⟨c_b, hc_b, C_d₀, hC_d₀, c_r₀, hc_r₀, C_e₀, hC_e₀, htwoiter⟩ := twoSetIterator
  let c₁ : ℝ := min (1 / 2) (min c_ts (1 / 24))
  have hc₁ : 0 < c₁ := lt_min (by norm_num) (lt_min hc_ts (by norm_num))
  let c₂ : ℝ := min (1 / 2) (min (c_b / 2) (1 / 24))
  have hc₂ : 0 < c₂ := lt_min (by norm_num) (lt_min (by positivity) (by norm_num))
  let c_34 : ℝ := ((3 / 4 : ℝ) ^ 2) ^ (3 * C_e₀ * Real.log (8 / 3))
  have hc_34 : 0 < c_34 := by positivity
  let C_d : ℝ := max 1 (162 * C_d₀)
  let c_r : ℝ := min (c₁ * c₂ / 4) (c_r₀ * (c₁ * c₂ / 4) * c_34)
  let C_e : ℝ := 6 * C_e₀ + 2
  let K_c : ℝ := max 10 (16 / (c₁ * c₂))
  let C_3 : ℝ := 12 * (2 * Real.log K_c + 2) + 1
  have hKc_ge1 : (1 : ℝ) ≤ K_c := (by norm_num : (1 : ℝ) ≤ 10).trans (le_max_left 10 _)
  have hC_3 : 0 < C_3 := by
    have : 0 ≤ Real.log K_c := Real.log_nonneg hKc_ge1
    dsimp [C_3]; linarith only [this]
  refine ⟨C_d, by positivity, c_r, by positivity, C_e, by positivity, C_3, hC_3, ?_⟩
  intro G _ _ hodd B hB hρ A hAB α hα hA
  classical
  have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
  have hApos : (0 : ℝ) < (#A : ℝ) := lt_of_lt_of_le (by positivity) hA
  have hα1 : α ≤ 1 := by
    have : (#A : ℝ) ≤ (#B.toFinset : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
    nlinarith
  have hlog2 : 1 / 2 ≤ Real.log (2 / α) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two ((le_div_iff₀ hα).mpr (by linarith)))
  have hlog2_pos : 0 < Real.log (2 / α) := by linarith
  let d₁ : ℝ := max 1 (B.rk : ℝ)
  have hd₁_ge1 : 1 ≤ d₁ := le_max_left 1 _
  have hrk_le_d₁ : (B.rk : ℝ) ≤ d₁ := le_max_right 1 _
  let τ₁ : ℝ := c₁ * α / d₁
  have hτ₁_pos : 0 < τ₁ := by dsimp [τ₁]; positivity
  have hτ₁_le_half : τ₁ ≤ 1 / 2 := by
    dsimp [τ₁]
    rw [div_le_iff₀ (by positivity)]
    have hc₁_le : c₁ ≤ 1 / 2 := min_le_left _ _
    nlinarith
  obtain ⟨s₁, hs₁, hB₁_reg⟩ := (B.narrow τ₁).exists_regular_narrow
  let B₁ : BohrSet G := B.narrow (s₁ * τ₁)
  have hB₁_eq : B₁ = (B.narrow τ₁).narrow s₁ :=
    (B.narrow_narrow hτ₁_pos.le (by linarith [hs₁.1])).symm
  have hB₁_reg' : B₁.IsRegular := by rwa [hB₁_eq]
  have hs₁_pos : 0 < s₁ := by linarith [hs₁.1]
  have hs₁τ₁_le1 : s₁ * τ₁ ≤ 1 := by nlinarith [hs₁.2]
  have hB₁_le_B : B₁ ≤ B := B.narrow_le_self hs₁τ₁_le1
  have hB₁_rad : B₁.radius = s₁ * τ₁ * B.radius := B.narrow_radius_of_nonneg (by positivity)
  have hB₁_rad_pos : 0 < B₁.radius := by rw [hB₁_rad]; positivity
  have hB₁_rad_ge : (c₁ / 2) * (α / d₁) * B.radius ≤ B₁.radius := by
    rw [hB₁_rad]
    have h1 : (1 / 2) * (c₁ * α / d₁) ≤ s₁ * τ₁ := by dsimp [τ₁]; nlinarith [hs₁.1]
    calc (c₁ / 2) * (α / d₁) * B.radius = ((1 / 2) * (c₁ * α / d₁)) * B.radius := by ring
      _ ≤ (s₁ * τ₁) * B.radius := mul_le_mul_of_nonneg_right h1 hρ.le
  let τ₂ : ℝ := c₂ / d₁
  have hτ₂_pos : 0 < τ₂ := by dsimp [τ₂]; positivity
  have hτ₂_le_half : τ₂ ≤ 1 / 2 := by
    dsimp [τ₂]
    rw [div_le_iff₀ (by positivity)]
    have hc₂_le : c₂ ≤ 1 / 2 := min_le_left _ _
    nlinarith
  obtain ⟨s₂, hs₂, hB₂_reg⟩ := (B₁.narrow τ₂).exists_regular_narrow
  let B₂ : BohrSet G := B₁.narrow (s₂ * τ₂)
  have hB₂_eq : B₂ = (B₁.narrow τ₂).narrow s₂ :=
    (B₁.narrow_narrow hτ₂_pos.le (by linarith [hs₂.1])).symm
  have hB₂_reg' : B₂.IsRegular := by rwa [hB₂_eq]
  have hs₂_pos : 0 < s₂ := by linarith [hs₂.1]
  have hs₂τ₂_le1 : s₂ * τ₂ ≤ 1 := by nlinarith [hs₂.2]
  have hB₂_le_B₁ : B₂ ≤ B₁ := B₁.narrow_le_self hs₂τ₂_le1
  have hB₂_rad : B₂.radius = s₂ * τ₂ * B₁.radius := B₁.narrow_radius_of_nonneg (by positivity)
  have hB₂_rad_pos : 0 < B₂.radius := by rw [hB₂_rad]; positivity
  have hB₂_rad_ge : (c₁ * c₂ / 4) * (α / d₁ ^ 2) * B.radius ≤ B₂.radius := by
    rw [hB₂_rad]
    have h1 : (1 / 2) * (c₂ / d₁) ≤ s₂ * τ₂ := by dsimp [τ₂]; nlinarith [hs₂.1]
    calc (c₁ * c₂ / 4) * (α / d₁ ^ 2) * B.radius
        = ((1 / 2) * (c₂ / d₁)) * ((c₁ / 2) * (α / d₁) * B.radius) := by ring
      _ ≤ (s₂ * τ₂) * B₁.radius :=
          mul_le_mul h1 hB₁_rad_ge (by positivity) (by positivity)
  have htrivial_inc : ∀ {T : BohrSet G}, T ≤ B →
      T.IsRegular → 0 < T.radius → T.rk = B.rk →
      (c₁ * c₂ / 4) * (α / d₁ ^ 2) * B.radius ≤ T.radius →
      (9 / 8) * α ≤ finSupNorm (addConv (indFn A) (normMeasFn T.toFinset)) →
      ∃ T' : BohrSet G,
        (T' ≤ B ∨ ∃ B₂ : BohrSet G, B₂ ≤ B ∧ T' ≤ B₂.dilateTwo hodd) ∧
        T'.toFinset ⊆ B.toFinset ∧ T'.radius ≤ B.radius ∧ T'.IsRegular ∧ 0 < T'.radius ∧
        (T'.rk : ℝ) ≤ (B.rk : ℝ) + C_d * α⁻¹ * Real.log (2 / α) ^ 4 ∧
        c_r * min B.radius 2 * α ^ (C_e * Real.log (2 / α)) / (max 1 (B.rk : ℝ)) ^ 5 ≤
          T'.radius ∧
        (9 / 8) * α ≤ finSupNorm (addConv (indFn A) (normMeasFn T'.toFinset)) := by
    intro T hT_le hTreg hTrad hTrk hTrad_ge hTinc
    refine ⟨T, Or.inl hT_le, BohrSet.toFinset_mono hT_le, hT_le.2, hTreg, hTrad, ?_, ?_, hTinc⟩
    · rw [hTrk]
      have h0 : 0 ≤ C_d * α⁻¹ * Real.log (2 / α) ^ 4 := by positivity
      linarith only [h0]
    · have hcr_le : c_r ≤ c₁ * c₂ / 4 := min_le_left _ _
      have hmin_le : min B.radius 2 ≤ B.radius := min_le_left _ _
      have hα_pow : α ^ (C_e * Real.log (2 / α)) ≤ α := by
        have h1 : α ^ (C_e * Real.log (2 / α)) ≤ α ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hα hα1 (by
            have hCe2 : 2 ≤ C_e := by dsimp [C_e]; linarith only [hC_e₀]
            nlinarith only [hCe2, hlog2])
        rwa [Real.rpow_one] at h1
      have hd_pow : (max 1 (B.rk : ℝ)) ^ 2 ≤ (max 1 (B.rk : ℝ)) ^ 5 :=
        pow_le_pow_right₀ hd₁_ge1 (by norm_num)
      have hmin_nn : 0 ≤ min B.radius 2 := le_min hρ.le zero_le_two
      calc c_r * min B.radius 2 * α ^ (C_e * Real.log (2 / α)) / (max 1 (B.rk : ℝ)) ^ 5
          ≤ (c₁ * c₂ / 4) * B.radius * α / (max 1 (B.rk : ℝ)) ^ 2 := by gcongr
        _ = (c₁ * c₂ / 4) * (α / d₁ ^ 2) * B.radius := by dsimp [d₁]; ring
        _ ≤ T.radius := hTrad_ge
  have hB₁_ts : B₁ ≤ B.narrow (c_ts * α / d₁) := by
    refine B.narrow_mono ?_
    have hc₁_ts : c₁ ≤ c_ts := (min_le_right _ _).trans (min_le_left _ _)
    calc s₁ * τ₁ ≤ 1 * τ₁ := mul_le_mul_of_nonneg_right hs₁.2 hτ₁_pos.le
      _ = c₁ * α / d₁ := by dsimp [τ₁]; ring
      _ ≤ c_ts * α / d₁ := by gcongr
  have hB₂_ts : B₂ ≤ B.narrow (c_ts * α / d₁) := hB₂_le_B₁.trans hB₁_ts
  rcases htwoscales hB hAB B₁.toFinset_nonempty B₂.toFinset_nonempty hα hA
      (BohrSet.toFinset_mono hB₁_ts) (BohrSet.toFinset_mono hB₂_ts) with
    ⟨x, _hxB, hx1, hx2⟩ | hsup1 | hsup2
  · let A₁ : Finset G := (A.image (· + (-x))) ∩ B₁.toFinset
    let A₂ : Finset G := (A.image (· + (-x))) ∩ B₂.toFinset
    let α' : ℝ := (3 / 4) * α
    have hα' : 0 < α' := by positivity
    have hA₁_dens : α' * (#B₁.toFinset : ℝ) ≤ (#A₁ : ℝ) := by
      rw [card_sub_inter_eq_card_mul_addConv A B₁.toFinset B₁.neg_toFinset x]
      calc α' * (#B₁.toFinset : ℝ) = (#B₁.toFinset : ℝ) * ((3 / 4) * α) := by dsimp [α']; ring
        _ ≤ (#B₁.toFinset : ℝ) * addConv (indFn A) (normMeasFn B₁.toFinset) x :=
            mul_le_mul_of_nonneg_left hx1 (Nat.cast_nonneg _)
    have hA₂_dens : α' * (#B₂.toFinset : ℝ) ≤ (#A₂ : ℝ) := by
      rw [card_sub_inter_eq_card_mul_addConv A B₂.toFinset B₂.neg_toFinset x]
      calc α' * (#B₂.toFinset : ℝ) = (#B₂.toFinset : ℝ) * ((3 / 4) * α) := by dsimp [α']; ring
        _ ≤ (#B₂.toFinset : ℝ) * addConv (indFn A) (normMeasFn B₂.toFinset) x :=
            mul_le_mul_of_nonneg_left hx2 (Nat.cast_nonneg _)
    let B' : BohrSet G := B₂.dilateTwo hodd
    have hB'_reg : B'.IsRegular := hB₂_reg'.dilateTwo hodd
    have hB'_rad_pos : 0 < B'.radius := hB₂_rad_pos
    have hB'_rk : B'.rk = B.rk :=
      (B₂.rk_dilateTwo hodd).trans ((B₁.narrow_rk _).trans (B.narrow_rk _))
    have hB'_card : #B'.toFinset = #B₂.toFinset := by
      rw [B₂.dilateTwo_toFinset_eq_setDilationTwo hodd, card_setDilationTwo_of_odd hodd]
    have hB'_dil1 : B' ≤ B₁.dilateTwo hodd := by
      rw [BohrSet.le_iff] at hB₂_le_B₁ ⊢
      exact ⟨Finset.image_subset_image hB₂_le_B₁.1, hB₂_le_B₁.2⟩
    have hB'_sub_scale : ∀ {τ_s : ℝ}, 0 ≤ τ_s → 2 * (s₂ * τ₂) ≤ τ_s →
        B'.toFinset ⊆ (B₁.narrow τ_s).toFinset := by
      intro τ_s hτs0 h2τ z hz
      rw [B₂.dilateTwo_toFinset_eq_setDilationTwo hodd, mem_setDilationTwo_iff] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [BohrSet.mem_toFinset_iff] at hy ⊢
      intro ψ hψ
      rw [B₁.narrow_freq] at hψ
      have hψ_b2 : ψ ∈ B₂.freq := hψ
      have hy_bound : ‖ψ y - 1‖ ≤ s₂ * τ₂ * B₁.radius :=
        (hy ψ hψ_b2).trans_eq hB₂_rad
      have h2y : ψ ((2 : ℕ) • y) - 1 = (ψ y + 1) * (ψ y - 1) := by
        rw [two_nsmul, ψ.map_add_eq_mul]; ring
      rw [h2y, norm_mul, B₁.narrow_radius_of_nonneg hτs0]
      have hψ1 : ‖ψ y + 1‖ ≤ 2 := by
        calc ‖ψ y + 1‖ ≤ ‖ψ y‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = 2 := by rw [ψ.norm_apply, norm_one]; norm_num
      calc ‖ψ y + 1‖ * ‖ψ y - 1‖ ≤ 2 * (s₂ * τ₂ * B₁.radius) :=
            mul_le_mul hψ1 hy_bound (norm_nonneg _) zero_le_two
        _ = (2 * (s₂ * τ₂)) * B₁.radius := by ring
        _ ≤ τ_s * B₁.radius := mul_le_mul_of_nonneg_right h2τ B₁.radius_nonneg
    have hB'_nar : B'.toFinset ⊆ (B₁.narrow (c_b / max 1 (B₁.rk : ℝ))).toFinset := by
      refine hB'_sub_scale (by positivity) ?_
      have hd_eq : max 1 (B₁.rk : ℝ) = d₁ := by dsimp [d₁]; rw [B.narrow_rk]
      rw [hd_eq]
      have hc₂_cb : 2 * c₂ ≤ c_b := by
        have h1 : c₂ ≤ c_b / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith only [h1]
      calc 2 * (s₂ * τ₂) ≤ 2 * (1 * τ₂) := by gcongr; exact hs₂.2
        _ = (2 * c₂) / d₁ := by dsimp [τ₂]; ring
        _ ≤ c_b / d₁ := by gcongr
    have hB'_sub_B₁ : B'.toFinset ⊆ B₁.toFinset := by
      have h1 := hB'_sub_scale zero_le_one
        (by nlinarith only [hs₂.2, hs₂_pos, hτ₂_le_half, hτ₂_pos])
      rwa [B₁.narrow_one] at h1
    have hA₁B₁ : A₁ ⊆ B₁.toFinset := Finset.inter_subset_right
    have hA₂B' : setDilationTwo A₂ ⊆ B'.toFinset := by
      rw [B₂.dilateTwo_toFinset_eq_setDilationTwo hodd]
      exact Finset.image_subset_image Finset.inter_subset_right
    have hA₂_dens' : α' * (#B'.toFinset : ℝ) ≤ (#A₂ : ℝ) := by rwa [hB'_card]
    rcases htwoiter hodd hB₁_reg' hB'_dil1 hB'_reg hB'_rad_pos hB'_nar hA₁B₁ hA₂B' hα'
        hA₁_dens hA₂_dens' with
      h3ap | ⟨T, hT_le, hT_reg, hT_rad_pos, hT_rk, hT_rad_ge, hT_inc⟩
    · left
      have h3ap_le : threeAPCount A₁ A₂ A₁ ≤ threeAPCountSelf A := by
        calc threeAPCount A₁ A₂ A₁
            ≤ threeAPCountSelf (A.image (· + (-x))) :=
              threeAPCount_mono Finset.inter_subset_left Finset.inter_subset_left
                Finset.inter_subset_left
          _ = threeAPCountSelf A := threeAPCountSelf_translate (-x) A
      have hB₁_card : (c₁ * α / (4 * d₁)) ^ (3 * B.rk) * (#A : ℝ) ≤ (#B₁.toFinset : ℝ) := by
        have hnar := card_narrow_ge_any_radius B hρ ⟨by positivity, hs₁τ₁_le1⟩
        have hstep : c₁ * α / (4 * d₁) ≤ s₁ * τ₁ / 2 := by
          dsimp [τ₁]
          calc c₁ * α / (4 * d₁) = (1 / 2) * (c₁ * α / d₁) / 2 := by ring
            _ ≤ s₁ * (c₁ * α / d₁) / 2 := by
                have hc_nn : 0 ≤ c₁ * α / d₁ := by positivity
                nlinarith only [hs₁.1, hc_nn]
        have hA_le_B : (#A : ℝ) ≤ (#B.toFinset : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
        calc (c₁ * α / (4 * d₁)) ^ (3 * B.rk) * (#A : ℝ)
            ≤ (s₁ * τ₁ / 2) ^ (3 * B.rk) * (#B.toFinset : ℝ) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hstep _) hA_le_B
                (Nat.cast_nonneg _) (by positivity)
          _ ≤ (#B₁.toFinset : ℝ) := hnar
      have hB₂_card :
          (c₂ / (4 * d₁)) ^ (3 * B.rk) * (c₁ * α / (4 * d₁)) ^ (3 * B.rk) * (#A : ℝ) ≤
            (#B₂.toFinset : ℝ) := by
        have hnar := card_narrow_ge_any_radius B₁ hB₁_rad_pos ⟨by positivity, hs₂τ₂_le1⟩
        rw [B.narrow_rk] at hnar
        have hstep : c₂ / (4 * d₁) ≤ s₂ * τ₂ / 2 := by
          dsimp [τ₂]
          calc c₂ / (4 * d₁) = (1 / 2) * (c₂ / d₁) / 2 := by ring
            _ ≤ s₂ * (c₂ / d₁) / 2 := by
                have hc_nn : 0 ≤ c₂ / d₁ := by positivity
                nlinarith only [hs₂.1, hc_nn]
        calc (c₂ / (4 * d₁)) ^ (3 * B.rk) * (c₁ * α / (4 * d₁)) ^ (3 * B.rk) * (#A : ℝ)
            = (c₂ / (4 * d₁)) ^ (3 * B.rk) * ((c₁ * α / (4 * d₁)) ^ (3 * B.rk) * (#A : ℝ)) := by
              ring
          _ ≤ (s₂ * τ₂ / 2) ^ (3 * B.rk) * (#B₁.toFinset : ℝ) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hstep _) hB₁_card
                (by positivity) (by positivity)
          _ ≤ (#B₂.toFinset : ℝ) := hnar
      have hc₁_le1 : c₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hc₂_le1 : c₂ ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hmain := mainIterator_threeAP_bound B.rk hα hα1 hc₁ hc₁_le1 hc₂ hc₂_le1
        (le_max_left 10 _) (le_max_right _ _) rfl hB₁_card hB₂_card hA₁_dens hA₂_dens
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact hmain.trans (h3ap.trans h3ap_le)
    · right
      have hT_sub_B : T.toFinset ⊆ B.toFinset :=
        (BohrSet.toFinset_mono hT_le).trans (hB'_sub_B₁.trans (BohrSet.toFinset_mono hB₁_le_B))
      have hT_rad_B : T.radius ≤ B.radius :=
        hT_le.2.trans (hB₂_le_B₁.2.trans hB₁_le_B.2)
      have hlog_α' : Real.log (2 / α') ≤ 3 * Real.log (2 / α) := by
        have heq : 2 / α' = (4 / 3) * (2 / α) := by dsimp [α']; field_simp
        rw [heq, Real.log_mul (by norm_num) (by positivity)]
        have h43 : Real.log (4 / 3) ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
        have h2 : Real.log 2 ≤ 2 * Real.log (2 / α) := by
          linarith only [hlog2, Real.log_two_lt_d9]
        linarith only [h43, h2]
      have hT_rk_bound : (T.rk : ℝ) ≤ (B.rk : ℝ) + C_d * α⁻¹ * Real.log (2 / α) ^ 4 := by
        have hα'inv : α'⁻¹ ≤ 2 * α⁻¹ := by
          dsimp [α']
          rw [mul_inv]
          have hαinv : 0 < α⁻¹ := inv_pos.mpr hα
          linarith only [hαinv]
        have hlog_α'_nn : 0 ≤ Real.log (2 / α') := by
          refine Real.log_nonneg ?_
          dsimp [α']
          rw [le_div_iff₀ (by positivity)]
          linarith only [hα, hα1]
        have hlog_α_nn : 0 ≤ Real.log (2 / α) := hlog2_pos.le
        have hterm : C_d₀ * α'⁻¹ * Real.log (2 / α') ^ 4 ≤ C_d * α⁻¹ * Real.log (2 / α) ^ 4 := by
          calc C_d₀ * α'⁻¹ * Real.log (2 / α') ^ 4
              ≤ C_d₀ * (2 * α⁻¹) * (3 * Real.log (2 / α)) ^ 4 := by gcongr
            _ = (162 * C_d₀) * α⁻¹ * Real.log (2 / α) ^ 4 := by ring
            _ ≤ C_d * α⁻¹ * Real.log (2 / α) ^ 4 := by
                have : 162 * C_d₀ ≤ C_d := le_max_right _ _
                gcongr
        rw [hB'_rk] at hT_rk
        linarith only [hT_rk, hterm]
      have hc₁_le1 : c₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hc₂_le1 : c₂ ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hT_rad_bound :
          c_r * min B.radius 2 * α ^ (C_e * Real.log (2 / α)) / (max 1 (B.rk : ℝ)) ^ 5 ≤
            T.radius := by
        rw [hB'_rk] at hT_rad_ge
        exact mainIterator_rad_bound hα hα1 hα' rfl hc₁ hc₁_le1 hc₂ hc₂_le1 hc_r₀ hc_34 rfl
          hC_e₀ le_rfl (min_le_right _ _) hρ hd₁_ge1 hB₂_rad_ge hT_rad_ge
      have hB₂_le_B : B₂ ≤ B := hB₂_le_B₁.trans hB₁_le_B
      refine ⟨T, Or.inr ⟨B₂, hB₂_le_B, hT_le⟩, hT_sub_B, hT_rad_B, hT_reg, hT_rad_pos,
        hT_rk_bound, hT_rad_bound, ?_⟩
      calc (9 / 8) * α = (3 / 2) * α' := by dsimp [α']; ring
        _ ≤ finSupNorm (addConv (indFn A₁) (normMeasFn T.toFinset)) := hT_inc
        _ ≤ finSupNorm (addConv (indFn A) (normMeasFn T.toFinset)) :=
            finSupNorm_addConv_sub_inter_le A B₁.toFinset T.toFinset x
  · right
    refine htrivial_inc hB₁_le_B hB₁_reg' hB₁_rad_pos (B.narrow_rk _) ?_ hsup1
    calc (c₁ * c₂ / 4) * (α / d₁ ^ 2) * B.radius
        ≤ (c₁ / 2) * (α / d₁) * B.radius := by
          have hc₂_le : c₂ ≤ 1 / 2 := min_le_left _ _
          have hd₁_sq : d₁ ≤ d₁ ^ 2 := by nlinarith only [hd₁_ge1]
          have h1 : c₁ * c₂ / 4 ≤ c₁ / 2 := by nlinarith only [hc₁, hc₂_le]
          have h2 : α / d₁ ^ 2 ≤ α / d₁ :=
            div_le_div_of_nonneg_left hα.le (by positivity) hd₁_sq
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (by positivity) (by positivity)) hρ.le
      _ ≤ B₁.radius := hB₁_rad_ge
  · right
    have hB₂_le_B : B₂ ≤ B := hB₂_le_B₁.trans hB₁_le_B
    exact htrivial_inc hB₂_le_B hB₂_reg' hB₂_rad_pos
      ((B₁.narrow_rk _).trans (B.narrow_rk _)) hB₂_rad_ge hsup2

end MainIterator

end Papers.arxiv_1810_12791
