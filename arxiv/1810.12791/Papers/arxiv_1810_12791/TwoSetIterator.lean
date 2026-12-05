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

public import Papers.arxiv_1810_12791.LowNormIncrement

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Set Iterator and Bourgain's Two-Scales Lemma

Formalizes Section 5 (Part 2: Proposition 5.5 `\label{prop:twoSetIterator}` and Lemma 5.6
`\label{lemma:twoscales}`) of Thomas F. Bloom and Olof Sisask, *"Logarithmic bounds for Roth's
theorem via almost-periodicity"* (`arXiv:1810.12791`, Discrete Analysis 2019:4):

- **Two-set iterator (`twoSetIterator`)**: given a regular Bohr set $B$, a regular sub-Bohr set
  $B' \le 2 \cdot B$ with $B' \le B_{c_b / \max(1, \mathrm{rk}(B))}$, and subsets $A \subseteq B$
  and $2 \cdot A' \subseteq B'$ of relative densities $\ge \alpha > 0$, either
  $T(A, A', A) \ge \frac{1}{4}\alpha |A| |A'|$ or there exists a regular sub-Bohr set $T \le B'$
  of rank $\le d + C \alpha^{-1} \log(2/\alpha)^4$ and radius
  $\ge c \min(\rho', 2) \alpha^{C \log(2/\alpha)} / \max(1, d)^3$ such that
  $\|1_A * \mu_T\|_\infty \ge \frac{3}{2}\alpha$.
- **Bourgain's two-scales lemma (`twoScales_bourgain`)**: given a regular Bohr set $B$ of rank $d$,
  $A \subseteq B$ of relative density $\ge \alpha > 0$, and nonempty
  $B', B'' \subseteq B_{c \alpha / \max(1, d)}$, either there is $x \in B$ with
  $(1_A * \mu_{B'})(x) \ge \frac{3}{4}\alpha$ and $(1_A * \mu_{B''})(x) \ge \frac{3}{4}\alpha$,
  or one of $\|1_A * \mu_{B'}\|_\infty$ and $\|1_A * \mu_{B''}\|_\infty$ is at least
  $\frac{9}{8}\alpha$.

## Main declarations

- `Papers.arxiv_1810_12791.twoSetIterator`
- `Papers.arxiv_1810_12791.twoScales_bourgain`

## Source correspondence

Source: `bloomsisask2019.tex` (`arXiv:1810.12791`, Section 5):
- Proposition 5.5 (`\label{prop:twoSetIterator}`, lines 443–449): `twoSetIterator`.
- Lemma 5.6 (`\label{lemma:twoscales}`, lines 453–468): `twoScales_bourgain`.

## Formalization notes

- In Proposition 5.5 (`\label{prop:twoSetIterator}`, line 447), inheriting $\min(\rho', 2)$ and
  $\max(1, d)$ from Theorem 4.7 replaces $\rho'$ by $\min(\rho', 2)$ and $d^3$ by $\max(1, d)^3$,
  which agrees with $\rho' \alpha^{C \log(2/\alpha)} / d^3$ whenever $\rho' \le 2$ and $d \ge 1$.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_1810_12791

/-! ### Section 1: Two-Set Iterator (Proposition 5.5) -/

section TwoSetIterator

/-- **Proposition 5.5 (`\label{prop:twoSetIterator}`)**: combining the high-$L^{2m}$ and
low-$L^{2m}$ Bohr density increments at $m \asymp \log(2/\alpha)$. Given an odd-order finite
abelian group $G$, a regular Bohr set $B$, a regular sub-Bohr set $B' \le 2 \cdot B$ of rank $d$
and radius $\rho' > 0$ with $B' \le B_{c_b / \max(1, \mathrm{rk}(B))}$, and subsets $A \subseteq B$
and $2 \cdot A' \subseteq B'$ of relative densities $\ge \alpha > 0$, either
$T(A, A', A) \ge \frac{1}{4}\alpha |A| |A'|$ or there exists a regular sub-Bohr set $T \le B'$ of
rank $\le d + C_d \alpha^{-1} \log(2/\alpha)^4$ and radius
$\ge c_r \min(\rho', 2) \alpha^{C_e \log(2/\alpha)} / \max(1, d)^3$ such that
$\|1_A * \mu_T\|_\infty \ge \frac{3}{2}\alpha$. -/
theorem twoSetIterator :
    ∃ c_b > (0 : ℝ), ∃ C_d > (0 : ℝ), ∃ c_r > (0 : ℝ), ∃ C_e > (0 : ℝ),
      ∀ {G : Type*} [AddCommGroup G] [Fintype G] (hodd : Odd (Fintype.card G))
        {B B' : BohrSet G}, B.IsRegular → B' ≤ B.dilateTwo hodd →
        B'.IsRegular → 0 < B'.radius →
        B'.toFinset ⊆ (B.narrow (c_b / max 1 (B.rk : ℝ))).toFinset →
        ∀ {A A' : Finset G}, A ⊆ B.toFinset → setDilationTwo A' ⊆ B'.toFinset →
        ∀ {α : ℝ}, 0 < α →
        α * (#B.toFinset : ℝ) ≤ (#A : ℝ) →
        α * (#B'.toFinset : ℝ) ≤ (#A' : ℝ) →
        (1 / 4) * α * (#A : ℝ) * (#A' : ℝ) ≤ threeAPCount A A' A ∨
        ∃ T : BohrSet G,
          T ≤ B' ∧ T.IsRegular ∧ 0 < T.radius ∧
          (T.rk : ℝ) ≤ (B'.rk : ℝ) + C_d * α⁻¹ * Real.log (2 / α) ^ 4 ∧
          c_r * min B'.radius 2 * α ^ (C_e * Real.log (2 / α)) / (max 1 (B'.rk : ℝ)) ^ 3 ≤
            T.radius ∧
          (3 / 2) * α ≤ finSupNorm (addConv (indFn A) (normMeasFn T.toFinset)) := by
  obtain ⟨C_d₁, hC_d₁, c_r₁, hc_r₁, C_e₁, hC_e₁, hhigh⟩ := densityIncrement_bohr_highNorm
  obtain ⟨c_b, hc_b, C_m, hC_m, C_d₂, hC_d₂, c_r₂, hc_r₂, C_e₂, hC_e₂, hlow⟩ :=
    densityIncrement_bohr_lowNorm
  let C_m' : ℝ := max 2 C_m
  let C_d : ℝ := (C_m' + 2) * max C_d₁ C_d₂
  let c_r : ℝ := min c_r₁ c_r₂
  let C_e : ℝ := (C_m' + 2) * max C_e₁ C_e₂
  refine ⟨c_b, hc_b, C_d, by positivity, c_r, by positivity, C_e, by positivity, ?_⟩
  intro G _ _ hodd B B' hB hB'B hB' hρ' hB'B_nar A A' hAB hA'B' α hα hA hA'
  have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
  have hApos : (0 : ℝ) < (#A : ℝ) := lt_of_lt_of_le (by positivity) hA
  have hα1 : α ≤ 1 := by
    have : (#A : ℝ) ≤ (#B.toFinset : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
    nlinarith
  have hlog_ge : 1 / 2 ≤ Real.log (2 / α) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two ((le_div_iff₀ hα).mpr (by linarith)))
  have hlog_pos : 0 < Real.log (2 / α) := by linarith
  let m : ℕ := ⌈C_m' * Real.log (2 / α)⌉₊
  have hm_ge_prod : C_m' * Real.log (2 / α) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_low : C_m * Real.log (2 / α) ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right 2 C_m) hlog_pos.le).trans hm_ge_prod
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by
    have h2 : 2 * Real.log (2 / α) ≤ (m : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left 2 C_m) hlog_pos.le).trans hm_ge_prod
    linarith
  have hm : 1 ≤ m := Nat.cast_le (α := ℝ).mp (by simpa using hm1_r)
  have hm_high : (m : ℝ) ≤ (C_m' + 2) * Real.log (2 / α) := by
    have hceil_lt : (m : ℝ) < C_m' * Real.log (2 / α) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hrk_transfer : ∀ {C : ℝ}, 0 < C → C ≤ max C_d₁ C_d₂ →
      C * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3 ≤ C_d * α⁻¹ * Real.log (2 / α) ^ 4 := by
    intro C hC hC_le
    calc C * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3
        ≤ max C_d₁ C_d₂ * ((C_m' + 2) * Real.log (2 / α)) * α⁻¹ * Real.log (2 / α) ^ 3 := by
          gcongr
      _ = ((C_m' + 2) * max C_d₁ C_d₂) * α⁻¹ * Real.log (2 / α) ^ 4 := by ring
  have hrad_transfer : ∀ {c Ce : ℝ}, c_r ≤ c → 0 < Ce → Ce ≤ max C_e₁ C_e₂ →
      c_r * min B'.radius 2 * α ^ (C_e * Real.log (2 / α)) / (max 1 (B'.rk : ℝ)) ^ 3 ≤
        c * min B'.radius 2 * α ^ (Ce * (m : ℝ)) / (max 1 (B'.rk : ℝ)) ^ 3 := by
    intro c Ce hc hCe hCe_le
    have hcr_nn : 0 ≤ c_r := by positivity
    have hc0 : 0 ≤ c := hcr_nn.trans hc
    have hmin_nn : 0 ≤ min B'.radius 2 := le_min hρ'.le zero_le_two
    have hexp_le : Ce * (m : ℝ) ≤ C_e * Real.log (2 / α) := by
      calc Ce * (m : ℝ) ≤ max C_e₁ C_e₂ * ((C_m' + 2) * Real.log (2 / α)) := by gcongr
        _ = C_e * Real.log (2 / α) := by dsimp [C_e]; ring
    have hpow_le : α ^ (C_e * Real.log (2 / α)) ≤ α ^ (Ce * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hα hα1 hexp_le
    gcongr
  by_cases hnorm : 10 * α ≤ normLP (addConv (normMeasFn A) (indFn A)) B'.toFinset (2 * m)
  · right
    obtain ⟨T, hT_le, hT_reg, hT_rad, hT_rk, hT_rad_ge, hT_inc⟩ :=
      hhigh hodd hB hB'B hB' hρ' hAB hα hA hm hnorm
    refine ⟨T, hT_le, hT_reg, hT_rad,
      hT_rk.trans (add_le_add le_rfl (hrk_transfer hC_d₁ (le_max_left _ _))),
      (hrad_transfer (min_le_left _ _) hC_e₁ (le_max_left _ _)).trans hT_rad_ge,
      (by linarith : (3 / 2) * α ≤ 5 * α).trans hT_inc⟩
  · push Not at hnorm
    rcases hlow hodd hB hB' hρ' hB'B_nar hAB hA'B' hα hA hA' hm_low hnorm.le with
      h3ap | ⟨T, hT_le, hT_reg, hT_rad, hT_rk, hT_rad_ge, hT_inc⟩
    · exact Or.inl h3ap
    · right
      refine ⟨T, hT_le, hT_reg, hT_rad,
        hT_rk.trans (add_le_add le_rfl (hrk_transfer hC_d₂ (le_max_right _ _))),
        (hrad_transfer (min_le_right _ _) hC_e₂ (le_max_right _ _)).trans hT_rad_ge,
        hT_inc⟩

end TwoSetIterator

/-! ### Section 2: Bourgain's Two-Scales Lemma (Lemma 5.6) -/

section TwoScales

private lemma expect_addConv_normMeasFn_ge {G : Type*} [AddCommGroup G] [Fintype G]
    {B : BohrSet G} (hB : B.IsRegular) {A S : Finset G} (hAB : A ⊆ B.toFinset)
    (hS : S.Nonempty) {α τ : ℝ} (_hα : 0 < α) (hA : α * (#B.toFinset : ℝ) ≤ (#A : ℝ))
    (hτ0 : 0 ≤ τ) (hτ_le : τ ≤ (1 / 192) * α / max 1 (B.rk : ℝ))
    (hSB : S ⊆ (B.narrow τ).toFinset) :
    (15 / 16) * α ≤ 𝔼 y ∈ B.toFinset, addConv (indFn A) (normMeasFn S) y := by
  classical
  have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
  have hSpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hAB_card : (#A : ℝ) ≤ (#B.toFinset : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
  have hα1 : α ≤ 1 := by nlinarith
  have hd_ge1 : (1 : ℝ) ≤ max 1 (B.rk : ℝ) := le_max_left 1 _
  have hrk_le : (B.rk : ℝ) ≤ max 1 (B.rk : ℝ) := le_max_right 1 _
  have h12dτ_le : 12 * (B.rk : ℝ) * τ ≤ (1 / 16) * α := by
    have h1 : τ * max 1 (B.rk : ℝ) ≤ (1 / 192) * α := (le_div_iff₀ (by positivity)).mp hτ_le
    nlinarith [Nat.cast_nonneg (α := ℝ) B.rk]
  have h12dτ1 : 12 * (B.rk : ℝ) * τ ≤ 1 := by linarith
  let B₁ : Finset G := (B.narrow (1 + τ)).toFinset
  have hB_sub_B1 : B.toFinset ⊆ B₁ := by
    dsimp [B₁]
    calc B.toFinset = (B.narrow 1).toFinset := by rw [B.narrow_one]
      _ ⊆ (B.narrow (1 + τ)).toFinset :=
          BohrSet.toFinset_mono (B.narrow_mono (le_add_of_nonneg_right hτ0))
  have hsdiff_card : (#(B₁ \ B.toFinset) : ℝ) ≤ (1 / 16) * α * (#B.toFinset : ℝ) := by
    rw [Finset.card_sdiff_of_subset hB_sub_B1, Nat.cast_sub (Finset.card_le_card hB_sub_B1)]
    have hreg := hB.card_narrow_one_add_le hτ0 h12dτ1
    nlinarith [Nat.cast_nonneg (α := ℝ) #B.toFinset]
  have hterm_shift : ∀ t ∈ S, (15 / 16) * α * (#B.toFinset : ℝ) ≤
      ∑ x ∈ A, indFn B.toFinset (x + t) := by
    intro t ht
    have ht_nar : t ∈ (B.narrow τ).toFinset := hSB ht
    let E : Finset G := A.filter (fun x ↦ x + t ∉ B.toFinset)
    have hE_img : E.image (· + t) ⊆ B₁ \ B.toFinset := by
      intro z hz
      obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hxA, hxt⟩ := Finset.mem_filter.mp hxE
      have hx1 : x ∈ (B.narrow 1).toFinset := by rw [B.narrow_one]; exact hAB hxA
      exact Finset.mem_sdiff.mpr
        ⟨B.add_narrow_toFinset_subset zero_le_one hτ0 (Finset.add_mem_add hx1 ht_nar), hxt⟩
    have hE_card : (#E : ℝ) ≤ (1 / 16) * α * (#B.toFinset : ℝ) := by
      have hinj : #E = #(E.image (· + t)) :=
        (Finset.card_image_of_injective E (fun _ _ h ↦ add_right_cancel h)).symm
      rw [hinj]
      exact (Nat.cast_le.mpr (Finset.card_le_card hE_img)).trans hsdiff_card
    have hsplit : ∑ x ∈ A, indFn B.toFinset (x + t) =
        (∑ x ∈ A.filter (fun x ↦ x + t ∈ B.toFinset), indFn B.toFinset (x + t)) +
          ∑ x ∈ E, indFn B.toFinset (x + t) :=
      (Finset.sum_filter_add_sum_filter_not A (fun x ↦ x + t ∈ B.toFinset) _).symm
    have h_in : ∑ x ∈ A.filter (fun x ↦ x + t ∈ B.toFinset), indFn B.toFinset (x + t) =
        (#(A.filter (fun x ↦ x + t ∈ B.toFinset)) : ℝ) := by
      calc ∑ x ∈ A.filter (fun x ↦ x + t ∈ B.toFinset), indFn B.toFinset (x + t)
          = ∑ _x ∈ A.filter (fun x ↦ x + t ∈ B.toFinset), (1 : ℝ) :=
            Finset.sum_congr rfl fun x hx ↦ indFn_of_mem (Finset.mem_filter.mp hx).2
        _ = (#(A.filter (fun x ↦ x + t ∈ B.toFinset)) : ℝ) := by simp
    have h_out : ∑ x ∈ E, indFn B.toFinset (x + t) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ indFn_of_notMem (Finset.mem_filter.mp hx).2
    have hcard_sum : (#(A.filter (fun x ↦ x + t ∈ B.toFinset)) : ℝ) + (#E : ℝ) = (#A : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) (fun x ↦ x + t ∈ B.toFinset)
    rw [hsplit, h_in, h_out, add_zero]
    linarith
  have hsum_eq : ∑ y ∈ B.toFinset, addConv (indFn A) (normMeasFn S) y =
      (#S : ℝ)⁻¹ * ∑ t ∈ S, ∑ x ∈ A, indFn B.toFinset (x + t) := by
    calc ∑ y ∈ B.toFinset, addConv (indFn A) (normMeasFn S) y
        = ∑ y ∈ B.toFinset, ∑ x : G, indFn A x * ((#S : ℝ)⁻¹ * indFn S (y - x)) := by
          simp only [addConv_def, normMeasFn_def, div_eq_inv_mul]
      _ = ∑ y ∈ B.toFinset, ∑ x : G, (#S : ℝ)⁻¹ * (indFn A x * indFn S (y - x)) := by
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (#S : ℝ)⁻¹ * ∑ y ∈ B.toFinset, ∑ x : G, indFn A x * indFn S (y - x) := by
          simp_rw [← Finset.mul_sum]
      _ = (#S : ℝ)⁻¹ * ∑ x ∈ A, ∑ y ∈ B.toFinset, indFn S (y - x) := by
          congr 1
          rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ A)
            (fun x _ hxA ↦ Finset.sum_eq_zero fun y _ ↦ by simp [indFn_of_notMem hxA])]
          refine Finset.sum_congr rfl fun x hxA ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [indFn_of_mem hxA, one_mul]
      _ = (#S : ℝ)⁻¹ * ∑ t ∈ S, ∑ x ∈ A, indFn B.toFinset (x + t) := by
          congr 1
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          calc ∑ y ∈ B.toFinset, indFn S (y - x)
              = ∑ y : G, indFn B.toFinset y * indFn S (y - x) := by
                rw [← Finset.sum_subset (Finset.subset_univ B.toFinset)
                  (fun y _ hyB ↦ by simp [indFn_of_notMem hyB])]
                refine Finset.sum_congr rfl fun y hyB ↦ by simp [indFn_of_mem hyB]
            _ = ∑ t : G, indFn B.toFinset (x + t) * indFn S t :=
                (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun t ↦ by
                  simp [add_sub_cancel_left]).symm
            _ = ∑ t ∈ S, indFn B.toFinset (x + t) := by
                rw [← Finset.sum_subset (Finset.subset_univ S)
                  (fun t _ htS ↦ by simp [indFn_of_notMem htS])]
                refine Finset.sum_congr rfl fun t htS ↦ by simp [indFn_of_mem htS]
  rw [Finset.expect_eq_sum_div_card, le_div_iff₀ hBpos, hsum_eq]
  have hS_sum : (15 / 16) * α * (#B.toFinset : ℝ) * (#S : ℝ) ≤
      ∑ t ∈ S, ∑ x ∈ A, indFn B.toFinset (x + t) := by
    calc (15 / 16) * α * (#B.toFinset : ℝ) * (#S : ℝ)
        = ∑ _t ∈ S, ((15 / 16) * α * (#B.toFinset : ℝ)) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ S, ∑ x ∈ A, indFn B.toFinset (x + t) :=
          Finset.sum_le_sum fun t ht ↦ hterm_shift t ht
  rw [le_inv_mul_iff₀ hSpos]
  linarith

/-- **Lemma 5.6 (`\label{lemma:twoscales}`, Bourgain's two-scales lemma)**: given a regular Bohr
set $B$ of rank $d$, $A \subseteq B$ of relative density $\ge \alpha > 0$, and nonempty
$B', B'' \subseteq B_{c \alpha / \max(1, d)}$, either there is $x \in B$ such that
$(1_A * \mu_{B'})(x) \ge \frac{3}{4}\alpha$ and $(1_A * \mu_{B''})(x) \ge \frac{3}{4}\alpha$, or
one of $\|1_A * \mu_{B'}\|_\infty$ and $\|1_A * \mu_{B''}\|_\infty$ is at least $\frac{9}{8}\alpha$.
-/
theorem twoScales_bourgain :
    ∃ c > (0 : ℝ),
      ∀ {G : Type*} [AddCommGroup G] [Fintype G]
        {B : BohrSet G}, B.IsRegular →
        ∀ {A B' B'' : Finset G}, A ⊆ B.toFinset → B'.Nonempty → B''.Nonempty →
        ∀ {α : ℝ}, 0 < α → α * (#B.toFinset : ℝ) ≤ (#A : ℝ) →
        B' ⊆ (B.narrow (c * α / max 1 (B.rk : ℝ))).toFinset →
        B'' ⊆ (B.narrow (c * α / max 1 (B.rk : ℝ))).toFinset →
        (∃ x ∈ B.toFinset,
          (3 / 4) * α ≤ addConv (indFn A) (normMeasFn B') x ∧
          (3 / 4) * α ≤ addConv (indFn A) (normMeasFn B'') x) ∨
        ((9 / 8) * α ≤ finSupNorm (addConv (indFn A) (normMeasFn B')) ∨
          (9 / 8) * α ≤ finSupNorm (addConv (indFn A) (normMeasFn B''))) := by
  refine ⟨1 / 192, by norm_num, ?_⟩
  intro G _ _ B hB A B' B'' hAB hB' hB'' α hα hA hB'sub hB''sub
  let τ : ℝ := (1 / 192) * α / max 1 (B.rk : ℝ)
  have hτ0 : 0 ≤ τ := by dsimp [τ]; positivity
  have havg1 := expect_addConv_normMeasFn_ge hB hAB hB' hα hA hτ0 le_rfl hB'sub
  have havg2 := expect_addConv_normMeasFn_ge hB hAB hB'' hα hA hτ0 le_rfl hB''sub
  have hsum_avg : (15 / 8) * α ≤
      𝔼 y ∈ B.toFinset, (addConv (indFn A) (normMeasFn B') y +
        addConv (indFn A) (normMeasFn B'') y) := by
    rw [Finset.expect_add_distrib]
    linarith
  have hex_x : ∃ x ∈ B.toFinset,
      (15 / 8) * α ≤ addConv (indFn A) (normMeasFn B') x +
        addConv (indFn A) (normMeasFn B'') x := by
    by_contra! hall
    have hlt : 𝔼 y ∈ B.toFinset, (addConv (indFn A) (normMeasFn B') y +
        addConv (indFn A) (normMeasFn B'') y) < (15 / 8) * α := by
      have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
      rw [Finset.expect_eq_sum_div_card, div_lt_iff₀ hBpos]
      calc ∑ y ∈ B.toFinset, (addConv (indFn A) (normMeasFn B') y +
              addConv (indFn A) (normMeasFn B'') y)
          < ∑ _y ∈ B.toFinset, ((15 / 8) * α) :=
            Finset.sum_lt_sum_of_nonempty B.toFinset_nonempty hall
        _ = (15 / 8) * α * (#B.toFinset : ℝ) := by simp [nsmul_eq_mul, mul_comm]
    linarith
  by_cases hsup1 : (9 / 8) * α ≤ finSupNorm (addConv (indFn A) (normMeasFn B'))
  · exact Or.inr (Or.inl hsup1)
  · by_cases hsup2 : (9 / 8) * α ≤ finSupNorm (addConv (indFn A) (normMeasFn B''))
    · exact Or.inr (Or.inr hsup2)
    · push Not at hsup1 hsup2
      obtain ⟨x, hxB, hx_ge⟩ := hex_x
      have hx1_lt : addConv (indFn A) (normMeasFn B') x < (9 / 8) * α :=
        ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
          (norm_apply_le_finSupNorm (addConv (indFn A) (normMeasFn B')) x))).trans_lt hsup1
      have hx2_lt : addConv (indFn A) (normMeasFn B'') x < (9 / 8) * α :=
        ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
          (norm_apply_le_finSupNorm (addConv (indFn A) (normMeasFn B'')) x))).trans_lt hsup2
      exact Or.inl ⟨x, hxB, by linarith, by linarith⟩

end TwoScales

end Papers.arxiv_1810_12791
