module

public import Papers.arxiv_1803_04521.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.GCD.Basic

/-!
# Refined Sub-Gaussian Bounds in the Coprime Frequency Case

Refined supremum and $\psi_2$ Orlicz norm upper bounds for $U_l(m, N)$, $V_l(m, N)$, and
$|X_l(m, N)|$ when $\gcd(N, l) = 1$, corresponding to Proposition 2.4 (Eq. (14)–(15)) and
Proposition 2.6 in Section 2 and Section 3 of Romeo Meštrović, "A note on some sub-Gaussian
random variables" (`arXiv:1803.04521v1`).

## Main declarations

* **Coprime phase re-indexing**: `phaseIdx`, `rvU_eq_sum_cos_image`, `rvV_eq_sum_sin_image`.
* **Contiguous trigonometric sums (Eq. (23), (32))**: `sum_Ico_cos_two_pi_div`,
  `sum_Ico_sin_two_pi_div`.
* **Supremum norm bounds**: `abs_rvU_le_of_coprime`, `sineRefinementBound`,
  `abs_rvV_le_of_coprime`, `norm_rvX_le_of_coprime`.
* **Main propositions (Proposition 2.4 & Proposition 2.6)**: `proposition_2_4_rvU`,
  `proposition_2_4_rvV`, `proposition_2_6`.

## Source correspondence

`main.tex` (`arXiv:1803.04521v1`), Section 2 (Proposition 2.4, Eq. (14)–(15), and
Proposition 2.6) and Section 3 (Proof of Proposition 2.4, Eq. (17)–(44)).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1803_04521

/-! ### Coprime phase re-indexing onto `{0, ..., N - 1}` -/

section CoprimeReindexing

/-- Canonical residue in `{0, ..., N - 1}` representing `-n * l mod N`. -/
def phaseIdx (N l n : ℕ) : ℕ :=
  (N - (n * l) % N) % N

/-- Definitional expansion of `phaseIdx`. -/
lemma phaseIdx_def (N l n : ℕ) : phaseIdx N l n = (N - (n * l) % N) % N := rfl

private lemma phaseIdx_lt {N : ℕ} (hN : 0 < N) (l n : ℕ) : phaseIdx N l n < N :=
  Nat.mod_lt _ hN

private lemma phaseIdx_injOn {N l : ℕ} (hN : 2 ≤ N) (hcop : Nat.Coprime N l) :
    Set.InjOn (phaseIdx N l) (Finset.Icc 1 N : Set ℕ) := by
  intro n₁ hn₁ n₂ hn₂ heq
  rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
  have hN0 : 0 < N := by omega
  let r₁ := (n₁ * l) % N
  let r₂ := (n₂ * l) % N
  have hr₁ : r₁ < N := Nat.mod_lt _ hN0
  have hr₂ : r₂ < N := Nat.mod_lt _ hN0
  have hmod : (N - r₁) % N = (N - r₂) % N := heq
  have hreq : r₁ = r₂ := by
    by_cases h1 : r₁ = 0
    · have h0 : (N - r₂) % N = 0 := by simpa [h1] using hmod.symm
      by_contra h2
      have hlt : 0 < N - r₂ ∧ N - r₂ < N := ⟨by omega, by omega⟩
      rw [Nat.mod_eq_of_lt hlt.2] at h0
      omega
    · by_cases h2 : r₂ = 0
      · have h0 : (N - r₁) % N = 0 := by simpa [h2] using hmod
        have hlt : 0 < N - r₁ ∧ N - r₁ < N := ⟨by omega, by omega⟩
        rw [Nat.mod_eq_of_lt hlt.2] at h0
        omega
      · have hlt₁ : N - r₁ < N := by omega
        have hlt₂ : N - r₂ < N := by omega
        rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
        omega
  have hmodeq : n₁ ≡ n₂ [MOD N] :=
    Nat.ModEq.cancel_right_of_coprime hcop hreq
  change n₁ % N = n₂ % N at hmodeq
  rcases Nat.lt_or_eq_of_le hn₁.2 with hlt₁ | rfl <;>
    rcases Nat.lt_or_eq_of_le hn₂.2 with hlt₂ | rfl
  · rwa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmodeq
  · rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_self] at hmodeq
    omega
  · rw [Nat.mod_self, Nat.mod_eq_of_lt hlt₂] at hmodeq
    omega
  · rfl

private lemma rootUnit_re_eq_cos_phaseIdx {N : ℕ} (hN : 0 < N) (l n : ℕ) :
    (rootUnit N l n).re = Real.cos (2 * Real.pi * (phaseIdx N l n : ℝ) / (N : ℝ)) := by
  rw [rootUnit_re]
  have hdvd : N ∣ n * l + phaseIdx N l n := by
    rw [Nat.dvd_iff_mod_eq_zero, phaseIdx_def, Nat.add_mod, Nat.mod_mod]
    by_cases h0 : (n * l) % N = 0
    · simp [h0]
    · have hlt : (n * l) % N < N := Nat.mod_lt _ hN
      have hsub : N - (n * l) % N < N := by omega
      rw [Nat.mod_eq_of_lt hsub, Nat.add_sub_cancel' hlt.le, Nat.mod_self]
  obtain ⟨q, hq⟩ := hdvd
  have hqR : (n : ℝ) * (l : ℝ) + (phaseIdx N l n : ℝ) = (N : ℝ) * (q : ℝ) := by
    exact_mod_cast hq
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hang : 2 * Real.pi * (phaseIdx N l n : ℝ) / (N : ℝ) =
      (q : ℝ) * (2 * Real.pi) - 2 * Real.pi * (n : ℝ) * (l : ℝ) / (N : ℝ) := by
    field_simp [hNne]
    linarith
  rw [hang, Real.cos_nat_mul_two_pi_sub]

private lemma rootUnit_im_eq_sin_phaseIdx {N : ℕ} (hN : 0 < N) (l n : ℕ) :
    (rootUnit N l n).im = Real.sin (2 * Real.pi * (phaseIdx N l n : ℝ) / (N : ℝ)) := by
  rw [rootUnit_im]
  have hdvd : N ∣ n * l + phaseIdx N l n := by
    rw [Nat.dvd_iff_mod_eq_zero, phaseIdx_def, Nat.add_mod, Nat.mod_mod]
    by_cases h0 : (n * l) % N = 0
    · simp [h0]
    · have hlt : (n * l) % N < N := Nat.mod_lt _ hN
      have hsub : N - (n * l) % N < N := by omega
      rw [Nat.mod_eq_of_lt hsub, Nat.add_sub_cancel' hlt.le, Nat.mod_self]
  obtain ⟨q, hq⟩ := hdvd
  have hqR : (n : ℝ) * (l : ℝ) + (phaseIdx N l n : ℝ) = (N : ℝ) * (q : ℝ) := by
    exact_mod_cast hq
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hang : 2 * Real.pi * (phaseIdx N l n : ℝ) / (N : ℝ) =
      (q : ℝ) * (2 * Real.pi) - 2 * Real.pi * (n : ℝ) * (l : ℝ) / (N : ℝ) := by
    field_simp [hNne]
    linarith
  rw [hang, Real.sin_nat_mul_two_pi_sub]

/-- When $\gcd(N, l) = 1$, $U_l(m, N)(S)$ equals the cosine sum over the $m$-element image
`K = S.sets.image (phaseIdx N l) ⊆ Finset.range N`. -/
theorem rvU_eq_sum_cos_image {N l m : ℕ} (hN : 2 ≤ N) (hcop : Nat.Coprime N l)
    (S : SubsetOmega N m) :
    ∃ K : Finset ℕ, K ⊆ Finset.range N ∧ K.card = m ∧
      rvU N l m S = ∑ k ∈ K, Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
  have hinj : Set.InjOn (phaseIdx N l) (S.sets : Set ℕ) :=
    (phaseIdx_injOn hN hcop).mono (Finset.coe_subset.mpr S.sets_subset)
  refine ⟨S.sets.image (phaseIdx N l), ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (phaseIdx_lt (by omega) l n)
  · rw [Finset.card_image_of_injOn hinj, S.card_sets]
  · rw [rvU_def, rvX_def, Complex.re_sum, Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun n _ ↦ rootUnit_re_eq_cos_phaseIdx (by omega) l n

/-- When $\gcd(N, l) = 1$, $V_l(m, N)(S)$ equals the sine sum over the $m$-element image
`K = S.sets.image (phaseIdx N l) ⊆ Finset.range N`. -/
theorem rvV_eq_sum_sin_image {N l m : ℕ} (hN : 2 ≤ N) (hcop : Nat.Coprime N l)
    (S : SubsetOmega N m) :
    ∃ K : Finset ℕ, K ⊆ Finset.range N ∧ K.card = m ∧
      rvV N l m S = ∑ k ∈ K, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
  have hinj : Set.InjOn (phaseIdx N l) (S.sets : Set ℕ) :=
    (phaseIdx_injOn hN hcop).mono (Finset.coe_subset.mpr S.sets_subset)
  refine ⟨S.sets.image (phaseIdx N l), ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (phaseIdx_lt (by omega) l n)
  · rw [Finset.card_image_of_injOn hinj, S.card_sets]
  · rw [rvV_def, rvX_def, Complex.im_sum, Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun n _ ↦ rootUnit_im_eq_sin_phaseIdx (by omega) l n

end CoprimeReindexing

/-! ### Closed-form Dirichlet trigonometric sums over contiguous intervals -/

section DirichletSums

private lemma sin_pi_div_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Real.sin (Real.pi / (N : ℝ)) := by
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))) ?_
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlt : Real.pi / (N : ℝ) < Real.pi / 1 :=
    div_lt_div_of_pos_left Real.pi_pos zero_lt_one (by linarith)
  simpa using hlt

/-- Dirichlet cosine sum over `Finset.Ico a b` (Eq. (23) / (31) of `main.tex`). -/
theorem sum_Ico_cos_two_pi_div {N : ℕ} (hN : 2 ≤ N) {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ico a b, Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) =
      Real.sin (((b - a : ℕ) : ℝ) * Real.pi / (N : ℝ)) *
        Real.cos (((a + b - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) /
        Real.sin (Real.pi / (N : ℝ)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hsin_pos : 0 < Real.sin (Real.pi / (N : ℝ)) := sin_pi_div_pos hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let g : ℕ → ℝ := fun k ↦ Real.sin (((2 * (k : ℝ) - 1) * Real.pi) / (N : ℝ))
    have hterm : ∀ k ∈ Finset.Ico a b,
        2 * Real.sin (Real.pi / (N : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) =
          g (k + 1) - g k := fun k _ ↦ by
      dsimp [g]
      have hsub := Real.sin_sub_sin (((2 * ((k + 1 : ℕ) : ℝ) - 1) * Real.pi) / (N : ℝ))
        (((2 * (k : ℝ) - 1) * Real.pi) / (N : ℝ))
      have ha1 : (((2 * ((k + 1 : ℕ) : ℝ) - 1) * Real.pi) / (N : ℝ) -
          ((2 * (k : ℝ) - 1) * Real.pi) / (N : ℝ)) / 2 = Real.pi / (N : ℝ) := by
        push_cast
        field_simp [hNne]
        ring
      have ha2 : (((2 * ((k + 1 : ℕ) : ℝ) - 1) * Real.pi) / (N : ℝ) +
          ((2 * (k : ℝ) - 1) * Real.pi) / (N : ℝ)) / 2 =
          2 * Real.pi * (k : ℝ) / (N : ℝ) := by
        push_cast
        field_simp [hNne]
        ring
      rw [ha1, ha2] at hsub
      linarith
    have hsum : 2 * Real.sin (Real.pi / (N : ℝ)) *
        (∑ k ∈ Finset.Ico a b, Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) = g b - g a := by
      rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_Ico_sub g hab]
    have hprod : g b - g a = 2 * Real.sin (((b - a : ℕ) : ℝ) * Real.pi / (N : ℝ)) *
        Real.cos (((a + b - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by
      dsimp [g]
      have hsub := Real.sin_sub_sin (((2 * (b : ℝ) - 1) * Real.pi) / (N : ℝ))
        (((2 * (a : ℝ) - 1) * Real.pi) / (N : ℝ))
      have ha1 : (((2 * (b : ℝ) - 1) * Real.pi) / (N : ℝ) -
          ((2 * (a : ℝ) - 1) * Real.pi) / (N : ℝ)) / 2 =
          ((b - a : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
        rw [Nat.cast_sub hab]
        field_simp [hNne]
        ring
      have ha2 : (((2 * (b : ℝ) - 1) * Real.pi) / (N : ℝ) +
          ((2 * (a : ℝ) - 1) * Real.pi) / (N : ℝ)) / 2 =
          ((a + b - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ a + b), Nat.cast_add, Nat.cast_one]
        field_simp [hNne]
        ring
      rw [ha1, ha2] at hsub
      exact hsub
    rw [eq_div_iff hsin_pos.ne']
    linarith

/-- Dirichlet sine sum over `Finset.Ico a b` (Eq. (32) of `main.tex`). -/
theorem sum_Ico_sin_two_pi_div {N : ℕ} (hN : 2 ≤ N) {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ico a b, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) =
      Real.sin (((b - a : ℕ) : ℝ) * Real.pi / (N : ℝ)) *
        Real.sin (((a + b - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) /
        Real.sin (Real.pi / (N : ℝ)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hsin_pos : 0 < Real.sin (Real.pi / (N : ℝ)) := sin_pi_div_pos hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let g : ℕ → ℝ := fun k ↦ -Real.cos (((2 * (k : ℝ) - 1) * Real.pi) / (N : ℝ))
    have hterm : ∀ k ∈ Finset.Ico a b,
        2 * Real.sin (Real.pi / (N : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ)) =
          g (k + 1) - g k := fun k _ ↦ by
      dsimp [g]
      have hsub := Real.cos_sub_cos (((2 * (k : ℝ) - 1) * Real.pi) / (N : ℝ))
        (((2 * ((k + 1 : ℕ) : ℝ) - 1) * Real.pi) / (N : ℝ))
      have ha1 : (((2 * (k : ℝ) - 1) * Real.pi) / (N : ℝ) +
          ((2 * ((k + 1 : ℕ) : ℝ) - 1) * Real.pi) / (N : ℝ)) / 2 =
          2 * Real.pi * (k : ℝ) / (N : ℝ) := by
        push_cast
        field_simp [hNne]
        ring
      have ha2 : (((2 * (k : ℝ) - 1) * Real.pi) / (N : ℝ) -
          ((2 * ((k + 1 : ℕ) : ℝ) - 1) * Real.pi) / (N : ℝ)) / 2 =
          -(Real.pi / (N : ℝ)) := by
        push_cast
        field_simp [hNne]
        ring
      rw [ha1, ha2, Real.sin_neg] at hsub
      linarith
    have hsum : 2 * Real.sin (Real.pi / (N : ℝ)) *
        (∑ k ∈ Finset.Ico a b, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) = g b - g a := by
      rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_Ico_sub g hab]
    have hprod : g b - g a = 2 * Real.sin (((b - a : ℕ) : ℝ) * Real.pi / (N : ℝ)) *
        Real.sin (((a + b - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by
      dsimp [g]
      have hsub := Real.cos_sub_cos (((2 * (a : ℝ) - 1) * Real.pi) / (N : ℝ))
        (((2 * (b : ℝ) - 1) * Real.pi) / (N : ℝ))
      have ha1 : (((2 * (a : ℝ) - 1) * Real.pi) / (N : ℝ) +
          ((2 * (b : ℝ) - 1) * Real.pi) / (N : ℝ)) / 2 =
          ((a + b - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ a + b), Nat.cast_add, Nat.cast_one]
        field_simp [hNne]
        ring
      have ha2 : (((2 * (a : ℝ) - 1) * Real.pi) / (N : ℝ) -
          ((2 * (b : ℝ) - 1) * Real.pi) / (N : ℝ)) / 2 =
          -(((b - a : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by
        rw [Nat.cast_sub hab]
        field_simp [hNne]
        ring
      rw [ha1, ha2, Real.sin_neg] at hsub
      linarith
    rw [eq_div_iff hsin_pos.ne']
    linarith

end DirichletSums

/-! ### Threshold-separation extremality and cosine/sine subset bounds -/

section ExtremalSubsetBounds

private lemma sum_le_of_threshold_sep {α : Type*} [DecidableEq α] {I W K : Finset α}
    (f : α → ℝ) (τ : ℝ) (hK : K ⊆ I) (hcard : K.card = W.card)
    (habove : ∀ x ∈ W, τ ≤ f x) (hbelow : ∀ x ∈ I \ W, f x ≤ τ) :
    ∑ x ∈ K, f x ≤ ∑ x ∈ W, f x := by
  have hcard_diff : (K \ W).card = (W \ K).card := by
    have h1 := Finset.card_sdiff_add_card_inter K W
    have h2 := Finset.card_sdiff_add_card_inter W K
    rw [Finset.inter_comm] at h2
    omega
  have hcard_diffR : ((K \ W).card : ℝ) = ((W \ K).card : ℝ) := by exact_mod_cast hcard_diff
  have hsub_K : K \ W ⊆ I \ W := Finset.sdiff_subset_sdiff hK (Finset.Subset.refl W)
  have h1 : ∑ x ∈ K \ W, f x ≤ ((K \ W).card : ℝ) * τ := by
    calc ∑ x ∈ K \ W, f x ≤ ∑ _ ∈ K \ W, τ := Finset.sum_le_sum fun x hx ↦ hbelow x (hsub_K hx)
      _ = ((K \ W).card : ℝ) * τ := by simp
  have h2 : ((W \ K).card : ℝ) * τ ≤ ∑ x ∈ W \ K, f x := by
    calc ((W \ K).card : ℝ) * τ = ∑ _ ∈ W \ K, τ := by simp
      _ ≤ ∑ x ∈ W \ K, f x := Finset.sum_le_sum fun x hx ↦ habove x (Finset.mem_sdiff.mp hx).1
  rw [hcard_diffR] at h1
  have hsplitK : ∑ x ∈ K \ W, f x + ∑ x ∈ K ∩ W, f x = ∑ x ∈ K, f x := by
    have h := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := K) (s₂ := W)) (f := f)
    rwa [Finset.sdiff_inter_self_left] at h
  have hsplitW : ∑ x ∈ W \ K, f x + ∑ x ∈ W ∩ K, f x = ∑ x ∈ W, f x := by
    have h := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := W) (s₂ := K)) (f := f)
    rwa [Finset.sdiff_inter_self_left] at h
  rw [Finset.inter_comm] at hsplitK
  linarith

private def distCos (N k : ℕ) : ℕ := 2 * min k (N - k)

private lemma cos_eq_cos_distCos {N k : ℕ} (hN : 0 < N) (hk : k < N) :
    Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) =
      Real.cos (Real.pi * (distCos N k : ℝ) / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  dsimp [distCos]
  by_cases hle : k ≤ N - k
  · rw [min_eq_left hle]
    congr 1
    push_cast
    field_simp [hNne]
  · rw [min_eq_right (by omega : N - k ≤ k)]
    have hsub : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hk.le
    have hang : Real.pi * (2 * ((N - k : ℕ) : ℝ)) / (N : ℝ) =
        2 * Real.pi - 2 * Real.pi * (k : ℝ) / (N : ℝ) := by
      rw [hsub]
      field_simp [hNne]
    rw [Nat.cast_mul, Nat.cast_ofNat, hang, Real.cos_two_pi_sub]

private lemma cos_ge_of_distCos_le {N k₁ k₂ : ℕ} (hN : 0 < N) (hk₁ : k₁ < N) (hk₂ : k₂ < N)
    (hd : distCos N k₁ ≤ distCos N k₂) :
    Real.cos (2 * Real.pi * (k₂ : ℝ) / (N : ℝ)) ≤
      Real.cos (2 * Real.pi * (k₁ : ℝ) / (N : ℝ)) := by
  rw [cos_eq_cos_distCos hN hk₁, cos_eq_cos_distCos hN hk₂]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine Real.cos_le_cos_of_nonneg_of_le_pi
    (div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)) hNpos.le) ?_ ?_
  · rw [div_le_iff₀ hNpos]
    have hd2 : (distCos N k₂ : ℝ) ≤ (N : ℝ) := by
      have : distCos N k₂ ≤ N := by dsimp [distCos]; omega
      exact_mod_cast this
    nlinarith [Real.pi_pos]
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) Real.pi_pos.le) hNpos.le

private def distNegCos (N k : ℕ) : ℕ := Int.natAbs (2 * (k : ℤ) - (N : ℤ))

private lemma neg_cos_eq_cos_distNegCos {N k : ℕ} (hN : 0 < N) :
    -Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) =
      Real.cos (Real.pi * (distNegCos N k : ℝ) / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  dsimp [distNegCos]
  by_cases hle : (N : ℤ) ≤ 2 * (k : ℤ)
  · have hnn : (0 : ℤ) ≤ 2 * (k : ℤ) - (N : ℤ) := by omega
    have hcast : ((2 * (k : ℤ) - (N : ℤ)).natAbs : ℝ) = 2 * (k : ℝ) - (N : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hnn, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast, Int.cast_natCast]
      norm_num
    have hang : Real.pi * ((2 * (k : ℤ) - (N : ℤ)).natAbs : ℝ) / (N : ℝ) =
        2 * Real.pi * (k : ℝ) / (N : ℝ) - Real.pi := by
      rw [hcast]
      field_simp [hNne]
    rw [hang, Real.cos_sub_pi]
  · have hnn : (0 : ℤ) ≤ (N : ℤ) - 2 * (k : ℤ) := by omega
    have hcast : ((2 * (k : ℤ) - (N : ℤ)).natAbs : ℝ) = (N : ℝ) - 2 * (k : ℝ) := by
      have habs : (2 * (k : ℤ) - (N : ℤ)).natAbs = ((N : ℤ) - 2 * (k : ℤ)).natAbs := by
        rw [← Int.natAbs_neg]; ring_nf
      rw [habs, ← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hnn, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast, Int.cast_natCast]
      norm_num
    have hang : Real.pi * ((2 * (k : ℤ) - (N : ℤ)).natAbs : ℝ) / (N : ℝ) =
        Real.pi - 2 * Real.pi * (k : ℝ) / (N : ℝ) := by
      rw [hcast]
      field_simp [hNne]
    rw [hang, Real.cos_pi_sub]

private lemma neg_cos_ge_of_distNegCos_le {N k₁ k₂ : ℕ} (hN : 0 < N) (hk₂ : k₂ < N)
    (hd : distNegCos N k₁ ≤ distNegCos N k₂) :
    -Real.cos (2 * Real.pi * (k₂ : ℝ) / (N : ℝ)) ≤
      -Real.cos (2 * Real.pi * (k₁ : ℝ) / (N : ℝ)) := by
  rw [neg_cos_eq_cos_distNegCos hN, neg_cos_eq_cos_distNegCos hN]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine Real.cos_le_cos_of_nonneg_of_le_pi
    (div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)) hNpos.le) ?_ ?_
  · rw [div_le_iff₀ hNpos]
    have hd2 : (distNegCos N k₂ : ℝ) ≤ (N : ℝ) := by
      have : distNegCos N k₂ ≤ N := by dsimp [distNegCos]; omega
      exact_mod_cast this
    nlinarith [Real.pi_pos]
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) Real.pi_pos.le) hNpos.le

private def distSin (N k : ℕ) : ℕ :=
  let d := Int.natAbs (4 * (k : ℤ) - (N : ℤ))
  min d (4 * N - d)

private lemma sin_eq_cos_distSin {N k : ℕ} (hN : 0 < N) (hk : k < N) :
    Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ)) =
      Real.cos (Real.pi * (distSin N k : ℝ) / (2 * (N : ℝ))) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  dsimp [distSin]
  let d := Int.natAbs (4 * (k : ℤ) - (N : ℤ))
  by_cases h1 : (N : ℤ) ≤ 4 * (k : ℤ)
  · have hnn : (0 : ℤ) ≤ 4 * (k : ℤ) - (N : ℤ) := by omega
    have hd_eq : (d : ℝ) = 4 * (k : ℝ) - (N : ℝ) := by
      dsimp [d]
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hnn, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast, Int.cast_natCast]
      norm_num
    by_cases h2 : d ≤ 4 * N - d
    · rw [min_eq_left h2]
      have hang : Real.pi * (d : ℝ) / (2 * (N : ℝ)) =
          2 * Real.pi * (k : ℝ) / (N : ℝ) - Real.pi / 2 := by
        rw [hd_eq]
        field_simp [hNne]
        ring
      rw [hang, Real.cos_sub_pi_div_two]
    · have hd_le : d ≤ 4 * N := by dsimp [d]; omega
      rw [min_eq_right (Nat.le_of_not_ge h2)]
      have hsub : ((4 * N - d : ℕ) : ℝ) = 4 * (N : ℝ) - (d : ℝ) := by
        rw [Nat.cast_sub hd_le, Nat.cast_mul, Nat.cast_ofNat]
      have hang : Real.pi * ((4 * N - d : ℕ) : ℝ) / (2 * (N : ℝ)) =
          2 * Real.pi - (2 * Real.pi * (k : ℝ) / (N : ℝ) - Real.pi / 2) := by
        rw [hsub, hd_eq]
        field_simp [hNne]
        ring
      rw [hang, Real.cos_two_pi_sub, Real.cos_sub_pi_div_two]
  · have hnn : (0 : ℤ) ≤ (N : ℤ) - 4 * (k : ℤ) := by omega
    have hd_eq : (d : ℝ) = (N : ℝ) - 4 * (k : ℝ) := by
      have habs : d = ((N : ℤ) - 4 * (k : ℤ)).natAbs := by
        dsimp [d]; rw [← Int.natAbs_neg]; ring_nf
      rw [habs, ← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hnn, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast, Int.cast_natCast]
      norm_num
    have h2 : d ≤ 4 * N - d := by dsimp [d]; omega
    rw [min_eq_left h2]
    have hang : Real.pi * (d : ℝ) / (2 * (N : ℝ)) =
        Real.pi / 2 - 2 * Real.pi * (k : ℝ) / (N : ℝ) := by
      rw [hd_eq]
      field_simp [hNne]
      ring
    rw [hang, Real.cos_pi_div_two_sub]

private lemma sin_m_pi_div_nonneg {N m : ℕ} (hN : 2 ≤ N) (hm : m ≤ N) :
    0 ≤ Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) := by
  refine Real.sin_nonneg_of_nonneg_of_le_pi
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (Nat.cast_nonneg _)) ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hNpos]
  have hmR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
  nlinarith [Real.pi_pos]

private lemma sum_cos_le_of_lt {N m : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N - 1)
    {K : Finset ℕ} (hK : K ⊆ Finset.range N) (hcard : K.card = m) :
    (∑ k ∈ K, Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) ≤
      Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ)) := by
  have hsin_pos : 0 < Real.sin (Real.pi / (N : ℝ)) := sin_pi_div_pos hN
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases Nat.even_or_odd m with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hm_eq : m = 2 * s := by omega
    subst hm_eq
    let W := Finset.range (s + 1) ∪ Finset.Ico (N - s + 1) N
    have hdisj : Disjoint (Finset.range (s + 1)) (Finset.Ico (N - s + 1) N) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rw [Finset.mem_Ico] at hx2
      omega
    have hWsub : W ⊆ Finset.range N := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rw [Finset.mem_range] at hx1 ⊢; omega
      · rw [Finset.mem_Ico] at hx2; exact Finset.mem_range.mpr hx2.2
    have hWcard : W.card = 2 * s := by
      dsimp [W]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, Nat.card_Ico]
      omega
    have hs_lt : s < N := by omega
    have hle_W : (∑ k ∈ K, Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) ≤
        ∑ k ∈ W, Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
      refine sum_le_of_threshold_sep _ (Real.cos (2 * Real.pi * (s : ℝ) / (N : ℝ)))
        hK (hcard.trans hWcard.symm) ?_ ?_
      · intro k hk
        have hk_lt : k < N := Finset.mem_range.mp (hWsub hk)
        refine cos_ge_of_distCos_le (by omega) hk_lt hs_lt ?_
        dsimp [distCos]
        rcases Finset.mem_union.mp hk with hk1 | hk2
        · rw [Finset.mem_range] at hk1; omega
        · rw [Finset.mem_Ico] at hk2; omega
      · intro k hk
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_union, Finset.mem_range,
          Finset.mem_Ico] at hk
        refine cos_ge_of_distCos_le (by omega) hs_lt hk.1 ?_
        dsimp [distCos]
        omega
    have hsum_W : (∑ k ∈ W, Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) =
        Real.sin (((2 * s : ℕ) : ℝ) * Real.pi / (N : ℝ)) *
          Real.cos (Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ)) := by
      dsimp [W]
      rw [Finset.sum_union hdisj, Finset.range_eq_Ico]
      have htail : (∑ k ∈ Finset.Ico (N - s + 1) N,
          Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) =
          ∑ j ∈ Finset.Ico 1 s, Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) := by
        refine Finset.sum_bij (fun k _ ↦ N - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro j hj; rw [Finset.mem_Ico] at hj
          refine ⟨N - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Ico] at hk
          have hsub : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hk.2.le
          have hang : 2 * Real.pi * ((N - k : ℕ) : ℝ) / (N : ℝ) =
              2 * Real.pi - 2 * Real.pi * (k : ℝ) / (N : ℝ) := by
            rw [hsub]; field_simp [hNne]
          rw [hang, Real.cos_two_pi_sub]
      rw [htail, sum_Ico_cos_two_pi_div hN (by omega : 0 ≤ s + 1),
        sum_Ico_cos_two_pi_div hN (by omega : 1 ≤ s)]
      have hc1 : (((s + 1 - 0 : ℕ) : ℝ) * Real.pi / (N : ℝ)) =
          ((s + 1 : ℝ) * Real.pi / (N : ℝ)) := by push_cast; ring
      have hc2 : (((0 + (s + 1) - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) =
          ((s : ℝ) * Real.pi / (N : ℝ)) := by
        rw [show 0 + (s + 1) - 1 = s by omega]
      have hc3 : (((s - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) =
          (((s : ℝ) - 1) * Real.pi / (N : ℝ)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      have hc4 : (((1 + s - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) =
          ((s : ℝ) * Real.pi / (N : ℝ)) := by
        rw [show 1 + s - 1 = s by omega]
      rw [hc1, hc2, hc3, hc4]
      have htrig : Real.sin ((s + 1 : ℝ) * Real.pi / (N : ℝ)) *
          Real.cos ((s : ℝ) * Real.pi / (N : ℝ)) +
          Real.sin (((s : ℝ) - 1) * Real.pi / (N : ℝ)) *
          Real.cos ((s : ℝ) * Real.pi / (N : ℝ)) =
          Real.sin (((2 * s : ℕ) : ℝ) * Real.pi / (N : ℝ)) *
          Real.cos (Real.pi / (N : ℝ)) := by
        have hadd := Real.sin_add ((s : ℝ) * Real.pi / (N : ℝ)) (Real.pi / (N : ℝ))
        have hsub := Real.sin_sub ((s : ℝ) * Real.pi / (N : ℝ)) (Real.pi / (N : ℝ))
        have h2s := Real.sin_two_mul ((s : ℝ) * Real.pi / (N : ℝ))
        have he1 : (s + 1 : ℝ) * Real.pi / (N : ℝ) =
            (s : ℝ) * Real.pi / (N : ℝ) + Real.pi / (N : ℝ) := by ring
        have he2 : ((s : ℝ) - 1) * Real.pi / (N : ℝ) =
            (s : ℝ) * Real.pi / (N : ℝ) - Real.pi / (N : ℝ) := by ring
        have he3 : ((2 * s : ℕ) : ℝ) * Real.pi / (N : ℝ) =
            2 * ((s : ℝ) * Real.pi / (N : ℝ)) := by push_cast; ring
        rw [he1, he2, he3, hadd, hsub, h2s]
        ring
      rw [← add_div, htrig]
    refine hle_W.trans (hsum_W.le.trans ?_)
    refine div_le_div_of_nonneg_right ?_ hsin_pos.le
    exact mul_le_of_le_one_right (sin_m_pi_div_nonneg hN (by omega)) (Real.cos_le_one _)
  · have hm_eq : m = 2 * s + 1 := by omega
    subst hm_eq
    let W := Finset.range (s + 1) ∪ Finset.Ico (N - s) N
    have hdisj : Disjoint (Finset.range (s + 1)) (Finset.Ico (N - s) N) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rw [Finset.mem_Ico] at hx2
      omega
    have hWsub : W ⊆ Finset.range N := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rw [Finset.mem_range] at hx1 ⊢; omega
      · rw [Finset.mem_Ico] at hx2; exact Finset.mem_range.mpr hx2.2
    have hWcard : W.card = 2 * s + 1 := by
      dsimp [W]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, Nat.card_Ico]
      omega
    have hs_lt : s < N := by omega
    have hle_W : (∑ k ∈ K, Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) ≤
        ∑ k ∈ W, Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
      refine sum_le_of_threshold_sep _ (Real.cos (2 * Real.pi * (s : ℝ) / (N : ℝ)))
        hK (hcard.trans hWcard.symm) ?_ ?_
      · intro k hk
        have hk_lt : k < N := Finset.mem_range.mp (hWsub hk)
        refine cos_ge_of_distCos_le (by omega) hk_lt hs_lt ?_
        dsimp [distCos]
        rcases Finset.mem_union.mp hk with hk1 | hk2
        · rw [Finset.mem_range] at hk1; omega
        · rw [Finset.mem_Ico] at hk2; omega
      · intro k hk
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_union, Finset.mem_range,
          Finset.mem_Ico] at hk
        refine cos_ge_of_distCos_le (by omega) hs_lt hk.1 ?_
        dsimp [distCos]
        omega
    have hsum_W : (∑ k ∈ W, Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) =
        Real.sin (((2 * s + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ)) := by
      dsimp [W]
      rw [Finset.sum_union hdisj, Finset.range_eq_Ico]
      have htail : (∑ k ∈ Finset.Ico (N - s) N,
          Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) =
          ∑ j ∈ Finset.Ico 1 (s + 1), Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) := by
        refine Finset.sum_bij (fun k _ ↦ N - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro j hj; rw [Finset.mem_Ico] at hj
          refine ⟨N - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Ico] at hk
          have hsub : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hk.2.le
          have hang : 2 * Real.pi * ((N - k : ℕ) : ℝ) / (N : ℝ) =
              2 * Real.pi - 2 * Real.pi * (k : ℝ) / (N : ℝ) := by
            rw [hsub]; field_simp [hNne]
          rw [hang, Real.cos_two_pi_sub]
      rw [htail, sum_Ico_cos_two_pi_div hN (by omega : 0 ≤ s + 1),
        sum_Ico_cos_two_pi_div hN (by omega : 1 ≤ s + 1)]
      have hc1 : (((s + 1 - 0 : ℕ) : ℝ) * Real.pi / (N : ℝ)) =
          ((s + 1 : ℝ) * Real.pi / (N : ℝ)) := by push_cast; ring
      have hc2 : (((0 + (s + 1) - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) =
          ((s : ℝ) * Real.pi / (N : ℝ)) := by
        rw [show 0 + (s + 1) - 1 = s by omega]
      have hc3 : (((s + 1 - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) =
          ((s : ℝ) * Real.pi / (N : ℝ)) := by
        rw [show s + 1 - 1 = s by omega]
      have hc4 : (((1 + (s + 1) - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) =
          ((s + 1 : ℝ) * Real.pi / (N : ℝ)) := by
        rw [show 1 + (s + 1) - 1 = s + 1 by omega]; push_cast; ring
      rw [hc1, hc2, hc3, hc4]
      have htrig : Real.sin ((s + 1 : ℝ) * Real.pi / (N : ℝ)) *
          Real.cos ((s : ℝ) * Real.pi / (N : ℝ)) +
          Real.sin ((s : ℝ) * Real.pi / (N : ℝ)) *
          Real.cos ((s + 1 : ℝ) * Real.pi / (N : ℝ)) =
          Real.sin (((2 * s + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by
        have hadd := Real.sin_add ((s + 1 : ℝ) * Real.pi / (N : ℝ))
          ((s : ℝ) * Real.pi / (N : ℝ))
        have he1 : ((2 * s + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) =
            (s + 1 : ℝ) * Real.pi / (N : ℝ) + (s : ℝ) * Real.pi / (N : ℝ) := by
          push_cast; ring
        rw [he1, hadd]
        ring
      rw [← add_div, htrig]
    exact hle_W.trans_eq hsum_W

private lemma neg_sum_cos_le_of_lt {N m : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N - 1)
    {K : Finset ℕ} (hK : K ⊆ Finset.range N) (hcard : K.card = m) :
    -(∑ k ∈ K, Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) ≤
      Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ)) := by
  have hsin_pos : 0 < Real.sin (Real.pi / (N : ℝ)) := sin_pi_div_pos hN
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Finset.sum_neg_distrib]
  rcases Nat.even_or_odd m with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hm_eq : m = 2 * s := by omega
    subst hm_eq
    let a := (N + 1) / 2 - s
    let W := Finset.Ico a (a + 2 * s)
    have hWsub : W ⊆ Finset.range N := by
      intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
    have hWcard : W.card = 2 * s := by dsimp [W]; rw [Nat.card_Ico]; omega
    have ha_lt : a < N := by dsimp [a]; omega
    have hle_W : (∑ k ∈ K, -Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) ≤
        ∑ k ∈ W, -Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
      refine sum_le_of_threshold_sep _
        (-Real.cos (2 * Real.pi * (a : ℝ) / (N : ℝ)))
        hK (hcard.trans hWcard.symm) ?_ ?_
      · intro k hk
        refine neg_cos_ge_of_distNegCos_le (by omega) ha_lt ?_
        rw [Finset.mem_Ico] at hk
        dsimp [distNegCos, a] at hk ⊢
        omega
      · intro k hk
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico] at hk
        refine neg_cos_ge_of_distNegCos_le (by omega) hk.1 ?_
        dsimp [distNegCos, a] at hk ⊢
        omega
    have hsum_W : (∑ k ∈ W, -Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) ≤
        Real.sin (((2 * s : ℕ) : ℝ) * Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ)) := by
      dsimp [W]
      rw [Finset.sum_neg_distrib, sum_Ico_cos_two_pi_div hN (by omega : a ≤ a + 2 * s),
        show a + 2 * s - a = 2 * s by omega,
        show a + (a + 2 * s) - 1 = 2 * a + 2 * s - 1 by omega]
      rcases Nat.even_or_odd N with ⟨n, hn⟩ | ⟨n, hn⟩
      · have hN_eq : N = 2 * n := by omega
        have hmid : 2 * a + 2 * s - 1 = N - 1 := by dsimp [a]; omega
        rw [hmid]
        have hcos : Real.cos (((N - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) =
            -Real.cos (Real.pi / (N : ℝ)) := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          have hang : ((N : ℝ) - 1) * Real.pi / (N : ℝ) = Real.pi - Real.pi / (N : ℝ) := by
            field_simp [hNne]
          rw [hang, Real.cos_pi_sub]
        rw [hcos]
        have heq : -(Real.sin (((2 * s : ℕ) : ℝ) * Real.pi / (N : ℝ)) *
            -Real.cos (Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ))) =
            Real.sin (((2 * s : ℕ) : ℝ) * Real.pi / (N : ℝ)) *
            Real.cos (Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ)) := by ring
        rw [heq]
        refine div_le_div_of_nonneg_right ?_ hsin_pos.le
        exact mul_le_of_le_one_right (sin_m_pi_div_nonneg hN (by omega)) (Real.cos_le_one _)
      · have hN_eq : N = 2 * n + 1 := by omega
        have hmid : 2 * a + 2 * s - 1 = N := by dsimp [a]; omega
        rw [hmid]
        have hang : (N : ℝ) * Real.pi / (N : ℝ) = Real.pi := by field_simp [hNne]
        rw [hang, Real.cos_pi]
        have heq : -(Real.sin (((2 * s : ℕ) : ℝ) * Real.pi / (N : ℝ)) * (-1) /
            Real.sin (Real.pi / (N : ℝ))) =
            Real.sin (((2 * s : ℕ) : ℝ) * Real.pi / (N : ℝ)) /
            Real.sin (Real.pi / (N : ℝ)) := by ring
        exact heq.le
    exact hle_W.trans hsum_W
  · have hm_eq : m = 2 * s + 1 := by omega
    subst hm_eq
    let a := N / 2 - s
    let W := Finset.Ico a (a + 2 * s + 1)
    have hWsub : W ⊆ Finset.range N := by
      intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
    have hWcard : W.card = 2 * s + 1 := by dsimp [W]; rw [Nat.card_Ico]; omega
    have ha_lt : a < N := by dsimp [a]; omega
    have hle_W : (∑ k ∈ K, -Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) ≤
        ∑ k ∈ W, -Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
      refine sum_le_of_threshold_sep _
        (-Real.cos (2 * Real.pi * (a : ℝ) / (N : ℝ)))
        hK (hcard.trans hWcard.symm) ?_ ?_
      · intro k hk
        refine neg_cos_ge_of_distNegCos_le (by omega) ha_lt ?_
        rw [Finset.mem_Ico] at hk
        dsimp [distNegCos, a] at hk ⊢
        omega
      · intro k hk
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico] at hk
        refine neg_cos_ge_of_distNegCos_le (by omega) hk.1 ?_
        dsimp [distNegCos, a] at hk ⊢
        omega
    have hsum_W : (∑ k ∈ W, -Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) ≤
        Real.sin (((2 * s + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ)) := by
      dsimp [W]
      rw [Finset.sum_neg_distrib, sum_Ico_cos_two_pi_div hN (by omega : a ≤ a + 2 * s + 1),
        show a + 2 * s + 1 - a = 2 * s + 1 by omega,
        show a + (a + 2 * s + 1) - 1 = 2 * a + 2 * s by omega]
      rcases Nat.even_or_odd N with ⟨n, hn⟩ | ⟨n, hn⟩
      · have hN_eq : N = 2 * n := by omega
        have hmid : 2 * a + 2 * s = N := by dsimp [a]; omega
        rw [hmid]
        have hang : (N : ℝ) * Real.pi / (N : ℝ) = Real.pi := by field_simp [hNne]
        rw [hang, Real.cos_pi]
        have heq : -(Real.sin (((2 * s + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) * (-1) /
            Real.sin (Real.pi / (N : ℝ))) =
            Real.sin (((2 * s + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) /
            Real.sin (Real.pi / (N : ℝ)) := by ring
        exact heq.le
      · have hN_eq : N = 2 * n + 1 := by omega
        have hmid : 2 * a + 2 * s = N - 1 := by dsimp [a]; omega
        rw [hmid]
        have hcos : Real.cos (((N - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) =
            -Real.cos (Real.pi / (N : ℝ)) := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          have hang : ((N : ℝ) - 1) * Real.pi / (N : ℝ) = Real.pi - Real.pi / (N : ℝ) := by
            field_simp [hNne]
          rw [hang, Real.cos_pi_sub]
        rw [hcos]
        have heq : -(Real.sin (((2 * s + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) *
            -Real.cos (Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ))) =
            Real.sin (((2 * s + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) *
            Real.cos (Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ)) := by ring
        rw [heq]
        refine div_le_div_of_nonneg_right ?_ hsin_pos.le
        exact mul_le_of_le_one_right (sin_m_pi_div_nonneg hN (by omega)) (Real.cos_le_one _)
    exact hle_W.trans hsum_W

/-- Refined upper bound constant in Eq. (15) of Proposition 2.4 (`main.tex:535–542`). -/
def sineRefinementBound (N m : ℕ) : ℝ :=
  if Even m then
    Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) *
      Real.sin (((2 * (N / 4) + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) /
      Real.sin (Real.pi / (N : ℝ))
  else
    Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) *
      Real.sin (((2 * ((N + 1) / 4) : ℕ) : ℝ) * Real.pi / (N : ℝ)) /
      Real.sin (Real.pi / (N : ℝ))

private lemma sineRefinementBound_symm {N m : ℕ} (hN : 2 ≤ N) (hmN : m ≤ N - 1) :
    sineRefinementBound N (N - m) = sineRefinementBound N m := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin_m : Real.sin (((N - m : ℕ) : ℝ) * Real.pi / (N : ℝ)) =
      Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) := by
    rw [Nat.cast_sub (by omega : m ≤ N)]
    have hang : ((N : ℝ) - (m : ℝ)) * Real.pi / (N : ℝ) =
        Real.pi - (m : ℝ) * Real.pi / (N : ℝ) := by
      field_simp [hNne]
    rw [hang, Real.sin_pi_sub]
  dsimp [sineRefinementBound]
  rcases Nat.even_or_odd N with ⟨n, hn⟩ | ⟨n, hn⟩
  · have hN_eq : N = 2 * n := by omega
    have hev : Even (N - m) ↔ Even m := by
      rw [Nat.even_sub (by omega : m ≤ N)]
      simp [hN_eq]
    split_ifs with h1 h2 h3
    · rw [hsin_m]
    · exact absurd (hev.mp h1) h2
    · exact absurd (hev.mpr h3) h1
    · rw [hsin_m]
  · have hN_eq : N = 2 * n + 1 := by omega
    have hsin_odd : Real.sin (((2 * (N / 4) + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) =
        Real.sin (((2 * ((N + 1) / 4) : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by
      have hsum_idx : 2 * (N / 4) + 1 + 2 * ((N + 1) / 4) = N := by omega
      have hcast : ((2 * (N / 4) + 1 : ℕ) : ℝ) = (N : ℝ) - ((2 * ((N + 1) / 4) : ℕ) : ℝ) := by
        have hc := congrArg (Nat.cast (R := ℝ)) hsum_idx
        push_cast at hc ⊢
        linarith
      have hang : ((2 * (N / 4) + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) =
          Real.pi - ((2 * ((N + 1) / 4) : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
        rw [hcast]; field_simp [hNne]
      rw [hang, Real.sin_pi_sub]
    have hev : Even (N - m) ↔ ¬ Even m := by
      rw [Nat.even_sub (by omega : m ≤ N)]
      have hnot : ¬ Even N := by simp [hN_eq]
      simp [hnot]
    split_ifs with h1 h2 h3
    · exact absurd h2 (hev.mp h1)
    · rw [hsin_m, hsin_odd]
    · rw [hsin_m, hsin_odd]
    · exact absurd (hev.mpr h3) h1

private lemma sum_sin_le_of_le_half {N m : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hm_half : m ≤ N / 2)
    {K : Finset ℕ} (hK : K ⊆ Finset.range N) (hcard : K.card = m) :
    (∑ k ∈ K, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) ≤ sineRefinementBound N m := by
  have hm2N : 2 * m ≤ N := by omega
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  rcases Nat.even_or_odd m with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hm_eq : m = 2 * s := by omega
    subst hm_eq
    let a := N / 4 + 1 - s
    let W := Finset.Ico a (a + 2 * s)
    have hWcard : W.card = 2 * s := by dsimp [W]; rw [Nat.card_Ico]; omega
    let τ := Real.cos (Real.pi * ((4 * s : ℕ) : ℝ) / (2 * (N : ℝ)))
    have hle_W : (∑ k ∈ K, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) ≤
        ∑ k ∈ W, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
      refine sum_le_of_threshold_sep _ τ hK (hcard.trans hWcard.symm) ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [sin_eq_cos_distSin (by omega) (by omega)]
        have hd : distSin N k ≤ 4 * s := by dsimp [distSin, a] at hk ⊢; omega
        refine Real.cos_le_cos_of_nonneg_of_le_pi
          (div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)) h2Npos.le) ?_ ?_
        · rw [div_le_iff₀ h2Npos]
          have hdR : ((4 * s : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
            exact_mod_cast (show 4 * s ≤ 2 * N by omega)
          nlinarith [Real.pi_pos]
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) Real.pi_pos.le) h2Npos.le
      · intro k hk
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico] at hk
        rw [sin_eq_cos_distSin (by omega) hk.1]
        have hd : 4 * s ≤ distSin N k := by dsimp [distSin, a] at hk ⊢; omega
        refine Real.cos_le_cos_of_nonneg_of_le_pi
          (div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)) h2Npos.le) ?_ ?_
        · rw [div_le_iff₀ h2Npos]
          have hdR : (distSin N k : ℝ) ≤ 2 * (N : ℝ) := by
            have : distSin N k ≤ 2 * N := by dsimp [distSin]; omega
            exact_mod_cast this
          nlinarith [Real.pi_pos]
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) Real.pi_pos.le) h2Npos.le
    have hsum_W : (∑ k ∈ W, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) =
        sineRefinementBound N (2 * s) := by
      dsimp [W, sineRefinementBound]
      split_ifs with hev
      · rw [sum_Ico_sin_two_pi_div hN (by omega : a ≤ a + 2 * s),
          show a + 2 * s - a = 2 * s by omega,
          show a + (a + 2 * s) - 1 = 2 * (N / 4) + 1 by dsimp [a]; omega]
      · exact absurd ⟨s, by omega⟩ hev
    exact hle_W.trans_eq hsum_W
  · have hm_eq : m = 2 * s + 1 := by omega
    subst hm_eq
    let a := (N + 1) / 4 - s
    let W := Finset.Ico a (a + 2 * s + 1)
    have hWcard : W.card = 2 * s + 1 := by dsimp [W]; rw [Nat.card_Ico]; omega
    let τ := Real.cos (Real.pi * ((4 * s + 2 : ℕ) : ℝ) / (2 * (N : ℝ)))
    have hle_W : (∑ k ∈ K, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) ≤
        ∑ k ∈ W, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
      refine sum_le_of_threshold_sep _ τ hK (hcard.trans hWcard.symm) ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [sin_eq_cos_distSin (by omega) (by omega)]
        have hd : distSin N k ≤ 4 * s + 2 := by dsimp [distSin, a] at hk ⊢; omega
        refine Real.cos_le_cos_of_nonneg_of_le_pi
          (div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)) h2Npos.le) ?_ ?_
        · rw [div_le_iff₀ h2Npos]
          have hdR : ((4 * s + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
            exact_mod_cast (show 4 * s + 2 ≤ 2 * N by omega)
          nlinarith [Real.pi_pos]
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) Real.pi_pos.le) h2Npos.le
      · intro k hk
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico] at hk
        rw [sin_eq_cos_distSin (by omega) hk.1]
        have hd : 4 * s + 2 ≤ distSin N k := by dsimp [distSin, a] at hk ⊢; omega
        refine Real.cos_le_cos_of_nonneg_of_le_pi
          (div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)) h2Npos.le) ?_ ?_
        · rw [div_le_iff₀ h2Npos]
          have hdR : (distSin N k : ℝ) ≤ 2 * (N : ℝ) := by
            have : distSin N k ≤ 2 * N := by dsimp [distSin]; omega
            exact_mod_cast this
          nlinarith [Real.pi_pos]
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) Real.pi_pos.le) h2Npos.le
    have hsum_W : (∑ k ∈ W, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) =
        sineRefinementBound N (2 * s + 1) := by
      dsimp [W, sineRefinementBound]
      split_ifs with hev
      · obtain ⟨r, hr⟩ := hev; omega
      · rw [sum_Ico_sin_two_pi_div hN (by omega : a ≤ a + 2 * s + 1),
          show a + 2 * s + 1 - a = 2 * s + 1 by omega,
          show a + (a + 2 * s + 1) - 1 = 2 * ((N + 1) / 4) by dsimp [a]; omega]
    exact hle_W.trans_eq hsum_W

private lemma sum_sin_le_of_lt {N m : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N - 1)
    {K : Finset ℕ} (hK : K ⊆ Finset.range N) (hcard : K.card = m) :
    (∑ k ∈ K, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) ≤ sineRefinementBound N m := by
  by_cases hm_half : m ≤ N / 2
  · exact sum_sin_le_of_le_half hN hm1 hm_half hK hcard
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let Kc := (Finset.range N \ K).image (fun k ↦ (N - k) % N)
    have hinj : Set.InjOn (fun k ↦ (N - k) % N) ((Finset.range N \ K : Finset ℕ) : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_range] at hk₁ hk₂
      by_cases h1 : k₁ = 0
      · have h0 : (N - k₂) % N = 0 := by simpa [h1] using heq.symm
        by_contra h2
        rw [Nat.mod_eq_of_lt (by omega)] at h0
        omega
      · by_cases h2 : k₂ = 0
        · have h0 : (N - k₁) % N = 0 := by simpa [h2] using heq
          rw [Nat.mod_eq_of_lt (by omega)] at h0
          omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
          omega
    have hKc_sub : Kc ⊆ Finset.range N := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hKc_card : Kc.card = N - m := by
      dsimp [Kc]
      rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset hK, Finset.card_range,
        hcard]
    have htot : (∑ k ∈ Finset.range N, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) = 0 := by
      rw [Finset.range_eq_Ico, sum_Ico_sin_two_pi_div hN (by omega : 0 ≤ N), Nat.sub_zero]
      have hang : (N : ℝ) * Real.pi / (N : ℝ) = Real.pi := by field_simp [hNne]
      rw [hang, Real.sin_pi, zero_mul, zero_div]
    have hsum_eq : (∑ k ∈ K, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) =
        ∑ j ∈ Kc, Real.sin (2 * Real.pi * (j : ℝ) / (N : ℝ)) := by
      have hcomp : (∑ k ∈ Finset.range N \ K, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) =
          -(∑ k ∈ K, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) := by
        have hadd := Finset.sum_sdiff (s₁ := K) (s₂ := Finset.range N) hK
          (f := fun k ↦ Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ)))
        rw [htot] at hadd
        linarith
      dsimp [Kc]
      rw [Finset.sum_image hinj, ← neg_eq_iff_eq_neg.mpr hcomp, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_range] at hk
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [Nat.mod_eq_of_lt (by omega)]
        have hsub : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hk.1.le
        have hang : 2 * Real.pi * ((N - k : ℕ) : ℝ) / (N : ℝ) =
            2 * Real.pi - 2 * Real.pi * (k : ℝ) / (N : ℝ) := by
          rw [hsub]; field_simp [hNne]
        rw [hang, Real.sin_two_pi_sub]
    rw [hsum_eq, ← sineRefinementBound_symm hN hmN]
    exact sum_sin_le_of_le_half hN (by omega) (by omega) hKc_sub hKc_card

private lemma neg_sum_sin_le_of_lt {N m : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N - 1)
    {K : Finset ℕ} (hK : K ⊆ Finset.range N) (hcard : K.card = m) :
    -(∑ k ∈ K, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) ≤ sineRefinementBound N m := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Kr := K.image (fun k ↦ (N - k) % N)
  have hinj : Set.InjOn (fun k ↦ (N - k) % N) (K : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    have hk₁' := Finset.mem_range.mp (hK hk₁)
    have hk₂' := Finset.mem_range.mp (hK hk₂)
    by_cases h1 : k₁ = 0
    · have h0 : (N - k₂) % N = 0 := by simpa [h1] using heq.symm
      by_contra h2
      rw [Nat.mod_eq_of_lt (by omega)] at h0
      omega
    · by_cases h2 : k₂ = 0
      · have h0 : (N - k₁) % N = 0 := by simpa [h2] using heq
        rw [Nat.mod_eq_of_lt (by omega)] at h0
        omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
        omega
  have hKr_sub : Kr ⊆ Finset.range N := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hKr_card : Kr.card = m := by
    dsimp [Kr]; rw [Finset.card_image_of_injOn hinj, hcard]
  have hsum_eq : -(∑ k ∈ K, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) =
      ∑ j ∈ Kr, Real.sin (2 * Real.pi * (j : ℝ) / (N : ℝ)) := by
    dsimp [Kr]
    rw [Finset.sum_image hinj, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp (hK hk)
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [Nat.mod_eq_of_lt (by omega)]
      have hsub : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hk'.le
      have hang : 2 * Real.pi * ((N - k : ℕ) : ℝ) / (N : ℝ) =
          2 * Real.pi - 2 * Real.pi * (k : ℝ) / (N : ℝ) := by
        rw [hsub]; field_simp [hNne]
      rw [hang, Real.sin_two_pi_sub]
  rw [hsum_eq]
  exact sum_sin_le_of_lt hN hm1 hmN hKr_sub hKr_card

end ExtremalSubsetBounds

/-! ### Supremum and $\psi_2$ norm bounds (Propositions 2.4 & 2.6) -/

section Propositions

/-- Supremum bound $|U_l(m, N)(S)| \le \frac{\sin(m \pi / N)}{\sin(\pi / N)}$ when $\gcd(N, l) = 1$,
$N \ge 2$, $1 \le l \le N - 1$, and $1 \le m \le N$. -/
theorem abs_rvU_le_of_coprime {N l m : ℕ} (hN : 2 ≤ N) (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hcop : Nat.Coprime N l) (hm1 : 1 ≤ m) (hmN : m ≤ N) (S : SubsetOmega N m) :
    |rvU N l m S| ≤ Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ)) := by
  rcases eq_or_lt_of_le hmN with rfl | hm_lt
  · have hm0 : m ≠ 0 := by omega
    have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hsets : S.sets = Finset.Icc 1 m :=
      Finset.eq_of_subset_of_card_le S.sets_subset (by simp [Nat.card_Icc, S.card_sets])
    have hU0 : rvU m l m S = 0 := by
      rw [rvU_def, rvX_def, hsets, sum_rootUnit_Icc_eq_zero hm0 hl1 hl2, Complex.zero_re]
    have hsinN : Real.sin ((m : ℝ) * Real.pi / (m : ℝ)) = 0 := by
      have hang : (m : ℝ) * Real.pi / (m : ℝ) = Real.pi := by field_simp [hmne]
      rw [hang, Real.sin_pi]
    simp [hU0, hsinN]
  · obtain ⟨K, hKsub, hKcard, hU⟩ := rvU_eq_sum_cos_image hN hcop S
    rw [hU, abs_le]
    exact ⟨neg_le.mp (neg_sum_cos_le_of_lt hN hm1 (by omega) hKsub hKcard),
      sum_cos_le_of_lt hN hm1 (by omega) hKsub hKcard⟩

/-- Supremum bound $|V_l(m, N)(S)| \le \mathrm{sineRefinementBound}(N, m)$ when
$\gcd(N, l) = 1$, $N \ge 2$, $1 \le l \le N - 1$, and $1 \le m \le N$. -/
theorem abs_rvV_le_of_coprime {N l m : ℕ} (hN : 2 ≤ N) (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hcop : Nat.Coprime N l) (hm1 : 1 ≤ m) (hmN : m ≤ N) (S : SubsetOmega N m) :
    |rvV N l m S| ≤ sineRefinementBound N m := by
  rcases eq_or_lt_of_le hmN with rfl | hm_lt
  · have hm0 : m ≠ 0 := by omega
    have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hsets : S.sets = Finset.Icc 1 m :=
      Finset.eq_of_subset_of_card_le S.sets_subset (by simp [Nat.card_Icc, S.card_sets])
    have hV0 : rvV m l m S = 0 := by
      rw [rvV_def, rvX_def, hsets, sum_rootUnit_Icc_eq_zero hm0 hl1 hl2, Complex.zero_im]
    have hsinN : Real.sin ((m : ℝ) * Real.pi / (m : ℝ)) = 0 := by
      have hang : (m : ℝ) * Real.pi / (m : ℝ) = Real.pi := by field_simp [hmne]
      rw [hang, Real.sin_pi]
    dsimp [sineRefinementBound]
    split_ifs <;> simp [hV0, hsinN]
  · obtain ⟨K, hKsub, hKcard, hV⟩ := rvV_eq_sum_sin_image hN hcop S
    rw [hV, abs_le]
    exact ⟨neg_le.mp (neg_sum_sin_le_of_lt hN hm1 (by omega) hKsub hKcard),
      sum_sin_le_of_lt hN hm1 (by omega) hKsub hKcard⟩

/-- Supremum bound $|X_l(m, N)(S)| \le \frac{\sqrt{2}\sin(m \pi / N)}{\sin(\pi / N)}$ when
$\gcd(N, l) = 1$, $N \ge 2$, $1 \le l \le N - 1$, and $1 \le m \le N$. -/
theorem norm_rvX_le_of_coprime {N l m : ℕ} (hN : 2 ≤ N) (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hcop : Nat.Coprime N l) (hm1 : 1 ≤ m) (hmN : m ≤ N) (S : SubsetOmega N m) :
    ‖rvX N l m S‖ ≤
      Real.sqrt 2 * Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ)) := by
  have hsin_pos : 0 < Real.sin (Real.pi / (N : ℝ)) := sin_pi_div_pos hN
  have hB_nn : 0 ≤ Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ)) :=
    div_nonneg (sin_m_pi_div_nonneg hN hmN) hsin_pos.le
  have hU : |rvU N l m S| ≤
      Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ)) :=
    abs_rvU_le_of_coprime hN hl1 hl2 hcop hm1 hmN S
  have hV : |rvV N l m S| ≤
      Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ)) := by
    refine (abs_rvV_le_of_coprime hN hl1 hl2 hcop hm1 hmN S).trans ?_
    dsimp [sineRefinementBound]
    split_ifs <;>
      · refine div_le_div_of_nonneg_right ?_ hsin_pos.le
        exact mul_le_of_le_one_right (sin_m_pi_div_nonneg hN hmN) (Real.sin_le_one _)
  have hsq : ‖rvX N l m S‖ ^ 2 ≤
      (Real.sqrt 2 * Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) /
        Real.sin (Real.pi / (N : ℝ))) ^ 2 := by
    rw [norm_sq_rvX_eq, ← sq_abs (rvU N l m S), ← sq_abs (rvV N l m S)]
    have hU2 : |rvU N l m S| ^ 2 ≤
        (Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hU 2
    have hV2 : |rvV N l m S| ^ 2 ≤
        (Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hV 2
    have hrhs : (Real.sqrt 2 * Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) /
        Real.sin (Real.pi / (N : ℝ))) ^ 2 =
        2 * (Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ))) ^ 2 := by
      rw [mul_div_assoc, mul_pow, Real.sq_sqrt zero_le_two]
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt 2 * Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) /
      Real.sin (Real.pi / (N : ℝ)) := by
    rw [mul_div_assoc]
    exact mul_nonneg (Real.sqrt_nonneg 2) hB_nn
  nlinarith [norm_nonneg (rvX N l m S)]

/-- Proposition 2.4, Eq. (14) (`main.tex:530`): if $N \ge 2$, $1 \le l \le N - 1$, $1 \le m \le N$,
and $\gcd(N, l) = 1$, then
$\Vert U_l(m, N) \Vert_{\psi_2} \le \frac{\sin(m \pi / N)}{\sqrt{\ln 2}\sin(\pi / N)}$. -/
theorem proposition_2_4_rvU {N l m : ℕ} (hN : 2 ≤ N) (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hcop : Nat.Coprime N l) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ProbabilityTheory.psiOrliczNorm 2 (rvU N l m) (uniformSubsetMeasure N m) ≤
      Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) /
        (Real.sqrt (Real.log 2) * Real.sin (Real.pi / (N : ℝ))) := by
  have hprob : IsProbabilityMeasure (uniformSubsetMeasure N m) :=
    isProbabilityMeasure_uniformSubsetMeasure hmN
  have hB_nn : 0 ≤ Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ)) :=
    div_nonneg (sin_m_pi_div_nonneg hN hmN) (sin_pi_div_pos hN).le
  have hle := (@psiOrliczNorm_two_le_of_abs_le _ _ _ _ hprob
    Measurable.of_discrete.aestronglyMeasurable _ hB_nn
    (ae_of_all _ fun S ↦ abs_rvU_le_of_coprime hN hl1 hl2 hcop hm1 hmN S)).2
  rwa [div_div, mul_comm (Real.sin (Real.pi / (N : ℝ)))] at hle

/-- Proposition 2.4, Eq. (15) (`main.tex:535–542`): if $N \ge 2$, $1 \le l \le N - 1$,
$1 \le m \le N$, and $\gcd(N, l) = 1$, then
$\Vert V_l(m, N) \Vert_{\psi_2} \le \frac{\mathrm{sineRefinementBound}(N, m)}{\sqrt{\ln 2}}$. -/
theorem proposition_2_4_rvV {N l m : ℕ} (hN : 2 ≤ N) (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hcop : Nat.Coprime N l) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ProbabilityTheory.psiOrliczNorm 2 (rvV N l m) (uniformSubsetMeasure N m) ≤
      sineRefinementBound N m / Real.sqrt (Real.log 2) := by
  have hprob : IsProbabilityMeasure (uniformSubsetMeasure N m) :=
    isProbabilityMeasure_uniformSubsetMeasure hmN
  have hB_nn : 0 ≤ sineRefinementBound N m := by
    have h0 : |rvV N l m (Classical.choice (nonempty_subsetOmega hmN))| ≤
        sineRefinementBound N m :=
      abs_rvV_le_of_coprime hN hl1 hl2 hcop hm1 hmN _
    exact (abs_nonneg _).trans h0
  exact (@psiOrliczNorm_two_le_of_abs_le _ _ _ _ hprob
    Measurable.of_discrete.aestronglyMeasurable _ hB_nn
    (ae_of_all _ fun S ↦ abs_rvV_le_of_coprime hN hl1 hl2 hcop hm1 hmN S)).2

/-- Proposition 2.6 (`main.tex:570–578`): if $N \ge 2$, $1 \le l \le N - 1$, $1 \le m \le N$, and
$\gcd(N, l) = 1$, then
$\Vert |X_l(m, N)| \Vert_{\psi_2} \le \frac{\sqrt{2}\sin(m \pi / N)}{\sqrt{\ln 2}\sin(\pi / N)}$. -/
theorem proposition_2_6 {N l m : ℕ} (hN : 2 ≤ N) (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hcop : Nat.Coprime N l) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ProbabilityTheory.psiOrliczNorm 2 (fun S ↦ ‖rvX N l m S‖) (uniformSubsetMeasure N m) ≤
      Real.sqrt 2 * Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) /
        (Real.sqrt (Real.log 2) * Real.sin (Real.pi / (N : ℝ))) := by
  have hprob : IsProbabilityMeasure (uniformSubsetMeasure N m) :=
    isProbabilityMeasure_uniformSubsetMeasure hmN
  have hB_nn : 0 ≤ Real.sqrt 2 * Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) /
      Real.sin (Real.pi / (N : ℝ)) :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (sin_m_pi_div_nonneg hN hmN))
      (sin_pi_div_pos hN).le
  have hle := (@psiOrliczNorm_two_le_of_abs_le _ _ _ _ hprob
    Measurable.of_discrete.aestronglyMeasurable _ hB_nn
    (ae_of_all _ fun S ↦ by
      rw [abs_of_nonneg (norm_nonneg (rvX N l m S))]
      exact norm_rvX_le_of_coprime hN hl1 hl2 hcop hm1 hmN S)).2
  rwa [div_div, mul_comm (Real.sin (Real.pi / (N : ℝ)))] at hle

end Propositions

end Papers.arxiv_1803_04521

end
