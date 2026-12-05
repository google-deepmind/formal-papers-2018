module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ingo Schoolmann, "On Bohr's theorem for general Dirichlet series", arXiv:1812.04925 (v1),
https://arxiv.org/abs/1812.04925. Original paper copyright (c) 2018 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fejér Polynomials and Uniform Bound on the Unit Disk (`arXiv:1812.04925`)

Formalizes the Fejér polynomials
$$F_m(z) := \sum_{j=1}^{2m-1} \frac{1}{m - j} z^j, \quad m \in \mathbb{N}, \quad \frac{1}{0} := 0,$$
and proves their uniform boundedness on the open unit disk
$\sup_{m \in \mathbb{N}} \sup_{|z| < 1} |F_m(z)| < \infty$ (`main.tex:773–777`, citing
Erdős–Herzog–Piranian 1954, §4) via trigonometric pairing on the unit circle, Dirichlet kernel /
Abel summation bounds for $\sum_{s=1}^{m-1} \frac{\sin(s\theta)}{s}$, and the maximum modulus
principle.
-/

@[expose] public section

namespace Papers.arxiv_1812_04925

open scoped Real

/-- The $m$-th Fejér polynomial (`main.tex:773`):
$$F_m(z) = \sum_{j=1}^{2m-1} \frac{1}{m - j} z^j,$$
with the convention $\frac{1}{0} := 0$ (satisfied natively by `0⁻¹ = 0` in `ℝ`). -/
noncomputable def fejerPoly (m : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.Ico 1 (2 * m), ((((m : ℝ) - (j : ℝ))⁻¹ : ℝ) : ℂ) * z ^ j

lemma fejerPoly_def (m : ℕ) (z : ℂ) :
    fejerPoly m z =
      ∑ j ∈ Finset.Ico 1 (2 * m), ((((m : ℝ) - (j : ℝ))⁻¹ : ℝ) : ℂ) * z ^ j := rfl

@[simp]
lemma fejerPoly_zero (z : ℂ) : fejerPoly 0 z = 0 := by
  simp [fejerPoly]

/-- Symmetric pairing identity for $F_m(z)$ ($m \ge 1$):
$$F_m(z) = \sum_{s=1}^{m-1} \frac{1}{s}\left(z^{m - s} - z^{m + s}\right).$$ -/
lemma fejerPoly_eq_sum_sub {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    fejerPoly m z = ∑ s ∈ Finset.Ico 1 m, (((s : ℝ)⁻¹ : ℝ) : ℂ) * (z ^ (m - s) - z ^ (m + s)) := by
  have hm2m : m + 1 ≤ 2 * m := by omega
  have hsplit1 : Finset.Ico 1 (2 * m) = Finset.Ico 1 (m + 1) ∪ Finset.Ico (m + 1) (2 * m) :=
    (Finset.Ico_union_Ico_eq_Ico (by omega) hm2m).symm
  unfold fejerPoly
  rw [hsplit1, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (m + 1) (2 * m)),
    Finset.sum_Ico_succ_top hm]
  simp only [sub_self, inv_zero, Complex.ofReal_zero, zero_mul, add_zero]
  have hleft : ∑ j ∈ Finset.Ico 1 m, ((((m : ℝ) - (j : ℝ))⁻¹ : ℝ) : ℂ) * z ^ j =
      ∑ s ∈ Finset.Ico 1 m, (((s : ℝ)⁻¹ : ℝ) : ℂ) * z ^ (m - s) := by
    refine Finset.sum_bij (fun j _ ↦ m - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun s hs ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_Ico] at hj ⊢; omega
    · simp only [Finset.mem_Ico] at hj₁ hj₂; omega
    · simp only [Finset.mem_Ico] at hs
      refine ⟨m - s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · simp only [Finset.mem_Ico] at hj
      have hjm : j ≤ m := by omega
      have hcast : ((m : ℝ) - (j : ℝ)) = ((m - j : ℕ) : ℝ) := (Nat.cast_sub hjm).symm
      rw [hcast, show m - (m - j) = j by omega]
  have hright : ∑ j ∈ Finset.Ico (m + 1) (2 * m), ((((m : ℝ) - (j : ℝ))⁻¹ : ℝ) : ℂ) * z ^ j =
      -∑ s ∈ Finset.Ico 1 m, (((s : ℝ)⁻¹ : ℝ) : ℂ) * z ^ (m + s) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ j - m) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun s hs ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_Ico] at hj ⊢; omega
    · simp only [Finset.mem_Ico] at hj₁ hj₂; omega
    · simp only [Finset.mem_Ico] at hs
      refine ⟨m + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · simp only [Finset.mem_Ico] at hj
      have hmj : m ≤ j := by omega
      have hcast : ((m : ℝ) - (j : ℝ)) = -((j - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub hmj]; ring
      rw [hcast, inv_neg, Complex.ofReal_neg, neg_mul, show m + (j - m) = j by omega]
  rw [hleft, hright, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

private lemma two_sin_half_mul_sin (θ : ℝ) (s : ℕ) :
    2 * Real.sin (θ / 2) * Real.sin ((s : ℝ) * θ) =
      Real.cos (((s : ℝ) - 1 / 2) * θ) - Real.cos (((s : ℝ) + 1 / 2) * θ) := by
  have h1 : ((s : ℝ) - 1 / 2) * θ = (s : ℝ) * θ - θ / 2 := by ring
  have h2 : ((s : ℝ) + 1 / 2) * θ = (s : ℝ) * θ + θ / 2 := by ring
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  ring

private lemma abs_sum_sin_le_pi_div {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) (K : ℕ) :
    |∑ s ∈ Finset.Icc 1 K, Real.sin ((s : ℝ) * θ)| ≤ Real.pi / θ := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hθ0) (by linarith [Real.pi_pos])
  have hsin_ge : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have h1 := Real.mul_le_sin (half_pos hθ0).le (by linarith : θ / 2 ≤ Real.pi / 2)
    calc θ / Real.pi = (2 / Real.pi) * (θ / 2) := by ring
      _ ≤ Real.sin (θ / 2) := h1
  have htel : 2 * Real.sin (θ / 2) * ∑ s ∈ Finset.Icc 1 K, Real.sin ((s : ℝ) * θ) =
      Real.cos (θ / 2) - Real.cos (((K : ℝ) + 1 / 2) * θ) := by
    induction K with
    | zero =>
      simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, mul_zero,
        CharP.cast_eq_zero, zero_add]
      have : 1 / 2 * θ = θ / 2 := by ring
      rw [this, sub_self]
    | succ K ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos K), mul_add, ih,
        two_sin_half_mul_sin θ (K + 1)]
      have hcast : (((K + 1 : ℕ) : ℝ) - 1 / 2) * θ = ((K : ℝ) + 1 / 2) * θ := by
        push_cast; ring
      rw [hcast]; ring
  have habs_num : |Real.cos (θ / 2) - Real.cos (((K : ℝ) + 1 / 2) * θ)| ≤ 2 := by
    calc |Real.cos (θ / 2) - Real.cos (((K : ℝ) + 1 / 2) * θ)|
        ≤ |Real.cos (θ / 2)| + |Real.cos (((K : ℝ) + 1 / 2) * θ)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  have hprod : 2 * Real.sin (θ / 2) * |∑ s ∈ Finset.Icc 1 K, Real.sin ((s : ℝ) * θ)| ≤ 2 := by
    rw [← abs_of_pos (by positivity : 0 < 2 * Real.sin (θ / 2)), ← abs_mul, htel]
    exact habs_num
  have hdiv1 : |∑ s ∈ Finset.Icc 1 K, Real.sin ((s : ℝ) * θ)| ≤ (Real.sin (θ / 2))⁻¹ := by
    by_cases h0 : |∑ s ∈ Finset.Icc 1 K, Real.sin ((s : ℝ) * θ)| = 0
    · rw [h0]; exact inv_nonneg.mpr hsin_pos.le
    · have hpos : 0 < |∑ s ∈ Finset.Icc 1 K, Real.sin ((s : ℝ) * θ)| :=
        lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      rw [le_inv_comm₀ hpos hsin_pos]
      by_contra hnot
      push Not at hnot
      have hmul : 1 < |∑ s ∈ Finset.Icc 1 K, Real.sin ((s : ℝ) * θ)| * Real.sin (θ / 2) := by
        have := mul_lt_mul_of_pos_left hnot hpos
        rwa [mul_inv_cancel₀ hpos.ne'] at this
      linarith
  calc |∑ s ∈ Finset.Icc 1 K, Real.sin ((s : ℝ) * θ)|
      ≤ (Real.sin (θ / 2))⁻¹ := hdiv1
    _ ≤ (θ / Real.pi)⁻¹ := inv_anti₀ (by positivity) hsin_ge
    _ = Real.pi / θ := inv_div θ Real.pi

private lemma abs_sum_sin_div_le_of_pos {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) (N : ℕ) :
    |∑ s ∈ Finset.Ico 1 N, Real.sin ((s : ℝ) * θ) / (s : ℝ)| ≤ 2 * Real.pi + 1 := by
  by_cases hN1 : N ≤ 1
  · have hemp : Finset.Ico 1 N = ∅ := Finset.Ico_eq_empty_of_le hN1
    simp only [hemp, Finset.sum_empty, abs_zero]
    positivity
  · push Not at hN1
    set K : ℕ := N - 1 with hK_def
    have hIco : Finset.Ico 1 N = Finset.Icc 1 K := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco]
    set M : ℕ := min K ⌊1 / θ⌋₊ with hM_def
    have hMK : M ≤ K := min_le_left _ _
    have hsplit : Finset.Icc 1 K = Finset.Ico 1 (M + 1) ∪ Finset.Ico (M + 1) (K + 1) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ico 1 (M + 1)) (Finset.Ico (M + 1) (K + 1)) :=
      Finset.Ico_disjoint_Ico_consecutive 1 (M + 1) (K + 1)
    rw [hsplit, Finset.sum_union hdisj]
    have hhead : |∑ s ∈ Finset.Ico 1 (M + 1), Real.sin ((s : ℝ) * θ) / (s : ℝ)| ≤ 1 := by
      calc |∑ s ∈ Finset.Ico 1 (M + 1), Real.sin ((s : ℝ) * θ) / (s : ℝ)|
          ≤ ∑ s ∈ Finset.Ico 1 (M + 1), |Real.sin ((s : ℝ) * θ) / (s : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ Finset.Ico 1 (M + 1), θ := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            simp only [Finset.mem_Ico] at hs
            have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
            calc |Real.sin ((s : ℝ) * θ)| ≤ |(s : ℝ) * θ| := Real.abs_sin_le_abs
              _ = θ * (s : ℝ) := by rw [abs_of_pos (mul_pos hs_pos hθ0)]; ring
        _ = (M : ℝ) * θ := by simp
        _ ≤ (1 / θ) * θ := by
            refine mul_le_mul_of_nonneg_right ?_ hθ0.le
            exact ((Nat.cast_le.mpr (min_le_right K ⌊1 / θ⌋₊)).trans
              (Nat.floor_le (by positivity)))
        _ = 1 := one_div_mul_cancel hθ0.ne'
    have htail : |∑ s ∈ Finset.Ico (M + 1) (K + 1), Real.sin ((s : ℝ) * θ) / (s : ℝ)| ≤
        2 * Real.pi := by
      by_cases hMK_eq : K ≤ M
      · have hemp : Finset.Ico (M + 1) (K + 1) = ∅ := Finset.Ico_eq_empty (by omega)
        simp only [hemp, Finset.sum_empty, abs_zero]; positivity
      · push Not at hMK_eq
        have hMK_lt : M < K := hMK_eq
        let D : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.Icc 1 k, Real.sin ((i : ℝ) * θ)
        have hD_sin : ∀ s : ℕ, 1 ≤ s → Real.sin ((s : ℝ) * θ) = D s - D (s - 1) := by
          intro s hs
          obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
          simp only [D, Nat.succ_sub_one, Finset.sum_Icc_succ_top (Nat.succ_pos r)]
          ring
        have habel : ∑ s ∈ Finset.Ico (M + 1) (K + 1), Real.sin ((s : ℝ) * θ) / (s : ℝ) =
            D K / (K : ℝ) - D M / ((M + 1 : ℕ) : ℝ) +
              ∑ s ∈ Finset.Ico (M + 1) K, D s * ((s : ℝ)⁻¹ - ((s + 1 : ℕ) : ℝ)⁻¹) := by
          have h1 : ∑ s ∈ Finset.Ico (M + 1) (K + 1), Real.sin ((s : ℝ) * θ) / (s : ℝ) =
              ∑ s ∈ Finset.Ico (M + 1) (K + 1), D s * (s : ℝ)⁻¹ -
                ∑ s ∈ Finset.Ico (M + 1) (K + 1), D (s - 1) * (s : ℝ)⁻¹ := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            simp only [Finset.mem_Ico] at hs
            rw [hD_sin s (by omega), sub_div, div_eq_mul_inv, div_eq_mul_inv]
          have h2 : ∑ s ∈ Finset.Ico (M + 1) (K + 1), D s * (s : ℝ)⁻¹ =
              (∑ s ∈ Finset.Ico (M + 1) K, D s * (s : ℝ)⁻¹) + D K / (K : ℝ) := by
            rw [Finset.sum_Ico_succ_top (by omega : M + 1 ≤ K), div_eq_mul_inv]
          have h3 : ∑ s ∈ Finset.Ico (M + 1) (K + 1), D (s - 1) * (s : ℝ)⁻¹ =
              D M / ((M + 1 : ℕ) : ℝ) +
                ∑ s ∈ Finset.Ico (M + 1) K, D s * ((s + 1 : ℕ) : ℝ)⁻¹ := by
            have hshift : ∑ s ∈ Finset.Ico (M + 1) (K + 1), D (s - 1) * (s : ℝ)⁻¹ =
                ∑ t ∈ Finset.Ico M K, D t * ((t + 1 : ℕ) : ℝ)⁻¹ := by
              refine Finset.sum_bij (fun s _ ↦ s - 1) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
                (fun t ht ↦ ?_) (fun s hs ↦ ?_)
              · simp only [Finset.mem_Ico] at hs ⊢; omega
              · simp only [Finset.mem_Ico] at hs₁ hs₂; omega
              · simp only [Finset.mem_Ico] at ht
                refine ⟨t + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · simp only [Finset.mem_Ico] at hs
                congr 2; norm_cast; omega
            rw [hshift, Finset.sum_eq_sum_Ico_succ_bot hMK_lt, div_eq_mul_inv]
          rw [h1, h2, h3]
          have hsub_sum : ∑ s ∈ Finset.Ico (M + 1) K, D s * (s : ℝ)⁻¹ -
              ∑ s ∈ Finset.Ico (M + 1) K, D s * ((s + 1 : ℕ) : ℝ)⁻¹ =
              ∑ s ∈ Finset.Ico (M + 1) K, D s * ((s : ℝ)⁻¹ - ((s + 1 : ℕ) : ℝ)⁻¹) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
          calc (∑ s ∈ Finset.Ico (M + 1) K, D s * (s : ℝ)⁻¹) + D K / (K : ℝ) -
                  (D M / ((M + 1 : ℕ) : ℝ) +
                    ∑ s ∈ Finset.Ico (M + 1) K, D s * ((s + 1 : ℕ) : ℝ)⁻¹)
              = D K / (K : ℝ) - D M / ((M + 1 : ℕ) : ℝ) +
                  (∑ s ∈ Finset.Ico (M + 1) K, D s * (s : ℝ)⁻¹ -
                    ∑ s ∈ Finset.Ico (M + 1) K, D s * ((s + 1 : ℕ) : ℝ)⁻¹) := by ring
            _ = _ := by rw [hsub_sum]
        have hM_floor : M = ⌊1 / θ⌋₊ := by
          rcases min_cases K ⌊1 / θ⌋₊ with ⟨h1, _⟩ | ⟨h1, _⟩
          · omega
          · exact h1
        have hM_gt : 1 / θ < ((M + 1 : ℕ) : ℝ) := by
          rw [hM_floor]; push_cast; exact Nat.lt_floor_add_one (1 / θ)
        have htel_inv : ∑ s ∈ Finset.Ico (M + 1) K, ((s : ℝ)⁻¹ - ((s + 1 : ℕ) : ℝ)⁻¹) =
            ((M + 1 : ℕ) : ℝ)⁻¹ - (K : ℝ)⁻¹ := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : M + 1 ≤ K)
          rw [hd]; clear hd
          induction d with
          | zero => simp
          | succ d ih =>
            have hset : Finset.Ico (M + 1) (M + 1 + (d + 1)) =
                Finset.Ico (M + 1) (M + 1 + d + 1) := by congr 1
            rw [hset, Finset.sum_Ico_succ_top (by omega), ih]
            push_cast; ring
        have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
        have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [habel]
        calc |D K / (K : ℝ) - D M / ((M + 1 : ℕ) : ℝ) +
                ∑ s ∈ Finset.Ico (M + 1) K, D s * ((s : ℝ)⁻¹ - ((s + 1 : ℕ) : ℝ)⁻¹)|
            ≤ |D K / (K : ℝ) - D M / ((M + 1 : ℕ) : ℝ)| +
                |∑ s ∈ Finset.Ico (M + 1) K, D s * ((s : ℝ)⁻¹ - ((s + 1 : ℕ) : ℝ)⁻¹)| :=
              abs_add_le _ _
          _ ≤ (|D K / (K : ℝ)| + |D M / ((M + 1 : ℕ) : ℝ)|) +
                ∑ s ∈ Finset.Ico (M + 1) K, |D s * ((s : ℝ)⁻¹ - ((s + 1 : ℕ) : ℝ)⁻¹)| :=
              add_le_add (abs_sub _ _) (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ((Real.pi / θ) * (K : ℝ)⁻¹ + (Real.pi / θ) * ((M + 1 : ℕ) : ℝ)⁻¹) +
                ∑ s ∈ Finset.Ico (M + 1) K,
                  (Real.pi / θ) * ((s : ℝ)⁻¹ - ((s + 1 : ℕ) : ℝ)⁻¹) := by
              refine add_le_add (add_le_add ?_ ?_) (Finset.sum_le_sum fun s hs ↦ ?_)
              · rw [abs_div, abs_of_pos hK_pos, div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_right (abs_sum_sin_le_pi_div hθ0 hθpi K) (by positivity)
              · rw [abs_div, abs_of_pos hM1_pos, div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_right (abs_sum_sin_le_pi_div hθ0 hθpi M) (by positivity)
              · simp only [Finset.mem_Ico] at hs
                have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
                have hdiff_nn : 0 ≤ (s : ℝ)⁻¹ - ((s + 1 : ℕ) : ℝ)⁻¹ :=
                  sub_nonneg.mpr (inv_anti₀ hs_pos (by exact_mod_cast Nat.le_succ s))
                rw [abs_mul, abs_of_nonneg hdiff_nn]
                exact mul_le_mul_of_nonneg_right (abs_sum_sin_le_pi_div hθ0 hθpi s) hdiff_nn
          _ = (Real.pi / θ) * (2 * ((M + 1 : ℕ) : ℝ)⁻¹) := by
              rw [← Finset.mul_sum, htel_inv]; ring
          _ ≤ (Real.pi / θ) * (2 * θ) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ?_ zero_le_two) (by positivity)
              have hinv : ((M + 1 : ℕ) : ℝ)⁻¹ ≤ (1 / θ)⁻¹ :=
                inv_anti₀ (by positivity) hM_gt.le
              simpa [one_div] using hinv
          _ = 2 * Real.pi := by field_simp [hθ0.ne']
    calc |∑ s ∈ Finset.Ico 1 (M + 1), Real.sin ((s : ℝ) * θ) / (s : ℝ) +
            ∑ s ∈ Finset.Ico (M + 1) (K + 1), Real.sin ((s : ℝ) * θ) / (s : ℝ)|
        ≤ |∑ s ∈ Finset.Ico 1 (M + 1), Real.sin ((s : ℝ) * θ) / (s : ℝ)| +
            |∑ s ∈ Finset.Ico (M + 1) (K + 1), Real.sin ((s : ℝ) * θ) / (s : ℝ)| := abs_add_le _ _
      _ ≤ 1 + 2 * Real.pi := add_le_add hhead htail
      _ = 2 * Real.pi + 1 := by ring

/-- Uniform bound on the Dirichlet sine polynomials:
$$\left|\sum_{s=1}^{N-1} \frac{\sin(s\theta)}{s}\right| \le 2\pi + 1$$
for all $N \in \mathbb{N}$ and $\theta \in [-\pi, \pi]$. -/
lemma abs_sum_sin_div_le {θ : ℝ} (hθ_lo : -Real.pi ≤ θ) (hθ_hi : θ ≤ Real.pi) (N : ℕ) :
    |∑ s ∈ Finset.Ico 1 N, Real.sin ((s : ℝ) * θ) / (s : ℝ)| ≤ 2 * Real.pi + 1 := by
  rcases lt_trichotomy θ 0 with hneg | rfl | hpos
  · have h1 := abs_sum_sin_div_le_of_pos (neg_pos.mpr hneg) (by linarith) N
    have heq : ∑ s ∈ Finset.Ico 1 N, Real.sin ((s : ℝ) * (-θ)) / (s : ℝ) =
        -∑ s ∈ Finset.Ico 1 N, Real.sin ((s : ℝ) * θ) / (s : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_neg, Real.sin_neg, neg_div]
    rwa [heq, abs_neg] at h1
  · simp only [mul_zero, Real.sin_zero, zero_div, Finset.sum_const_zero, abs_zero]
    positivity
  · exact abs_sum_sin_div_le_of_pos hpos hθ_hi N

/-- Uniform bound for the Fejér polynomials on the unit circle $\|w\| = 1$:
$$\|F_m(w)\| \le 4\pi + 2.$$ -/
theorem norm_fejerPoly_le_of_norm_eq_one (m : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖fejerPoly m w‖ ≤ 4 * Real.pi + 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [fejerPoly_zero, norm_zero]; positivity
  · set θ : ℝ := Complex.arg w
    have hw_eq : w = Complex.exp ((θ : ℂ) * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I w
      rw [hw, Complex.ofReal_one, one_mul] at h
      exact h.symm
    have hpair : ∀ s : ℕ, 1 ≤ s → s < m →
        w ^ (m - s) - w ^ (m + s) =
          Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I) *
            ((-2 : ℂ) * Complex.I * ((Real.sin ((s : ℝ) * θ) : ℝ) : ℂ)) := by
      intro s hs1 hsm
      rw [hw_eq, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have h1 : ((m - s : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
          (((m : ℝ) * θ : ℝ) * Complex.I) + (-(((s : ℝ) * θ : ℝ) * Complex.I)) := by
        rw [Nat.cast_sub (by omega : s ≤ m)]; push_cast; ring
      have h2 : ((m + s : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
          (((m : ℝ) * θ : ℝ) * Complex.I) + (((s : ℝ) * θ : ℝ) * Complex.I) := by
        push_cast; ring
      rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub]
      congr 1
      have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      have hsin : (((Real.sin ((s : ℝ) * θ) : ℝ) : ℂ)) =
          (Complex.exp (((s : ℝ) * θ : ℝ) * Complex.I) -
            Complex.exp (-(((s : ℝ) * θ : ℝ) * Complex.I))) / (2 * Complex.I) := by
        rw [Complex.ofReal_sin, Complex.sin]
        push_cast
        field_simp [h2i]
        rw [Complex.I_sq]
        ring
      rw [hsin]
      field_simp [h2i]
      ring
    rw [fejerPoly_eq_sum_sub hm]
    have hsum_eq : ∑ s ∈ Finset.Ico 1 m, (((s : ℝ)⁻¹ : ℝ) : ℂ) * (w ^ (m - s) - w ^ (m + s)) =
        Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I) * ((-2 : ℂ) * Complex.I) *
          (((∑ s ∈ Finset.Ico 1 m, Real.sin ((s : ℝ) * θ) / (s : ℝ) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp only [Finset.mem_Ico] at hs
      rw [hpair s hs.1 hs.2, Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_inv]
      ring
    rw [hsum_eq, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc 2 * |∑ s ∈ Finset.Ico 1 m, Real.sin ((s : ℝ) * θ) / (s : ℝ)|
        ≤ 2 * (2 * Real.pi + 1) :=
          mul_le_mul_of_nonneg_left
            (abs_sum_sin_div_le (Complex.neg_pi_lt_arg w).le (Complex.arg_le_pi w) m) zero_le_two
      _ = 4 * Real.pi + 2 := by ring

/-- **Fejér polynomial uniform bound on the unit disk (`main.tex:773–777`)**:
$$\sup_{m \in \mathbb{N}} \sup_{|z| < 1} |F_m(z)| \le 4\pi + 2 < \infty.$$ -/
theorem norm_fejerPoly_le_of_norm_lt_one (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖fejerPoly m z‖ ≤ 4 * Real.pi + 2 := by
  have hdiff : Differentiable ℂ (fejerPoly m) := by
    unfold fejerPoly
    fun_prop
  have hz_mem : z ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hz.le
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (isCompact_closedBall (0 : ℂ) 1).isBounded
    hdiff.diffContOnCl (fun w hw ↦ ?_) (subset_closure hz_mem)
  rw [frontier_closedBall (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hw
  exact norm_fejerPoly_le_of_norm_eq_one m hw

end Papers.arxiv_1812_04925
