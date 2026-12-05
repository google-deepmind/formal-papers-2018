module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Innocent Ndikubwayo, "Criterion of reality
   of zeros in a polynomial sequence satisfying a three-term recurrence relation",
   arXiv:1812.08601, https://arxiv.org/abs/1812.08601. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_08601.MainTheorem

/-!
# Worked Examples and Joint Non-Vacuity Witness (Section 2, Examples 1–4)

This module formalizes Examples 1–4 from Section 2 of Innocent Ndikubwayo, "Criterion of reality
of zeros in a polynomial sequence satisfying a three-term recurrence relation"
(`arXiv:1812.08601`):

1. **Example 1** (`Q₁ = -X^2 + 2X`, `Q₂ = 5X^2 - 1`): satisfies conditions (a), (b), (c) but fails
   (e) at `x = 0` (`Q₂(0) = -1 < 0`), so not all zeros of `{P_i}` are real.
2. **Example 2** (`Q₁ = 2X^2 - 8X + 6`, `Q₂ = -5X^3 + 37X^2 - 43X - 21`): satisfies (a), (b), (c)
   (with discriminant `D = 4(X + 3)(X + 1)(X - 2)(X - 5)`) but fails (d) via an interior critical
   point `x_c ∈ (-3, -1)` whose critical value lies in `(0, 4)`, so not all zeros of `{P_i}` are
   real.
3. **Example 3** (`Q₁ = 2X^2 - 8X + 6`, `Q₂ = X^4 - 8X^3 + 21X^2 - 14X - 16`): satisfies (a), (b),
   (c), and (d) (with `D = 4(X - 5)^2` and no critical value in `(0, 4)`) but fails (e) at both
   zeros of `Q₁` (`Q₂(1) = -16 < 0`, `Q₂(3) = -4 < 0`), so not all zeros of `{P_i}` are real.
4. **Example 4** (`Q₁ = X^2 - 2X - 5`, `Q₂ = X^2`): satisfies all five conditions (a)–(e) together
   with `Q₂.natDegree ≤ 2 * Q₁.natDegree + 1`, yielding `AllZerosReal Q₁ Q₂`, exact support
   `gammaQReal Q₁ Q₂ = {z : ℂ | z.im = 0 ∧ (z.re ∈ [-√5, -1] ∨ z.re ∈ [√5, 5])}`, density of the
   zeros of `{P_i}` in this support, and an explicit joint intended-domain non-vacuity witness for
   `theorem5_repaired_iff` and `theorem5_iff_of_natDegree_le`.

## Main declarations

* `Papers.arxiv_1812_08601.example1_Q1`, `Papers.arxiv_1812_08601.example1_Q2`,
  `Papers.arxiv_1812_08601.example1_criterion_failure`
* `Papers.arxiv_1812_08601.example2_Q1`, `Papers.arxiv_1812_08601.example2_Q2`,
  `Papers.arxiv_1812_08601.example2_criterion_failure`
* `Papers.arxiv_1812_08601.example3_Q1`, `Papers.arxiv_1812_08601.example3_Q2`,
  `Papers.arxiv_1812_08601.example3_criterion_failure`
* `Papers.arxiv_1812_08601.example4_Q1`, `Papers.arxiv_1812_08601.example4_Q2`,
  `Papers.arxiv_1812_08601.example4_allZerosReal`,
  `Papers.arxiv_1812_08601.example4_gammaQReal_eq`,
  `Papers.arxiv_1812_08601.example4_zeros_dense_in_support`
-/

namespace Papers.arxiv_1812_08601

open Complex OnePoint Polynomial Set Topology

private lemma isCoprime_X_sub_C_of_eval_ne_zero {a : ℝ} {q : ℝ[X]} (hq : q.eval a ≠ 0) :
    IsCoprime (X - C a) q := by
  have hdvd : X - C a ∣ q - C (q.eval a) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_sub, eval_C, sub_self]
  obtain ⟨r, hr⟩ := hdvd
  refine ⟨-(C (q.eval a)⁻¹ * r), C (q.eval a)⁻¹, ?_⟩
  have h1 : q - (X - C a) * r = C (q.eval a) := by
    rw [← hr]
    ring
  calc
    -(C (q.eval a)⁻¹ * r) * (X - C a) + C (q.eval a)⁻¹ * q
        = C (q.eval a)⁻¹ * (q - (X - C a) * r) := by ring
    _ = C (q.eval a)⁻¹ * C (q.eval a) := by rw [h1]
    _ = C ((q.eval a)⁻¹ * q.eval a) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hq, map_one]

private lemma roots_real_and_simple_of_finset_card_eq_natDegree {p : ℝ[X]} (hp : p ≠ 0)
    (S : Finset ℝ) (hcard : S.card = p.natDegree) (hroots : ∀ x ∈ S, p.IsRoot x) :
    ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0 ∧ Polynomial.rootMultiplicity z (p.map (algebraMap ℝ ℂ)) = 1 := by
  classical
  set pℂ : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hpℂ : pℂ ≠ 0 := Polynomial.map_ne_zero hp
  set T : Finset ℂ := S.image ((↑) : ℝ → ℂ)
  have hT_card : T.card = pℂ.natDegree := by
    rw [Finset.card_image_of_injective _ Complex.ofReal_injective, hcard,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  have hle : T.val ≤ pℂ.roots := by
    rw [Multiset.le_iff_count]
    intro w
    by_cases hw : w ∈ T
    · rw [Multiset.count_eq_one_of_mem T.nodup hw]
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hw
      have hrootℂ : pℂ.IsRoot (x : ℂ) := by
        rw [Polynomial.IsRoot.def, eval_map_ofReal, Polynomial.IsRoot.def.mp (hroots x hxS),
          Complex.ofReal_zero]
      exact Nat.succ_le_of_lt
        (Multiset.count_pos.mpr ((Polynomial.mem_roots hpℂ).mpr hrootℂ))
    · rw [Multiset.count_eq_zero.mpr hw]
      exact Nat.zero_le _
  have hroots_eq : T.val = pℂ.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa [hT_card] using Polynomial.card_roots' pℂ)
  intro z hz
  have hzT : z ∈ T := by
    have hzmem : z ∈ pℂ.roots := (Polynomial.mem_roots hpℂ).mpr hz
    rw [← hroots_eq] at hzmem
    exact hzmem
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hzT
  refine ⟨Complex.ofReal_im x, ?_⟩
  rw [← Polynomial.count_roots, ← hroots_eq, Multiset.count_eq_one_of_mem T.nodup hzT]

private lemma not_exists_const_mul_of_root_ne {Q₁ Q₂ : ℝ[X]} {x₀ x₁ : ℝ}
    (hQ₁₀ : Q₁.eval x₀ = 0) (hQ₂₀ : Q₂.eval x₀ ≠ 0) (hQ₁₁ : Q₁.eval x₁ ≠ 0) :
    ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ) := by
  intro c heq
  have hev0 := congrArg (Polynomial.eval (x₀ : ℂ)) heq
  simp only [Polynomial.map_pow, eval_pow, eval_mul, eval_C, eval_map_ofReal, hQ₁₀,
    Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0)] at hev0
  have hc0 : c = 0 :=
    (mul_eq_zero.mp hev0.symm).resolve_right (Complex.ofReal_ne_zero.mpr hQ₂₀)
  have hev1 := congrArg (Polynomial.eval (x₁ : ℂ)) heq
  simp only [hc0, map_zero, zero_mul, Polynomial.map_pow, eval_pow, eval_map_ofReal,
    eval_zero] at hev1
  exact hQ₁₁ (Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp hev1))

private lemma continuous_eval_real (p : ℝ[X]) : Continuous (fun x : ℝ ↦ p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : Continuous fun x : ℝ ↦ p.eval x + q.eval x := hp.add hq
    simpa only [eval_add] using h
  | monomial n a =>
    have h : Continuous fun x : ℝ ↦ a * x ^ n := continuous_const.mul (continuous_id.pow n)
    simpa only [eval_monomial] using h

private lemma hasDerivAt_eval_real (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ p.eval t) ((Polynomial.derivative p).eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : HasDerivAt (fun t : ℝ ↦ p.eval t + q.eval t)
        ((Polynomial.derivative p).eval x + (Polynomial.derivative q).eval x) x := hp.add hq
    simpa only [eval_add, Polynomial.derivative_add] using h
  | monomial n a =>
    simp only [eval_monomial, Polynomial.derivative_monomial]
    rcases n with _ | n
    · simpa using hasDerivAt_const x a
    · have h1 : HasDerivAt (fun t : ℝ ↦ a * t ^ (n + 1))
          (a * ((n + 1 : ℕ) * x ^ n)) x :=
        (hasDerivAt_pow (n + 1) x).const_mul a
      convert h1 using 1
      simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
      ring

private lemma exists_root_Ioo_of_neg_mul {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hsign : p.eval a * p.eval b < 0) : ∃ x ∈ Set.Ioo a b, p.IsRoot x := by
  have hcont : ContinuousOn (fun x : ℝ ↦ p.eval x) (Set.Icc a b) :=
    (continuous_eval_real p).continuousOn
  have ha0 : p.eval a ≠ 0 := fun h ↦ by simp [h] at hsign
  have hb0 : p.eval b ≠ 0 := fun h ↦ by simp [h] at hsign
  have hex : ∃ x ∈ Set.Icc a b, p.eval x = 0 := by
    rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
    · have hb_pos : 0 < p.eval b := by nlinarith
      exact intermediate_value_Icc hab.le hcont ⟨ha_neg.le, hb_pos.le⟩
    · have hb_neg : p.eval b < 0 := by nlinarith
      exact intermediate_value_Icc' hab.le hcont ⟨hb_neg.le, ha_pos.le⟩
  obtain ⟨x, ⟨hax, hxb⟩, hx0⟩ := hex
  refine ⟨x, ⟨lt_of_le_of_ne hax fun h ↦ ha0 (h ▸ hx0),
    lt_of_le_of_ne hxb fun h ↦ hb0 (h.symm ▸ hx0)⟩, hx0⟩

public section

section Example1

/-- First coefficient polynomial $Q_1(x) = -x^2 + 2x$ of the first worked example. -/
@[expose] noncomputable def example1_Q1 : ℝ[X] :=
  -(X ^ 2) + C 2 * X

/-- Second coefficient polynomial $Q_2(x) = 5x^2 - 1$ of the first worked example. -/
@[expose] noncomputable def example1_Q2 : ℝ[X] :=
  C 5 * X ^ 2 - 1

/-- For $Q_1(x) = -x^2 + 2x$ and $Q_2(x) = 5x^2 - 1$, conditions (a), (b), and (c) of the reality
criterion hold (with $Q_1$ having simple real roots $0, 2$ and $D(x) = x^4 - 4x^3 - 16x^2 + 4$
having four real roots), while condition (e) fails at $x = 0$ ($Q_2(0) = -1 < 0$), so not all
zeros of $\{P_i\}_{i \ge 1}$ are real. -/
theorem example1_criterion_failure :
    IsCoprime example1_Q1 example1_Q2 ∧
    example1_Q2 ≠ 0 ∧
    (∀ c : ℂ, (example1_Q1 ^ 2).map (algebraMap ℝ ℂ) ≠
      C c * example1_Q2.map (algebraMap ℝ ℂ)) ∧
    (example1_Q1 ≠ 0 ∧ ∀ z : ℂ, (example1_Q1.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0 ∧ Polynomial.rootMultiplicity z (example1_Q1.map (algebraMap ℝ ℂ)) = 1) ∧
    (¬ ∃ γ : Set CP1, TauCeti.IsJordanCurve γ ∧
      γ ⊆ tildeGammaQ example1_Q1 example1_Q2 \ RP1) ∧
    discriminant example1_Q1 example1_Q2 = X ^ 4 - C 4 * X ^ 3 - C 16 * X ^ 2 + C 4 ∧
    (∀ z : ℂ, ((discriminant example1_Q1 example1_Q2).map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0) ∧
    (example1_Q1.IsRoot 0 ∧ example1_Q2.eval 0 = -1) ∧
    ¬ AllZerosReal example1_Q1 example1_Q2 := by
  let Q₁ := example1_Q1
  let Q₂ := example1_Q2
  have hQ₁_fac : Q₁ = -(X * (X - C 2)) := by
    simp only [Q₁, example1_Q1, map_ofNat]; ring
  have hQ₁_ne : Q₁ ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval (1 : ℝ)) h0
    simp [Q₁, example1_Q1] at this
    norm_num at this
  have hQ₂_ne : Q₂ ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval (0 : ℝ)) h0
    simp [Q₂, example1_Q2] at this
  have hQ₂0 : Q₂.eval 0 = -1 := by simp [Q₂, example1_Q2]
  have hQ₂2 : Q₂.eval 2 = 19 := by simp [Q₂, example1_Q2]; norm_num
  have hcop : IsCoprime Q₁ Q₂ := by
    rw [hQ₁_fac]
    have h1 : IsCoprime (X - C (0 : ℝ)) Q₂ :=
      isCoprime_X_sub_C_of_eval_ne_zero (by rw [hQ₂0]; norm_num)
    have h2 : IsCoprime (X - C (2 : ℝ)) Q₂ :=
      isCoprime_X_sub_C_of_eval_ne_zero (by rw [hQ₂2]; norm_num)
    simp only [map_zero, sub_zero] at h1
    exact (h1.mul_left h2).neg_left
  have hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ) :=
    not_exists_const_mul_of_root_ne (x₀ := 0) (x₁ := 1)
      (by simp [Q₁, example1_Q1]) (by rw [hQ₂0]; norm_num)
      (by simp [Q₁, example1_Q1]; norm_num)
  have hQ₁_deg : Q₁.natDegree = 2 := by
    rw [hQ₁_fac, Polynomial.natDegree_neg, Polynomial.natDegree_mul X_ne_zero (X_sub_C_ne_zero 2),
      Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
  have ha : Q₁ ≠ 0 ∧ ∀ z : ℂ, (Q₁.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0 ∧ Polynomial.rootMultiplicity z (Q₁.map (algebraMap ℝ ℂ)) = 1 := by
    refine ⟨hQ₁_ne, roots_real_and_simple_of_finset_card_eq_natDegree hQ₁_ne {0, 2} ?_ ?_⟩
    · rw [hQ₁_deg, Finset.card_pair (by norm_num)]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Polynomial.IsRoot.def, Q₁, example1_Q1]; norm_num
  have hb : ¬ ∃ γ : Set CP1, TauCeti.IsJordanCurve γ ∧ γ ⊆ tildeGammaQ Q₁ Q₂ \ RP1 :=
    not_exists_isJordanCurve_disjoint_RP1_of_all_roots_Q1_real hcop hQ₂_ne hnc
      fun z hz ↦ (ha.2 z hz).1
  have hD_eq : discriminant Q₁ Q₂ = X ^ 4 - C 4 * X ^ 3 - C 16 * X ^ 2 + C 4 := by
    rw [discriminant_def]
    simp only [Q₁, Q₂, example1_Q1, example1_Q2, map_ofNat]
    ring
  have hD_ne : discriminant Q₁ Q₂ ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval (0 : ℝ)) h0
    rw [hD_eq] at this
    simp at this
  have hD_deg : (discriminant Q₁ Q₂).natDegree = 4 := by
    rw [hD_eq]
    have hlt : (-(C (4 : ℝ) * X ^ 3) - C 16 * X ^ 2 + C 4).natDegree <
        (X ^ 4 : ℝ[X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      have h1 : (-(C (4 : ℝ) * X ^ 3) - C 16 * X ^ 2 + C 4).natDegree ≤ 3 := by
        compute_degree!
      omega
    have hrew : (X ^ 4 : ℝ[X]) - C 4 * X ^ 3 - C 16 * X ^ 2 + C 4 =
        X ^ 4 + (-(C 4 * X ^ 3) - C 16 * X ^ 2 + C 4) := by ring
    rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hc : ∀ z : ℂ, ((discriminant Q₁ Q₂).map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0 := by
    set D := discriminant Q₁ Q₂
    have hev : ∀ x : ℝ, D.eval x = x ^ 4 - 4 * x ^ 3 - 16 * x ^ 2 + 4 := fun x ↦ by
      simp [D, hD_eq]
    obtain ⟨r₁, hr₁I, hr₁⟩ := exists_root_Ioo_of_neg_mul (p := D) (a := -3) (b := -1)
      (by norm_num) (by rw [hev, hev]; norm_num)
    obtain ⟨r₂, hr₂I, hr₂⟩ := exists_root_Ioo_of_neg_mul (p := D) (a := -1) (b := 0)
      (by norm_num) (by rw [hev, hev]; norm_num)
    obtain ⟨r₃, hr₃I, hr₃⟩ := exists_root_Ioo_of_neg_mul (p := D) (a := 0) (b := 1)
      (by norm_num) (by rw [hev, hev]; norm_num)
    obtain ⟨r₄, hr₄I, hr₄⟩ := exists_root_Ioo_of_neg_mul (p := D) (a := 1) (b := 7)
      (by norm_num) (by rw [hev, hev]; norm_num)
    have hcard4 : ({r₁, r₂, r₃, r₄} : Finset ℝ).card = D.natDegree := by
      rw [hD_deg]
      have h12 : r₁ ≠ r₂ := by linarith [hr₁I.2, hr₂I.1]
      have h13 : r₁ ≠ r₃ := by linarith [hr₁I.2, hr₃I.1]
      have h14 : r₁ ≠ r₄ := by linarith [hr₁I.2, hr₄I.1]
      have h23 : r₂ ≠ r₃ := by linarith [hr₂I.2, hr₃I.1]
      have h24 : r₂ ≠ r₄ := by linarith [hr₂I.2, hr₄I.1]
      have h34 : r₃ ≠ r₄ := by linarith [hr₃I.2, hr₄I.1]
      simp [Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
    intro z hz
    refine (roots_real_and_simple_of_finset_card_eq_natDegree hD_ne {r₁, r₂, r₃, r₄} hcard4
      ?_ z hz).1
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hroot0 : Q₁.IsRoot 0 := by simp [Polynomial.IsRoot.def, Q₁, example1_Q1]
  have hnot_real : ¬ AllZerosReal Q₁ Q₂ := fun hall ↦ by
    have hpos := theorem5_necessity_e hcop hnc hall 0 hroot0
    linarith
  exact ⟨hcop, hQ₂_ne, hnc, ha, hb, hD_eq, hc, ⟨hroot0, hQ₂0⟩, hnot_real⟩

end Example1

section Example2

/-- First coefficient polynomial $Q_1(x) = 2x^2 - 8x + 6$ of the second worked example. -/
@[expose] noncomputable def example2_Q1 : ℝ[X] :=
  C 2 * X ^ 2 - C 8 * X + C 6

/-- Second coefficient polynomial $Q_2(x) = -5x^3 + 37x^2 - 43x - 21$ of the second worked
example. -/
@[expose] noncomputable def example2_Q2 : ℝ[X] :=
  -(C 5 * X ^ 3) + C 37 * X ^ 2 - C 43 * X - C 21

private lemma example23_setup {Q₂ : ℝ[X]} (hQ₂0 : Q₂.eval 0 ≠ 0) (hQ₂1 : Q₂.eval 1 ≠ 0)
    (hQ₂3 : Q₂.eval 3 ≠ 0) :
    IsCoprime example2_Q1 Q₂ ∧
    Q₂ ≠ 0 ∧
    (∀ c : ℂ, (example2_Q1 ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ)) ∧
    (example2_Q1 ≠ 0 ∧ ∀ z : ℂ, (example2_Q1.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0 ∧ Polynomial.rootMultiplicity z (example2_Q1.map (algebraMap ℝ ℂ)) = 1) ∧
    (¬ ∃ γ : Set CP1, TauCeti.IsJordanCurve γ ∧ γ ⊆ tildeGammaQ example2_Q1 Q₂ \ RP1) := by
  have hQ₁_fac : example2_Q1 = C 2 * (X - C 1) * (X - C 3) := by
    simp only [example2_Q1, map_ofNat, map_one]; ring
  have hQ₁_ne : example2_Q1 ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval (0 : ℝ)) h0
    simp [example2_Q1] at this
  have hQ₂_ne : Q₂ ≠ 0 := fun h0 ↦ hQ₂0 (by simp [h0])
  have hcop : IsCoprime example2_Q1 Q₂ := by
    rw [hQ₁_fac]
    have h0 : IsCoprime (C (2 : ℝ)) Q₂ := ⟨C (1 / 2 : ℝ), 0, by simp [← map_mul]⟩
    have h1 : IsCoprime (X - C (1 : ℝ)) Q₂ := isCoprime_X_sub_C_of_eval_ne_zero hQ₂1
    have h3 : IsCoprime (X - C (3 : ℝ)) Q₂ := isCoprime_X_sub_C_of_eval_ne_zero hQ₂3
    exact (h0.mul_left h1).mul_left h3
  have hnc : ∀ c : ℂ, (example2_Q1 ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ) :=
    not_exists_const_mul_of_root_ne (x₀ := 1) (x₁ := 0)
      (by simp [example2_Q1]; norm_num) hQ₂1 (by simp [example2_Q1])
  have hQ₁_deg : example2_Q1.natDegree = 2 := by
    rw [hQ₁_fac, Polynomial.natDegree_mul
      (mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num)) (X_sub_C_ne_zero 1))
      (X_sub_C_ne_zero 3),
      Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_X_sub_C]
  have ha : example2_Q1 ≠ 0 ∧ ∀ z : ℂ, (example2_Q1.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0 ∧ Polynomial.rootMultiplicity z (example2_Q1.map (algebraMap ℝ ℂ)) = 1 := by
    refine ⟨hQ₁_ne, roots_real_and_simple_of_finset_card_eq_natDegree hQ₁_ne {1, 3} ?_ ?_⟩
    · rw [hQ₁_deg, Finset.card_pair (by norm_num)]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Polynomial.IsRoot.def, hQ₁_fac]
  have hb : ¬ ∃ γ : Set CP1, TauCeti.IsJordanCurve γ ∧ γ ⊆ tildeGammaQ example2_Q1 Q₂ \ RP1 :=
    not_exists_isJordanCurve_disjoint_RP1_of_all_roots_Q1_real hcop hQ₂_ne hnc
      fun z hz ↦ (ha.2 z hz).1
  exact ⟨hcop, hQ₂_ne, hnc, ha, hb⟩

/-- For $Q_1(x) = 2x^2 - 8x + 6$ and $Q_2(x) = -5x^3 + 37x^2 - 43x - 21$, conditions (a), (b),
and (c) hold (with $D(x) = 4(x + 3)(x + 1)(x - 2)(x - 5)$ having real roots $-3, -1, 2, 5$), while
condition (d) fails at an interior real critical point $x_c \in (-3, -1)$ with critical value
$f(x_c) \in (0, 4)$, so not all zeros of $\{P_i\}_{i \ge 1}$ are real. -/
theorem example2_criterion_failure :
    IsCoprime example2_Q1 example2_Q2 ∧
    example2_Q2 ≠ 0 ∧
    (∀ c : ℂ, (example2_Q1 ^ 2).map (algebraMap ℝ ℂ) ≠
      C c * example2_Q2.map (algebraMap ℝ ℂ)) ∧
    (example2_Q1 ≠ 0 ∧ ∀ z : ℂ, (example2_Q1.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0 ∧ Polynomial.rootMultiplicity z (example2_Q1.map (algebraMap ℝ ℂ)) = 1) ∧
    (¬ ∃ γ : Set CP1, TauCeti.IsJordanCurve γ ∧
      γ ⊆ tildeGammaQ example2_Q1 example2_Q2 \ RP1) ∧
    discriminant example2_Q1 example2_Q2 = C 4 * (X + C 3) * (X + C 1) * (X - C 2) * (X - C 5) ∧
    (∀ z : ℂ, ((discriminant example2_Q1 example2_Q2).map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0) ∧
    (∃ x_c ∈ Set.Ioo (-3 : ℝ) (-1),
      IsCriticalPoint ((example2_Q1 ^ 2).map (algebraMap ℝ ℂ))
        (example2_Q2.map (algebraMap ℝ ℂ)) ((x_c : ℂ) : CP1) ∧
      ratMapReal (example2_Q1 ^ 2) example2_Q2 ((x_c : ℂ) : CP1) ∈ IooCP1 0 4) ∧
    ¬ AllZerosReal example2_Q1 example2_Q2 := by
  let Q₁ := example2_Q1
  let Q₂ := example2_Q2
  have hQ₁_fac : Q₁ = C 2 * (X - C 1) * (X - C 3) := by
    simp only [Q₁, example2_Q1, map_ofNat, map_one]; ring
  obtain ⟨hcop, hQ₂_ne, hnc, ha, hb⟩ := example23_setup (Q₂ := Q₂)
    (by simp [Q₂, example2_Q2]) (by simp [Q₂, example2_Q2]; norm_num)
    (by simp [Q₂, example2_Q2]; norm_num)
  have hD_eq : discriminant Q₁ Q₂ = C 4 * (X + C 3) * (X + C 1) * (X - C 2) * (X - C 5) := by
    rw [discriminant_def]
    simp only [Q₁, Q₂, example2_Q1, example2_Q2, map_ofNat, map_one]
    ring
  have hc : ∀ z : ℂ, ((discriminant Q₁ Q₂).map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0 := by
    intro z hz
    have hz' : (z + 3) * (z + 1) * (z - 2) * (z - 5) = 0 := by
      simpa [Polynomial.IsRoot.def, hD_eq] using hz
    simp only [mul_eq_zero] at hz'
    rcases hz' with ((h3 | h1) | h2) | h5
    · have : z = (-3 : ℂ) := by linear_combination h3
      rw [this]; simp
    · have : z = (-1 : ℂ) := by linear_combination h1
      rw [this]; simp
    · have : z = (2 : ℂ) := by linear_combination h2
      rw [this]; simp
    · have : z = (5 : ℂ) := by linear_combination h5
      rw [this]; simp
  -- Condition (d) fails via EVT minimum of `f(x) = Q₁(x)^2 / Q₂(x)` on `[-3, -1]`.
  have hQ₂_pos_Icc : ∀ x ∈ Set.Icc (-3 : ℝ) (-1), 0 < Q₂.eval x := by
    intro x ⟨hx1, hx2⟩
    have hev : Q₂.eval x = -5 * x ^ 3 + 37 * x ^ 2 - 43 * x - 21 := by
      simp [Q₂, example2_Q2]
    rw [hev]
    have hx3 : x ^ 3 ≤ -1 := by nlinarith
    nlinarith
  let g : ℝ → ℝ := fun x ↦ (Q₁.eval x) ^ 2 / Q₂.eval x
  have hg_cont : ContinuousOn g (Set.Icc (-3 : ℝ) (-1)) :=
    ((continuous_eval_real Q₁).pow 2).continuousOn.div (continuous_eval_real Q₂).continuousOn
      fun x hx ↦ (hQ₂_pos_Icc x hx).ne'
  obtain ⟨x_c, hx_c_Icc, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (-3 : ℝ) ≤ -1)) hg_cont
  have hg_m3 : g (-3) = 4 := by
    simp only [g, Q₁, Q₂, example2_Q1, example2_Q2, eval_add, eval_sub, eval_mul, eval_neg,
      eval_pow, eval_C, eval_X]
    norm_num
  have hg_m1 : g (-1) = 4 := by
    simp only [g, Q₁, Q₂, example2_Q1, example2_Q2, eval_add, eval_sub, eval_mul, eval_neg,
      eval_pow, eval_C, eval_X]
    norm_num
  have hg_m2 : g (-2) = 900 / 253 := by
    simp only [g, Q₁, Q₂, example2_Q1, example2_Q2, eval_add, eval_sub, eval_mul, eval_neg,
      eval_pow, eval_C, eval_X]
    norm_num
  have hg_xc_le : g x_c ≤ 900 / 253 := by
    have hle : g x_c ≤ g (-2) := hmin (by norm_num : (-2 : ℝ) ∈ Set.Icc (-3 : ℝ) (-1))
    linarith [hg_m2]
  have hx_c_Ioo : x_c ∈ Set.Ioo (-3 : ℝ) (-1) := by
    refine ⟨lt_of_le_of_ne hx_c_Icc.1 fun h ↦ by linarith [h ▸ hg_m3],
      lt_of_le_of_ne hx_c_Icc.2 fun h ↦ by linarith [h ▸ hg_m1]⟩
  have hloc_min : IsLocalMin g x_c :=
    hmin.isLocalMin (Icc_mem_nhds hx_c_Ioo.1 hx_c_Ioo.2)
  have hderiv0 : deriv g x_c = 0 := hloc_min.deriv_eq_zero
  have hQ₂_xc_pos : 0 < Q₂.eval x_c := hQ₂_pos_Icc x_c hx_c_Icc
  have hhd_P : HasDerivAt (fun x : ℝ ↦ (Q₁ ^ 2).eval x)
      ((Polynomial.derivative (Q₁ ^ 2)).eval x_c) x_c :=
    hasDerivAt_eval_real (Q₁ ^ 2) x_c
  have hhd_Q : HasDerivAt (fun x : ℝ ↦ Q₂.eval x) ((Polynomial.derivative Q₂).eval x_c) x_c :=
    hasDerivAt_eval_real Q₂ x_c
  have hhd_g : HasDerivAt g
      (((Polynomial.derivative (Q₁ ^ 2)).eval x_c * Q₂.eval x_c -
        (Q₁ ^ 2).eval x_c * (Polynomial.derivative Q₂).eval x_c) / (Q₂.eval x_c) ^ 2) x_c := by
    have hfun : g = fun x ↦ (Q₁ ^ 2).eval x / Q₂.eval x := by
      ext x; simp [g]
    rw [hfun]
    exact hhd_P.div hhd_Q hQ₂_xc_pos.ne'
  have hwronsk_zero : (Polynomial.wronskian (Q₁ ^ 2) Q₂).eval x_c = 0 := by
    have h1 := hhd_g.deriv
    rw [hderiv0] at h1
    have hnum : (Polynomial.derivative (Q₁ ^ 2)).eval x_c * Q₂.eval x_c -
        (Q₁ ^ 2).eval x_c * (Polynomial.derivative Q₂).eval x_c = 0 :=
      (div_eq_zero_iff.mp h1.symm).resolve_right (pow_ne_zero 2 hQ₂_xc_pos.ne')
    rw [Polynomial.wronskian]
    simp only [eval_sub, eval_mul]
    linear_combination -hnum
  have hcrit : IsCriticalPoint ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ))
      ((x_c : ℂ) : CP1) := by
    have hcopℂ : IsCoprime ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) :=
      (hcop.pow_left (m := 2)).map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
    rw [isCriticalPoint_coe_iff_isRoot_wronskian ((Q₁ ^ 2).map (algebraMap ℝ ℂ))
      (Q₂.map (algebraMap ℝ ℂ)) hcopℂ (Polynomial.map_ne_zero hQ₂_ne) hnc]
    have hmap_w : Polynomial.wronskian ((Q₁ ^ 2).map (algebraMap ℝ ℂ))
        (Q₂.map (algebraMap ℝ ℂ)) =
        (Polynomial.wronskian (Q₁ ^ 2) Q₂).map (algebraMap ℝ ℂ) := by
      rw [Polynomial.wronskian, Polynomial.wronskian, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_mul, Polynomial.derivative_map,
        Polynomial.derivative_map]
    rw [hmap_w, Polynomial.IsRoot.def, eval_map_ofReal, hwronsk_zero, Complex.ofReal_zero]
  have hQ₁_xc_ne : Q₁.eval x_c ≠ 0 := by
    rw [hQ₁_fac]
    simp only [eval_mul, eval_sub, eval_C, eval_X]
    have h1 : x_c - 1 < 0 := by linarith [hx_c_Ioo.2]
    have h2 : x_c - 3 < 0 := by linarith [hx_c_Ioo.2]
    nlinarith
  have hg_xc_pos : 0 < g x_c := div_pos (sq_pos_of_ne_zero hQ₁_xc_ne) hQ₂_xc_pos
  have hval_Ioo : ratMapReal (Q₁ ^ 2) Q₂ ((x_c : ℂ) : CP1) ∈ IooCP1 0 4 := by
    have hQ₂_xc_ℂ : (Q₂.map (algebraMap ℝ ℂ)).eval (x_c : ℂ) ≠ 0 := by
      rw [eval_map_ofReal]; exact Complex.ofReal_ne_zero.mpr hQ₂_xc_pos.ne'
    have hlt4 : g x_c < 4 := lt_of_le_of_lt hg_xc_le (by norm_num : (900 : ℝ) / 253 < 4)
    rw [ratMapReal_def, ratMap_coe_of_eval_ne_zero _ _ hQ₂_xc_ℂ, coe_mem_IooCP1_iff,
      Polynomial.map_pow, eval_pow, eval_map_ofReal, eval_map_ofReal, ← Complex.ofReal_pow,
      ← Complex.ofReal_div, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, hg_xc_pos, hlt4⟩
  have hnot_real : ¬ AllZerosReal Q₁ Q₂ := fun hall ↦
    theorem5_necessity_d hcop hQ₂_ne hnc hall ((x_c : ℂ) : CP1) hcrit hval_Ioo
  exact ⟨hcop, hQ₂_ne, hnc, ha, hb, hD_eq, hc, ⟨x_c, hx_c_Ioo, hcrit, hval_Ioo⟩, hnot_real⟩

end Example2

section Example3

/-- First coefficient polynomial $Q_1(x) = 2x^2 - 8x + 6$ of the third worked example. -/
@[expose] noncomputable def example3_Q1 : ℝ[X] :=
  C 2 * X ^ 2 - C 8 * X + C 6

/-- Second coefficient polynomial $Q_2(x) = x^4 - 8x^3 + 21x^2 - 14x - 16$ of the third worked
example. -/
@[expose] noncomputable def example3_Q2 : ℝ[X] :=
  X ^ 4 - C 8 * X ^ 3 + C 21 * X ^ 2 - C 14 * X - C 16

/-- For $Q_1(x) = 2x^2 - 8x + 6$ and $Q_2(x) = x^4 - 8x^3 + 21x^2 - 14x - 16$, conditions
(a)–(d) all hold (with $D(x) = 4(x - 5)^2$ and no real critical value in $(0, 4)$), while
condition (e) fails at both zeros of $Q_1$ ($Q_2(1) = -16 < 0$ and $Q_2(3) = -4 < 0$), so not all
zeros of $\{P_i\}_{i \ge 1}$ are real. -/
theorem example3_criterion_failure :
    IsCoprime example3_Q1 example3_Q2 ∧
    example3_Q2 ≠ 0 ∧
    (∀ c : ℂ, (example3_Q1 ^ 2).map (algebraMap ℝ ℂ) ≠
      C c * example3_Q2.map (algebraMap ℝ ℂ)) ∧
    (example3_Q1 ≠ 0 ∧ ∀ z : ℂ, (example3_Q1.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0 ∧ Polynomial.rootMultiplicity z (example3_Q1.map (algebraMap ℝ ℂ)) = 1) ∧
    (¬ ∃ γ : Set CP1, TauCeti.IsJordanCurve γ ∧
      γ ⊆ tildeGammaQ example3_Q1 example3_Q2 \ RP1) ∧
    discriminant example3_Q1 example3_Q2 = C 4 * (X - C 5) ^ 2 ∧
    (∀ z : ℂ, ((discriminant example3_Q1 example3_Q2).map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0) ∧
    (∀ p ∈ RP1, IsCriticalPoint ((example3_Q1 ^ 2).map (algebraMap ℝ ℂ))
        (example3_Q2.map (algebraMap ℝ ℂ)) p →
      ratMapReal (example3_Q1 ^ 2) example3_Q2 p ∉ IooCP1 0 4) ∧
    (example3_Q1.IsRoot 1 ∧ example3_Q2.eval 1 = -16 ∧
      example3_Q1.IsRoot 3 ∧ example3_Q2.eval 3 = -4) ∧
    ¬ AllZerosReal example3_Q1 example3_Q2 := by
  let Q₁ := example3_Q1
  let Q₂ := example3_Q2
  have hQ₁_fac : Q₁ = C 2 * (X - C 1) * (X - C 3) := by
    simp only [Q₁, example3_Q1, map_ofNat, map_one]; ring
  have hQ₂1 : Q₂.eval 1 = -16 := by simp [Q₂, example3_Q2]; norm_num
  have hQ₂3 : Q₂.eval 3 = -4 := by simp [Q₂, example3_Q2]; norm_num
  obtain ⟨hcop, hQ₂_ne, hnc, ha, hb⟩ :
      IsCoprime Q₁ Q₂ ∧
      Q₂ ≠ 0 ∧
      (∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ)) ∧
      (Q₁ ≠ 0 ∧ ∀ z : ℂ, (Q₁.map (algebraMap ℝ ℂ)).IsRoot z →
        z.im = 0 ∧ Polynomial.rootMultiplicity z (Q₁.map (algebraMap ℝ ℂ)) = 1) ∧
      (¬ ∃ γ : Set CP1, TauCeti.IsJordanCurve γ ∧ γ ⊆ tildeGammaQ Q₁ Q₂ \ RP1) :=
    example23_setup (Q₂ := Q₂) (by simp [Q₂, example3_Q2])
      (by rw [hQ₂1]; norm_num) (by rw [hQ₂3]; norm_num)
  have hQ₁_deg : Q₁.natDegree = 2 := by
    rw [hQ₁_fac, Polynomial.natDegree_mul
      (mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num)) (X_sub_C_ne_zero 1))
      (X_sub_C_ne_zero 3),
      Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_X_sub_C]
  have hD_eq : discriminant Q₁ Q₂ = C 4 * (X - C 5) ^ 2 := by
    rw [discriminant_def]
    simp only [Q₁, Q₂, example3_Q1, example3_Q2, map_ofNat]
    ring
  have hc : ∀ z : ℂ, ((discriminant Q₁ Q₂).map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0 := by
    intro z hz
    have hz' : z - 5 = 0 := by simpa [Polynomial.IsRoot.def, hD_eq] using hz
    have : z = (5 : ℂ) := by linear_combination hz'
    rw [this]; simp
  -- Condition (d): since `Q₁(x)^2 - 4 Q₂(x) = 4(x - 5)^2 ≥ 0` on `ℝ`, no point of `RP1`
  -- maps into `(0, 4)` at all.
  have hd : ∀ p ∈ RP1,
      IsCriticalPoint ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) p →
      ratMapReal (Q₁ ^ 2) Q₂ p ∉ IooCP1 0 4 := by
    intro p hp _ hIoo
    rcases (mem_RP1_iff p).mp hp with rfl | ⟨x, rfl⟩
    · have hQ₂ℂ : Q₂.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hQ₂_ne
      have hPdeg : ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).natDegree = 4 := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
          Polynomial.natDegree_pow, hQ₁_deg]
      have hQdeg : (Q₂.map (algebraMap ℝ ℂ)).natDegree = 4 := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
        have hlt : (-(C (8 : ℝ) * X ^ 3) + C 21 * X ^ 2 - C 14 * X - C 16).natDegree <
            (X ^ 4 : ℝ[X]).natDegree := by
          rw [Polynomial.natDegree_X_pow]
          have h1 : (-(C (8 : ℝ) * X ^ 3) + C 21 * X ^ 2 - C 14 * X - C 16).natDegree ≤ 3 := by
            compute_degree!
          omega
        have hrew : Q₂ = X ^ 4 + (-(C 8 * X ^ 3) + C 21 * X ^ 2 - C 14 * X - C 16) := by
          simp only [Q₂, example3_Q2]; ring
        rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      have hPlc : ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).leadingCoeff = 4 := by
        rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective,
          Polynomial.leadingCoeff_pow, hQ₁_fac]
        simp only [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          Polynomial.leadingCoeff_X_sub_C, mul_one]
        norm_num
      have hQlc : (Q₂.map (algebraMap ℝ ℂ)).leadingCoeff = 1 := by
        rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective]
        have hlt : (-(C (8 : ℝ) * X ^ 3) + C 21 * X ^ 2 - C 14 * X - C 16).degree <
            (X ^ 4 : ℝ[X]).degree := by
          compute_degree!
        have hrew : Q₂ = X ^ 4 + (-(C (8 : ℝ) * X ^ 3) + C 21 * X ^ 2 - C 14 * X - C 16) := by
          simp only [Q₂, example3_Q2]; ring
        have hlc_sum :
            (X ^ 4 + (-(C (8 : ℝ) * X ^ 3) + C 21 * X ^ 2 - C 14 * X - C 16)).leadingCoeff =
              (1 : ℝ) := by
          rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt hlt, Polynomial.leadingCoeff_X_pow]
        rw [hrew, hlc_sum, map_one]
      have hinf := ratMap_infty_of_natDegree_le hQ₂ℂ (by omega :
        ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).natDegree ≤ (Q₂.map (algebraMap ℝ ℂ)).natDegree)
      rw [ite_eq_left (by omega), hPlc, hQlc, div_one] at hinf
      rw [ratMapReal_def, hinf, coe_mem_IooCP1_iff] at hIoo
      norm_num at hIoo
    · by_cases hQ0 : Q₂.eval x = 0
      · have hcopℂ : IsCoprime ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) :=
          (hcop.pow_left (m := 2)).map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
        have hQ0ℂ : (Q₂.map (algebraMap ℝ ℂ)).eval (x : ℂ) = 0 := by
          rw [eval_map_ofReal, hQ0, Complex.ofReal_zero]
        rw [ratMapReal_def, ratMap_coe_of_isCoprime_of_eval_eq_zero hcopℂ hQ0ℂ] at hIoo
        exact infty_notMem_IooCP1 0 4 hIoo
      · have hQ0ℂ : (Q₂.map (algebraMap ℝ ℂ)).eval (x : ℂ) ≠ 0 := by
          rw [eval_map_ofReal]; exact Complex.ofReal_ne_zero.mpr hQ0
        rw [ratMapReal_def, ratMap_coe_of_eval_ne_zero _ _ hQ0ℂ, coe_mem_IooCP1_iff,
          Polynomial.map_pow, eval_pow, eval_map_ofReal, eval_map_ofReal, ← Complex.ofReal_pow,
          ← Complex.ofReal_div, Complex.ofReal_re] at hIoo
        have hD_nonneg : 0 ≤ (Q₁.eval x) ^ 2 - 4 * Q₂.eval x := by
          have h1 := congrArg (Polynomial.eval x) hD_eq
          rw [discriminant_def] at h1
          simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X] at h1
          nlinarith [sq_nonneg (x - 5)]
        rcases lt_or_gt_of_ne hQ0 with hQneg | hQpos
        · have hle0 : (Q₁.eval x) ^ 2 / Q₂.eval x ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hQneg.le
          linarith [hIoo.2.1]
        · have hge4 : 4 ≤ (Q₁.eval x) ^ 2 / Q₂.eval x :=
            (le_div_iff₀ hQpos).mpr (by linarith)
          linarith [hIoo.2.2]
  have hr1 : Q₁.IsRoot 1 := by simp [Polynomial.IsRoot.def, hQ₁_fac]
  have hr3 : Q₁.IsRoot 3 := by simp [Polynomial.IsRoot.def, hQ₁_fac]
  have hnot_real : ¬ AllZerosReal Q₁ Q₂ := fun hall ↦ by
    have hpos := theorem5_necessity_e hcop hnc hall 1 hr1
    linarith
  exact ⟨hcop, hQ₂_ne, hnc, ha, hb, hD_eq, hc, hd, ⟨hr1, hQ₂1, hr3, hQ₂3⟩, hnot_real⟩

end Example3

section Example4

/-- First coefficient polynomial $Q_1(x) = x^2 - 2x - 5$ of the fourth worked example. -/
@[expose] noncomputable def example4_Q1 : ℝ[X] :=
  X ^ 2 - C 2 * X - C 5

/-- Second coefficient polynomial $Q_2(x) = x^2$ of the fourth worked example. -/
@[expose] noncomputable def example4_Q2 : ℝ[X] :=
  X ^ 2

/-- For $Q_1(x) = x^2 - 2x - 5$ and $Q_2(x) = x^2$, all hypotheses and all five conditions (a)–(e)
of the reality criterion hold together with $\deg Q_2 \le 2 \deg Q_1 + 1$, giving an explicit
intended-domain witness that `AllZerosReal example4_Q1 example4_Q2` holds (in particular every
complex zero of $P_i(x)$ for every $i \ge 1$, including $P_{200}(x)$, is real). -/
theorem example4_allZerosReal :
    IsCoprime example4_Q1 example4_Q2 ∧
    example4_Q2 ≠ 0 ∧
    (∀ c : ℂ, (example4_Q1 ^ 2).map (algebraMap ℝ ℂ) ≠
      C c * example4_Q2.map (algebraMap ℝ ℂ)) ∧
    example4_Q2.natDegree ≤ 2 * example4_Q1.natDegree + 1 ∧
    (example4_Q1 ≠ 0 ∧ ∀ z : ℂ, (example4_Q1.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0 ∧ Polynomial.rootMultiplicity z (example4_Q1.map (algebraMap ℝ ℂ)) = 1) ∧
    (¬ ∃ γ : Set CP1, TauCeti.IsJordanCurve γ ∧
      γ ⊆ tildeGammaQ example4_Q1 example4_Q2 \ RP1) ∧
    discriminant example4_Q1 example4_Q2 = (X + C 1) * (X - C 5) * (X ^ 2 - C 5) ∧
    (∀ z : ℂ, ((discriminant example4_Q1 example4_Q2).map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0) ∧
    (∀ p ∈ RP1, IsCriticalPoint ((example4_Q1 ^ 2).map (algebraMap ℝ ℂ))
        (example4_Q2.map (algebraMap ℝ ℂ)) p →
      ratMapReal (example4_Q1 ^ 2) example4_Q2 p ∉ IooCP1 0 4) ∧
    (∀ x : ℝ, example4_Q1.IsRoot x → 0 ≤ example4_Q2.eval x) ∧
    AllZerosReal example4_Q1 example4_Q2 := by
  let Q₁ := example4_Q1
  let Q₂ := example4_Q2
  have hQ₁_ne : Q₁ ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval (0 : ℝ)) h0
    simp [Q₁, example4_Q1] at this
  have hQ₂_ne : Q₂ ≠ 0 := pow_ne_zero 2 X_ne_zero
  have hcop : IsCoprime Q₁ Q₂ := by
    have hX : IsCoprime (X - C (0 : ℝ)) Q₁ :=
      isCoprime_X_sub_C_of_eval_ne_zero (by simp [Q₁, example4_Q1])
    simp only [map_zero, sub_zero] at hX
    exact (hX.pow_left (m := 2)).symm
  have hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ) := by
    intro c heq
    have hev0 := congrArg (Polynomial.eval (0 : ℂ)) heq
    simp [Q₁, Q₂, example4_Q1, example4_Q2] at hev0
  have hQ₁_deg : Q₁.natDegree = 2 := by
    have hlt : (-(C (2 : ℝ) * X) - C 5).natDegree < (X ^ 2 : ℝ[X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      have h1 : (-(C (2 : ℝ) * X) - C 5).natDegree ≤ 1 := by compute_degree!
      omega
    have hrew : Q₁ = X ^ 2 + (-(C 2 * X) - C 5) := by simp only [Q₁, example4_Q1]; ring
    rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hQ₂_deg : Q₂.natDegree = 2 := by simp [Q₂, example4_Q2]
  have hdeg : Q₂.natDegree ≤ 2 * Q₁.natDegree + 1 := by omega
  have ha : Q₁ ≠ 0 ∧ ∀ z : ℂ, (Q₁.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0 ∧ Polynomial.rootMultiplicity z (Q₁.map (algebraMap ℝ ℂ)) = 1 := by
    set s6 : ℝ := Real.sqrt 6
    have hs6_sq : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hs6_pos : 0 < s6 := Real.sqrt_pos.mpr (by norm_num)
    refine ⟨hQ₁_ne,
      roots_real_and_simple_of_finset_card_eq_natDegree hQ₁_ne {1 - s6, 1 + s6} ?_ ?_⟩
    · rw [hQ₁_deg, Finset.card_pair (by linarith)]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;>
        (simp only [Polynomial.IsRoot.def, Q₁, example4_Q1, eval_sub, eval_pow, eval_mul, eval_C,
          eval_X]; nlinarith [hs6_sq])
  have hb : ¬ ∃ γ : Set CP1, TauCeti.IsJordanCurve γ ∧ γ ⊆ tildeGammaQ Q₁ Q₂ \ RP1 :=
    not_exists_isJordanCurve_disjoint_RP1_of_all_roots_Q1_real hcop hQ₂_ne hnc
      fun z hz ↦ (ha.2 z hz).1
  have hD_eq : discriminant Q₁ Q₂ = (X + C 1) * (X - C 5) * (X ^ 2 - C 5) := by
    rw [discriminant_def]
    simp only [Q₁, Q₂, example4_Q1, example4_Q2, map_ofNat, map_one]
    ring
  have hc : ∀ z : ℂ, ((discriminant Q₁ Q₂).map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0 := by
    intro z hz
    have hz' : (z + 1) * (z - 5) * (z ^ 2 - 5) = 0 := by
      simpa [Polynomial.IsRoot.def, hD_eq] using hz
    simp only [mul_eq_zero] at hz'
    rcases hz' with (h1 | h5) | hsq
    · have : z = (-1 : ℂ) := by linear_combination h1
      rw [this]; simp
    · have : z = (5 : ℂ) := by linear_combination h5
      rw [this]; simp
    · have hsq' : z ^ 2 = ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
        linear_combination hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with rfl | rfl <;> simp
  have hd : ∀ p ∈ RP1,
      IsCriticalPoint ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) p →
      ratMapReal (Q₁ ^ 2) Q₂ p ∉ IooCP1 0 4 := by
    intro p hp hcrit hIoo
    rcases (mem_RP1_iff p).mp hp with rfl | ⟨x, rfl⟩
    · have hQ₂ℂ : Q₂.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hQ₂_ne
      have hlt : (Q₂.map (algebraMap ℝ ℂ)).natDegree <
          ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
          Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
          Polynomial.natDegree_pow, hQ₁_deg, hQ₂_deg]
        omega
      rw [ratMapReal_def, ratMap_infty_of_natDegree_lt hQ₂ℂ hlt] at hIoo
      exact infty_notMem_IooCP1 0 4 hIoo
    · have hcopℂ : IsCoprime ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) :=
        (hcop.pow_left (m := 2)).map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
      rw [isCriticalPoint_coe_iff_isRoot_wronskian ((Q₁ ^ 2).map (algebraMap ℝ ℂ))
        (Q₂.map (algebraMap ℝ ℂ)) hcopℂ (Polynomial.map_ne_zero hQ₂_ne) hnc] at hcrit
      have hW_eq : Polynomial.wronskian (Q₁ ^ 2) Q₂ = -(C 2 * Q₁ * X * (X ^ 2 + C 5)) := by
        rw [Polynomial.wronskian]
        simp only [Q₁, Q₂, example4_Q1, example4_Q2, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
          Polynomial.derivative_ofNat, mul_one, map_ofNat, Polynomial.C_eq_natCast]
        ring
      have hmap_w : Polynomial.wronskian ((Q₁ ^ 2).map (algebraMap ℝ ℂ))
          (Q₂.map (algebraMap ℝ ℂ)) =
          (Polynomial.wronskian (Q₁ ^ 2) Q₂).map (algebraMap ℝ ℂ) := by
        rw [Polynomial.wronskian, Polynomial.wronskian, Polynomial.map_sub,
          Polynomial.map_mul, Polynomial.map_mul, Polynomial.derivative_map,
          Polynomial.derivative_map]
      rw [hmap_w, hW_eq, Polynomial.IsRoot.def, eval_map_ofReal, Complex.ofReal_eq_zero] at hcrit
      simp only [eval_neg, eval_mul, eval_add, eval_pow, eval_C, eval_X, neg_eq_zero,
        mul_eq_zero] at hcrit
      rcases hcrit with ((h2 | hQ1x) | hx0) | hx25
      · norm_num at h2
      · have hQ₂x : (Q₂.map (algebraMap ℝ ℂ)).eval (x : ℂ) ≠ 0 := by
          intro h0
          rw [eval_map_ofReal, Complex.ofReal_eq_zero] at h0
          have hx0' : x = 0 := by simpa [Q₂, example4_Q2] using h0
          rw [hx0'] at hQ1x
          simp [Q₁, example4_Q1] at hQ1x
        rw [ratMapReal_def, ratMap_coe_of_eval_ne_zero _ _ hQ₂x, coe_mem_IooCP1_iff,
          Polynomial.map_pow, eval_pow, eval_map_ofReal, hQ1x] at hIoo
        simp at hIoo
      · have hQ₂0 : (Q₂.map (algebraMap ℝ ℂ)).eval (x : ℂ) = 0 := by
          rw [hx0, eval_map_ofReal]; simp [Q₂, example4_Q2]
        rw [ratMapReal_def, ratMap_coe_of_isCoprime_of_eval_eq_zero hcopℂ hQ₂0] at hIoo
        exact infty_notMem_IooCP1 0 4 hIoo
      · nlinarith [sq_nonneg x]
  have he : ∀ x : ℝ, Q₁.IsRoot x → 0 ≤ Q₂.eval x := fun x _ ↦ by
    simp only [Q₂, example4_Q2, eval_pow, eval_X]
    exact sq_nonneg x
  have hall : AllZerosReal Q₁ Q₂ :=
    (theorem5_iff_of_natDegree_le hcop hQ₂_ne hnc hdeg).mpr ⟨ha, hb, hc, hd, he⟩
  exact ⟨hcop, hQ₂_ne, hnc, hdeg, ha, hb, hD_eq, hc, hd, he, hall⟩

/-- Exact real support of the zeros in the fourth worked example:
$\Gamma_Q = [-\sqrt{5}, -1] \cup [\sqrt{5}, 5] \subset \mathbb{R}$. -/
theorem example4_gammaQReal_eq :
    gammaQReal example4_Q1 example4_Q2 =
      {z : ℂ | z.im = 0 ∧
        (z.re ∈ Set.Icc (-Real.sqrt 5) (-1) ∨ z.re ∈ Set.Icc (Real.sqrt 5) 5)} := by
  have ⟨hcop, _, hnc, _, _, _, hD_eq, _, _, _, hall⟩ := example4_allZerosReal
  have hs5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
    have h1 : (2 : ℝ) ^ 2 < (Real.sqrt 5) ^ 2 := by rw [hs5_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hs5_lt3 : Real.sqrt 5 < 3 := by
    have h1 : (Real.sqrt 5) ^ 2 < (3 : ℝ) ^ 2 := by rw [hs5_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · intro hz
    have hzim : z.im = 0 := (allZerosReal_iff_gammaQReal_subset_real hcop hnc).mp hall z hz
    refine ⟨hzim, ?_⟩
    set x : ℝ := z.re
    have hz_eq : z = (x : ℂ) := Complex.ext rfl (by simp [hzim])
    obtain ⟨hQ₂ne, _, _, hle4⟩ := hz
    rw [hz_eq, eval_map_ofReal, eval_map_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_div,
      Complex.ofReal_re] at hle4
    rw [hz_eq, eval_map_ofReal, Complex.ofReal_ne_zero] at hQ₂ne
    have hx_ne : x ≠ 0 := by simpa [example4_Q2] using hQ₂ne
    have hQ₂_pos : 0 < example4_Q2.eval x := by
      simp only [example4_Q2, eval_pow, eval_X]
      exact sq_pos_of_ne_zero hx_ne
    have hD_le : (discriminant example4_Q1 example4_Q2).eval x ≤ 0 := by
      rw [discriminant_def]
      simp only [eval_sub, eval_pow, eval_mul, eval_C]
      have := (div_le_iff₀ hQ₂_pos).mp hle4
      linarith
    have hprod_le : (x + 1) * (x - 5) * (x - Real.sqrt 5) * (x + Real.sqrt 5) ≤ 0 := by
      have h1 := congrArg (Polynomial.eval x) hD_eq
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X] at h1
      have h2 : (x - Real.sqrt 5) * (x + Real.sqrt 5) = x ^ 2 - 5 := by nlinarith [hs5_sq]
      have h3 : (x + 1) * (x - 5) * (x - Real.sqrt 5) * (x + Real.sqrt 5) =
          (x + 1) * (x - 5) * (x ^ 2 - 5) := by
        calc (x + 1) * (x - 5) * (x - Real.sqrt 5) * (x + Real.sqrt 5)
            = (x + 1) * (x - 5) * ((x - Real.sqrt 5) * (x + Real.sqrt 5)) := by ring
          _ = (x + 1) * (x - 5) * (x ^ 2 - 5) := by rw [h2]
      linarith
    by_cases h1 : x ≤ -1
    · left
      refine ⟨?_, h1⟩
      by_contra hlt
      push Not at hlt
      have ha : x + 1 < 0 := by linarith
      have hb : x - 5 < 0 := by linarith
      have hc : x - Real.sqrt 5 < 0 := by linarith
      have hd : x + Real.sqrt 5 < 0 := by linarith
      have hp1 : 0 < (x + 1) * (x - 5) := mul_pos_of_neg_of_neg ha hb
      have hp2 : 0 < (x - Real.sqrt 5) * (x + Real.sqrt 5) := mul_pos_of_neg_of_neg hc hd
      nlinarith
    · push Not at h1
      right
      refine ⟨?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        have ha : 0 < x + 1 := by linarith
        have hb : x - 5 < 0 := by linarith
        have hc : x - Real.sqrt 5 < 0 := by linarith
        have hd : 0 < x + Real.sqrt 5 := by linarith
        have hp1 : 0 < (x + 1) * (x + Real.sqrt 5) := mul_pos ha hd
        have hp2 : 0 < (x - 5) * (x - Real.sqrt 5) := mul_pos_of_neg_of_neg hb hc
        nlinarith
      · by_contra hgt
        push Not at hgt
        have ha : 0 < x + 1 := by linarith
        have hb : 0 < x - 5 := by linarith
        have hc : 0 < x - Real.sqrt 5 := by linarith
        have hd : 0 < x + Real.sqrt 5 := by linarith
        have hp1 : 0 < (x + 1) * (x - 5) := mul_pos ha hb
        have hp2 : 0 < (x - Real.sqrt 5) * (x + Real.sqrt 5) := mul_pos hc hd
        nlinarith
  · rintro ⟨hzim, hmem⟩
    set x : ℝ := z.re
    have hz_eq : z = (x : ℂ) := Complex.ext rfl (by simp [hzim])
    have hx_ne : x ≠ 0 := by
      rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
    have hQ₂_pos : 0 < example4_Q2.eval x := by
      simp only [example4_Q2, eval_pow, eval_X]
      exact sq_pos_of_ne_zero hx_ne
    have hQ₂_ne : (example4_Q2.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
      rw [hz_eq, eval_map_ofReal]
      exact Complex.ofReal_ne_zero.mpr hQ₂_pos.ne'
    have hprod_le : (x + 1) * (x - 5) * (x ^ 2 - 5) ≤ 0 := by
      have hfac : x ^ 2 - 5 = (x - Real.sqrt 5) * (x + Real.sqrt 5) := by nlinarith [hs5_sq]
      rw [hfac]
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hp1 : 0 ≤ (x + 1) * (x - 5) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        have hp2 : (x - Real.sqrt 5) * (x + Real.sqrt 5) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        nlinarith
      · have hp1 : (x + 1) * (x - 5) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        have hp2 : 0 ≤ (x - Real.sqrt 5) * (x + Real.sqrt 5) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
    have hD_le : (example4_Q1.eval x) ^ 2 - 4 * example4_Q2.eval x ≤ 0 := by
      have h1 := congrArg (Polynomial.eval x) hD_eq
      rw [discriminant_def] at h1
      simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_C, eval_X] at h1
      linarith
    refine ⟨hQ₂_ne, ?_, ?_, ?_⟩
    · rw [hz_eq, eval_map_ofReal, eval_map_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_div,
        Complex.ofReal_im]
    · rw [hz_eq, eval_map_ofReal, eval_map_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_div,
        Complex.ofReal_re]
      exact div_nonneg (sq_nonneg _) hQ₂_pos.le
    · rw [hz_eq, eval_map_ofReal, eval_map_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_div,
        Complex.ofReal_re]
      exact (div_le_iff₀ hQ₂_pos).mpr (by linarith)

/-- In the fourth worked example, the zeros of $\{P_i\}_{i \ge 1}$ are dense in the real support
$[-\sqrt{5}, -1] \cup [\sqrt{5}, 5]$. -/
theorem example4_zeros_dense_in_support :
    ∀ x : ℝ, (x ∈ Set.Icc (-Real.sqrt 5) (-1) ∨ x ∈ Set.Icc (Real.sqrt 5) 5) →
      ∀ ε : ℝ, 0 < ε → ∃ i : ℕ, 1 ≤ i ∧ ∃ z : ℂ,
        ((threeTermPoly example4_Q1 example4_Q2 i).map (algebraMap ℝ ℂ)).IsRoot z ∧
        z.im = 0 ∧ ‖z - (x : ℂ)‖ < ε := by
  intro x hx ε hε
  have ⟨_, _, hnc, _, _, _, _, _, _, _, hall⟩ := example4_allZerosReal
  have hx_mem : (x : ℂ) ∈ gammaQReal example4_Q1 example4_Q2 := by
    rw [example4_gammaQReal_eq]
    exact ⟨Complex.ofReal_im x, by simpa using hx⟩
  have hnc' : ∀ c : ℂ, (example4_Q1.map (algebraMap ℝ ℂ)) ^ 2 ≠
      C c * example4_Q2.map (algebraMap ℝ ℂ) := fun c ↦ by
    simpa only [Polynomial.map_pow] using hnc c
  obtain ⟨N, hN⟩ := tran_eventually_exists_isRoot_ball
    (example4_Q1.map (algebraMap ℝ ℂ)) (example4_Q2.map (algebraMap ℝ ℂ)) hnc' hx_mem hε
  obtain ⟨z, hz_ball, _, hroot⟩ := hN (max N 1) (le_max_left _ _)
  rw [← threeTermPoly_map] at hroot
  refine ⟨max N 1, le_max_right _ _, z, hroot, hall (max N 1) (le_max_right _ _) z hroot, ?_⟩
  simpa [Metric.mem_ball, Complex.dist_eq] using hz_ball

end Example4

end

end Papers.arxiv_1812_08601
