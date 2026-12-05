module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Improved results on the
   oscillation of the modulus of the Rudin-Shapiro polynomials on the unit circle",
   arXiv:1802.02906, https://arxiv.org/abs/1802.02906, DOI: https://doi.org/10.1090/proc/14490.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1802_02906.DyadicNodes

/-!
# Dyadic Sign-Change Bounds and Mean-Level Zero Counts for Rudin–Shapiro Polynomials

This module formalizes **Theorem 2.1** (`main.tex`, lines 163–167), its complete Section 4 proof
(`main.tex`, lines 190–220), and the associated $k < 2$ boundary counterexamples and $k = 1, 2$
explicit trigonometric formulas from Tamás Erdélyi, *Improved results on the oscillation of the
modulus of the Rudin-Shapiro polynomials on the unit circle* (`arXiv:1802.02906`), proved from
standard Lean axioms:

1. **Sign-change bounds on $\langle A_0, \dots, A_{2^k} \rangle$ and good dyadic indices
   (`main.tex`, lines 193–201, equation (4.1))**:
   for $A_j = R_{k-2}(t_j) - 2^k / 4$ ($k \ge 2$), bounds tuple sign-change chains in
   $\langle A_0, \dots, A_{2^k} \rangle$ by $2^{k-1} - 2$ (`dyadic_tuple_signChanges_P_le`,
   `dyadic_tuple_signChanges_Q_le`), yielding at least $2^{k-1} + 2$ indices
   $j \in \{0, \dots, 2^k - 1\}$ with $A_j A_{j+1} \ge 0$ (`goodDyadicIndicesP`,
   `goodDyadicIndicesQ`, `card_goodDyadicIndicesP_ge`, `card_goodDyadicIndicesQ_ge`).
2. **Zero-bearing dyadic intervals and distinct mean-level zeros (`main.tex`, Theorem 2.1 on
   lines 163–167 and proof on lines 212–220)**:
   `dyadicZeroIntervalsP`, `dyadicZeroIntervalsQ`, `goodDyadicIndicesP_subset_dyadicZeroIntervalsP`,
   `card_dyadicZeroIntervalsP_ge`, `card_dyadicZeroIntervalsQ_ge`, `theorem_2_1_intervals_P`,
   `theorem_2_1_intervals_Q` ($k \ge 2$), explicit $k = 1, 2$ formulas (`rsModSqP_one`,
   `rsModSqQ_one`, `rsModSqP_two`, `rsModSqQ_two`), and distinct-zero lower bounds of $2^k / 4 + 1$
   in $[0, 2\pi)$ and on `AddCircle (2 * Real.pi)` for all $k \in \mathbb{N}$
   (`theorem_2_1_zeros_Ico_P`, `theorem_2_1_zeros_Ico_Q`, `theorem_2_1_zeros_P`,
   `theorem_2_1_zeros_Q`, `finite_zeros_rsModSqPCircle`, `finite_zeros_rsModSqQCircle`,
   `theorem_2_1_zeros_ncard_P`, `theorem_2_1_zeros_ncard_Q`, `theorem_2_1_zeros_encard_P`,
   `theorem_2_1_zeros_encard_Q`).
3. **Source erratum counterexamples and concrete witness (`main.tex`, lines 165–166)**:
   `theorem_2_1_intervals_false_of_lt_two` and `not_theorem_2_1_intervals_one` showing that the
   $2^k / 2 + 2$ dyadic-interval count requires $k \ge 2$, together with
   `witness_zeros_rsModSqP_two` exhibiting the four exact zeros $\{0, \pi/2, \pi, 3\pi/2\}$ at
   $k = 2$.
-/

public section

noncomputable section

open scoped Polynomial Real

namespace Papers.arxiv_1802_02906

/-! ### Sign-Change Upper Bounds on $\langle A_0, \dots, A_{2^k} \rangle$ and Good Dyadic Indices -/

section SignChanges

private lemma exists_zero_Icc_of_mul_nonpos {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (hmul : f a * f b ≤ 0) : ∃ t ∈ Set.Icc a b, f t = 0 := by
  rcases lt_trichotomy (f a) 0 with hlt | heq | hgt
  · exact intermediate_value_Icc hab hf.continuousOn ⟨hlt.le, by nlinarith⟩
  · exact ⟨a, Set.left_mem_Icc.mpr hab, heq⟩
  · exact intermediate_value_Icc' hab hf.continuousOn ⟨by nlinarith, hgt.le⟩

private lemma exists_zero_Ioo_of_mul_neg {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (hmul : f a * f b < 0) : ∃ t ∈ Set.Ioo a b, f t = 0 := by
  obtain ⟨t, ht, hft⟩ := exists_zero_Icc_of_mul_nonpos hf hab.le hmul.le
  have hne_a : t ≠ a := fun h ↦ by subst h; simp [hft] at hmul
  have hne_b : t ≠ b := fun h ↦ by subst h; simp [hft] at hmul
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 hne_a.symm, lt_of_le_of_ne ht.2 hne_b⟩, hft⟩

private lemma rsModSqQ_sub_two_pow_div_four {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    rsModSqQ (k - 2) t - (2 : ℝ) ^ k / 4 = -(rsModSqP (k - 2) t - (2 : ℝ) ^ k / 4) := by
  linarith [four_mul_rsModSqQ_sub_two_pow hk t]

private lemma card_strict_sign_intervals_P_le {k : ℕ} (hk : 2 ≤ k) {α : Type*}
    (I : Finset α) (a b : α → ℤ)
    (hab : ∀ x ∈ I, 0 ≤ a x ∧ a x < b x ∧ b x ≤ 2 ^ k)
    (hdisj : ∀ x₁ ∈ I, ∀ x₂ ∈ I, x₁ ≠ x₂ → b x₁ ≤ a x₂ ∨ b x₂ ≤ a x₁)
    (hneg : ∀ x ∈ I,
      (rsModSqP (k - 2) (dyadicAngle k (a x)) - (2 ^ k : ℝ) / 4) *
        (rsModSqP (k - 2) (dyadicAngle k (b x)) - (2 ^ k : ℝ) / 4) < 0) :
    I.card ≤ 2 ^ (k - 1) - 2 := by
  classical
  by_cases hk2 : k = 2
  · subst hk2
    have hempty : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have h := hneg x hx; simp only [Nat.sub_self, rsModSqP_zero] at h; norm_num at h
    simp [hempty]
  · have hk1 : 1 ≤ k - 2 := by omega
    have hroot : ∀ x ∈ I, ∃ t ∈ Set.Ioo (dyadicAngle k (a x)) (dyadicAngle k (b x)),
        rsModSqP (k - 2) t = (2 ^ k : ℝ) / 4 := fun x hx ↦ by
      obtain ⟨t, ht, hft⟩ := exists_zero_Ioo_of_mul_neg
        ((continuous_rsModSqP (k - 2)).sub continuous_const)
        (strictMono_dyadicAngle k (hab x hx).2.1) (hneg x hx)
      exact ⟨t, ht, sub_eq_zero.mp hft⟩
    let pick : α → ℝ := fun x ↦ if hx : x ∈ I then Classical.choose (hroot x hx) else 0
    have hpick : ∀ x (hx : x ∈ I),
        pick x ∈ Set.Ioo (dyadicAngle k (a x)) (dyadicAngle k (b x)) ∧
          rsModSqP (k - 2) (pick x) = (2 ^ k : ℝ) / 4 := fun x hx ↦ by
      dsimp only [pick]; split_ifs; exact Classical.choose_spec (hroot x hx)
    let Z : Set ℝ := {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
      ‖(Polynomial.rudinShapiroP (k - 2)).eval (Complex.exp (Complex.I * t))‖ ^ 2 =
        (2 ^ k : ℝ) / 4}
    have hsub : pick '' (I : Set α) ⊆ Z := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨hIoo, hval⟩ := hpick x hx
      obtain ⟨ha0, _, hble⟩ := hab x hx
      have hlo : 0 ≤ dyadicAngle k (a x) := by
        rw [← dyadicAngle_zero k]; exact (strictMono_dyadicAngle k).monotone ha0
      have hhi : dyadicAngle k (b x) ≤ 2 * Real.pi := by
        rw [← dyadicAngle_two_pow k]; exact (strictMono_dyadicAngle k).monotone hble
      rw [rsModSqP_def] at hval
      exact ⟨⟨le_trans hlo hIoo.1.le, lt_of_lt_of_le hIoo.2 hhi⟩, hval⟩
    have hinj : Set.InjOn pick (I : Set α) := by
      intro x₁ hx₁ x₂ hx₂ heq
      by_contra hne
      have h1 := (hpick x₁ hx₁).1; have h2 := (hpick x₂ hx₂).1
      rcases hdisj x₁ hx₁ x₂ hx₂ hne with hle | hle
      · linarith [(strictMono_dyadicAngle k).monotone hle, h1.2, h2.1]
      · linarith [(strictMono_dyadicAngle k).monotone hle, h2.2, h1.1]
    have hfin : Z.Finite :=
      Polynomial.finite_zeros_norm_eval_rudinShapiroP_exp_sq hk1 ((2 ^ k : ℝ) / 4)
    have hncard_le : Z.ncard ≤ 2 ^ (k - 1) - 2 := by
      have hbound :=
        Polynomial.ncard_zeros_norm_eval_rudinShapiroP_exp_sq_le hk1 ((2 ^ k : ℝ) / 4)
      rwa [show k - 2 + 1 = k - 1 by omega] at hbound
    calc
      I.card = (I : Set α).ncard := (Set.ncard_coe_finset I).symm
      _ = (pick '' (I : Set α)).ncard := hinj.ncard_image.symm
      _ ≤ Z.ncard := Set.ncard_le_ncard hsub hfin
      _ ≤ 2 ^ (k - 1) - 2 := hncard_le

/-- Sign-change upper bound for the $(2^k + 1)$-tuple
$A_j = R_{k-2}^P(t_j) - 2^k / 4$ ($0 \le j \le 2^k$, $k \ge 2$): any strictly increasing chain of
$s + 1$ indices with $A_{i_r} A_{i_{r+1}} < 0$ satisfies $s \le 2^{k-1} - 2$. -/
theorem dyadic_tuple_signChanges_P_le {k s : ℕ} (hk : 2 ≤ k)
    (idx : Fin (s + 1) → Fin (2 ^ k + 1)) (hmono : StrictMono idx)
    (hsign : ∀ r : Fin s,
      (rsModSqP (k - 2) (dyadicAngle k (idx r.castSucc).1) - (2 ^ k : ℝ) / 4) *
        (rsModSqP (k - 2) (dyadicAngle k (idx r.succ).1) - (2 ^ k : ℝ) / 4) < 0) :
    s ≤ 2 ^ (k - 1) - 2 := by
  simpa using card_strict_sign_intervals_P_le hk (Finset.univ : Finset (Fin s))
    (fun r ↦ ((idx r.castSucc).1 : ℤ)) (fun r ↦ ((idx r.succ).1 : ℤ))
    (fun r _ ↦ ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (hmono Fin.castSucc_lt_succ),
      by exact_mod_cast Nat.lt_succ_iff.mp (idx r.succ).2⟩)
    (fun r₁ _ r₂ _ hne ↦ by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact Or.inl <| Int.ofNat_le.mpr <| hmono.monotone (by simp [Fin.le_def]; omega)
      · exact Or.inr <| Int.ofNat_le.mpr <| hmono.monotone (by simp [Fin.le_def]; omega))
    (fun r _ ↦ hsign r)

/-- Sign-change upper bound for the companion $(2^k + 1)$-tuple
$A_j = R_{k-2}^Q(t_j) - 2^k / 4$ ($0 \le j \le 2^k$, $k \ge 2$): any strictly increasing chain of
$s + 1$ indices with $A_{i_r} A_{i_{r+1}} < 0$ satisfies $s \le 2^{k-1} - 2$. -/
theorem dyadic_tuple_signChanges_Q_le {k s : ℕ} (hk : 2 ≤ k)
    (idx : Fin (s + 1) → Fin (2 ^ k + 1)) (hmono : StrictMono idx)
    (hsign : ∀ r : Fin s,
      (rsModSqQ (k - 2) (dyadicAngle k (idx r.castSucc).1) - (2 ^ k : ℝ) / 4) *
        (rsModSqQ (k - 2) (dyadicAngle k (idx r.succ).1) - (2 ^ k : ℝ) / 4) < 0) :
    s ≤ 2 ^ (k - 1) - 2 := by
  refine dyadic_tuple_signChanges_P_le hk idx hmono fun r ↦ ?_
  have h := hsign r
  rwa [rsModSqQ_sub_two_pow_div_four hk, rsModSqQ_sub_two_pow_div_four hk, neg_mul_neg] at h

/-- Dyadic interval indices $j \in \{0, \dots, 2^k - 1\}$ at which the level-$(k-2)$ deviations
$A_j = R_{k-2}^P(t_j) - 2^k / 4$ satisfy $A_j A_{j+1} \ge 0$. -/
def goodDyadicIndicesP (k : ℕ) : Finset (Fin (2 ^ k)) :=
  @Finset.filter _ (fun j : Fin (2 ^ k) ↦
    0 ≤ (rsModSqP (k - 2) (dyadicAngle k j.1) - (2 ^ k : ℝ) / 4) *
      (rsModSqP (k - 2) (dyadicAngle k (j.1 + 1)) - (2 ^ k : ℝ) / 4))
    (Classical.decPred _) Finset.univ

/-- Dyadic interval indices $j \in \{0, \dots, 2^k - 1\}$ at which the companion level-$(k-2)$
deviations $A_j = R_{k-2}^Q(t_j) - 2^k / 4$ satisfy $A_j A_{j+1} \ge 0$. -/
def goodDyadicIndicesQ (k : ℕ) : Finset (Fin (2 ^ k)) :=
  @Finset.filter _ (fun j : Fin (2 ^ k) ↦
    0 ≤ (rsModSqQ (k - 2) (dyadicAngle k j.1) - (2 ^ k : ℝ) / 4) *
      (rsModSqQ (k - 2) (dyadicAngle k (j.1 + 1)) - (2 ^ k : ℝ) / 4))
    (Classical.decPred _) Finset.univ

/-- Defining equation for `goodDyadicIndicesP`. -/
theorem goodDyadicIndicesP_def (k : ℕ) :
    goodDyadicIndicesP k = @Finset.filter _ (fun j : Fin (2 ^ k) ↦
      0 ≤ (rsModSqP (k - 2) (dyadicAngle k j.1) - (2 ^ k : ℝ) / 4) *
        (rsModSqP (k - 2) (dyadicAngle k (j.1 + 1)) - (2 ^ k : ℝ) / 4))
      (Classical.decPred _) Finset.univ := by rfl

/-- Defining equation for `goodDyadicIndicesQ`. -/
theorem goodDyadicIndicesQ_def (k : ℕ) :
    goodDyadicIndicesQ k = @Finset.filter _ (fun j : Fin (2 ^ k) ↦
      0 ≤ (rsModSqQ (k - 2) (dyadicAngle k j.1) - (2 ^ k : ℝ) / 4) *
        (rsModSqQ (k - 2) (dyadicAngle k (j.1 + 1)) - (2 ^ k : ℝ) / 4))
      (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization of `goodDyadicIndicesP`. -/
@[simp, grind =] theorem mem_goodDyadicIndicesP {k : ℕ} {j : Fin (2 ^ k)} :
    j ∈ goodDyadicIndicesP k ↔
      0 ≤ (rsModSqP (k - 2) (dyadicAngle k j.1) - (2 ^ k : ℝ) / 4) *
        (rsModSqP (k - 2) (dyadicAngle k (j.1 + 1)) - (2 ^ k : ℝ) / 4) := by
  simp [goodDyadicIndicesP_def]

/-- Membership characterization of `goodDyadicIndicesQ`. -/
@[simp, grind =] theorem mem_goodDyadicIndicesQ {k : ℕ} {j : Fin (2 ^ k)} :
    j ∈ goodDyadicIndicesQ k ↔
      0 ≤ (rsModSqQ (k - 2) (dyadicAngle k j.1) - (2 ^ k : ℝ) / 4) *
        (rsModSqQ (k - 2) (dyadicAngle k (j.1 + 1)) - (2 ^ k : ℝ) / 4) := by
  simp [goodDyadicIndicesQ_def]

/-- For $k \ge 2$, the nonnegative-product dyadic index sets for $Q_k$ and $P_k$ coincide. -/
theorem goodDyadicIndicesQ_eq_P {k : ℕ} (hk : 2 ≤ k) :
    goodDyadicIndicesQ k = goodDyadicIndicesP k := by
  ext j
  simp only [mem_goodDyadicIndicesQ, mem_goodDyadicIndicesP,
    rsModSqQ_sub_two_pow_div_four hk, neg_mul_neg]

/-- For $k \ge 2$, at least $2^{k-1} + 2$ dyadic indices $j \in \{0, \dots, 2^k - 1\}$ satisfy
$A_j A_{j+1} \ge 0$ for $P_k$. -/
theorem card_goodDyadicIndicesP_ge {k : ℕ} (hk : 2 ≤ k) :
    2 ^ (k - 1) + 2 ≤ (goodDyadicIndicesP k).card := by
  classical
  let P : Fin (2 ^ k) → Prop := fun j ↦
    0 ≤ (rsModSqP (k - 2) (dyadicAngle k j.1) - (2 ^ k : ℝ) / 4) *
      (rsModSqP (k - 2) (dyadicAngle k (j.1 + 1)) - (2 ^ k : ℝ) / 4)
  let bad : Finset (Fin (2 ^ k)) := Finset.univ.filter fun j ↦ ¬ P j
  have hsum : (goodDyadicIndicesP k).card + bad.card = 2 ^ k := by
    have hgood_eq : goodDyadicIndicesP k = Finset.univ.filter P := by ext j; simp [P]
    rw [hgood_eq]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ k)))) P
  have hbad_le : bad.card ≤ 2 ^ (k - 1) - 2 :=
    card_strict_sign_intervals_P_le hk bad (fun j ↦ (j.1 : ℤ)) (fun j ↦ (j.1 : ℤ) + 1)
      (fun j _ ↦ ⟨Int.natCast_nonneg j.1, by omega, by exact_mod_cast j.2⟩)
      (fun j₁ _ j₂ _ hne ↦ by have := Fin.val_ne_of_ne hne; omega)
      (fun _ hj ↦ lt_of_not_ge (Finset.mem_filter.mp hj).2)
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have h2pow : 2 ≤ 2 ^ (k - 1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ k - 1)
  omega

/-- For $k \ge 2$, at least $2^{k-1} + 2$ dyadic indices $j \in \{0, \dots, 2^k - 1\}$ satisfy
$A_j A_{j+1} \ge 0$ for $Q_k$. -/
theorem card_goodDyadicIndicesQ_ge {k : ℕ} (hk : 2 ≤ k) :
    2 ^ (k - 1) + 2 ≤ (goodDyadicIndicesQ k).card := by
  rw [goodDyadicIndicesQ_eq_P hk]; exact card_goodDyadicIndicesP_ge hk

end SignChanges

/-! ### Zero-Bearing Dyadic Subintervals -/

section ZeroIntervals

/-- Dyadic interval indices $j \in \{0, \dots, 2^k - 1\}$ for which $[t_j, t_{j+1}]$ contains a
solution of $|P_k(e^{it})|^2 = 2^k$. -/
def dyadicZeroIntervalsP (k : ℕ) : Finset (Fin (2 ^ k)) :=
  @Finset.filter _ (fun j : Fin (2 ^ k) ↦
    ∃ t ∈ Set.Icc (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1)), rsModSqP k t = 2 ^ k)
    (Classical.decPred _) Finset.univ

/-- Dyadic interval indices $j \in \{0, \dots, 2^k - 1\}$ for which $[t_j, t_{j+1}]$ contains a
solution of $|Q_k(e^{it})|^2 = 2^k$. -/
def dyadicZeroIntervalsQ (k : ℕ) : Finset (Fin (2 ^ k)) :=
  @Finset.filter _ (fun j : Fin (2 ^ k) ↦
    ∃ t ∈ Set.Icc (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1)), rsModSqQ k t = 2 ^ k)
    (Classical.decPred _) Finset.univ

/-- Defining equation for `dyadicZeroIntervalsP`. -/
theorem dyadicZeroIntervalsP_def (k : ℕ) :
    dyadicZeroIntervalsP k = @Finset.filter _ (fun j : Fin (2 ^ k) ↦
      ∃ t ∈ Set.Icc (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1)), rsModSqP k t = 2 ^ k)
      (Classical.decPred _) Finset.univ := by rfl

/-- Defining equation for `dyadicZeroIntervalsQ`. -/
theorem dyadicZeroIntervalsQ_def (k : ℕ) :
    dyadicZeroIntervalsQ k = @Finset.filter _ (fun j : Fin (2 ^ k) ↦
      ∃ t ∈ Set.Icc (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1)), rsModSqQ k t = 2 ^ k)
      (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization of `dyadicZeroIntervalsP`. -/
@[simp, grind =] theorem mem_dyadicZeroIntervalsP {k : ℕ} {j : Fin (2 ^ k)} :
    j ∈ dyadicZeroIntervalsP k ↔
      ∃ t ∈ Set.Icc (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1)), rsModSqP k t = 2 ^ k := by
  simp [dyadicZeroIntervalsP_def]

/-- Membership characterization of `dyadicZeroIntervalsQ`. -/
@[simp, grind =] theorem mem_dyadicZeroIntervalsQ {k : ℕ} {j : Fin (2 ^ k)} :
    j ∈ dyadicZeroIntervalsQ k ↔
      ∃ t ∈ Set.Icc (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1)), rsModSqQ k t = 2 ^ k := by
  simp [dyadicZeroIntervalsQ_def]

/-- The dyadic zero-interval sets for $Q_k$ and $P_k$ coincide identically. -/
theorem dyadicZeroIntervalsQ_eq_P (k : ℕ) : dyadicZeroIntervalsQ k = dyadicZeroIntervalsP k := by
  ext j; simp only [mem_dyadicZeroIntervalsQ, mem_dyadicZeroIntervalsP, rsModSqP_eq_two_pow_iff_Q]

/-- For $k \ge 2$, every index in `goodDyadicIndicesP k` yields a zero of
$|P_k(e^{it})|^2 = 2^k$ in $[t_j, t_{j+1}]$. -/
theorem goodDyadicIndicesP_subset_dyadicZeroIntervalsP {k : ℕ} (hk : 2 ≤ k) :
    goodDyadicIndicesP k ⊆ dyadicZeroIntervalsP k := by
  intro j hj
  rw [mem_goodDyadicIndicesP] at hj; rw [mem_dyadicZeroIntervalsP]
  have hprod : (rsModSqP k (dyadicAngle k j.1) - (2 : ℝ) ^ k) *
      (rsModSqP k (dyadicAngle k (j.1 + 1)) - (2 : ℝ) ^ k) ≤ 0 := by
    linarith [dyadic_product_identity_P hk (j.1 : ℤ)]
  obtain ⟨t, ht, hft⟩ := exists_zero_Icc_of_mul_nonpos
    ((continuous_rsModSqP k).sub continuous_const) (dyadicAngle_lt_succ k j.1).le hprod
  exact ⟨t, ht, sub_eq_zero.mp hft⟩

/-- For $k \ge 2$, every index in `goodDyadicIndicesQ k` yields a zero of
$|Q_k(e^{it})|^2 = 2^k$ in $[t_j, t_{j+1}]$. -/
theorem goodDyadicIndicesQ_subset_dyadicZeroIntervalsQ {k : ℕ} (hk : 2 ≤ k) :
    goodDyadicIndicesQ k ⊆ dyadicZeroIntervalsQ k := by
  rw [goodDyadicIndicesQ_eq_P hk, dyadicZeroIntervalsQ_eq_P]
  exact goodDyadicIndicesP_subset_dyadicZeroIntervalsP hk

/-- For $k \ge 2$, at least $2^{k-1} + 2$ dyadic intervals $[t_j, t_{j+1}]$ ($0 \le j < 2^k$)
contain a zero of $|P_k(e^{it})|^2 = 2^k$. -/
theorem card_dyadicZeroIntervalsP_ge {k : ℕ} (hk : 2 ≤ k) :
    2 ^ (k - 1) + 2 ≤ (dyadicZeroIntervalsP k).card :=
  (card_goodDyadicIndicesP_ge hk).trans
    (Finset.card_le_card (goodDyadicIndicesP_subset_dyadicZeroIntervalsP hk))

/-- For $k \ge 2$, at least $2^{k-1} + 2$ dyadic intervals $[t_j, t_{j+1}]$ ($0 \le j < 2^k$)
contain a zero of $|Q_k(e^{it})|^2 = 2^k$. -/
theorem card_dyadicZeroIntervalsQ_ge {k : ℕ} (hk : 2 ≤ k) :
    2 ^ (k - 1) + 2 ≤ (dyadicZeroIntervalsQ k).card := by
  rw [dyadicZeroIntervalsQ_eq_P]; exact card_dyadicZeroIntervalsP_ge hk

/-- Real-valued dyadic zero-interval lower bound: for $k \ge 2$, at least $2^k / 2 + 2$ dyadic
intervals $[t_j, t_{j+1}]$ ($0 \le j < 2^k$) contain a zero of $|P_k(e^{it})|^2 = 2^k$. -/
theorem theorem_2_1_intervals_P {k : ℕ} (hk : 2 ≤ k) :
    (2 ^ k : ℝ) / 2 + 2 ≤ ((dyadicZeroIntervalsP k).card : ℝ) := by
  have hnat : ((2 ^ (k - 1) + 2 : ℕ) : ℝ) ≤ ((dyadicZeroIntervalsP k).card : ℝ) :=
    Nat.cast_le.mpr (card_dyadicZeroIntervalsP_ge hk)
  have hpow : (2 : ℝ) ^ (k - 1) = (2 ^ k : ℝ) / 2 := by
    have hsplit : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hsplit]
    rw [pow_succ]; ring
  push_cast at hnat; linarith

/-- Real-valued dyadic zero-interval lower bound: for $k \ge 2$, at least $2^k / 2 + 2$ dyadic
intervals $[t_j, t_{j+1}]$ ($0 \le j < 2^k$) contain a zero of $|Q_k(e^{it})|^2 = 2^k$. -/
theorem theorem_2_1_intervals_Q {k : ℕ} (hk : 2 ≤ k) :
    (2 ^ k : ℝ) / 2 + 2 ≤ ((dyadicZeroIntervalsQ k).card : ℝ) := by
  rw [dyadicZeroIntervalsQ_eq_P]; exact theorem_2_1_intervals_P hk

end ZeroIntervals

/-! ### Explicit Trigonometric Formulas for $k = 1$ and $k = 2$ -/

section ExplicitLowDegree

private lemma exp_I_mul_re (t : ℝ) : (Complex.exp (Complex.I * (t : ℂ))).re = Real.cos t := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_re]

private lemma exp_I_mul_im (t : ℝ) : (Complex.exp (Complex.I * (t : ℂ))).im = Real.sin t := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_im]

/-- Explicit trigonometric formula $|P_1(e^{it})|^2 = 2 + 2 \cos t$. -/
theorem rsModSqP_one (t : ℝ) : rsModSqP 1 t = 2 + 2 * Real.cos t := by
  rw [rsModSqP_def, Polynomial.rudinShapiroP_succ, Polynomial.rudinShapiroP_zero,
    Polynomial.rudinShapiroQ_zero, pow_zero, pow_one, mul_one, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, exp_I_mul_re, exp_I_mul_im]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- Explicit trigonometric formula $|Q_1(e^{it})|^2 = 2 - 2 \cos t$. -/
theorem rsModSqQ_one (t : ℝ) : rsModSqQ 1 t = 2 - 2 * Real.cos t := by
  have hsum := rsModSqP_add_rsModSqQ 1 t; rw [rsModSqP_one] at hsum; norm_num at hsum; linarith

/-- Explicit trigonometric formula $|P_2(e^{it})|^2 = 4 + 2 \cos t - 2 \cos(3t)$. -/
theorem rsModSqP_two (t : ℝ) : rsModSqP 2 t = 4 + 2 * Real.cos t - 2 * Real.cos (3 * t) := by
  have hP2 : Polynomial.rudinShapiroP 2 =
      (1 + Polynomial.X + Polynomial.X ^ 2 - Polynomial.X ^ 3 : ℂ[X]) := by
    rw [Polynomial.rudinShapiroP_succ, Polynomial.rudinShapiroP_succ,
      Polynomial.rudinShapiroQ_succ, Polynomial.rudinShapiroP_zero,
      Polynomial.rudinShapiroQ_zero]
    ring
  rw [rsModSqP_def, hP2, ← Complex.normSq_eq_norm_sq]
  set z : ℂ := Complex.exp (Complex.I * (t : ℂ))
  have hz_re : z.re = Real.cos t := exp_I_mul_re t
  have hz_im : z.im = Real.sin t := exp_I_mul_im t
  have heval : (1 + Polynomial.X + Polynomial.X ^ 2 - Polynomial.X ^ 3 : ℂ[X]).eval z =
      1 + z + z * z - z * (z * z) := by
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_pow]
    ring
  have hre : (1 + z + z * z - z * (z * z)).re =
      1 + Real.cos t + Real.cos t ^ 2 - Real.sin t ^ 2 -
        (Real.cos t ^ 3 - 3 * Real.cos t * Real.sin t ^ 2) := by simp [hz_re, hz_im]; ring
  have him : (1 + z + z * z - z * (z * z)).im =
      Real.sin t * (1 + 2 * Real.cos t - 3 * Real.cos t ^ 2 + Real.sin t ^ 2) := by
    simp [hz_re, hz_im]; ring
  rw [heval, Complex.normSq_apply, hre, him, Real.cos_three_mul]
  calc
    _ = (1 + Real.cos t + Real.cos t ^ 2 - Real.sin t ^ 2 -
          (Real.cos t ^ 3 - 3 * Real.cos t * Real.sin t ^ 2)) ^ 2 +
        Real.sin t ^ 2 * (1 + 2 * Real.cos t - 3 * Real.cos t ^ 2 + Real.sin t ^ 2) ^ 2 := by ring
    _ = 4 + 2 * Real.cos t - 2 * (4 * Real.cos t ^ 3 - 3 * Real.cos t) := by
      rw [Real.sin_sq]; ring

/-- Explicit trigonometric formula $|Q_2(e^{it})|^2 = 4 - 2 \cos t + 2 \cos(3t)$. -/
theorem rsModSqQ_two (t : ℝ) : rsModSqQ 2 t = 4 - 2 * Real.cos t + 2 * Real.cos (3 * t) := by
  have hsum := rsModSqP_add_rsModSqQ 2 t; rw [rsModSqP_two] at hsum; norm_num at hsum; linarith

end ExplicitLowDegree

/-! ### Distinct Zeros in $[0, 2\pi)$ and on `AddCircle (2 * Real.pi)` -/

section DistinctZeros

private lemma exists_finset_zeros_Ico_of_dyadicIntervals (k : ℕ) :
    ∃ S : Finset ℝ,
      (∀ t ∈ S, t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ rsModSqP k t = 2 ^ k) ∧
        (dyadicZeroIntervalsP k).card ≤ 2 * S.card := by
  classical
  let I : Finset (Fin (2 ^ k)) := dyadicZeroIntervalsP k
  have hzero : ∀ j ∈ I,
      ∃ t ∈ Set.Icc (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1)), rsModSqP k t = 2 ^ k :=
    fun j hj ↦ mem_dyadicZeroIntervalsP.mp hj
  let raw : Fin (2 ^ k) → ℝ := fun j ↦ if hj : j ∈ I then Classical.choose (hzero j hj) else 0
  let wrap : Fin (2 ^ k) → ℝ := fun j ↦ if raw j = 2 * Real.pi then 0 else raw j
  have hraw : ∀ j (hj : j ∈ I),
      raw j ∈ Set.Icc (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1)) ∧
        rsModSqP k (raw j) = 2 ^ k := fun j hj ↦ by
    dsimp only [raw]; split_ifs; exact Classical.choose_spec (hzero j hj)
  let S : Finset ℝ := I.image wrap
  refine ⟨S, fun t ht ↦ ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hIcc, hval⟩ := hraw j hj
    dsimp only [wrap]
    split_ifs with htop
    · have hper := periodic_rsModSqP k 0; rw [zero_add] at hper
      exact ⟨⟨le_rfl, Real.two_pi_pos⟩, by rw [← hper, ← htop, hval]⟩
    · exact ⟨⟨le_trans (dyadicAngle_nonneg k j) hIcc.1,
        lt_of_le_of_ne (le_trans hIcc.2 (dyadicAngle_succ_le_two_pi k j)) htop⟩, hval⟩
  · have hfiber : ∀ z ∈ S, (I.filter fun j ↦ wrap j = z).card ≤ 2 := by
      intro z _
      let F : Finset (Fin (2 ^ k)) := I.filter fun j ↦ wrap j = z
      change F.card ≤ 2
      by_cases hz0 : z = 0
      · have hsub : F.image Fin.val ⊆ ({0, 2 ^ k - 1} : Finset ℕ) := by
          intro n hn; obtain ⟨j, hjF, rfl⟩ := Finset.mem_image.mp hn
          obtain ⟨hjI, hwrap⟩ := Finset.mem_filter.mp hjF
          have hIcc := (hraw j hjI).1
          rw [Finset.mem_insert, Finset.mem_singleton]
          by_cases htop : raw j = 2 * Real.pi
          · right
            have hle : (2 : ℤ) ^ k ≤ (j.1 : ℤ) + 1 := (strictMono_dyadicAngle k).le_iff_le.mp
              (by rw [dyadicAngle_two_pow, ← htop]; exact hIcc.2)
            have hle' : 2 ^ k ≤ j.1 + 1 := by exact_mod_cast hle
            omega
          · left
            have hraw0 : raw j = 0 := by
              dsimp only [wrap] at hwrap
              rwa [ite_eq_right_iff.mpr fun h ↦ absurd h htop, hz0] at hwrap
            have hle : (j.1 : ℤ) ≤ 0 := (strictMono_dyadicAngle k).le_iff_le.mp
              (by rw [dyadicAngle_zero, ← hraw0]; exact hIcc.1)
            omega
        exact (Finset.card_image_of_injective F Fin.val_injective).symm.trans_le <|
          (Finset.card_le_card hsub).trans Finset.card_le_two
      · rcases F.eq_empty_or_nonempty with hemp | hne
        · rw [hemp]; simp
        · let m : Fin (2 ^ k) := F.min' hne
          have hraw_eq : ∀ j ∈ F, raw j = z := fun j hjF ↦ by
            have hj_wrap : wrap j = z := (Finset.mem_filter.mp hjF).2
            dsimp only [wrap] at hj_wrap
            split_ifs at hj_wrap with htop
            · exact absurd hj_wrap.symm hz0
            · exact hj_wrap
          have hmF : m ∈ F := Finset.min'_mem F hne
          have hm_le : z ≤ dyadicAngle k (m.1 + 1) :=
            hraw_eq m hmF ▸ (hraw m (Finset.mem_filter.mp hmF).1).1.2
          have hsub : F.image Fin.val ⊆ ({m.1, m.1 + 1} : Finset ℕ) := by
            intro n hn; obtain ⟨j, hjF, rfl⟩ := Finset.mem_image.mp hn
            have hmj : m.1 ≤ j.1 := Finset.min'_le F j hjF
            have hjm : (j.1 : ℤ) ≤ (m.1 : ℤ) + 1 := (strictMono_dyadicAngle k).le_iff_le.mp <|
              le_trans (hraw_eq j hjF ▸ (hraw j (Finset.mem_filter.mp hjF).1).1.1) hm_le
            rw [Finset.mem_insert, Finset.mem_singleton]; omega
          exact (Finset.card_image_of_injective F Fin.val_injective).symm.trans_le <|
            (Finset.card_le_card hsub).trans Finset.card_le_two
    calc
      I.card = ∑ z ∈ S, (I.filter fun j ↦ wrap j = z).card := Finset.card_eq_sum_card_image wrap I
      _ ≤ ∑ _z ∈ S, 2 := Finset.sum_le_sum hfiber
      _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- For every $k \in \mathbb{N}$, $|P_k(e^{it})|^2 = 2^k$ has at least $2^k / 4 + 1$ distinct
zeros in $[0, 2\pi)$. -/
theorem theorem_2_1_zeros_Ico_P (k : ℕ) :
    ∃ S : Finset ℝ,
      (∀ t ∈ S, t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ rsModSqP k t = 2 ^ k) ∧
        (2 ^ k : ℝ) / 4 + 1 ≤ (S.card : ℝ) := by
  classical
  rcases lt_or_ge k 2 with hk | hk
  · interval_cases k
    · refine ⟨({0, Real.pi} : Finset ℝ), fun t ht ↦ ?_,
        by rw [Finset.card_pair Real.pi_pos.ne]; norm_num⟩
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact ⟨⟨le_rfl, Real.two_pi_pos⟩, by simp⟩
      · rw [Finset.mem_singleton.mp ht']
        exact ⟨⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, by simp⟩
    · refine ⟨({Real.pi / 2, 3 * Real.pi / 2} : Finset ℝ), fun t ht ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
            by rw [rsModSqP_one, Real.cos_pi_div_two]; norm_num⟩
        · rw [Finset.mem_singleton.mp ht']
          exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
            by rw [rsModSqP_one, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
              Real.cos_add_pi, Real.cos_pi_div_two]; norm_num⟩
      · rw [Finset.card_pair (by linarith [Real.pi_pos] : Real.pi / 2 ≠ 3 * Real.pi / 2)]; norm_num
  · obtain ⟨S, hS, hcard⟩ := exists_finset_zeros_Ico_of_dyadicIntervals k
    have hcard_real : ((dyadicZeroIntervalsP k).card : ℝ) ≤ 2 * (S.card : ℝ) := by
      exact_mod_cast hcard
    exact ⟨S, hS, by linarith [theorem_2_1_intervals_P hk]⟩

/-- For every $k \in \mathbb{N}$, $|Q_k(e^{it})|^2 = 2^k$ has at least $2^k / 4 + 1$ distinct
zeros in $[0, 2\pi)$. -/
theorem theorem_2_1_zeros_Ico_Q (k : ℕ) :
    ∃ S : Finset ℝ,
      (∀ t ∈ S, t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ rsModSqQ k t = 2 ^ k) ∧
        (2 ^ k : ℝ) / 4 + 1 ≤ (S.card : ℝ) := by
  obtain ⟨S, hS, hcard⟩ := theorem_2_1_zeros_Ico_P k
  exact ⟨S, fun t ht ↦ ⟨(hS t ht).1, (rsModSqP_eq_two_pow_iff_Q k t).mp (hS t ht).2⟩, hcard⟩

private lemma injOn_coe_addCircle_Ico :
    Set.InjOn (fun t : ℝ ↦ (t : AddCircle (2 * Real.pi))) (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  intro t₁ ht₁ t₂ ht₂ h; dsimp only at h
  have h1 := AddCircle.equivIco_coe_eq (p := 2 * Real.pi) (a := (0 : ℝ))
    (by simpa only [zero_add] using ht₁)
  have h2 := AddCircle.equivIco_coe_eq (p := 2 * Real.pi) (a := (0 : ℝ))
    (by simpa only [zero_add] using ht₂)
  exact congrArg Subtype.val (h1.symm.trans (h ▸ h2))

private lemma image_coe_zeros_Ico_eq_circle {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (c : ℝ) :
    (fun t : ℝ ↦ (t : AddCircle (2 * Real.pi))) ''
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | f t = c} =
      {x : AddCircle (2 * Real.pi) | hf.lift x = c} := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨t, ⟨_, ht⟩, htx⟩ ↦ by rwa [← htx, Function.Periodic.lift_coe], fun hx ↦ ?_⟩
  let y := AddCircle.equivIco (2 * Real.pi) (0 : ℝ) x
  have hy_coe : ((y : ℝ) : AddCircle (2 * Real.pi)) = x :=
    AddCircle.coe_equivIco (p := 2 * Real.pi) (a := (0 : ℝ))
  exact ⟨(y : ℝ), ⟨by simpa only [zero_add] using y.2,
    by rwa [← Function.Periodic.lift_coe hf, hy_coe]⟩, hy_coe⟩

/-- For every $k \in \mathbb{N}$, $|P_k(e^{it})|^2 = 2^k$ has at least $2^k / 4 + 1$ distinct
zeros on `AddCircle (2 * Real.pi)`. -/
theorem theorem_2_1_zeros_P (k : ℕ) :
    ∃ S : Finset (AddCircle (2 * Real.pi)),
      (∀ t ∈ S, rsModSqPCircle k t = 2 ^ k) ∧ (2 ^ k : ℝ) / 4 + 1 ≤ (S.card : ℝ) := by
  classical
  obtain ⟨S₀, hS₀, hcard⟩ := theorem_2_1_zeros_Ico_P k
  refine ⟨S₀.image (fun t : ℝ ↦ (t : AddCircle (2 * Real.pi))), fun x hx ↦ ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    rw [rsModSqPCircle_coe]; exact (hS₀ t ht).2
  · have hinj := injOn_coe_addCircle_Ico.mono fun t ht ↦ (hS₀ t ht).1
    rwa [Finset.card_image_of_injOn hinj]

/-- For every $k \in \mathbb{N}$, $|Q_k(e^{it})|^2 = 2^k$ has at least $2^k / 4 + 1$ distinct
zeros on `AddCircle (2 * Real.pi)`. -/
theorem theorem_2_1_zeros_Q (k : ℕ) :
    ∃ S : Finset (AddCircle (2 * Real.pi)),
      (∀ t ∈ S, rsModSqQCircle k t = 2 ^ k) ∧ (2 ^ k : ℝ) / 4 + 1 ≤ (S.card : ℝ) := by
  obtain ⟨S, hS, hcard⟩ := theorem_2_1_zeros_P k
  exact ⟨S, fun t ht ↦ (rsModSqPCircle_eq_two_pow_iff_Q k t).mp (hS t ht), hcard⟩

/-- For $k \ge 1$, the level set $\{t \in \mathbb{R} / 2\pi\mathbb{Z} : |P_k(e^{it})|^2 = c\}$ is
finite. -/
theorem finite_zeros_rsModSqPCircle {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    {t : AddCircle (2 * Real.pi) | rsModSqPCircle k t = c}.Finite := by
  rw [rsModSqPCircle_def, ← image_coe_zeros_Ico_eq_circle (periodic_rsModSqP k) c]
  simp only [rsModSqP_def]
  exact (Polynomial.finite_zeros_norm_eval_rudinShapiroP_exp_sq hk c).image _

/-- For $k \ge 1$, the level set $\{t \in \mathbb{R} / 2\pi\mathbb{Z} : |Q_k(e^{it})|^2 = c\}$ is
finite. -/
theorem finite_zeros_rsModSqQCircle {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    {t : AddCircle (2 * Real.pi) | rsModSqQCircle k t = c}.Finite := by
  have heq : {t : AddCircle (2 * Real.pi) | rsModSqQCircle k t = c} =
      {t : AddCircle (2 * Real.pi) | rsModSqPCircle k t = (2 : ℝ) ^ (k + 1) - c} := by
    ext t; simp only [Set.mem_ofPred_eq]
    constructor <;> intro ht <;> linarith [rsModSqPCircle_add_rsModSqQCircle k t]
  rw [heq]; exact finite_zeros_rsModSqPCircle hk _

/-- `Set.ncard` lower bound on `AddCircle (2 * Real.pi)` for $P_k$ ($k \ge 1$):
$2^k / 4 + 1 \le \#\{t \in \mathbb{R} / 2\pi\mathbb{Z} : |P_k(e^{it})|^2 = 2^k\}$. -/
theorem theorem_2_1_zeros_ncard_P {k : ℕ} (hk : 1 ≤ k) :
    (2 ^ k : ℝ) / 4 + 1 ≤
      ({t : AddCircle (2 * Real.pi) | rsModSqPCircle k t = 2 ^ k}.ncard : ℝ) := by
  obtain ⟨S, hS, hcard⟩ := theorem_2_1_zeros_P k
  have hle : S.card ≤ {t : AddCircle (2 * Real.pi) | rsModSqPCircle k t = 2 ^ k}.ncard := by
    rw [← Set.ncard_coe_finset S]
    exact Set.ncard_le_ncard (fun t ht ↦ hS t ht) (finite_zeros_rsModSqPCircle hk (2 ^ k))
  exact hcard.trans (Nat.cast_le.mpr hle)

/-- `Set.ncard` lower bound on `AddCircle (2 * Real.pi)` for $Q_k$ ($k \ge 1$):
$2^k / 4 + 1 \le \#\{t \in \mathbb{R} / 2\pi\mathbb{Z} : |Q_k(e^{it})|^2 = 2^k\}$. -/
theorem theorem_2_1_zeros_ncard_Q {k : ℕ} (hk : 1 ≤ k) :
    (2 ^ k : ℝ) / 4 + 1 ≤
      ({t : AddCircle (2 * Real.pi) | rsModSqQCircle k t = 2 ^ k}.ncard : ℝ) := by
  have heq : {t : AddCircle (2 * Real.pi) | rsModSqQCircle k t = 2 ^ k} =
      {t : AddCircle (2 * Real.pi) | rsModSqPCircle k t = 2 ^ k} := by
    ext t; exact (rsModSqPCircle_eq_two_pow_iff_Q k t).symm
  rw [heq]; exact theorem_2_1_zeros_ncard_P hk

/-- `Set.encard` lower bound on `AddCircle (2 * Real.pi)` for $P_k$ (all $k \in \mathbb{N}$):
$2^k + 4 \le 4 \cdot \mathrm{encard}\{t \in \mathbb{R} / 2\pi\mathbb{Z} : |P_k(e^{it})|^2 = 2^k\}$.
-/
theorem theorem_2_1_zeros_encard_P (k : ℕ) :
    ((2 ^ k + 4 : ℕ) : ℕ∞) ≤
      4 * {t : AddCircle (2 * Real.pi) | rsModSqPCircle k t = 2 ^ k}.encard := by
  obtain ⟨S, hS, hcard⟩ := theorem_2_1_zeros_P k
  have hnat : 2 ^ k + 4 ≤ 4 * S.card := by
    have h4 : ((2 ^ k + 4 : ℕ) : ℝ) ≤ ((4 * S.card : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h4
  have henc : (S.card : ℕ∞) ≤
      {t : AddCircle (2 * Real.pi) | rsModSqPCircle k t = 2 ^ k}.encard := by
    rw [← Set.encard_coe_eq_coe_finsetCard S]; exact Set.encard_le_encard fun t ht ↦ hS t ht
  calc
    ((2 ^ k + 4 : ℕ) : ℕ∞) ≤ ((4 * S.card : ℕ) : ℕ∞) := Nat.cast_le.mpr hnat
    _ = 4 * (S.card : ℕ∞) := by push_cast; rfl
    _ ≤ 4 * {t : AddCircle (2 * Real.pi) | rsModSqPCircle k t = 2 ^ k}.encard := by gcongr

/-- `Set.encard` lower bound on `AddCircle (2 * Real.pi)` for $Q_k$ (all $k \in \mathbb{N}$):
$2^k + 4 \le 4 \cdot \mathrm{encard}\{t \in \mathbb{R} / 2\pi\mathbb{Z} : |Q_k(e^{it})|^2 = 2^k\}$.
-/
theorem theorem_2_1_zeros_encard_Q (k : ℕ) :
    ((2 ^ k + 4 : ℕ) : ℕ∞) ≤
      4 * {t : AddCircle (2 * Real.pi) | rsModSqQCircle k t = 2 ^ k}.encard := by
  have heq : {t : AddCircle (2 * Real.pi) | rsModSqQCircle k t = 2 ^ k} =
      {t : AddCircle (2 * Real.pi) | rsModSqPCircle k t = 2 ^ k} := by
    ext t; exact (rsModSqPCircle_eq_two_pow_iff_Q k t).symm
  rw [heq]; exact theorem_2_1_zeros_encard_P k

end DistinctZeros

/-! ### Boundary Counterexamples and Concrete Intended-Domain Witnesses -/

section BoundaryAndWitnesses

/-- For $k < 2$, the dyadic-interval count bound $2^k / 2 + 2 \le \#\text{intervals}$ fails because
there are only $2^k < 2^k / 2 + 2$ dyadic intervals in total. -/
theorem theorem_2_1_intervals_false_of_lt_two {k : ℕ} (hk : k < 2) :
    ¬ ((2 ^ k : ℝ) / 2 + 2 ≤ ((dyadicZeroIntervalsP k).card : ℝ)) := by
  intro hle
  have hcard : (dyadicZeroIntervalsP k).card ≤ 2 ^ k := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_univ (dyadicZeroIntervalsP k)
  have hcardR : ((dyadicZeroIntervalsP k).card : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast hcard
  have hsmall : (2 ^ k : ℝ) ≤ 2 := by interval_cases k <;> norm_num
  linarith

/-- Concrete boundary counterexample at $k = 1$: the dyadic-interval count bound $2^1 / 2 + 2 = 3$
cannot hold among only $2^1 = 2$ dyadic intervals. -/
theorem not_theorem_2_1_intervals_one :
    ¬ ((2 ^ 1 : ℝ) / 2 + 2 ≤ ((dyadicZeroIntervalsP 1).card : ℝ)) :=
  theorem_2_1_intervals_false_of_lt_two (by decide : 1 < 2)

/-- Concrete intended-domain witness at $k = 2$: the four points $0, \pi/2, \pi, 3\pi/2$ are
distinct zeros of $|P_2(e^{it})|^2 = 4$ in $[0, 2\pi)$. -/
theorem witness_zeros_rsModSqP_two :
    ({0, Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Finset ℝ).card = 4 ∧
      ∀ t ∈ ({0, Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Finset ℝ),
        t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ rsModSqP 2 t = 4 := by
  have hpi := Real.pi_pos
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
        exact ⟨by linarith, by linarith, by linarith⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
        exact ⟨by linarith, by linarith⟩),
      Finset.card_pair (by linarith)]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨⟨le_rfl, Real.two_pi_pos⟩, by rw [rsModSqP_two, mul_zero, Real.cos_zero]; ring⟩
    · exact ⟨⟨by linarith, by linarith⟩, by
        rw [rsModSqP_two, Real.cos_pi_div_two,
          show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
          Real.cos_add_pi, Real.cos_pi_div_two]; ring⟩
    · exact ⟨⟨by linarith, by linarith⟩, by
        rw [rsModSqP_two, Real.cos_pi, show 3 * Real.pi = Real.pi + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_pi]; ring⟩
    · exact ⟨⟨by linarith, by linarith⟩, by
        rw [rsModSqP_two, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
          Real.cos_add_pi, Real.cos_pi_div_two,
          show 3 * (Real.pi / 2 + Real.pi) = (Real.pi / 2 + 2 * Real.pi) + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_pi_div_two]; ring⟩

end BoundaryAndWitnesses

end Papers.arxiv_1802_02906
