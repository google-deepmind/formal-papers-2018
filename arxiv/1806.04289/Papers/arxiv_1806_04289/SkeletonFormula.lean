module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Anton
Dochtermann and Westin King, "Trees, parking functions, and standard monomials of skeleton ideals",
arXiv:1806.04289 (v4), https://arxiv.org/abs/1806.04289. Original paper copyright (c) 2018-2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1806_04289.MainTheorem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Enumeration Formula for `k`-Skeleton Ideals and `u_{n, k}`-Parking Functions

This module formalizes Corollary 2.2 and the `k = n - 2` reduction in Corollary 3.9 of Dochtermann
and King (`arXiv:1806.04289v4`):

1. **Corollary 2.2 (`|stan_n^k|` and `|PF(u_{n, k})|`)**: for `1 ≤ n` and `k < n`, the number of
   standard monomials of `skeletonParkingIdeal R n k` (and `Module.finrank K (S ⧸ M_n^{(k)})` and
   `Nat.card {a // IsVectorParkingFunction (skeletonWeightVector n k) a}`) equals
   `∑ j ∈ Finset.range (k + 1), n.choose j * takacsForestCount (k + 1) (k + 1 - j) *`
   `(n - k) ^ (n - j)`, or over `ℚ`:
   `∑ j ∈ Finset.range (k + 1), (n.choose j : ℚ) * ((k + 1 : ℚ) - j) *`
   `(k + 1 : ℚ) ^ ((j : ℤ) - 1) * ((n - k : ℕ) : ℚ) ^ (n - j)`.
2. **Specialization at `k = n - 2` (Corollary 3.9)**: combining Corollary 2.2 with
   `natCard_standardMonomialExponents_codimOneSkeletonIdeal` yields
   `∑ j ∈ Finset.range (n - 2 + 1), n.choose j * takacsForestCount (n - 1) (n - 1 - j) *`
   `2 ^ (n - j) = (n + 1)^(n - 1) + (n - 1)^(n - 1)` for all `n ≥ 2` (and its `ℚ` form).

## Main declarations

- `natCard_standardMonomialExponents_skeletonParkingIdeal`,
  `natCard_standardMonomialExponents_skeletonParkingIdeal_cast_rat`,
  `finrank_quotient_skeletonParkingIdeal`: Corollary 2.2 for standard monomials and quotient
  dimension of `M_n^{(k)}`.
- `natCard_vectorParking_skeletonWeightVector`,
  `natCard_vectorParking_skeletonWeightVector_cast_rat`: Corollary 2.2 for `PF(u_{n, k})`.
- `sum_yan_skeleton_sub_two_eq`, `sum_yan_skeleton_sub_two_cast_rat`: `k = n - 2` reduction to
  `(n + 1)^(n - 1) + (n - 1)^(n - 1)` (Corollary 3.9).

## Source correspondence

- `Parking.tex` (arXiv:1806.04289v4):
  - Section 2, Corollary 2.2 (`|stan_n^k|` / `|PF(u_{n, k})|`):
    `natCard_standardMonomialExponents_skeletonParkingIdeal`,
    `natCard_standardMonomialExponents_skeletonParkingIdeal_cast_rat`,
    `finrank_quotient_skeletonParkingIdeal`, `natCard_vectorParking_skeletonWeightVector`,
    `natCard_vectorParking_skeletonWeightVector_cast_rat`.
  - Section 3.2, Corollary 3.9 (`k = n - 2` specialization):
    `sum_yan_skeleton_sub_two_eq`, `sum_yan_skeleton_sub_two_cast_rat`.
-/

public section

namespace Papers.arxiv_1806_04289

section TailSection

open Combinatorics

/-! ### 1. Circular-Shift Enumeration of Bounded-Tail Sequences -/

private def IsGoodTail {k j : ℕ} (d : Fin j → Fin (k + 1)) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ k + 1 →
    (Finset.univ.filter fun i : Fin j ↦ k + 1 - r ≤ (d i).1).card < r

private instance instDecidableIsGoodTail {k j : ℕ} (d : Fin j → Fin (k + 1)) :
    Decidable (IsGoodTail d) := by
  unfold IsGoodTail
  infer_instance

private def IsGoodTailZMod {k j : ℕ} (y : Fin j → ZMod (k + 1)) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ k + 1 →
    (Finset.univ.filter fun i : Fin j ↦ k + 1 - r ≤ (y i).val).card < r

private instance instDecidableIsGoodTailZMod {k j : ℕ} (y : Fin j → ZMod (k + 1)) :
    Decidable (IsGoodTailZMod y) := by
  unfold IsGoodTailZMod
  infer_instance

private lemma mod_inj_on_Ico_tail {a d M : ℕ} (hd : d ≤ M) {r₁ r₂ : ℕ}
    (hr₁ : r₁ ∈ Finset.Ico a (a + d)) (hr₂ : r₂ ∈ Finset.Ico a (a + d))
    (hmod : r₁ % M = r₂ % M) : r₁ = r₂ := by
  have h1 := Finset.mem_Ico.mp hr₁
  have h2 := Finset.mem_Ico.mp hr₂
  have h1' : r₁ = M * (r₁ / M) + r₁ % M := (Nat.div_add_mod r₁ M).symm
  have h2' : r₂ = M * (r₂ / M) + r₂ % M := (Nat.div_add_mod r₂ M).symm
  have hq : r₁ / M = r₂ / M := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : M * (r₁ / M) + M ≤ M * (r₂ / M) := by
        simpa [Nat.mul_succ] using Nat.mul_le_mul_left M hlt
      omega
    · have hmul : M * (r₂ / M) + M ≤ M * (r₁ / M) := by
        simpa [Nat.mul_succ] using Nat.mul_le_mul_left M hgt
      omega
  rw [h1', h2', hq, hmod]

private lemma card_goodTailZMod_shift_eq {k j : ℕ} (hjk : j ≤ k) (y : Fin j → ZMod (k + 1)) :
    (Finset.univ.filter fun c : ZMod (k + 1) ↦ IsGoodTailZMod fun i ↦ y i + c).card =
      k + 1 - j := by
  classical
  let M := k + 1
  let s := M - j
  have hs_def : s = M - j := by rfl
  have hM_pos : 0 < M := by omega
  have hs_pos : 1 ≤ s := by omega
  let diff : ℕ → ℤ := fun r ↦
    1 - ((Finset.univ.filter fun i : Fin j ↦ (y i).val = r % M).card : ℤ)
  let g : ℕ → ℤ := fun t ↦ ∑ r ∈ Finset.range t, diff r
  have hstep_le : ∀ b : ℕ, g (b + 1) ≤ g b + 1 := fun b ↦ by
    rw [show g (b + 1) = g b + diff b from Finset.sum_range_succ diff b]
    have hnonneg : (0 : ℤ) ≤
        ((Finset.univ.filter fun i : Fin j ↦ (y i).val = b % M).card : ℤ) := Int.natCast_nonneg _
    dsimp only [diff]
    omega
  have hperiod : ∀ t : ℕ, g (t + M) = g t + (s : ℤ) := fun t ↦ by
    have hsplit : g (t + M) = g t + ∑ r ∈ Finset.Ico t (t + M), diff r := by
      simp only [g, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right t M)]
    rw [hsplit]
    have hmod_bij :
        ∑ r ∈ Finset.Ico t (t + M),
            ((Finset.univ.filter fun i : Fin j ↦ (y i).val = r % M).card : ℤ) =
          ∑ r ∈ Finset.range M,
            ((Finset.univ.filter fun i : Fin j ↦ (y i).val = r).card : ℤ) := by
      refine Finset.sum_bij (fun r _ ↦ r % M)
        (fun r _ ↦ Finset.mem_range.mpr (Nat.mod_lt r hM_pos))
        (fun r₁ hr₁ r₂ hr₂ hmod ↦ mod_inj_on_Ico_tail le_rfl hr₁ hr₂ hmod)
        (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
      have hrlt : r < M := Finset.mem_range.mp hr
      have htm : t % M < M := Nat.mod_lt t hM_pos
      refine ⟨t + (r + M - t % M) % M,
        Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hM_pos) t⟩, ?_⟩
      calc (t + (r + M - t % M) % M) % M
          = (t % M + (r + M - t % M) % M) % M := by rw [Nat.add_mod, Nat.mod_mod]
        _ = (t % M + (r + M - t % M)) % M := Nat.add_mod_mod _ _ _
        _ = (r + M) % M := by rw [show t % M + (r + M - t % M) = r + M by omega]
        _ = r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hrlt]
    have htot : ∑ r ∈ Finset.range M,
        (Finset.univ.filter fun i : Fin j ↦ (y i).val = r).card = j := by
      rw [← Finset.card_biUnion]
      · have huniv : (Finset.range M).biUnion
            (fun r ↦ Finset.univ.filter fun i : Fin j ↦ (y i).val = r) = Finset.univ := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          exact ⟨(y i).val, ZMod.val_lt (y i), rfl⟩
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      · intro r₁ _ r₂ _ hne
        exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
          hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
    have hsum_diff : ∑ r ∈ Finset.Ico t (t + M), diff r = (s : ℤ) := by
      simp only [diff, Finset.sum_sub_distrib, hmod_bij, Finset.sum_const, Nat.card_Ico,
        Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
      have htotZ : (∑ r ∈ Finset.range M,
          ((Finset.univ.filter fun i : Fin j ↦ (y i).val = r).card : ℤ)) = j := by
        exact_mod_cast htot
      rw [htotZ, hs_def, Nat.cast_sub (by omega)]
    rw [hsum_diff]
  have hdiff : ∀ (a d : ℕ), 1 ≤ d → d ≤ M →
      g (a + M) - g (a + M - d) =
        (d : ℤ) - ((Finset.univ.filter fun i : Fin j ↦
          M - d ≤ (y i + -(a : ZMod M)).val).card : ℤ) := by
    intro a d hd1 hdM
    have hsplit : g (a + M) - g (a + M - d) = ∑ r ∈ Finset.Ico (a + M - d) (a + M), diff r := by
      have h := Finset.sum_range_add_sum_Ico diff (show a + M - d ≤ a + M by omega)
      have hsum_eq : g (a + M) = g (a + M - d) + ∑ r ∈ Finset.Ico (a + M - d) (a + M), diff r := by
        simpa [g, Nat.sub_add_cancel (show d ≤ a + M by omega)] using h.symm
      omega
    rw [hsplit]
    simp only [diff, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
      show a + M - (a + M - d) = d by omega, nsmul_eq_mul, mul_one]
    congr 2
    norm_cast
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, ⟨har, hrad⟩, hir⟩
        have hcast : y i = (r : ZMod M) := by
          rw [← ZMod.natCast_zmod_val (y i), hir, ZMod.natCast_mod]
        have hsub : y i + -(a : ZMod M) = ((r - a : ℕ) : ZMod M) := by
          rw [hcast, ← sub_eq_add_neg, Nat.cast_sub (by omega)]
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]
        omega
      · intro hge
        let t := (y i + -(a : ZMod M)).val
        have ht_lt : t < M := ZMod.val_lt _
        refine ⟨a + t, ⟨by omega, by omega⟩, ?_⟩
        have hcast : ((a + t : ℕ) : ZMod M) = y i := by
          push_cast; simp [t]
        rw [← hcast, ZMod.val_natCast]
    · intro r₁ hr₁ r₂ hr₂ hne
      have hIco : Finset.Ico (a + M - d) (a + M) = Finset.Ico (a + M - d) ((a + M - d) + d) := by
        congr 1; omega
      rw [hIco] at hr₁ hr₂
      exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
        hne (mod_inj_on_Ico_tail hdM hr₁ hr₂
          ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2))
  have hgood_iff : ∀ a : ℕ,
      IsGoodTailZMod (fun i ↦ y i + -(a : ZMod M)) ↔ ∀ u < a + M, g u < g (a + M) := by
    intro a
    constructor
    · intro hgood u hu
      have hwin : ∀ u', u' < a + M → a ≤ u' → g u' < g (a + M) := by
        intro u' hu1 hu2
        set d := a + M - u' with hd_def
        have hd1 : 1 ≤ d := by omega
        have hdM : d ≤ M := by omega
        have h1 := hgood d hd1 hdM
        have h2 := hdiff a d hd1 hdM
        have hu_eq : a + M - d = u' := by omega
        rw [hu_eq] at h2
        change
            (Finset.univ.filter fun i : Fin j ↦ M - d ≤ (y i + -(a : ZMod M)).val).card < d at h1
        omega
      have hdescent : ∀ q w : ℕ, w < a + M → a ≤ q * M + w →
          ∃ u', a ≤ u' ∧ u' < a + M ∧ g w ≤ g u' := by
        intro q
        induction q with
        | zero =>
          intro w hw hge
          exact ⟨w, by omega, hw, le_rfl⟩
        | succ q ih =>
          intro w hw hge
          by_cases hwa : a ≤ w
          · exact ⟨w, hwa, hw, le_rfl⟩
          · have hwM : w + M < a + M := by omega
            have hge' : a ≤ q * M + (w + M) := by
              have : (q + 1) * M + w = q * M + (w + M) := by ring
              omega
            obtain ⟨u', hu1, hu2, hgu⟩ := ih (w + M) hwM hge'
            have hper : g w < g (w + M) := by rw [hperiod w]; omega
            exact ⟨u', hu1, hu2, le_of_lt (hper.trans_le hgu)⟩
      obtain ⟨u', hu1, hu2, hgu⟩ := hdescent a u hu (by
        have hMul : a ≤ a * M := Nat.le_mul_of_pos_right a hM_pos
        omega)
      exact hgu.trans_lt (hwin u' hu2 hu1)
    · intro hmax r hr1 hrM
      have h1 := hmax (a + M - r) (by omega)
      have h2 := hdiff a r hr1 hrM
      change (Finset.univ.filter fun i : Fin j ↦ M - r ≤ (y i + -(a : ZMod M)).val).card < r
      omega
  have hne_range : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.mpr hM_pos⟩
  let L : ℤ := ((Finset.range M).image g).max' (hne_range.image g)
  have hL_mem : L ∈ (Finset.range M).image g := Finset.max'_mem _ _
  have hL_ge : ∀ t < M, g t ≤ L := fun t ht ↦
    Finset.le_max' _ _ (Finset.mem_image_of_mem g (Finset.mem_range.mpr ht))
  obtain ⟨t₀, ht₀_mem, ht₀_val⟩ := Finset.mem_image.mp hL_mem
  have ht₀_lt : t₀ < M := Finset.mem_range.mp ht₀_mem
  have hval_bij :
      ((Finset.univ : Finset (Fin M)).filter fun a : Fin M ↦
          IsGoodTailZMod (fun i ↦ y i + -((a.1 : ℕ) : ZMod M))).card =
        (Finset.Icc (L + 1) (L + (s : ℤ))).card := by
    refine Finset.card_bij (fun a _ ↦ g (a.1 + M))
      (fun a ha ↦ ?_)
      (fun a₁ ha₁ a₂ ha₂ _ ↦ ?_)
      (fun v hv ↦ ?_)
    · have hmax := (hgood_iff a.1).mp (Finset.mem_filter.mp ha).2
      have h1 : L < g (a.1 + M) := ht₀_val ▸ hmax t₀ (by omega)
      have h2 : g (a.1 + M) ≤ L + (s : ℤ) := by
        rw [hperiod a.1]
        linarith [hL_ge a.1 a.2]
      exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    · have h1 := (hgood_iff a₁.1).mp (Finset.mem_filter.mp ha₁).2
      have h2 := (hgood_iff a₂.1).mp (Finset.mem_filter.mp ha₂).2
      rcases lt_trichotomy a₁.1 a₂.1 with hlt | heq' | hgt
      · exfalso; have := h2 (a₁.1 + M) (by omega); omega
      · exact Fin.ext heq'
      · exfalso; have := h1 (a₂.1 + M) (by omega); omega
    · obtain ⟨hv1, hv2⟩ := Finset.mem_Icc.mp hv
      have hex : ∃ b : ℕ, v ≤ g b := ⟨t₀ + M, by rw [hperiod t₀, ht₀_val]; exact hv2⟩
      let b₀ := Nat.find hex
      have hb₀_ge : v ≤ g b₀ := Nat.find_spec hex
      have hb₀_lt_prev : ∀ u < b₀, g u < v := fun u hu ↦ by
        by_contra hnot
        exact Nat.find_min hex hu (not_lt.mp hnot)
      have hb₀_geM : M ≤ b₀ := by
        by_contra hlt
        push Not at hlt
        have := hL_ge b₀ hlt
        omega
      have hb₀_le_top : b₀ ≤ t₀ + M := Nat.find_min' hex (by rw [hperiod t₀, ht₀_val]; exact hv2)
      have hb₀_pos : 0 < b₀ := by omega
      have hb₀_eq : g b₀ = v := by
        have h1 := hb₀_lt_prev (b₀ - 1) (by omega)
        have h2 := hstep_le (b₀ - 1)
        rw [show (b₀ - 1) + 1 = b₀ by omega] at h2
        omega
      let a : Fin M := ⟨b₀ - M, by omega⟩
      have ha_eq : a.1 + M = b₀ := by dsimp [a]; omega
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgood_iff a.1).mpr fun u hu ↦ ?_⟩, ?_⟩
      · rw [ha_eq] at hu ⊢
        exact (hb₀_lt_prev u hu).trans_le hb₀_ge
      · rw [ha_eq, hb₀_eq]
  have hIcc_card : (Finset.Icc (L + 1) (L + (s : ℤ))).card = s := by
    rw [Int.card_Icc]
    omega
  rw [hIcc_card] at hval_bij
  change ((Finset.univ : Finset (Fin M)).filter fun a : Fin M ↦
      IsGoodTailZMod (fun i ↦ y i + -((a.1 : ℕ) : ZMod M))).card = k + 1 - j at hval_bij
  rw [← hval_bij]
  let φ : ZMod (k + 1) → Fin M := fun c ↦ ⟨(-c).val, ZMod.val_lt (-c)⟩
  refine Finset.card_bij (fun c _ ↦ φ c) (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ ?_) (fun a ha ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    change IsGoodTailZMod (fun i ↦ y i + -(((-c).val : ℕ) : ZMod (k + 1)))
    rw [ZMod.natCast_zmod_val (-c), neg_neg]
    exact hc
  · have hv : (-c₁).val = (-c₂).val := congrArg Fin.val h
    exact neg_injective
      (by rw [← ZMod.natCast_zmod_val (-c₁), ← ZMod.natCast_zmod_val (-c₂), hv])
  · refine ⟨-((a.1 : ℕ) : ZMod (k + 1)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (Finset.mem_filter.mp ha).2
    · apply Fin.ext
      change (- -((a.1 : ℕ) : ZMod (k + 1))).val = a.1
      rw [neg_neg, ZMod.val_natCast_of_lt a.2]

private lemma card_goodTail_eq_takacsForestCount {k j : ℕ} (hjk : j ≤ k) :
    (Finset.univ.filter fun d : Fin j → Fin (k + 1) ↦ IsGoodTail d).card =
      takacsForestCount (k + 1) (k + 1 - j) := by
  classical
  set M := k + 1 with hM_def
  set s := M - j with hs_def
  have hM_pos : 0 < M := by omega
  have hs1 : 1 ≤ s := by omega
  have hsM : s ≤ M := by omega
  let eZ : (Fin j → Fin M) ≃ (Fin j → ZMod M) :=
    { toFun := fun d i ↦ ((d i).1 : ZMod M)
      invFun := fun y i ↦ ⟨(y i).val, ZMod.val_lt (y i)⟩
      left_inv := fun d ↦ funext fun i ↦ Fin.ext (ZMod.val_natCast_of_lt (d i).2)
      right_inv := fun y ↦ funext fun i ↦ ZMod.natCast_zmod_val (y i) }
  have hgood_eZ : ∀ y : Fin j → ZMod M, IsGoodTailZMod y ↔ IsGoodTail (eZ.symm y) :=
    fun _ ↦ Iff.rfl
  have hcard_zmod :
      (Finset.univ.filter fun d : Fin j → Fin M ↦ IsGoodTail d).card =
        (Finset.univ.filter fun y : Fin j → ZMod M ↦ IsGoodTailZMod y).card := by
    refine Finset.card_bij (fun d _ ↦ eZ d)
      (fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hgood_eZ, eZ.symm_apply_apply]; exact (Finset.mem_filter.mp hd).2⟩)
      (fun _ _ _ _ h ↦ eZ.injective h)
      (fun y hy ↦ ⟨eZ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hgood_eZ y).mp (Finset.mem_filter.mp hy).2⟩, eZ.apply_symm_apply y⟩)
  rw [hcard_zmod]
  let P := (Finset.univ : Finset ((Fin j → ZMod M) × ZMod M)).filter
    fun p ↦ IsGoodTailZMod fun i ↦ p.1 i + p.2
  have hway1 : P.card = M ^ j * s := by
    have hpart : P = (Finset.univ : Finset (Fin j → ZMod M)).biUnion fun y ↦
        ((Finset.univ : Finset (ZMod M)).filter fun c ↦ IsGoodTailZMod fun i ↦ y i + c).map
          ⟨fun c ↦ (y, c), fun _ _ h ↦ congrArg Prod.snd h⟩ := by
      ext ⟨y, c⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · intro h
        exact ⟨y, c, h, rfl⟩
      · rintro ⟨y', c', h', heq⟩
        have hy_eq : y' = y := congrArg Prod.fst heq
        have hc_eq : c' = c := congrArg Prod.snd heq
        subst hy_eq hc_eq
        exact h'
    have hdisj : Set.PairwiseDisjoint
        ((Finset.univ : Finset (Fin j → ZMod M)) : Set (Fin j → ZMod M))
        (fun y ↦ ((Finset.univ : Finset (ZMod M)).filter fun c ↦
          IsGoodTailZMod fun i ↦ y i + c).map
            ⟨fun c ↦ (y, c), fun _ _ h ↦ congrArg Prod.snd h⟩) := by
      intro y₁ _ y₂ _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        rcases Finset.mem_map.mp h1 with ⟨c₁, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨c₂, _, h2'⟩
        exact hne (congrArg Prod.fst h2').symm
    rw [hpart, Finset.card_biUnion hdisj]
    have hfib : ∀ y ∈ (Finset.univ : Finset (Fin j → ZMod M)),
        (((Finset.univ : Finset (ZMod M)).filter fun c ↦ IsGoodTailZMod fun i ↦ y i + c).map
          ⟨fun c ↦ (y, c), fun _ _ h ↦ congrArg Prod.snd h⟩).card = s := fun y _ ↦ by
      rw [Finset.card_map]
      exact card_goodTailZMod_shift_eq hjk y
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card, smul_eq_mul]
  have hway2 :
      P.card = M * (Finset.univ.filter fun y : Fin j → ZMod M ↦ IsGoodTailZMod y).card := by
    let emb (c : ZMod M) : (Fin j → ZMod M) ↪ (Fin j → ZMod M) × ZMod M :=
      ⟨fun z ↦ (fun i ↦ z i - c, c), fun _ _ h ↦
        funext fun i ↦ sub_left_inj.mp (congrFun (congrArg Prod.fst h) i)⟩
    have hpart : P = (Finset.univ : Finset (ZMod M)).biUnion fun c ↦
        ((Finset.univ : Finset (Fin j → ZMod M)).filter fun z ↦ IsGoodTailZMod z).map (emb c) := by
      ext ⟨y, c⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · intro h
        refine ⟨c, fun i ↦ y i + c, h, Prod.ext (funext fun i ↦ ?_) rfl⟩
        change y i + c - c = y i
        ring
      · rintro ⟨c', z, hz, heq⟩
        have hc_eq : c' = c := congrArg Prod.snd heq
        subst hc_eq
        have hy_eq : (fun i ↦ z i - c') = y := congrArg Prod.fst heq
        rw [← hy_eq]
        simpa [sub_add_cancel] using hz
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (ZMod M)) : Set (ZMod M))
        (fun c ↦ ((Finset.univ : Finset (Fin j → ZMod M)).filter fun z ↦
          IsGoodTailZMod z).map (emb c)) := by
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        rcases Finset.mem_map.mp h1 with ⟨z₁, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨z₂, _, h2'⟩
        exact hne (congrArg Prod.snd h2').symm
    rw [hpart, Finset.card_biUnion hdisj]
    have hfib : ∀ c ∈ (Finset.univ : Finset (ZMod M)),
        (((Finset.univ : Finset (Fin j → ZMod M)).filter fun z ↦ IsGoodTailZMod z).map
          (emb c)).card =
          (Finset.univ.filter fun z : Fin j → ZMod M ↦ IsGoodTailZMod z).card := fun c _ ↦
      Finset.card_map _
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have hmul_eq : M * (Finset.univ.filter fun y : Fin j → ZMod M ↦ IsGoodTailZMod y).card =
      M * takacsForestCount M s := by
    rw [← hway2, hway1, mul_comm, mul_takacsForestCount hs1 hsM]
    have hsub : M - s = j := by omega
    rw [hsub]
  exact Nat.eq_of_mul_eq_mul_left hM_pos hmul_eq

end TailSection

section MvPolynomialSection

open MvPolynomial

/-! ### 2. Yan's Enumeration Formula for `M_n^{(k)}` and `PF(u_{n, k})` -/

/-- For `1 ≤ n` and `k < n`, the number of standard monomials of the `k`-skeleton ideal
`skeletonParkingIdeal R n k` equals
`∑ j ∈ Finset.range (k + 1), n.choose j * takacsForestCount (k + 1) (k + 1 - j) * (n - k)^(n - j)`.
-/
theorem natCard_standardMonomialExponents_skeletonParkingIdeal {R : Type*} [CommSemiring R]
    [Nontrivial R] {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    Nat.card (standardMonomialExponents (skeletonParkingIdeal R n k)) =
      ∑ j ∈ Finset.range (k + 1),
        n.choose j * takacsForestCount (k + 1) (k + 1 - j) * (n - k) ^ (n - j) := by
  classical
  let SFin : Finset (Fin n → Fin n) := Finset.univ.filter fun x ↦
    ∀ r : ℕ, 1 ≤ r → r ≤ k + 1 →
      (Finset.univ.filter fun i : Fin n ↦ n - r + 1 ≤ (x i).1).card < r
  have hcard_eq :
      Nat.card (standardMonomialExponents (skeletonParkingIdeal R n k)) = SFin.card := by
    let e : standardMonomialExponents (skeletonParkingIdeal R n k) ≃ ↥SFin :=
      { toFun := fun α ↦
          ⟨fun i ↦ ⟨α.1 i, apply_lt_of_mem_standardMonomialExponents_skeletonParkingIdeal α.2 i⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              mem_standardMonomialExponents_skeletonParkingIdeal_iff_card.mp α.2⟩⟩
        invFun := fun x ↦
          ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (x.1 i).1),
            mem_standardMonomialExponents_skeletonParkingIdeal_iff_card.mpr
              (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun α ↦ Subtype.ext (Finsupp.ext fun _ ↦ rfl)
        right_inv := fun x ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard_eq]
  let highSet (x : Fin n → Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ n - k ≤ (x i).1
  have hhigh_le : ∀ x ∈ SFin, (highSet x).card ≤ k := by
    intro x hx
    have hr := (Finset.mem_filter.mp hx).2 (k + 1) (by omega) le_rfl
    have hsub : n - (k + 1) + 1 = n - k := by omega
    rw [hsub] at hr
    change (highSet x).card < k + 1 at hr
    omega
  let JSet : Finset (Finset (Fin n)) := Finset.univ.filter fun J : Finset (Fin n) ↦ J.card ≤ k
  have hpart : SFin = JSet.biUnion fun J ↦ SFin.filter fun x ↦ highSet x = J := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, JSet, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨highSet x, hhigh_le x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hdisj : Set.PairwiseDisjoint (JSet : Set (Finset (Fin n)))
      (fun J ↦ SFin.filter fun x ↦ highSet x = J) := by
    intro J₁ _ J₂ _ hne
    exact Finset.disjoint_left.mpr fun x h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart, Finset.card_biUnion hdisj]
  have hfiber : ∀ J ∈ JSet,
      (SFin.filter fun x ↦ highSet x = J).card =
        takacsForestCount (k + 1) (k + 1 - J.card) * (n - k) ^ (n - J.card) := by
    intro J hJ
    have hJk : J.card ≤ k := (Finset.mem_filter.mp hJ).2
    let eJ : Fin J.card ≃ ↥J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
    let GoodTail := Finset.univ.filter fun d : Fin J.card → Fin (k + 1) ↦
      IsGoodTail d
    let LowMap := {i : Fin n // i ∉ J} → Fin (n - k)
    have hcard_prod : (GoodTail.card * Fintype.card LowMap) =
        takacsForestCount (k + 1) (k + 1 - J.card) * (n - k) ^ (n - J.card) := by
      rw [card_goodTail_eq_takacsForestCount hJk]
      congr 1
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_fin]
    let xMap (d : Fin J.card → Fin (k + 1)) (g : LowMap) : Fin n → Fin n :=
      fun i ↦
        if hi : i ∈ J then
          ⟨min (n - 1) (n - k + (d (eJ.symm ⟨i, hi⟩)).1), by omega⟩
        else
          ⟨(g ⟨i, hi⟩).1, by have := (g ⟨i, hi⟩).2; omega⟩
    have hxMap_val : ∀ (d : Fin J.card → Fin (k + 1)) (hd : d ∈ GoodTail) (g : LowMap)
        (i : Fin n),
        (xMap d g i).1 =
          if hi : i ∈ J then n - k + (d (eJ.symm ⟨i, hi⟩)).1 else (g ⟨i, hi⟩).1 := by
      intro d hd g i
      dsimp only [xMap]
      split_ifs with hi
      · have hr1 := (Finset.mem_filter.mp hd).2 1 le_rfl (by omega)
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub] at hr1
        have hcard_z : (Finset.univ.filter fun a : Fin J.card ↦ k ≤ (d a).1).card = 0 := by omega
        have hemp := Finset.card_eq_zero.mp hcard_z
        have hd_lt : (d (eJ.symm ⟨i, hi⟩)).1 < k := by
          by_contra hge
          have hmem : eJ.symm ⟨i, hi⟩ ∈ Finset.univ.filter fun a : Fin J.card ↦ k ≤ (d a).1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty _ hmem
        change min (n - 1) (n - k + (d (eJ.symm ⟨i, hi⟩)).1) =
          n - k + (d (eJ.symm ⟨i, hi⟩)).1
        omega
      · rfl
    have hbij : ↥GoodTail × LowMap ≃ ↥(SFin.filter fun x ↦ highSet x = J) :=
      { toFun := fun ⟨⟨d, hd⟩, g⟩ ↦
          ⟨xMap d g, by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr1 hrk ↦ ?_⟩, ?_⟩
            · by_cases hr_top : r = k + 1
              · subst hr_top
                have hfilt :
                    (Finset.univ.filter fun i : Fin n ↦
                        n - (k + 1) + 1 ≤ (xMap d g i).1) = J := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hxMap_val d hd g i]
                  split_ifs with hi
                  · simp only [hi, iff_true]; omega
                  · have := (g ⟨i, hi⟩).2
                    simp only [hi, iff_false]; omega
                rw [hfilt]
                omega
              · have hbij_r :
                    (Finset.univ.filter fun i : Fin n ↦
                        n - r + 1 ≤ (xMap d g i).1).card =
                      (Finset.univ.filter fun a : Fin J.card ↦
                        k + 1 - r ≤ (d a).1).card := by
                  refine Finset.card_bij
                    (fun i hi ↦
                      eJ.symm ⟨i, by
                        have hle := (Finset.mem_filter.mp hi).2
                        rw [hxMap_val d hd g i] at hle
                        by_contra hnot
                        rw [dite_eq_right hnot] at hle
                        have := (g ⟨i, hnot⟩).2
                        omega⟩)
                    (fun i hi ↦ ?_)
                    (fun i₁ hi₁ i₂ hi₂ heq ↦ congrArg Subtype.val (eJ.symm.injective heq))
                    (fun a ha ↦ ?_)
                  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                    rw [hxMap_val d hd g i] at hi
                    split_ifs at hi with hmem
                    · omega
                    · have := (g ⟨i, hmem⟩).2; omega
                  · refine ⟨(eJ a).1, ?_, by simp⟩
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
                    rw [hxMap_val d hd g (eJ a).1, dite_eq_left (eJ a).2]
                    have heq_a : eJ.symm ⟨(eJ a).1, (eJ a).2⟩ = a := eJ.symm_apply_apply a
                    rw [heq_a]
                    omega
                rw [hbij_r]
                exact (Finset.mem_filter.mp hd).2 r hr1 (by omega)
            · ext i
              simp only [highSet, Finset.mem_filter, Finset.mem_univ, true_and, hxMap_val d hd g i]
              split_ifs with hi
              · simp only [hi, iff_true]; omega
              · have := (g ⟨i, hi⟩).2
                simp only [hi, iff_false]; omega⟩
        invFun := fun ⟨x, hx⟩ ↦
          let hx' := Finset.mem_filter.mp hx
          let hxS := (Finset.mem_filter.mp hx'.1).2
          let hhigh := hx'.2
          ⟨⟨fun a ↦ ⟨(x (eJ a).1).1 - (n - k), by
              have := (x (eJ a).1).2
              have haJ : (eJ a).1 ∈ highSet x := hhigh.symm ▸ (eJ a).2
              have ha_ge : n - k ≤ (x (eJ a).1).1 := (Finset.mem_filter.mp haJ).2
              omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr1 hrk ↦ ?_⟩⟩,
            fun i ↦ ⟨(x i.1).1, by
              by_contra hge
              have hiJ : i.1 ∈ highSet x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
              rw [hhigh] at hiJ
              exact i.2 hiJ⟩⟩
        left_inv := fun ⟨⟨d, hd⟩, g⟩ ↦ by
          refine Prod.ext (Subtype.ext (funext fun a ↦ Fin.ext ?_)) (funext fun i ↦ Fin.ext ?_)
          · change (xMap d g (eJ a).1).1 - (n - k) = (d a).1
            rw [hxMap_val d hd g (eJ a).1, dite_eq_left (eJ a).2]
            have heq_a : eJ.symm ⟨(eJ a).1, (eJ a).2⟩ = a := eJ.symm_apply_apply a
            rw [heq_a]
            omega
          · change (xMap d g i.1).1 = (g i).1
            rw [hxMap_val d hd g i.1, dite_eq_right i.2]
        right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| funext fun i ↦ Fin.ext <| by
          have hhigh := (Finset.mem_filter.mp hx).2
          dsimp only [xMap]
          by_cases hi : i ∈ J
          · have hiJ : i ∈ highSet x := hhigh.symm ▸ hi
            have hge := (Finset.mem_filter.mp hiJ).2
            have hlt := (x i).2
            simp only [dite_eq_left hi, Equiv.apply_symm_apply]
            omega
          · simp only [dite_eq_right hi] }
    · rw [← hcard_prod, ← Fintype.card_coe GoodTail, ← Fintype.card_prod,
        ← Nat.card_eq_fintype_card, Nat.card_congr hbij, Nat.card_eq_fintype_card,
        Fintype.card_coe]
    · by_cases hr_top : r = k + 1
      · subst hr_top
        calc (Finset.univ.filter fun a : Fin J.card ↦ k + 1 - (k + 1) ≤ _).card
            ≤ (Finset.univ : Finset (Fin J.card)).card := Finset.card_le_univ _
          _ = J.card := Fintype.card_fin _
          _ < k + 1 := by omega
      · by_cases hr1' : r = 1
        · subst hr1'
          have hemp : (Finset.univ.filter fun a : Fin J.card ↦
              k + 1 - 1 ≤ (x (eJ a).1).1 - (n - k)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro a ha
            have hle := (Finset.mem_filter.mp ha).2
            have hlt := (x (eJ a).1).2
            omega
          rw [hemp]
          omega
        · have hbij_r :
              (Finset.univ.filter fun a : Fin J.card ↦
                  k + 1 - r ≤ (x (eJ a).1).1 - (n - k)).card =
                (Finset.univ.filter fun i : Fin n ↦ n - r + 1 ≤ (x i).1).card := by
            refine Finset.card_bij (fun a _ ↦ (eJ a).1)
              (fun a ha ↦ ?_)
              (fun a₁ _ a₂ _ heq ↦ eJ.injective (Subtype.ext heq))
              (fun i hi ↦ ?_)
            · have hle := (Finset.mem_filter.mp ha).2
              have haJ : (eJ a).1 ∈ highSet x := hhigh.symm ▸ (eJ a).2
              have ha_ge := (Finset.mem_filter.mp haJ).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            · have hle := (Finset.mem_filter.mp hi).2
              have hiJ : i ∈ J := by
                rw [← hhigh]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
              refine ⟨eJ.symm ⟨i, hiJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
              simp only [Equiv.apply_symm_apply]
              omega
          rw [hbij_r]
          exact hxS r hr1 hrk
  rw [Finset.sum_congr rfl hfiber]
  have hpow_part : JSet = (Finset.range (k + 1)).biUnion fun j ↦ Finset.univ.powersetCard j := by
    ext J
    simp only [JSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨J.card, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨_, hj, heq⟩ ↦ heq ▸ Nat.lt_succ_iff.mp hj⟩
  have hpow_disj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ)
      (fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j) := by
    intro j₁ _ j₂ _ hne
    exact Finset.disjoint_left.mpr fun J h1 h2 ↦
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hpow_part, Finset.sum_biUnion hpow_disj]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hconst :
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          takacsForestCount (k + 1) (k + 1 - J.card) * (n - k) ^ (n - J.card) =
        ∑ _J ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          takacsForestCount (k + 1) (k + 1 - j) * (n - k) ^ (n - j) :=
    Finset.sum_congr rfl fun J hJ ↦ by rw [(Finset.mem_powersetCard.mp hJ).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_assoc]

/-- Rational form of Yan's enumeration formula for `skeletonParkingIdeal R n k` (`1 ≤ n`, `k < n`):
`(Nat.card (standardMonomialExponents (skeletonParkingIdeal R n k)) : ℚ) =
∑ j ∈ Finset.range (k + 1), (n.choose j : ℚ) * (k + 1 - j : ℚ) * (k + 1 : ℚ) ^ ((j : ℤ) - 1) *
(n - k : ℚ) ^ (n - j)`. -/
theorem natCard_standardMonomialExponents_skeletonParkingIdeal_cast_rat {R : Type*}
    [CommSemiring R] [Nontrivial R] {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    (Nat.card (standardMonomialExponents (skeletonParkingIdeal R n k)) : ℚ) =
      ∑ j ∈ Finset.range (k + 1),
        (n.choose j : ℚ) * ((k + 1 : ℚ) - j) * (k + 1 : ℚ) ^ ((j : ℤ) - 1) *
          ((n - k : ℕ) : ℚ) ^ (n - j) := by
  rw [natCard_standardMonomialExponents_skeletonParkingIdeal hn hk]
  push_cast
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : 1 ≤ k + 1 - j := by omega
  have h2 : k + 1 - j ≤ k + 1 := by omega
  rw [takacsForestCount_cast_rat h1 h2]
  have hexp : ((k + 1 : ℕ) : ℤ) - ((k + 1 - j : ℕ) : ℤ) - 1 = (j : ℤ) - 1 := by omega
  have hbase : ((k + 1 - j : ℕ) : ℚ) = (k + 1 : ℚ) - j := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [hexp, hbase]
  push_cast
  ring

/-- Over a field `K`, for `1 ≤ n` and `k < n`,
`Module.finrank K (MvPolynomial (Fin n) K ⧸ skeletonParkingIdeal K n k)` equals Yan's formula. -/
theorem finrank_quotient_skeletonParkingIdeal {K : Type*} [Field K] {n k : ℕ}
    (hn : 1 ≤ n) (hk : k < n) :
    Module.finrank K (MvPolynomial (Fin n) K ⧸ skeletonParkingIdeal K n k) =
      ∑ j ∈ Finset.range (k + 1),
        n.choose j * takacsForestCount (k + 1) (k + 1 - j) * (n - k) ^ (n - j) := by
  rw [finrank_quotient_eq_natCard (isMonomialIdeal_skeletonParkingIdeal K n k),
    natCard_standardMonomialExponents_skeletonParkingIdeal hn hk]

end MvPolynomialSection

section VectorParkingSection

open Combinatorics MvPolynomial

/-- Yan's enumeration formula for `u_{n, k}`-vector parking functions (`1 ≤ n`, `k < n`). -/
theorem natCard_vectorParking_skeletonWeightVector {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    Nat.card {a : Fin n → ℕ // IsVectorParkingFunction (skeletonWeightVector n k) a} =
      ∑ j ∈ Finset.range (k + 1),
        n.choose j * takacsForestCount (k + 1) (k + 1 - j) * (n - k) ^ (n - j) := by
  rw [← Nat.card_congr (standardMonomialExponentsSkeletonEquivVectorParking ℚ hk),
    natCard_standardMonomialExponents_skeletonParkingIdeal hn hk]

/-- Rational form of Yan's enumeration formula for `PF(u_{n, k})` (`1 ≤ n`, `k < n`). -/
theorem natCard_vectorParking_skeletonWeightVector_cast_rat {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    (Nat.card {a : Fin n → ℕ // IsVectorParkingFunction (skeletonWeightVector n k) a} : ℚ) =
      ∑ j ∈ Finset.range (k + 1),
        (n.choose j : ℚ) * ((k + 1 : ℚ) - j) * (k + 1 : ℚ) ^ ((j : ℤ) - 1) *
          ((n - k : ℕ) : ℚ) ^ (n - j) := by
  rw [← Nat.card_congr (standardMonomialExponentsSkeletonEquivVectorParking ℚ hk),
    natCard_standardMonomialExponents_skeletonParkingIdeal_cast_rat hn hk]

/-- Specialization of Yan's formula at `k = n - 2` (`n ≥ 2`): via `M_n^{(n-2)}`, the sum reduces
to `(n + 1) ^ (n - 1) + (n - 1) ^ (n - 1)`. -/
theorem sum_yan_skeleton_sub_two_eq {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range (n - 2 + 1),
        n.choose j * takacsForestCount (n - 1) (n - 1 - j) * 2 ^ (n - j) =
      (n + 1) ^ (n - 1) + (n - 1) ^ (n - 1) := by
  have hk : n - 2 < n := by omega
  have h1 := natCard_standardMonomialExponents_skeletonParkingIdeal (R := ℚ)
    (by omega : 1 ≤ n) hk
  rw [skeletonParkingIdeal_sub_two_eq_codimOneSkeletonIdeal ℚ hn,
    natCard_standardMonomialExponents_codimOneSkeletonIdeal hn] at h1
  have hsub1 : n - 2 + 1 = n - 1 := by omega
  have hsub2 : n - (n - 2) = 2 := by omega
  have hL :
      ∑ j ∈ Finset.range (n - 2 + 1),
          n.choose j * takacsForestCount (n - 1) (n - 1 - j) * 2 ^ (n - j) =
        ∑ j ∈ Finset.range (n - 2 + 1),
          n.choose j * takacsForestCount (n - 2 + 1) (n - 2 + 1 - j) *
            (n - (n - 2)) ^ (n - j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsub1, hsub2]
  rw [hL, ← h1]

/-- Rational form of the `k = n - 2` reduction of Yan's formula (`n ≥ 2`). -/
theorem sum_yan_skeleton_sub_two_cast_rat {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range (n - 2 + 1),
        (n.choose j : ℚ) * ((n - 1 : ℚ) - j) * (n - 1 : ℚ) ^ ((j : ℤ) - 1) * (2 : ℚ) ^ (n - j) =
      ((n + 1 : ℚ) ^ (n - 1) + (n - 1 : ℚ) ^ (n - 1)) := by
  have hk : n - 2 < n := by omega
  have h1 := natCard_standardMonomialExponents_skeletonParkingIdeal_cast_rat (R := ℚ)
    (by omega : 1 ≤ n) hk
  rw [skeletonParkingIdeal_sub_two_eq_codimOneSkeletonIdeal ℚ hn,
    natCard_standardMonomialExponents_codimOneSkeletonIdeal hn] at h1
  have hsub2 : n - (n - 2) = 2 := by omega
  have hcast : (((n - 2 : ℕ) : ℚ) + 1) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  have hL :
      ∑ j ∈ Finset.range (n - 2 + 1),
          (n.choose j : ℚ) * ((n - 1 : ℚ) - j) * (n - 1 : ℚ) ^ ((j : ℤ) - 1) *
            (2 : ℚ) ^ (n - j) =
        ∑ j ∈ Finset.range (n - 2 + 1),
          (n.choose j : ℚ) * (((n - 2 : ℕ) : ℚ) + 1 - j) *
            (((n - 2 : ℕ) : ℚ) + 1) ^ ((j : ℤ) - 1) * ((n - (n - 2) : ℕ) : ℚ) ^ (n - j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcast, hsub2]
    norm_num
  rw [hL, ← h1]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  rfl

end VectorParkingSection

end Papers.arxiv_1806_04289
