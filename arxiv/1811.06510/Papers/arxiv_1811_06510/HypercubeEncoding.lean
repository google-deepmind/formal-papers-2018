module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Rao, Amir Yehudayoff,
   "Anti-concentration in most directions", arXiv:1811.06510v4 (v2, 2019-03-04),
   https://arxiv.org/abs/1811.06510. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1811_06510.HypercubeFourier

/-!
# Hypercube Good Coordinate Sets, Chain Rule, and Encoding Lemmas

This module formalizes Section 3.2 of Rao and Yehudayoff, *"Anti-concentration in most
directions"* (`arXiv:1811.06510v4`, `CC BY 4.0`):

1. **Large-contribution coordinates and conditional probabilities (`goodG`, `condProb`)**:
   defines `G(x, y) = {j ∈ J(y) : sin^2(φ_j(x, y) + x_j η) ≥ sin^2(2η) / 4}` (`goodG`) and the
   coordinatewise conditional probability `Pr[Y_j = y_j | Y_{< j} = y_{< j}]` (`condProb`), along
   with the prefix chain rule `∏ j, condProb Y j y = (Y y).toReal` (`prod_condProb_eq_toReal`).
2. **Low-entropy encoding bound (`card_badJ_le`, Lemma 5)**: shows that for any
   nonempty subset `B ⊆ {±1}^n` with uniform distribution `Y`, the number of `y ∈ B` satisfying
   `|J(y)| ≤ n(β - 3λ)` is at most `2^{n(β - 2λ)}`.
3. **Few bad directions encoding bound (`card_badX_le`, Lemma 6)**: shows via
   bipartite edge double-counting and descending coordinate decoding (`one_good_choice_unique`) that
   if `|B| ≥ 2^{β n}` and `λ n > 1`, then the number of `x ∈ {±1}^n` with
   `Pr_Y[|G(x, Y)| ≤ τ n] ≥ 2^{-λ n}` is at most `2^{n(1 - β + 6λ)}`.

## Main declarations

* `Papers.arxiv_1811_06510.goodG`, `Papers.arxiv_1811_06510.condProb`:
  large-contribution coordinate set `G(x, y)` and coordinatewise conditional probability.
* `Papers.arxiv_1811_06510.prod_condProb_eq_toReal`:
  chain-rule factorization of `(Y y).toReal` into coordinatewise conditional probabilities.
* `Papers.arxiv_1811_06510.card_badJ_le`:
  encoding bound on `{y ∈ B : |J(y)| ≤ n(β - 3λ)}` (Lemma 5).
* `Papers.arxiv_1811_06510.card_badX_le`:
  bipartite double-counting and decoding bound on bad directions (Lemma 6).

## Source correspondence

* `main.tex` (`arXiv:1811.06510v4`):
  * Definition of `G(x, y)` (line 805): `goodG`.
  * Lemma 5 (lines 809–847): `card_badJ_le` (repaired proof step using
    `condProb Y j y < κ` rather than `condMinProb Y j y < κ`).
  * Lemma 6 (lines 852–971): `card_badX_le`.

## Formalization notes

* Proof of Lemma 5 (lines 820, 825–826, 828–830): the compiled text sets
  `S = {j : γ_j(y) < κ}` and infers `κ^{|S|} ≥ 2^{-n}`, whereas the decoding argument on
  lines 836–839 corresponds to the condition `Pr[Y_j = y_j | Y_{< j} = y_{< j}] < κ`.
  `card_badJ_le` formalizes the valid encoding with `S = {j : condProb Y j y < κ}` and proves
  the theorem statement completely. See `README.md` (`## Formalization Notes`) for details and
  for the explicit equation `(1)` left-branch guards (`1 / log₂(1 / κ) ≤ 1 / 2`, `τ < 1 / 2`).
-/

@[expose] public section

open PaperLib
open scoped BigOperators

namespace Papers.arxiv_1811_06510

section HypercubeGoodSet

/-- Good coordinate set `G(x, y) = {j ∈ J(y) : sin^2(φ_j(x, y) + x_j η) ≥ sin^2(2η) / 4}`. -/
noncomputable def goodG {n : ℕ} (Y : PMF (Fin n → ℤ)) (κ η : ℝ) (x y : Fin n → ℤ) :
    Finset (Fin n) := by
  classical
  exact (goodJ Y κ y).filter fun j ↦
    Real.sin (2 * η) ^ 2 / 4 ≤
      Real.sin (condPhase Y η (fun i ↦ (x i : ℝ)) j y + (x j : ℝ) * η) ^ 2

/-- Membership characterization for `goodG`. -/
@[simp, grind =]
theorem mem_goodG_iff {n : ℕ} {Y : PMF (Fin n → ℤ)} {κ η : ℝ} {x y : Fin n → ℤ} {j : Fin n} :
    j ∈ goodG Y κ η x y ↔
      j ∈ goodJ Y κ y ∧
        Real.sin (2 * η) ^ 2 / 4 ≤
          Real.sin (condPhase Y η (fun i ↦ (x i : ℝ)) j y + (x j : ℝ) * η) ^ 2 := by
  classical
  simp [goodG]

/-- Every element of `goodG Y κ η x y` lies in `goodJ Y κ y`. -/
theorem goodG_subset_goodJ {n : ℕ} (Y : PMF (Fin n → ℤ)) (κ η : ℝ) (x y : Fin n → ℤ) :
    goodG Y κ η x y ⊆ goodJ Y κ y := fun _ hj ↦ (mem_goodG_iff.mp hj).1

/-- Coordinatewise conditional probability `Pr[Y_j = y_j | Y_{< j} = y_{< j}]`. -/
noncomputable def condProb {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n) (y : Fin n → ℤ) : ℝ :=
  prefixBranchMass Y j y (y j) / prefixMass Y j y

/-- Definitional unfolding of `condProb`. -/
theorem condProb_def {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n) (y : Fin n → ℤ) :
    condProb Y j y = prefixBranchMass Y j y (y j) / prefixMass Y j y :=
  rfl

/-- `condProb` is nonnegative. -/
theorem condProb_nonneg {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n) (y : Fin n → ℤ) :
    0 ≤ condProb Y j y :=
  div_nonneg (prefixBranchMass_nonneg Y j y (y j)) (prefixMass_nonneg Y j y)

/-- `condProb Y j y ≤ 1` whenever `y ∈ pmOneFinset n`. -/
theorem condProb_le_one {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n) {y : Fin n → ℤ}
    (hy : y ∈ pmOneFinset n) :
    condProb Y j y ≤ 1 := by
  rw [condProb_def]
  rcases eq_or_lt_of_le (prefixMass_nonneg Y j y) with h0 | hpos
  · simp [← h0]
  · rw [div_le_one hpos, prefixMass_def]
    rcases mem_pmOneFinset_iff.mp hy j with h1 | hm1
    · rw [h1]
      exact le_add_of_nonneg_right (prefixBranchMass_nonneg Y j y (-1))
    · rw [hm1]
      exact le_add_of_nonneg_left (prefixBranchMass_nonneg Y j y 1)

end HypercubeGoodSet

section ChainRuleAndEncoding1

/-- On `y ∈ pmOneFinset n` with positive weight `(Y y).toReal > 0`, the branch mass at every
coordinate `j` is strictly positive. -/
theorem prefixBranchMass_pos_of_toReal_pos {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n)
    {y : Fin n → ℤ} (hy : y ∈ pmOneFinset n) (hypos : 0 < (Y y).toReal) :
    0 < prefixBranchMass Y j y (y j) := by
  rw [prefixBranchMass_def]
  refine Finset.sum_pos' (fun _ _ ↦ ENNReal.toReal_nonneg) ⟨y, ?_, hypos⟩
  exact Finset.mem_filter.mpr ⟨hy, fun _ _ ↦ rfl, rfl⟩

/-- On `y ∈ pmOneFinset n` with positive weight `(Y y).toReal > 0`, the prefix mass at every
coordinate `j` is strictly positive. -/
theorem prefixMass_pos_of_toReal_pos {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n)
    {y : Fin n → ℤ} (hy : y ∈ pmOneFinset n) (hypos : 0 < (Y y).toReal) :
    0 < prefixMass Y j y := by
  have hb := prefixBranchMass_pos_of_toReal_pos Y j hy hypos
  rw [prefixMass_def]
  rcases mem_pmOneFinset_iff.mp hy j with h1 | hm1
  · rw [h1] at hb
    exact add_pos_of_pos_of_nonneg hb (prefixBranchMass_nonneg Y j y (-1))
  · rw [hm1] at hb
    exact add_pos_of_nonneg_of_pos (prefixBranchMass_nonneg Y j y 1) hb

/-- Chain rule on `{±1}^n`: for any `Y` supported in `pmOneCube n` and `y ∈ pmOneFinset n`
with `(Y y).toReal > 0`, `∏ j, condProb Y j y = (Y y).toReal`. -/
theorem prod_condProb_eq_toReal :
    ∀ (n : ℕ) (Y : PMF (Fin n → ℤ)),
      Y.support ⊆ pmOneCube n →
      ∀ (y : Fin n → ℤ), y ∈ pmOneFinset n → 0 < (Y y).toReal →
        ∏ j : Fin n, condProb Y j y = (Y y).toReal
  | 0, Y, hY, y, _, _ => by
    have hsum1 : ∑ z ∈ pmOneFinset 0, (Y z).toReal = 1 := sum_pmOneFinset_toReal_eq_one hY
    have hcard : (pmOneFinset 0).card = 1 := by simp [card_pmOneFinset]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have hy0 : y = w := by
      have hyw : y ∈ ({w} : Finset (Fin 0 → ℤ)) :=
        hw ▸ mem_pmOneFinset_iff.mpr fun j ↦ j.elim0
      exact Finset.mem_singleton.mp hyw
    rw [Fin.prod_univ_zero, hy0]
    rw [hw, Finset.sum_singleton] at hsum1
    exact hsum1.symm
  | n + 1, Y, hY, y, hy, hypos => by
    let ε : ℤ := y 0
    have hε : ε = 1 ∨ ε = -1 := mem_pmOneFinset_iff.mp hy 0
    have hy0_eq : Fin.cons ε (Fin.tail y) = y := by
      ext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    let p_ε : ℝ := prefixBranchMass Y 0 (fun _ ↦ 1) ε
    have hp_ε_eq : p_ε = prefixBranchMass Y 0 y ε :=
      prefixBranchMass_eq_of_prefix Y (fun i hi ↦ absurd hi (Fin.not_lt_zero i)) ε
    have hp_ε_pos : 0 < p_ε := by
      rw [hp_ε_eq]
      exact prefixBranchMass_pos_of_toReal_pos Y 0 hy hypos
    have hmass0 : prefixMass Y 0 y = 1 := by
      rw [prefixMass_eq_sum]
      have hfilt : (pmOneFinset (n + 1)).filter
          (fun z ↦ ∀ i : Fin (n + 1), i < 0 → z i = y i) = pmOneFinset (n + 1) := by
        ext z; simp
      rw [hfilt]
      exact sum_pmOneFinset_toReal_eq_one hY
    let Y' := condTailPMF Y ε hp_ε_pos
    have htail_mem : Fin.tail y ∈ pmOneFinset n :=
      mem_pmOneFinset_iff.mpr fun j ↦ mem_pmOneFinset_iff.mp hy j.succ
    have hY'_toReal : (Y' (Fin.tail y)).toReal = (Y y).toReal / p_ε := by
      rw [condTailPMF_toReal Y hp_ε_pos htail_mem, hy0_eq]
    have hY'_pos : 0 < (Y' (Fin.tail y)).toReal := hY'_toReal ▸ div_pos hypos hp_ε_pos
    have ih := prod_condProb_eq_toReal n Y' (condTailPMF_support_subset Y hp_ε_pos)
      (Fin.tail y) htail_mem hY'_pos
    have hsucc : ∀ j : Fin n, condProb Y j.succ y = condProb Y' j (Fin.tail y) := by
      intro j
      rw [condProb_def, condProb_def,
        prefixBranchMass_condTailPMF Y hε hp_ε_pos j (Fin.tail y) (Fin.tail y j),
        prefixMass_condTailPMF Y hε hp_ε_pos j (Fin.tail y), hy0_eq,
        div_div_div_cancel_right₀ hp_ε_pos.ne']
      rfl
    rw [Fin.prod_univ_succ]
    simp_rw [hsucc]
    rw [ih, condProb_def, hmass0, div_one, show y 0 = ε from rfl, hY'_toReal, ← hp_ε_eq,
      mul_div_cancel₀ _ hp_ε_pos.ne']

private noncomputable def packBoolBits {n : ℕ} (S : Finset (Fin n)) (t : ℕ)
    (f : Fin n → ℤ) : Fin t → Bool := by
  classical
  exact fun k ↦ decide (∃ j ∈ S, (S.filter (· < j)).card = k.1 ∧ f j = 1)

private lemma filter_lt_card_lt_card {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S) :
    (S.filter (· < j)).card < S.card := by
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
  exact lt_irrefl j (Finset.mem_filter.mp (hsub hj)).2

private lemma filter_lt_card_inj {n : ℕ} {S : Finset (Fin n)} {j₁ j₂ : Fin n}
    (hj₁ : j₁ ∈ S) (hj₂ : j₂ ∈ S)
    (hcard : (S.filter (· < j₁)).card = (S.filter (· < j₂)).card) :
    j₁ = j₂ := by
  have hlt_absurd : ∀ {a b : Fin n}, a ∈ S → a < b →
      (S.filter (· < a)).card = (S.filter (· < b)).card → False := by
    intro a b ha hab heq
    have hsub : S.filter (· < a) ⊆ S.filter (· < b) := Finset.subset_iff.mpr fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.trans hab⟩
    have hne : S.filter (· < a) ≠ S.filter (· < b) := by
      intro h
      have hm : a ∈ S.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
      rw [← h] at hm
      exact lt_irrefl a (Finset.mem_filter.mp hm).2
    exact heq.not_lt (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩))
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact absurd hcard (fun h ↦ hlt_absurd hj₁ hlt h)
  · rfl
  · exact absurd hcard.symm (fun h ↦ hlt_absurd hj₂ hgt h)

private lemma packBoolBits_eq_true_iff {n : ℕ} {S : Finset (Fin n)} {t : ℕ} {f : Fin n → ℤ}
    (ht : S.card ≤ t) {j : Fin n} (hj : j ∈ S) :
    packBoolBits S t f ⟨(S.filter (· < j)).card, (filter_lt_card_lt_card hj).trans_le ht⟩ = true ↔
      f j = 1 := by
  classical
  dsimp [packBoolBits]
  rw [decide_eq_true_eq]
  exact ⟨fun ⟨j', hj', hcard, hfj⟩ ↦ filter_lt_card_inj hj' hj hcard ▸ hfj,
    fun hfj ↦ ⟨j, hj, rfl, hfj⟩⟩

private lemma pmOne_eq_of_eq_one_iff {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hiff : a = 1 ↔ b = 1) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

private lemma card_fin_bool_le_rpow {R : ℝ} (hR : 0 ≤ R) :
    ((Fintype.card (Fin ⌊R⌋₊ → Bool) : ℕ) : ℝ) ≤ (2 : ℝ) ^ R := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  calc
    ((2 ^ ⌊R⌋₊ : ℕ) : ℝ) = (2 : ℝ) ^ ((⌊R⌋₊ : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ R := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hR)

private lemma condMinProb_eq_condProb_of_lt_half {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n)
    {y₁ y₂ : Fin n → ℤ} (hy₁ : y₁ ∈ pmOneFinset n) (hy₂ : y₂ ∈ pmOneFinset n)
    (hpre : ∀ i : Fin n, i < j → y₁ i = y₂ i) (hne : y₁ j ≠ y₂ j)
    (hpm_pos : 0 < prefixMass Y j y₁) {κ : ℝ} (hκ : κ < 1 / 2)
    (hcond : condMinProb Y j y₁ < κ) :
    (condProb Y j y₁ < κ ∧ κ ≤ condProb Y j y₂) ∨
      (condProb Y j y₂ < κ ∧ κ ≤ condProb Y j y₁) := by
  have hb1 := (prefixBranchMass_eq_of_prefix Y hpre 1).symm
  have hbm1 := (prefixBranchMass_eq_of_prefix Y hpre (-1)).symm
  have hm := (prefixMass_eq_of_prefix Y hpre).symm
  set p1 := prefixBranchMass Y j y₁ 1 / prefixMass Y j y₁
  set pm1 := prefixBranchMass Y j y₁ (-1) / prefixMass Y j y₁
  have hsum : p1 + pm1 = 1 := by
    dsimp [p1, pm1]
    rw [← add_div, ← prefixMass_def, div_self hpm_pos.ne']
  have hmin_eq : min p1 pm1 = condMinProb Y j y₁ := rfl
  have hc1 : ∀ h : y₁ j = 1, condProb Y j y₁ = p1 := fun h ↦ by rw [condProb_def, h]
  have hc1m : ∀ h : y₁ j = -1, condProb Y j y₁ = pm1 := fun h ↦ by rw [condProb_def, h]
  have hc2 : ∀ h : y₂ j = 1, condProb Y j y₂ = p1 := fun h ↦ by rw [condProb_def, h, hb1, hm]
  have hc2m : ∀ h : y₂ j = -1, condProb Y j y₂ = pm1 := fun h ↦ by rw [condProb_def, h, hbm1, hm]
  rcases mem_pmOneFinset_iff.mp hy₁ j with h1 | hm1 <;>
    rcases mem_pmOneFinset_iff.mp hy₂ j with h2 | hm2
  · exact absurd (h1.trans h2.symm) hne
  · rw [hc1 h1, hc2m hm2]
    rcases lt_or_ge p1 pm1 with hlt | hge
    · exact Or.inl ⟨by rwa [← hmin_eq, min_eq_left hlt.le] at hcond, by
        have : p1 < κ := by rwa [← hmin_eq, min_eq_left hlt.le] at hcond
        linarith⟩
    · exact Or.inr ⟨by rwa [← hmin_eq, min_eq_right hge] at hcond, by
        have : pm1 < κ := by rwa [← hmin_eq, min_eq_right hge] at hcond
        linarith⟩
  · rw [hc1m hm1, hc2 h2]
    rcases lt_or_ge p1 pm1 with hlt | hge
    · exact Or.inr ⟨by rwa [← hmin_eq, min_eq_left hlt.le] at hcond, by
        have : p1 < κ := by rwa [← hmin_eq, min_eq_left hlt.le] at hcond
        linarith⟩
    · exact Or.inl ⟨by rwa [← hmin_eq, min_eq_right hge] at hcond, by
        have : pm1 < κ := by rwa [← hmin_eq, min_eq_right hge] at hcond
        linarith⟩
  · exact absurd (hm1.trans hm2.symm) hne

/-- **Low-entropy encoding bound (Lemma 5)**: for any nonempty subset `B ⊆ pmOneFinset n`
with uniform distribution `Y` and parameters `0 < κ < 1 / 2`, `0 < λ ≤ 1` satisfying
`1 / log₂(1 / κ) ≤ 1 / 2` and `H₂(1 / log₂(1 / κ)) = λ`, the number of `y ∈ B` with
`|J_{Y, κ}(y)| ≤ n(β - 3λ)` is at most `2^{n(β - 2λ)}`. -/
theorem card_badJ_le {n : ℕ} {B : Finset (Fin n → ℤ)} (hBsub : B ⊆ pmOneFinset n)
    (hBne : B.Nonempty) (β : ℝ) {lam κ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1 / 2) (hp1 : 1 / Real.logb 2 (1 / κ) ≤ 1 / 2)
    (hH : InformationTheory.binEntropyBase2 (1 / Real.logb 2 (1 / κ)) = lam) :
    ((B.filter fun y ↦
        ((goodJ (uniformFinsetPMF B hBne) κ y).card : ℝ) ≤ (n : ℝ) * (β - 3 * lam)).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (β - 2 * lam)) := by
  classical
  let Y := uniformFinsetPMF B hBne
  let BadY := B.filter fun y ↦ ((goodJ Y κ y).card : ℝ) ≤ (n : ℝ) * (β - 3 * lam)
  change (BadY.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (β - 2 * lam))
  rcases lt_or_ge ((n : ℝ) * (β - 3 * lam)) 0 with hneg | hnonneg
  · have hempty : BadY = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      have h0 : (0 : ℝ) ≤ ((goodJ Y κ y).card : ℝ) := Nat.cast_nonneg _
      linarith [(Finset.mem_filter.mp hy).2]
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · let t : ℕ := ⌊(n : ℝ) * (β - 3 * lam)⌋₊
    let p : ℝ := 1 / Real.logb 2 (1 / κ)
    have hinvκ_gt2 : 2 < 1 / κ := (lt_div_iff₀ hκ0).mpr (by linarith)
    have hlogκ_pos : 0 < Real.logb 2 (1 / κ) := Real.logb_pos (by norm_num) (by linarith)
    have hp0 : 0 < p := div_pos one_pos hlogκ_pos
    let SFam := Finset.univ.filter fun S : Finset (Fin n) ↦ (S.card : ℝ) ≤ p * n
    let enc : (Fin n → ℤ) → (Fin t → Bool) × Finset (Fin n) := fun y ↦
      (packBoolBits (goodJ Y κ y) t y, Finset.univ.filter fun j : Fin n ↦ condProb Y j y < κ)
    have hBcard_le : B.card ≤ 2 ^ n :=
      (Finset.card_le_card hBsub).trans_eq (card_pmOneFinset n)
    have hy_toReal_ge : ∀ y ∈ B, (2 : ℝ) ^ (-(n : ℝ)) ≤ (Y y).toReal := by
      intro y hy
      rw [uniformFinsetPMF_toReal hBne y]
      simp only [hy, ↓reduceIte]
      have hpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hBne.card_pos
      have h2n : (B.card : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hBcard_le
      calc
        (2 : ℝ) ^ (-(n : ℝ)) = ((2 : ℝ) ^ (n : ℝ))⁻¹ := by rw [Real.rpow_neg (by norm_num)]
        _ ≤ (B.card : ℝ)⁻¹ := inv_anti₀ hpos h2n
    have hmaps : ∀ y ∈ BadY, enc y ∈ (Finset.univ : Finset (Fin t → Bool)) ×ˢ SFam := by
      intro y hy
      rw [Finset.mem_product]
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hyB : y ∈ B := (Finset.mem_filter.mp hy).1
      have hy_cube : y ∈ pmOneFinset n := hBsub hyB
      have hypos : 0 < (Y y).toReal := lt_of_lt_of_le (by positivity) (hy_toReal_ge y hyB)
      have hchain := prod_condProb_eq_toReal n Y (uniformFinsetPMF_support_subset hBne hBsub)
        y hy_cube hypos
      let S := Finset.univ.filter fun j : Fin n ↦ condProb Y j y < κ
      have hprod_le : ∏ j : Fin n, condProb Y j y ≤ κ ^ S.card := by
        have hsplit : ∏ j : Fin n, condProb Y j y =
            (∏ j ∈ S, condProb Y j y) * ∏ j ∈ Finset.univ \ S, condProb Y j y := by
          rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
            (Finset.subset_univ S)]
        have h1 : ∏ j ∈ S, condProb Y j y ≤ ∏ _j ∈ S, κ :=
          Finset.prod_le_prod₀ (fun j _ ↦ condProb_nonneg Y j y) fun j hj ↦
            (Finset.mem_filter.mp hj).2.le
        have h2 : ∏ j ∈ Finset.univ \ S, condProb Y j y ≤ 1 := by
          calc
            ∏ j ∈ Finset.univ \ S, condProb Y j y ≤ ∏ _j ∈ Finset.univ \ S, (1 : ℝ) :=
              Finset.prod_le_prod₀ (fun j _ ↦ condProb_nonneg Y j y)
                (fun j _ ↦ condProb_le_one Y j hy_cube)
            _ = 1 := by simp
        rw [hsplit]
        calc
          (∏ j ∈ S, condProb Y j y) * ∏ j ∈ Finset.univ \ S, condProb Y j y
            ≤ (∏ _j ∈ S, κ) * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg
              fun j _ ↦ condProb_nonneg Y j y) (Finset.prod_nonneg fun _ _ ↦ hκ0.le)
          _ = κ ^ S.card := by simp
      have hκ_eq : κ = (2 : ℝ) ^ (-Real.logb 2 (1 / κ)) := by
        rw [one_div, Real.logb_inv, neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hκ0]
      have h2_exp : (2 : ℝ) ^ (-(n : ℝ)) ≤ (2 : ℝ) ^ (-Real.logb 2 (1 / κ) * (S.card : ℝ)) := by
        calc
          (2 : ℝ) ^ (-(n : ℝ)) ≤ κ ^ S.card :=
              (hy_toReal_ge y hyB).trans (hchain.symm.trans_le hprod_le)
          _ = ((2 : ℝ) ^ (-Real.logb 2 (1 / κ))) ^ (S.card : ℝ) := by
              rw [← hκ_eq, Real.rpow_natCast]
          _ = (2 : ℝ) ^ (-Real.logb 2 (1 / κ) * (S.card : ℝ)) := by
              rw [← Real.rpow_mul (by norm_num)]
      have hexp := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h2_exp
      change (S.card : ℝ) ≤ p * n
      dsimp [p]
      rw [one_div_mul_eq_div, le_div_iff₀ hlogκ_pos]
      linarith
    have hinj : Set.InjOn enc BadY := by
      intro y₁ hy₁ y₂ hy₂ henc
      by_contra hne
      have hy₁_mem := Finset.mem_filter.mp hy₁
      have hy₂_mem := Finset.mem_filter.mp hy₂
      have hy₁_cube : y₁ ∈ pmOneFinset n := hBsub hy₁_mem.1
      have hy₂_cube : y₂ ∈ pmOneFinset n := hBsub hy₂_mem.1
      let D := Finset.univ.filter fun i : Fin n ↦ y₁ i ≠ y₂ i
      have hDne : D.Nonempty := by
        by_contra hDe
        rw [Finset.not_nonempty_iff_eq_empty] at hDe
        apply hne; ext i; by_contra hi
        have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hDe] at hiD; simp at hiD
      let j : Fin n := D.min' hDne
      have hj_ne : y₁ j ≠ y₂ j := (Finset.mem_filter.mp (Finset.min'_mem D hDne)).2
      have hpre : ∀ i : Fin n, i < j → y₁ i = y₂ i := by
        intro i hi; by_contra hine
        have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hine⟩
        exact absurd hi (not_lt.mpr (Finset.min'_le D i hiD))
      have hq_eq : packBoolBits (goodJ Y κ y₁) t y₁ = packBoolBits (goodJ Y κ y₂) t y₂ :=
        (Prod.ext_iff.mp henc).1
      have hS_eq : (Finset.univ.filter fun j : Fin n ↦ condProb Y j y₁ < κ) =
          Finset.univ.filter fun j : Fin n ↦ condProb Y j y₂ < κ :=
        (Prod.ext_iff.mp henc).2
      have hJ_iff : j ∈ goodJ Y κ y₁ ↔ j ∈ goodJ Y κ y₂ := mem_goodJ_iff_of_prefix Y κ hpre
      by_cases hjJ : j ∈ goodJ Y κ y₁
      · have hjJ₂ : j ∈ goodJ Y κ y₂ := hJ_iff.mp hjJ
        have hfilt_eq : (goodJ Y κ y₁).filter (· < j) = (goodJ Y κ y₂).filter (· < j) := by
          ext i; simp only [Finset.mem_filter]
          constructor <;> rintro ⟨hi, hij⟩
          · exact ⟨(mem_goodJ_iff_of_prefix Y κ fun r hr ↦ hpre r (hr.trans hij)).mp hi, hij⟩
          · exact ⟨(mem_goodJ_iff_of_prefix Y κ fun r hr ↦ hpre r (hr.trans hij)).mpr hi, hij⟩
        have ht₁ : (goodJ Y κ y₁).card ≤ t := Nat.le_floor hy₁_mem.2
        have ht₂ : (goodJ Y κ y₂).card ≤ t := Nat.le_floor hy₂_mem.2
        let k : Fin t := ⟨((goodJ Y κ y₁).filter (· < j)).card,
          (filter_lt_card_lt_card hjJ).trans_le ht₁⟩
        have hk₂ : k = ⟨((goodJ Y κ y₂).filter (· < j)).card,
            (filter_lt_card_lt_card hjJ₂).trans_le ht₂⟩ := by
          ext; exact congrArg Finset.card hfilt_eq
        have h1_iff : y₁ j = 1 ↔ y₂ j = 1 := by
          rw [← packBoolBits_eq_true_iff ht₁ hjJ, congrFun hq_eq k, hk₂,
            packBoolBits_eq_true_iff ht₂ hjJ₂]
        exact hj_ne (pmOne_eq_of_eq_one_iff (mem_pmOneFinset_iff.mp hy₁_cube j)
          (mem_pmOneFinset_iff.mp hy₂_cube j) h1_iff)
      · have hmin_lt : condMinProb Y j y₁ < κ := lt_of_not_ge (mem_goodJ_iff.not.mp hjJ)
        have hy₁pos : 0 < (Y y₁).toReal :=
          lt_of_lt_of_le (by positivity) (hy_toReal_ge y₁ hy₁_mem.1)
        have hsplit := condMinProb_eq_condProb_of_lt_half Y j hy₁_cube hy₂_cube hpre hj_ne
          (prefixMass_pos_of_toReal_pos Y j hy₁_cube hy₁pos) hκ1 hmin_lt
        have hjS_iff : condProb Y j y₁ < κ ↔ condProb Y j y₂ < κ := by
          simpa using congrArg (j ∈ ·) hS_eq
        rcases hsplit with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · exact absurd (hjS_iff.mp h1) (not_lt.mpr h2)
        · exact absurd (hjS_iff.mpr h2) (not_lt.mpr h1)
    have hcard_le : BadY.card ≤ Fintype.card (Fin t → Bool) * SFam.card := by
      have h := Finset.card_le_card_of_injOn enc hmaps hinj
      rwa [Finset.card_product, Finset.card_univ] at h
    have hq_bound : ((Fintype.card (Fin t → Bool) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (β - 3 * lam)) :=
      card_fin_bool_le_rpow hnonneg
    have hS_bound : (SFam.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * lam) := by
      simp only [SFam]
      exact (card_finset_card_le n hp0 hp1).trans_eq (by rw [hH])
    calc
      (BadY.card : ℝ) ≤ (Fintype.card (Fin t → Bool) : ℝ) * (SFam.card : ℝ) := by
          exact_mod_cast hcard_le
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * (β - 3 * lam)) * (2 : ℝ) ^ ((n : ℝ) * lam) :=
          mul_le_mul hq_bound hS_bound (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ ((n : ℝ) * (β - 3 * lam) + (n : ℝ) * lam) := by
          rw [← Real.rpow_add (by norm_num)]
      _ = (2 : ℝ) ^ ((n : ℝ) * (β - 2 * lam)) := by congr 1; ring

end ChainRuleAndEncoding1

section Encoding2

private lemma not_pmOne_both_not_mem_goodG {n : ℕ} (Y : PMF (Fin n → ℤ)) (κ η : ℝ)
    {j : Fin n} {y x₁ x₂ : Fin n → ℤ}
    (hsuf : ∀ i : Fin n, j < i → (x₁ i : ℝ) = (x₂ i : ℝ))
    (hjJ : j ∈ goodJ Y κ y) (hjG₁ : j ∉ goodG Y κ η x₁ y) (hjG₂ : j ∉ goodG Y κ η x₂ y)
    (hx₁ : x₁ j = 1 ∨ x₁ j = -1) (hx₂ : x₂ j = 1 ∨ x₂ j = -1) :
    x₁ j = x₂ j := by
  have hφ_eq : condPhase Y η (fun i ↦ (x₁ i : ℝ)) j y =
      condPhase Y η (fun i ↦ (x₂ i : ℝ)) j y :=
    condPhase_eq_of_prefix_suffix Y η hsuf (fun _ _ ↦ rfl)
  let φ : ℝ := condPhase Y η (fun i ↦ (x₁ i : ℝ)) j y
  have h1 : Real.sin (φ + η * (x₁ j : ℝ)) ^ 2 < Real.sin (η * ((1 : ℤ) - (-1 : ℤ))) ^ 2 / 4 := by
    have hlt := (not_and.mp (mem_goodG_iff.not.mp hjG₁)) hjJ
    have hs1 : φ + η * (x₁ j : ℝ) = condPhase Y η (fun i ↦ (x₁ i : ℝ)) j y + (x₁ j : ℝ) * η := by
      dsimp [φ]; ring
    have hs2 : η * (((1 : ℤ) : ℝ) - ((-1 : ℤ) : ℝ)) = 2 * η := by push_cast; ring
    rw [hs1, hs2]
    exact lt_of_not_ge hlt
  have h2 : Real.sin (φ + η * (x₂ j : ℝ)) ^ 2 < Real.sin (η * ((1 : ℤ) - (-1 : ℤ))) ^ 2 / 4 := by
    have hlt := (not_and.mp (mem_goodG_iff.not.mp hjG₂)) hjJ
    have hs1 : φ + η * (x₂ j : ℝ) = condPhase Y η (fun i ↦ (x₂ i : ℝ)) j y + (x₂ j : ℝ) * η := by
      dsimp [φ]; rw [hφ_eq]; ring
    have hs2 : η * (((1 : ℤ) : ℝ) - ((-1 : ℤ) : ℝ)) = 2 * η := by push_cast; ring
    rw [hs1, hs2]
    exact lt_of_not_ge hlt
  rcases hx₁ with h1a | h1b <;> rcases hx₂ with h2a | h2b
  · exact h1a.trans h2a.symm
  · rw [h1a] at h1; rw [h2b] at h2; exact absurd (one_good_choice_unique h1 h2) False.elim
  · rw [h1b] at h1; rw [h2a] at h2; exact absurd (one_good_choice_unique h2 h1) False.elim
  · exact h1b.trans h2b.symm

private lemma card_badX_given_largeJ {n : ℕ} {B : Finset (Fin n → ℤ)}
    (hBsub : B ⊆ pmOneFinset n) (hBne : B.Nonempty)
    {β lam κ τ : ℝ} (hlam0 : 0 < lam) (hlamn : 1 < lam * n)
    (hBcard : (2 : ℝ) ^ (β * (n : ℝ)) ≤ (B.card : ℝ))
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2)
    (hHτ : τ + InformationTheory.binEntropyBase2 τ = lam)
    (η : ℝ) {y : Fin n → ℤ}
    (hyJ : (n : ℝ) * (β - 3 * lam) < ((goodJ (uniformFinsetPMF B hBne) κ y).card : ℝ)) :
    (((pmOneFinset n).filter fun x ↦
        ((goodG (uniformFinsetPMF B hBne) κ η x y).card : ℝ) ≤ τ * n).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (1 - β + 4 * lam)) := by
  classical
  let Y := uniformFinsetPMF B hBne
  let X_y := (pmOneFinset n).filter fun x ↦ ((goodG Y κ η x y).card : ℝ) ≤ τ * n
  change (X_y.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + 4 * lam))
  have hn_pos : (0 : ℝ) < n := by
    by_contra hn0
    have hn_eq : (n : ℝ) = 0 := le_antisymm (not_lt.mp hn0) (Nat.cast_nonneg _)
    rw [hn_eq, mul_zero] at hlamn; linarith
  have hβ_le : β ≤ 1 := by
    have hB_le : (B.card : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (Finset.card_le_card hBsub).trans_eq (card_pmOneFinset n)
    have hexp := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp (hBcard.trans hB_le)
    nlinarith
  have hqR_nonneg : 0 ≤ (n : ℝ) * (1 - β + 3 * lam) := mul_nonneg hn_pos.le (by linarith)
  have hrR_nonneg : 0 ≤ τ * n := mul_nonneg hτ0.le hn_pos.le
  let t : ℕ := ⌊(n : ℝ) * (1 - β + 3 * lam)⌋₊
  let s : ℕ := ⌊τ * n⌋₊
  let Jc := Finset.univ \ goodJ Y κ y
  have hJc_le : Jc.card ≤ t := by
    refine Nat.le_floor ?_
    have hsub : Jc.card = n - (goodJ Y κ y).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hJ_le_n : (goodJ Y κ y).card ≤ n := by
      simpa using Finset.card_le_univ (goodJ Y κ y)
    rw [hsub, Nat.cast_sub hJ_le_n]
    linarith
  let GFam := Finset.univ.filter fun G : Finset (Fin n) ↦ (G.card : ℝ) ≤ τ * n
  let enc : (Fin n → ℤ) → (Fin t → Bool) × Finset (Fin n) × (Fin s → Bool) := fun x ↦
    (packBoolBits Jc t x, goodG Y κ η x y, packBoolBits (goodG Y κ η x y) s x)
  have hmaps : ∀ x ∈ X_y,
      enc x ∈ (Finset.univ : Finset (Fin t → Bool)) ×ˢ
        (GFam ×ˢ (Finset.univ : Finset (Fin s → Bool))) := by
    intro x hx
    rw [Finset.mem_product, Finset.mem_product]
    refine ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _⟩
  have hinj : Set.InjOn enc X_y := by
    intro x₁ hx₁ x₂ hx₂ henc
    by_contra hne
    have hx₁_mem := Finset.mem_filter.mp hx₁
    have hx₂_mem := Finset.mem_filter.mp hx₂
    let D := Finset.univ.filter fun i : Fin n ↦ x₁ i ≠ x₂ i
    have hDne : D.Nonempty := by
      by_contra hDe
      rw [Finset.not_nonempty_iff_eq_empty] at hDe
      apply hne; ext i; by_contra hi
      have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hDe] at hiD; simp at hiD
    let j : Fin n := D.max' hDne
    have hj_ne : x₁ j ≠ x₂ j := (Finset.mem_filter.mp (Finset.max'_mem D hDne)).2
    have hsuf : ∀ i : Fin n, j < i → (x₁ i : ℝ) = (x₂ i : ℝ) := by
      intro i hi; by_contra hine
      have hiD : i ∈ D := Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, fun h ↦ hine (congrArg (Int.cast : ℤ → ℝ) h)⟩
      exact absurd hi (not_lt.mpr (Finset.le_max' D i hiD))
    have hq_eq : packBoolBits Jc t x₁ = packBoolBits Jc t x₂ := (Prod.ext_iff.mp henc).1
    have hG_eq : goodG Y κ η x₁ y = goodG Y κ η x₂ y := (Prod.ext_iff.mp (Prod.ext_iff.mp henc).2).1
    have hr_eq : packBoolBits (goodG Y κ η x₁ y) s x₁ = packBoolBits (goodG Y κ η x₂ y) s x₂ :=
      (Prod.ext_iff.mp (Prod.ext_iff.mp henc).2).2
    by_cases hjJ : j ∈ goodJ Y κ y
    · by_cases hjG : j ∈ goodG Y κ η x₁ y
      · have hjG₂ : j ∈ goodG Y κ η x₂ y := hG_eq ▸ hjG
        have hs₁ : (goodG Y κ η x₁ y).card ≤ s := Nat.le_floor hx₁_mem.2
        have hs₂ : (goodG Y κ η x₂ y).card ≤ s := Nat.le_floor hx₂_mem.2
        let k : Fin s := ⟨((goodG Y κ η x₁ y).filter (· < j)).card,
          (filter_lt_card_lt_card hjG).trans_le hs₁⟩
        have hk₂ : k = ⟨((goodG Y κ η x₂ y).filter (· < j)).card,
            (filter_lt_card_lt_card hjG₂).trans_le hs₂⟩ := by
          ext; dsimp [k]; rw [hG_eq]
        have h1_iff : x₁ j = 1 ↔ x₂ j = 1 := by
          rw [← packBoolBits_eq_true_iff hs₁ hjG, congrFun hr_eq k, hk₂,
            packBoolBits_eq_true_iff hs₂ hjG₂]
        exact hj_ne (pmOne_eq_of_eq_one_iff (mem_pmOneFinset_iff.mp hx₁_mem.1 j)
          (mem_pmOneFinset_iff.mp hx₂_mem.1 j) h1_iff)
      · exact hj_ne (not_pmOne_both_not_mem_goodG Y κ η hsuf hjJ hjG (hG_eq ▸ hjG)
          (mem_pmOneFinset_iff.mp hx₁_mem.1 j) (mem_pmOneFinset_iff.mp hx₂_mem.1 j))
    · have hjJc : j ∈ Jc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjJ⟩
      let k : Fin t := ⟨(Jc.filter (· < j)).card, (filter_lt_card_lt_card hjJc).trans_le hJc_le⟩
      have h1_iff : x₁ j = 1 ↔ x₂ j = 1 := by
        rw [← packBoolBits_eq_true_iff hJc_le hjJc, congrFun hq_eq k,
          packBoolBits_eq_true_iff hJc_le hjJc]
      exact hj_ne (pmOne_eq_of_eq_one_iff (mem_pmOneFinset_iff.mp hx₁_mem.1 j)
        (mem_pmOneFinset_iff.mp hx₂_mem.1 j) h1_iff)
  have hcard_le : X_y.card ≤
      Fintype.card (Fin t → Bool) * (GFam.card * Fintype.card (Fin s → Bool)) := by
    have h := Finset.card_le_card_of_injOn enc hmaps hinj
    rwa [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ] at h
  have hq_bd : ((Fintype.card (Fin t → Bool) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + 3 * lam)) :=
    card_fin_bool_le_rpow hqR_nonneg
  have hr_bd : ((Fintype.card (Fin s → Bool) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (τ * (n : ℝ)) :=
    card_fin_bool_le_rpow hrR_nonneg
  have hG_bd : (GFam.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * InformationTheory.binEntropyBase2 τ) := by
    simp only [GFam]
    exact card_finset_card_le n hτ0 hτ1.le
  calc
    (X_y.card : ℝ)
      ≤ (Fintype.card (Fin t → Bool) : ℝ) *
          ((GFam.card : ℝ) * (Fintype.card (Fin s → Bool) : ℝ)) := by exact_mod_cast hcard_le
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + 3 * lam)) *
          ((2 : ℝ) ^ ((n : ℝ) * InformationTheory.binEntropyBase2 τ) * (2 : ℝ) ^ (τ * n)) :=
        mul_le_mul hq_bd (mul_le_mul hG_bd hr_bd (Nat.cast_nonneg _) (by positivity))
          (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((n : ℝ) * (1 - β + 3 * lam) +
          ((n : ℝ) * InformationTheory.binEntropyBase2 τ + τ * n)) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    _ = (2 : ℝ) ^ ((n : ℝ) * (1 - β + 4 * lam)) := by
        congr 1
        have hτlam : (n : ℝ) * InformationTheory.binEntropyBase2 τ + τ * n = (n : ℝ) * lam := by
          calc
            (n : ℝ) * InformationTheory.binEntropyBase2 τ + τ * n
              = (n : ℝ) * (τ + InformationTheory.binEntropyBase2 τ) := by ring
            _ = (n : ℝ) * lam := by rw [hHτ]
        linarith

/-- **Bad-directions encoding bound (Lemma 6)**: for `B ⊆ pmOneFinset n` of size
`≥ 2^{β n}` with uniform distribution `Y`, and parameters `λ ∈ (0, 1]` with `λ n > 1` and
`κ, τ` satisfying `(1)`, the number of directions `x ∈ pmOneFinset n` with
`Pr_Y[|G(x, Y)| ≤ τ n] ≥ 2^{-λ n}` is at most `2^{n(1 - β + 6λ)}`. -/
theorem card_badX_le {n : ℕ} {B : Finset (Fin n → ℤ)} (hBsub : B ⊆ pmOneFinset n)
    (hBne : B.Nonempty) {β lam κ τ : ℝ} (hlam0 : 0 < lam)
    (hlamn : 1 < lam * n) (hBcard : (2 : ℝ) ^ (β * (n : ℝ)) ≤ (B.card : ℝ))
    (hκ0 : 0 < κ) (hκ1 : κ < 1 / 2) (hp1 : 1 / Real.logb 2 (1 / κ) ≤ 1 / 2)
    (hHκ : InformationTheory.binEntropyBase2 (1 / Real.logb 2 (1 / κ)) = lam)
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) (hHτ : τ + InformationTheory.binEntropyBase2 τ = lam)
    (η : ℝ) :
    (((pmOneFinset n).filter fun x ↦
        (2 : ℝ) ^ (-(lam * n)) ≤
          ((B.filter fun y ↦
            ((goodG (uniformFinsetPMF B hBne) κ η x y).card : ℝ) ≤ τ * n).card : ℝ) /
            (B.card : ℝ)).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (1 - β + 6 * lam)) := by
  classical
  let Y := uniformFinsetPMF B hBne
  let BadX := (pmOneFinset n).filter fun x ↦
    (2 : ℝ) ^ (-(lam * n)) ≤
      ((B.filter fun y ↦ ((goodG Y κ η x y).card : ℝ) ≤ τ * n).card : ℝ) / (B.card : ℝ)
  change (BadX.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + 6 * lam))
  let edge (x y : Fin n → ℤ) : Prop := ((goodG Y κ η x y).card : ℝ) ≤ τ * n
  let E := (BadX ×ˢ B).filter fun p ↦ edge p.1 p.2
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hBne.card_pos
  have hE_lower : (2 : ℝ) ^ (-(lam * n)) * (BadX.card : ℝ) * (B.card : ℝ) ≤ (E.card : ℝ) := by
    have hsum : (E.card : ℝ) = ∑ x ∈ BadX, ((B.filter fun y ↦ edge x y).card : ℝ) := by
      have hnat : E.card = ∑ x ∈ BadX, (B.filter fun y ↦ edge x y).card := by
        rw [Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun x _ ↦ (Finset.card_filter _ _).symm
      exact_mod_cast hnat
    rw [hsum]
    calc
      (2 : ℝ) ^ (-(lam * n)) * (BadX.card : ℝ) * (B.card : ℝ)
        = ∑ _x ∈ BadX, (2 : ℝ) ^ (-(lam * n)) * (B.card : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ BadX, ((B.filter fun y ↦ edge x y).card : ℝ) :=
          Finset.sum_le_sum fun x hx ↦ (le_div_iff₀ hBpos).mp (Finset.mem_filter.mp hx).2
  let Bsmall := B.filter fun y ↦ ((goodJ Y κ y).card : ℝ) ≤ (n : ℝ) * (β - 3 * lam)
  let Blarge := B.filter fun y ↦ (n : ℝ) * (β - 3 * lam) < ((goodJ Y κ y).card : ℝ)
  have hBsmall_le : (Bsmall.card : ℝ) ≤ (2 : ℝ) ^ (-(2 * lam * n)) * (B.card : ℝ) := by
    have h1 := card_badJ_le hBsub hBne β hκ0 hκ1 hp1 hHκ
    have h2 : (2 : ℝ) ^ ((n : ℝ) * (β - 2 * lam)) =
        (2 : ℝ) ^ (-(2 * lam * n)) * (2 : ℝ) ^ (β * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    exact h1.trans (h2.symm ▸ mul_le_mul_of_nonneg_left hBcard (by positivity))
  have hE_upper : (E.card : ℝ) ≤
      (2 : ℝ) ^ (-(2 * lam * n)) * (BadX.card : ℝ) * (B.card : ℝ) +
        (B.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (1 - β + 4 * lam)) := by
    have hsum : (E.card : ℝ) = ∑ y ∈ B, ((BadX.filter fun x ↦ edge x y).card : ℝ) := by
      have hnat : E.card = ∑ y ∈ B, (BadX.filter fun x ↦ edge x y).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        exact Finset.sum_congr rfl fun y _ ↦ (Finset.card_filter _ _).symm
      exact_mod_cast hnat
    have hpart : B = Bsmall ∪ Blarge := by
      ext y; simp only [Bsmall, Blarge, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hy
        rcases le_or_gt ((goodJ Y κ y).card : ℝ) ((n : ℝ) * (β - 3 * lam)) with h | h
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have hdisj : Disjoint Bsmall Blarge := Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
      linarith [(Finset.mem_filter.mp hy1).2, (Finset.mem_filter.mp hy2).2]
    have hsum_split : ∑ y ∈ B, ((BadX.filter fun x ↦ edge x y).card : ℝ) =
        (∑ y ∈ Bsmall, ((BadX.filter fun x ↦ edge x y).card : ℝ)) +
          ∑ y ∈ Blarge, ((BadX.filter fun x ↦ edge x y).card : ℝ) := by
      rw [← Finset.sum_union hdisj, ← hpart]
    rw [hsum, hsum_split]
    have h1 : ∑ y ∈ Bsmall, ((BadX.filter fun x ↦ edge x y).card : ℝ) ≤
        (2 : ℝ) ^ (-(2 * lam * n)) * (BadX.card : ℝ) * (B.card : ℝ) := by
      calc
        ∑ y ∈ Bsmall, ((BadX.filter fun x ↦ edge x y).card : ℝ)
          ≤ ∑ _y ∈ Bsmall, (BadX.card : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ by exact_mod_cast Finset.card_filter_le _ _
        _ = (Bsmall.card : ℝ) * (BadX.card : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ (-(2 * lam * n)) * (B.card : ℝ)) * (BadX.card : ℝ) :=
            mul_le_mul_of_nonneg_right hBsmall_le (Nat.cast_nonneg _)
        _ = (2 : ℝ) ^ (-(2 * lam * n)) * (BadX.card : ℝ) * (B.card : ℝ) := by ring
    have h2 : ∑ y ∈ Blarge, ((BadX.filter fun x ↦ edge x y).card : ℝ) ≤
        (B.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (1 - β + 4 * lam)) := by
      have hterm : ∀ y ∈ Blarge,
          ((BadX.filter fun x ↦ edge x y).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + 4 * lam)) := by
        intro y hy
        have hsub : BadX.filter (fun x ↦ edge x y) ⊆ (pmOneFinset n).filter fun x ↦ edge x y :=
          Finset.filter_subset_filter _ (Finset.filter_subset _ _)
        have hcard1 : ((BadX.filter fun x ↦ edge x y).card : ℝ) ≤
            (((pmOneFinset n).filter fun x ↦ edge x y).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        exact hcard1.trans (card_badX_given_largeJ hBsub hBne hlam0 hlamn hBcard hτ0 hτ1 hHτ η
          (Finset.mem_filter.mp hy).2)
      have hBlarge_le : (Blarge.card : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      calc
        ∑ y ∈ Blarge, ((BadX.filter fun x ↦ edge x y).card : ℝ)
          ≤ ∑ _y ∈ Blarge, (2 : ℝ) ^ ((n : ℝ) * (1 - β + 4 * lam)) := Finset.sum_le_sum hterm
        _ = (Blarge.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (1 - β + 4 * lam)) := by
            simp [nsmul_eq_mul]
        _ ≤ (B.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (1 - β + 4 * lam)) :=
            mul_le_mul_of_nonneg_right hBlarge_le (by positivity)
    exact add_le_add h1 h2
  have hdivB :
      ((2 : ℝ) ^ (-(lam * n)) - (2 : ℝ) ^ (-(2 * lam * n))) * (BadX.card : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * (1 - β + 4 * lam)) := by
    have hmul : (((2 : ℝ) ^ (-(lam * n)) - (2 : ℝ) ^ (-(2 * lam * n))) * (BadX.card : ℝ)) *
        (B.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + 4 * lam)) * (B.card : ℝ) := by
      linarith [hE_lower.trans hE_upper]
    exact le_of_mul_le_mul_right hmul hBpos
  have hgap : (2 : ℝ) ^ (-(2 * lam * n)) ≤
      (2 : ℝ) ^ (-(lam * n)) - (2 : ℝ) ^ (-(2 * lam * n)) := by
    have h2ge : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (lam * n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hlamn.le
    have hmul_eq : (2 : ℝ) ^ (lam * n) * (2 : ℝ) ^ (-(2 * lam * n)) =
        (2 : ℝ) ^ (-(lam * n)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have h2_eq : (2 : ℝ) * (2 : ℝ) ^ (-(2 * lam * n)) ≤ (2 : ℝ) ^ (-(lam * n)) := by
      calc
        (2 : ℝ) * (2 : ℝ) ^ (-(2 * lam * n))
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(2 * lam * n)) := by norm_num
        _ ≤ (2 : ℝ) ^ (lam * n) * (2 : ℝ) ^ (-(2 * lam * n)) :=
            mul_le_mul_of_nonneg_right h2ge (by positivity)
        _ = (2 : ℝ) ^ (-(lam * n)) := hmul_eq
    linarith
  have hstep : (2 : ℝ) ^ (-(2 * lam * n)) * (BadX.card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (1 - β + 4 * lam)) :=
    (mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg _)).trans hdivB
  calc
    (BadX.card : ℝ)
      = (2 : ℝ) ^ (2 * lam * n) * ((2 : ℝ) ^ (-(2 * lam * n)) * (BadX.card : ℝ)) := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ (2 : ℝ) ^ (2 * lam * n) * (2 : ℝ) ^ ((n : ℝ) * (1 - β + 4 * lam)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (2 : ℝ) ^ (2 * lam * n + (n : ℝ) * (1 - β + 4 * lam)) := by
        rw [← Real.rpow_add (by norm_num)]
    _ = (2 : ℝ) ^ ((n : ℝ) * (1 - β + 6 * lam)) := by congr 1; ring

end Encoding2

end Papers.arxiv_1811_06510
