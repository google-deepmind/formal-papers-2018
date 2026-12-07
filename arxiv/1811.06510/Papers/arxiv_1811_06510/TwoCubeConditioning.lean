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

public import Papers.arxiv_1811_06510.HypercubeEncoding

/-!
# Reverse-Order Conditioning and High-Entropy Sets on Discrete Two-Cubes

This module formalizes the reverse-order coordinate conditioning `μ_j(x)`, high-entropy set
`J'(x)`, and intersection `G(x, y) = J'(x) ∩ J(y)` on a discrete two-cube `A ⊆ ℤ^n` from
Section 4.2 of Rao and Yehudayoff, *"Anti-concentration in most directions"* (`arXiv:1811.06510v4`,
`CC BY 4.0`), together with the two-cube analogue of Lemma 5 obtained via
coordinate reversal:

1. **Two-cube `Fin.snoc` splitting and coordinate reversal (`sum_twoCubeFinset_snoc`,
   `twoCubeToRevPmOne`, `revPmOneToTwoCube`)**: relates non-degenerate two-cubes `twoCube u v`
   to `pmOneFinset n` via coordinate reversal and splits sums at `Fin.last n`.
2. **Suffix conditional probabilities (`suffixBranchMass`, `suffixMass`, `revCondMinProb`,
   `revGoodJ`, `twoCubeGoodG`)**: formalizes
   `μ_j(x) = min_{ε ∈ {u_j, v_j}} Pr[X_j = ε | X_{> j} = x_{> j}]`,
   `J'(x) = {j : μ_j(x) ≥ κ}`, and `G(x, y) = J'(x) ∩ J(y)`, along with last-coordinate
   conditional `PMF`s (`condInitPMF`).
3. **Reverse encoding bound (`card_badRevJ_le`)**: transfers `card_badJ_le` across coordinate
   reversal to bound `{x ∈ A₀ : |J'(x)| ≤ n(α - 3λ)}` by `2^{n(α - 2λ)}`.

## Main declarations

* `Papers.arxiv_1811_06510.revCondMinProb`, `Papers.arxiv_1811_06510.revGoodJ`,
  `Papers.arxiv_1811_06510.twoCubeGoodG`:
  reverse-order conditional minimum probability `μ_j(x)`, `J'(x)`, and `G(x, y)`.
* `Papers.arxiv_1811_06510.condInitPMF`:
  conditional distribution on `Fin n → ℤ` given the last coordinate `X_{n-1} = a`.
* `Papers.arxiv_1811_06510.card_badRevJ_le`:
  encoding upper bound on two-cube directions with small `J'(x)`.

## Source correspondence

* `main.tex` (`arXiv:1811.06510v4`):
  * Reverse conditioning `μ_j`, `J'(x)`, `G(x, y)` (Section 4.2, lines 1355–1366):
    `revCondMinProb`, `revGoodJ`, `twoCubeGoodG`.
  * Symmetric application of Lemma 5 to `J'(x)` (line 1821): `card_badRevJ_le`.
-/

@[expose] public section

open PaperLib
open scoped BigOperators ENNReal

namespace Papers.arxiv_1811_06510

section TwoCubeSplittingAndReversal

/-- Split a sum over `twoCubeFinset u v` on `Fin (n + 1)` by its last coordinate `u (Fin.last n)`
and `v (Fin.last n)`, assuming `u (Fin.last n) ≠ v (Fin.last n)`. -/
theorem sum_twoCubeFinset_snoc {n : ℕ} {M : Type*} [AddCommMonoid M]
    {u v : Fin (n + 1) → ℤ} (hne : u (Fin.last n) ≠ v (Fin.last n))
    (f : (Fin (n + 1) → ℤ) → M) :
    ∑ x ∈ twoCubeFinset u v, f x =
      ∑ z ∈ twoCubeFinset (Fin.init u) (Fin.init v), f (Fin.snoc z (u (Fin.last n))) +
        ∑ z ∈ twoCubeFinset (Fin.init u) (Fin.init v), f (Fin.snoc z (v (Fin.last n))) := by
  classical
  let snocU : (Fin n → ℤ) → Fin (n + 1) → ℤ := fun z ↦ Fin.snoc z (u (Fin.last n))
  let snocV : (Fin n → ℤ) → Fin (n + 1) → ℤ := fun z ↦ Fin.snoc z (v (Fin.last n))
  have hpart : twoCubeFinset u v =
      (twoCubeFinset (Fin.init u) (Fin.init v)).image snocU ∪
        (twoCubeFinset (Fin.init u) (Fin.init v)).image snocV := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, mem_twoCubeFinset_iff]
    constructor
    · intro hx
      have hinit : ∀ j : Fin n, Fin.init x j = Fin.init u j ∨ Fin.init x j = Fin.init v j :=
        fun j ↦ hx j.castSucc
      rcases hx (Fin.last n) with hu | hv
      · left
        refine ⟨Fin.init x, hinit, ?_⟩
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [snocU] using hu.symm
        · simp [snocU, Fin.init]
      · right
        refine ⟨Fin.init x, hinit, ?_⟩
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [snocV] using hv.symm
        · simp [snocV, Fin.init]
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · intro i
        refine Fin.lastCases (Or.inl ?_) (fun j ↦ ?_) i
        · simp [snocU]
        · simpa [snocU, Fin.init] using hz j
      · intro i
        refine Fin.lastCases (Or.inr ?_) (fun j ↦ ?_) i
        · simp [snocV]
        · simpa [snocV, Fin.init] using hz j
  have hdisj :
      Disjoint ((twoCubeFinset (Fin.init u) (Fin.init v)).image snocU)
        ((twoCubeFinset (Fin.init u) (Fin.init v)).image snocV) := by
    rw [Finset.disjoint_left]
    rintro x hxU hxV
    rcases Finset.mem_image.mp hxU with ⟨z₁, _, rfl⟩
    rcases Finset.mem_image.mp hxV with ⟨z₂, _, hz⟩
    have hlast := congrFun hz (Fin.last n)
    simp only [snocU, snocV, Fin.snoc_last] at hlast
    exact hne hlast.symm
  have hinjU : Function.Injective snocU := by
    intro a b hab
    ext j
    simpa [snocU] using congrFun hab j.castSucc
  have hinjV : Function.Injective snocV := by
    intro a b hab
    ext j
    simpa [snocV] using congrFun hab j.castSucc
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinjU h),
    Finset.sum_image (fun _ _ _ _ h ↦ hinjV h)]

/-- Any `PMF (Fin n → ℤ)` supported in `twoCube u v` has real weights summing to `1` over
`twoCubeFinset u v`. -/
theorem sum_twoCubeFinset_toReal_eq_one {n : ℕ} {u v : Fin n → ℤ} {X : PMF (Fin n → ℤ)}
    (hX : X.support ⊆ twoCube u v) :
    ∑ x ∈ twoCubeFinset u v, (X x).toReal = 1 := by
  have hzero : ∀ x : Fin n → ℤ, x ∉ twoCubeFinset u v → X x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ X.support := (PMF.mem_support_iff X x).mpr hne
    exact hx (Finset.mem_coe.mp (coe_twoCubeFinset u v ▸ hX hmem))
  have hhas : HasSum (fun x ↦ X x) (∑ x ∈ twoCubeFinset u v, X x) :=
    hasSum_sum_of_ne_finset_zero hzero
  have henn : ∑ x ∈ twoCubeFinset u v, X x = 1 := hhas.tsum_eq.symm.trans X.tsum_coe
  have hto := congrArg ENNReal.toReal henn
  rw [ENNReal.toReal_sum (fun x _ ↦ X.apply_ne_top x), ENNReal.toReal_one] at hto
  exact hto

/-- Map a vector in `twoCube u v` to `{±1}^n` in reverse coordinate order. -/
def twoCubeToRevPmOne {n : ℕ} (u _v x : Fin n → ℤ) (j : Fin n) : ℤ :=
  if x (Fin.rev j) = u (Fin.rev j) then 1 else -1

/-- Definitional unfolding of `twoCubeToRevPmOne`. -/
theorem twoCubeToRevPmOne_def {n : ℕ} (u v x : Fin n → ℤ) (j : Fin n) :
    twoCubeToRevPmOne u v x j = if x (Fin.rev j) = u (Fin.rev j) then 1 else -1 :=
  rfl

/-- Inverse map from `{±1}^n` (in reverse coordinate order) back to `twoCube u v`. -/
def revPmOneToTwoCube {n : ℕ} (u v z : Fin n → ℤ) (j : Fin n) : ℤ :=
  if z (Fin.rev j) = 1 then u j else v j

/-- Definitional unfolding of `revPmOneToTwoCube`. -/
theorem revPmOneToTwoCube_def {n : ℕ} (u v z : Fin n → ℤ) (j : Fin n) :
    revPmOneToTwoCube u v z j = if z (Fin.rev j) = 1 then u j else v j :=
  rfl

/-- Image of `twoCubeToRevPmOne` always lies in `pmOneFinset n`. -/
theorem twoCubeToRevPmOne_mem {n : ℕ} (u v x : Fin n → ℤ) :
    twoCubeToRevPmOne u v x ∈ pmOneFinset n := by
  rw [mem_pmOneFinset_iff]
  intro j
  rw [twoCubeToRevPmOne_def]
  split_ifs <;> simp

/-- Image of `revPmOneToTwoCube` always lies in `twoCubeFinset u v`. -/
theorem revPmOneToTwoCube_mem {n : ℕ} (u v z : Fin n → ℤ) :
    revPmOneToTwoCube u v z ∈ twoCubeFinset u v := by
  rw [mem_twoCubeFinset_iff]
  intro j
  rw [revPmOneToTwoCube_def]
  split_ifs <;> simp

/-- Left inverse on `twoCubeFinset u v`. -/
theorem revPmOneToTwoCube_leftInv {n : ℕ} {u v x : Fin n → ℤ} (hx : x ∈ twoCubeFinset u v) :
    revPmOneToTwoCube u v (twoCubeToRevPmOne u v x) = x := by
  rw [mem_twoCubeFinset_iff] at hx
  ext j
  rw [revPmOneToTwoCube_def, twoCubeToRevPmOne_def, Fin.rev_rev]
  rcases hx j with hu | hv
  · simp [hu]
  · by_cases hxu : x j = u j
    · simp [hxu]
    · rw [hv] at hxu
      simp [hv, hxu]

/-- Right inverse on `pmOneFinset n` when `u j ≠ v j` for all `j`. -/
theorem twoCubeToRevPmOne_rightInv {n : ℕ} {u v z : Fin n → ℤ}
    (huv : ∀ j : Fin n, u j ≠ v j) (hz : z ∈ pmOneFinset n) :
    twoCubeToRevPmOne u v (revPmOneToTwoCube u v z) = z := by
  rw [mem_pmOneFinset_iff] at hz
  ext j
  rw [twoCubeToRevPmOne_def, revPmOneToTwoCube_def, Fin.rev_rev]
  rcases hz j with h1 | hm1
  · simp [h1]
  · have hne : v (Fin.rev j) ≠ u (Fin.rev j) := (huv (Fin.rev j)).symm
    simp [hm1, hne]

/-- Injectivity of `twoCubeToRevPmOne` on `twoCubeFinset u v`. -/
theorem twoCubeToRevPmOne_injOn {n : ℕ} (u v : Fin n → ℤ) :
    (twoCubeFinset u v : Set (Fin n → ℤ)).InjOn (twoCubeToRevPmOne u v) := by
  intro x₁ hx₁ x₂ hx₂ h
  have h1 := revPmOneToTwoCube_leftInv (Finset.mem_coe.mp hx₁)
  have h2 := revPmOneToTwoCube_leftInv (Finset.mem_coe.mp hx₂)
  rw [← h1, h, h2]

end TwoCubeSplittingAndReversal

section SuffixConditioning

/-- Unnormalized suffix-conditioned probability mass `Pr[X_{> j} = x_{> j} ∧ X_j = ε]` for a
distribution `X` on `twoCube u v`. -/
noncomputable def suffixBranchMass {n : ℕ} (u v : Fin n → ℤ) (X : PMF (Fin n → ℤ))
    (j : Fin n) (x : Fin n → ℤ) (ε : ℤ) : ℝ :=
  ∑ w ∈ (twoCubeFinset u v).filter (fun w ↦ (∀ i : Fin n, j < i → w i = x i) ∧ w j = ε),
    (X w).toReal

/-- Definitional unfolding of `suffixBranchMass`. -/
theorem suffixBranchMass_def {n : ℕ} (u v : Fin n → ℤ) (X : PMF (Fin n → ℤ))
    (j : Fin n) (x : Fin n → ℤ) (ε : ℤ) :
    suffixBranchMass u v X j x ε =
      ∑ w ∈ (twoCubeFinset u v).filter (fun w ↦ (∀ i : Fin n, j < i → w i = x i) ∧ w j = ε),
        (X w).toReal :=
  rfl

/-- Unnormalized suffix probability mass `Pr[X_{> j} = x_{> j}]`. -/
noncomputable def suffixMass {n : ℕ} (u v : Fin n → ℤ) (X : PMF (Fin n → ℤ))
    (j : Fin n) (x : Fin n → ℤ) : ℝ :=
  suffixBranchMass u v X j x (u j) + suffixBranchMass u v X j x (v j)

/-- Definitional unfolding of `suffixMass`. -/
theorem suffixMass_def {n : ℕ} (u v : Fin n → ℤ) (X : PMF (Fin n → ℤ))
    (j : Fin n) (x : Fin n → ℤ) :
    suffixMass u v X j x = suffixBranchMass u v X j x (u j) + suffixBranchMass u v X j x (v j) :=
  rfl

/-- `suffixBranchMass` is nonnegative. -/
theorem suffixBranchMass_nonneg {n : ℕ} (u v : Fin n → ℤ) (X : PMF (Fin n → ℤ))
    (j : Fin n) (x : Fin n → ℤ) (ε : ℤ) :
    0 ≤ suffixBranchMass u v X j x ε :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- `suffixMass` is nonnegative. -/
theorem suffixMass_nonneg {n : ℕ} (u v : Fin n → ℤ) (X : PMF (Fin n → ℤ))
    (j : Fin n) (x : Fin n → ℤ) :
    0 ≤ suffixMass u v X j x :=
  add_nonneg (suffixBranchMass_nonneg u v X j x (u j))
    (suffixBranchMass_nonneg u v X j x (v j))

/-- When `u j ≠ v j`, `suffixMass u v X j x` equals the sum of `(X w).toReal` over all
`w ∈ twoCubeFinset u v` matching `x` on `> j`. -/
theorem suffixMass_eq_sum {n : ℕ} {u v : Fin n → ℤ} {j : Fin n} (hne : u j ≠ v j)
    (X : PMF (Fin n → ℤ)) (x : Fin n → ℤ) :
    suffixMass u v X j x =
      ∑ w ∈ (twoCubeFinset u v).filter (fun w ↦ ∀ i : Fin n, j < i → w i = x i),
        (X w).toReal := by
  classical
  let sU := (twoCubeFinset u v).filter (fun w ↦ (∀ i : Fin n, j < i → w i = x i) ∧ w j = u j)
  let sV := (twoCubeFinset u v).filter (fun w ↦ (∀ i : Fin n, j < i → w i = x i) ∧ w j = v j)
  let s := (twoCubeFinset u v).filter (fun w ↦ ∀ i : Fin n, j < i → w i = x i)
  have hunion : sU ∪ sV = s := by
    ext w
    simp only [sU, sV, s, Finset.mem_union, Finset.mem_filter, mem_twoCubeFinset_iff]
    constructor
    · rintro (⟨⟨hw, hsuf, _⟩⟩ | ⟨⟨hw, hsuf, _⟩⟩)
      · exact ⟨hw, hsuf⟩
      · exact ⟨hw, hsuf⟩
    · rintro ⟨hw, hsuf⟩
      rcases hw j with hu | hv
      · exact Or.inl ⟨hw, hsuf, hu⟩
      · exact Or.inr ⟨hw, hsuf, hv⟩
  have hdisj : Disjoint sU sV := by
    rw [Finset.disjoint_left]
    intro w hwU hwV
    simp only [sU, sV, Finset.mem_filter] at hwU hwV
    exact hne (hwU.2.2.symm.trans hwV.2.2)
  change (∑ w ∈ sU, (X w).toReal) + ∑ w ∈ sV, (X w).toReal = ∑ w ∈ s, (X w).toReal
  rw [← Finset.sum_union hdisj, hunion]

/-- `suffixBranchMass` depends only on coordinates `> j`. -/
theorem suffixBranchMass_eq_of_suffix {n : ℕ} (u v : Fin n → ℤ) (X : PMF (Fin n → ℤ))
    {j : Fin n} {x₁ x₂ : Fin n → ℤ} (h : ∀ i : Fin n, j < i → x₁ i = x₂ i) (ε : ℤ) :
    suffixBranchMass u v X j x₁ ε = suffixBranchMass u v X j x₂ ε := by
  classical
  have hfilt :
      (twoCubeFinset u v).filter (fun w ↦ (∀ i : Fin n, j < i → w i = x₁ i) ∧ w j = ε) =
        (twoCubeFinset u v).filter (fun w ↦ (∀ i : Fin n, j < i → w i = x₂ i) ∧ w j = ε) := by
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, hs, hj⟩; exact ⟨hw, fun i hi ↦ (hs i hi).trans (h i hi), hj⟩
    · rintro ⟨hw, hs, hj⟩; exact ⟨hw, fun i hi ↦ (hs i hi).trans (h i hi).symm, hj⟩
  rw [suffixBranchMass_def, suffixBranchMass_def, hfilt]

/-- `suffixMass` depends only on coordinates `> j`. -/
theorem suffixMass_eq_of_suffix {n : ℕ} (u v : Fin n → ℤ) (X : PMF (Fin n → ℤ))
    {j : Fin n} {x₁ x₂ : Fin n → ℤ} (h : ∀ i : Fin n, j < i → x₁ i = x₂ i) :
    suffixMass u v X j x₁ = suffixMass u v X j x₂ := by
  rw [suffixMass_def, suffixBranchMass_eq_of_suffix u v X h (u j),
    suffixBranchMass_eq_of_suffix u v X h (v j), suffixMass_def]

/-- Reverse-order conditional minimum coordinate probability
`μ_j(x) = min_{ε ∈ {u_j, v_j}} Pr[X_j = ε | X_{> j} = x_{> j}]`. -/
noncomputable def revCondMinProb {n : ℕ} (u v : Fin n → ℤ) (X : PMF (Fin n → ℤ))
    (j : Fin n) (x : Fin n → ℤ) : ℝ :=
  min (suffixBranchMass u v X j x (u j) / suffixMass u v X j x)
    (suffixBranchMass u v X j x (v j) / suffixMass u v X j x)

/-- Definitional unfolding of `revCondMinProb`. -/
theorem revCondMinProb_def {n : ℕ} (u v : Fin n → ℤ) (X : PMF (Fin n → ℤ))
    (j : Fin n) (x : Fin n → ℤ) :
    revCondMinProb u v X j x =
      min (suffixBranchMass u v X j x (u j) / suffixMass u v X j x)
        (suffixBranchMass u v X j x (v j) / suffixMass u v X j x) :=
  rfl

/-- `revCondMinProb` is nonnegative. -/
theorem revCondMinProb_nonneg {n : ℕ} (u v : Fin n → ℤ) (X : PMF (Fin n → ℤ))
    (j : Fin n) (x : Fin n → ℤ) :
    0 ≤ revCondMinProb u v X j x := by
  refine le_min ?_ ?_
  · exact div_nonneg (suffixBranchMass_nonneg u v X j x (u j)) (suffixMass_nonneg u v X j x)
  · exact div_nonneg (suffixBranchMass_nonneg u v X j x (v j)) (suffixMass_nonneg u v X j x)

/-- `revCondMinProb` is at most `1 / 2`. -/
theorem revCondMinProb_le_half {n : ℕ} (u v : Fin n → ℤ) (X : PMF (Fin n → ℤ))
    (j : Fin n) (x : Fin n → ℤ) :
    revCondMinProb u v X j x ≤ 1 / 2 := by
  by_cases h0 : suffixMass u v X j x = 0
  · simp [revCondMinProb_def, h0]
  have hsum : suffixBranchMass u v X j x (u j) / suffixMass u v X j x +
      suffixBranchMass u v X j x (v j) / suffixMass u v X j x = 1 := by
    rw [← add_div, ← suffixMass_def, div_self h0]
  rw [revCondMinProb_def]
  linarith [min_le_left (suffixBranchMass u v X j x (u j) / suffixMass u v X j x)
      (suffixBranchMass u v X j x (v j) / suffixMass u v X j x),
    min_le_right (suffixBranchMass u v X j x (u j) / suffixMass u v X j x)
      (suffixBranchMass u v X j x (v j) / suffixMass u v X j x)]

/-- `revCondMinProb` depends only on coordinates `> j`. -/
theorem revCondMinProb_eq_of_suffix {n : ℕ} (u v : Fin n → ℤ) (X : PMF (Fin n → ℤ))
    {j : Fin n} {x₁ x₂ : Fin n → ℤ} (h : ∀ i : Fin n, j < i → x₁ i = x₂ i) :
    revCondMinProb u v X j x₁ = revCondMinProb u v X j x₂ := by
  rw [revCondMinProb_def, suffixBranchMass_eq_of_suffix u v X h (u j),
    suffixBranchMass_eq_of_suffix u v X h (v j), suffixMass_eq_of_suffix u v X h,
    revCondMinProb_def]

/-- Reverse-order high-entropy coordinate set `J'(x) = {j : μ_j(x) ≥ κ}`. -/
noncomputable def revGoodJ {n : ℕ} (u v : Fin n → ℤ) (X : PMF (Fin n → ℤ))
    (κ : ℝ) (x : Fin n → ℤ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n ↦ κ ≤ revCondMinProb u v X j x

/-- Membership characterization for `revGoodJ`. -/
theorem mem_revGoodJ_iff {n : ℕ} {u v : Fin n → ℤ} {X : PMF (Fin n → ℤ)}
    {κ : ℝ} {x : Fin n → ℤ} {j : Fin n} :
    j ∈ revGoodJ u v X κ x ↔ κ ≤ revCondMinProb u v X j x := by
  classical
  simp [revGoodJ]

/-- Two-cube joint good coordinate set `G(x, y) = J'(x) ∩ J(y)` (Section 4.2, line 1365). -/
noncomputable def twoCubeGoodG {n : ℕ} (u v : Fin n → ℤ) (X Y : PMF (Fin n → ℤ))
    (κ : ℝ) (x y : Fin n → ℤ) : Finset (Fin n) :=
  revGoodJ u v X κ x ∩ goodJ Y κ y

/-- Definitional unfolding of `twoCubeGoodG`. -/
theorem twoCubeGoodG_def {n : ℕ} (u v : Fin n → ℤ) (X Y : PMF (Fin n → ℤ))
    (κ : ℝ) (x y : Fin n → ℤ) :
    twoCubeGoodG u v X Y κ x y = revGoodJ u v X κ x ∩ goodJ Y κ y :=
  rfl

/-- Membership characterization for `twoCubeGoodG`. -/
theorem mem_twoCubeGoodG_iff {n : ℕ} {u v : Fin n → ℤ} {X Y : PMF (Fin n → ℤ)}
    {κ : ℝ} {x y : Fin n → ℤ} {j : Fin n} :
    j ∈ twoCubeGoodG u v X Y κ x y ↔
      κ ≤ revCondMinProb u v X j x ∧ κ ≤ condMinProb Y j y := by
  simp only [twoCubeGoodG, Finset.mem_inter, mem_revGoodJ_iff, mem_goodJ_iff]

/-- Express `suffixBranchMass` at the last coordinate `Fin.last n` as a sum over
`twoCubeFinset (Fin.init u) (Fin.init v)`. -/
theorem suffixBranchMass_last_eq_sum {n : ℕ} {u v : Fin (n + 1) → ℤ}
    (X : PMF (Fin (n + 1) → ℤ)) {a : ℤ} (ha : a = u (Fin.last n) ∨ a = v (Fin.last n)) :
    suffixBranchMass u v X (Fin.last n) (fun _ ↦ 1) a =
      ∑ z ∈ twoCubeFinset (Fin.init u) (Fin.init v), (X (Fin.snoc z a)).toReal := by
  classical
  rw [suffixBranchMass_def]
  symm
  refine Finset.sum_bij (fun z _ ↦ Fin.snoc z a) ?_ ?_ ?_ ?_
  · intro z hz
    rw [mem_twoCubeFinset_iff] at hz
    rw [Finset.mem_filter, mem_twoCubeFinset_iff]
    refine ⟨?_, fun i hi ↦ absurd hi (not_lt_of_ge (Fin.le_last i)), by simp⟩
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [Fin.snoc_last] using ha
    · simpa [Fin.snoc_castSucc, Fin.init] using hz j
  · intro z₁ _ z₂ _ hz
    ext j
    simpa using congrFun hz j.castSucc
  · intro w hw
    rw [Finset.mem_filter, mem_twoCubeFinset_iff] at hw
    refine ⟨Fin.init w, mem_twoCubeFinset_iff.mpr fun j ↦ hw.1 j.castSucc, ?_⟩
    ext i
    refine Fin.lastCases (by simp [hw.2.2]) (fun j ↦ by simp [Fin.init]) i
  · intro _ _
    rfl

/-- Conditional distribution of `Fin.init X` given `X (Fin.last n) = a`, when the marginal
probability `Pr[X (Fin.last n) = a]` is positive. -/
noncomputable def condInitPMF {n : ℕ} (u v : Fin (n + 1) → ℤ) (X : PMF (Fin (n + 1) → ℤ))
    (a : ℤ) (hpos : 0 < suffixBranchMass u v X (Fin.last n) (fun _ ↦ 1) a) :
    PMF (Fin n → ℤ) :=
  PMF.ofFinset
    (fun z ↦ if z ∈ twoCubeFinset (Fin.init u) (Fin.init v) then
      X (Fin.snoc z a) / ENNReal.ofReal (suffixBranchMass u v X (Fin.last n) (fun _ ↦ 1) a)
    else 0)
    (twoCubeFinset (Fin.init u) (Fin.init v))
    (by
      let p := suffixBranchMass u v X (Fin.last n) (fun _ ↦ 1) a
      have hp_eq : ∑ z ∈ twoCubeFinset (Fin.init u) (Fin.init v), X (Fin.snoc z a) =
          ENNReal.ofReal p := by
        have ha : a = u (Fin.last n) ∨ a = v (Fin.last n) := by
          by_contra hnot
          have h0 : p = 0 := by
            change suffixBranchMass u v X (Fin.last n) (fun _ ↦ 1) a = 0
            rw [suffixBranchMass_def]
            refine Finset.sum_eq_zero fun w hw ↦ ?_
            rw [Finset.mem_filter, mem_twoCubeFinset_iff] at hw
            exact absurd (hw.2.2 ▸ hw.1 (Fin.last n)) hnot
          exact hpos.ne' h0
        have hp_real : p =
            ∑ z ∈ twoCubeFinset (Fin.init u) (Fin.init v), (X (Fin.snoc z a)).toReal :=
          suffixBranchMass_last_eq_sum X ha
        rw [hp_real, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        exact (ENNReal.ofReal_toReal (X.apply_ne_top _)).symm
      have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
      have hpTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
      calc
        ∑ z ∈ twoCubeFinset (Fin.init u) (Fin.init v),
            (if z ∈ twoCubeFinset (Fin.init u) (Fin.init v) then
              X (Fin.snoc z a) / ENNReal.ofReal p
            else 0)
          = ∑ z ∈ twoCubeFinset (Fin.init u) (Fin.init v),
              X (Fin.snoc z a) * (ENNReal.ofReal p)⁻¹ := by
                refine Finset.sum_congr rfl fun z hz ↦ ?_
                simp [hz, div_eq_mul_inv]
        _ = (∑ z ∈ twoCubeFinset (Fin.init u) (Fin.init v), X (Fin.snoc z a)) *
              (ENNReal.ofReal p)⁻¹ := by
                rw [← Finset.sum_mul]
        _ = ENNReal.ofReal p * (ENNReal.ofReal p)⁻¹ := by rw [hp_eq]
        _ = 1 := ENNReal.mul_inv_cancel hp0 hpTop)
    (fun z hz ↦ by simp [hz])

/-- Support of `condInitPMF` is contained in `twoCube (Fin.init u) (Fin.init v)`. -/
theorem condInitPMF_support_subset {n : ℕ} {u v : Fin (n + 1) → ℤ}
    (X : PMF (Fin (n + 1) → ℤ)) {a : ℤ}
    (hpos : 0 < suffixBranchMass u v X (Fin.last n) (fun _ ↦ 1) a) :
    (condInitPMF u v X a hpos).support ⊆ twoCube (Fin.init u) (Fin.init v) := by
  intro z hz
  dsimp [condInitPMF] at hz
  rw [PMF.mem_support_ofFinset_iff] at hz
  exact (coe_twoCubeFinset (Fin.init u) (Fin.init v)) ▸ Finset.mem_coe.mpr hz.1

/-- Real probability values of `condInitPMF` on `twoCubeFinset (Fin.init u) (Fin.init v)`. -/
theorem condInitPMF_toReal {n : ℕ} {u v : Fin (n + 1) → ℤ} (X : PMF (Fin (n + 1) → ℤ))
    {a : ℤ} (hpos : 0 < suffixBranchMass u v X (Fin.last n) (fun _ ↦ 1) a) {z : Fin n → ℤ}
    (hz : z ∈ twoCubeFinset (Fin.init u) (Fin.init v)) :
    (condInitPMF u v X a hpos z).toReal =
      (X (Fin.snoc z a)).toReal / suffixBranchMass u v X (Fin.last n) (fun _ ↦ 1) a := by
  rw [condInitPMF, PMF.ofFinset_apply]
  simp only [hz, ↓reduceIte, ENNReal.toReal_div, ENNReal.toReal_ofReal hpos.le]

/-- Conditioning `X` on its last coordinate `X (Fin.last n) = a` preserves `revCondMinProb`
at all earlier coordinates `i.castSucc`. -/
theorem revCondMinProb_condInitPMF {n : ℕ} {u v : Fin (n + 1) → ℤ}
    (X : PMF (Fin (n + 1) → ℤ)) {a : ℤ} (ha : a = u (Fin.last n) ∨ a = v (Fin.last n))
    (hpos : 0 < suffixBranchMass u v X (Fin.last n) (fun _ ↦ 1) a)
    (i : Fin n) (z : Fin n → ℤ) :
    revCondMinProb (Fin.init u) (Fin.init v) (condInitPMF u v X a hpos) i z =
      revCondMinProb u v X i.castSucc (Fin.snoc z a) := by
  classical
  let p := suffixBranchMass u v X (Fin.last n) (fun _ ↦ 1) a
  have hbranch : ∀ ε : ℤ,
      suffixBranchMass (Fin.init u) (Fin.init v) (condInitPMF u v X a hpos) i z ε =
        suffixBranchMass u v X i.castSucc (Fin.snoc z a) ε / p := by
    intro ε
    rw [suffixBranchMass_def, suffixBranchMass_def, Finset.sum_div]
    refine Finset.sum_bij (fun w' _ ↦ Fin.snoc w' a) ?_ ?_ ?_ ?_
    · intro w' hw'
      rw [Finset.mem_filter, mem_twoCubeFinset_iff] at hw' ⊢
      refine ⟨?_, ?_, ?_⟩
      · intro k
        refine Fin.lastCases (by simpa using ha) (fun j ↦ ?_) k
        simpa [Fin.snoc_castSucc, Fin.init] using hw'.1 j
      · intro k
        refine Fin.lastCases (fun _ ↦ by simp [Fin.snoc_last]) (fun j hj ↦ ?_) k
        have hij : i < j := (Fin.castSucc_lt_castSucc_iff).mp hj
        simpa [Fin.snoc_castSucc] using hw'.2.1 j hij
      · simpa [Fin.snoc_castSucc] using hw'.2.2
    · intro w₁ _ w₂ _ hw
      ext j
      simpa using congrFun hw j.castSucc
    · intro w hw
      rw [Finset.mem_filter, mem_twoCubeFinset_iff] at hw
      have hw_last : w (Fin.last n) = a := by
        simpa [Fin.snoc_last] using hw.2.1 (Fin.last n) (Fin.castSucc_lt_last i)
      refine ⟨Fin.init w, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_twoCubeFinset_iff]
        refine ⟨fun j ↦ hw.1 j.castSucc, fun j hj ↦ ?_, hw.2.2⟩
        have hkj := hw.2.1 j.castSucc ((Fin.castSucc_lt_castSucc_iff).mpr hj)
        simpa [Fin.snoc_castSucc, Fin.init] using hkj
      · ext k
        refine Fin.lastCases (by simp [hw_last]) (fun j ↦ by simp [Fin.init]) k
    · intro w' hw'
      rw [condInitPMF_toReal X hpos (Finset.mem_filter.mp hw').1]
  have hden :
      suffixMass (Fin.init u) (Fin.init v) (condInitPMF u v X a hpos) i z =
        suffixMass u v X i.castSucc (Fin.snoc z a) / p := by
    rw [suffixMass_def, suffixMass_def, hbranch (Fin.init u i), hbranch (Fin.init v i),
      add_div]
    rfl
  rw [revCondMinProb_def, revCondMinProb_def, hbranch (Fin.init u i),
    hbranch (Fin.init v i), hden]
  have hru :
      (suffixBranchMass u v X i.castSucc (Fin.snoc z a) (Fin.init u i) / p) /
          (suffixMass u v X i.castSucc (Fin.snoc z a) / p) =
        suffixBranchMass u v X i.castSucc (Fin.snoc z a) (u i.castSucc) /
          suffixMass u v X i.castSucc (Fin.snoc z a) := by
    rw [div_div_div_cancel_right₀ hpos.ne']
    rfl
  have hrv :
      (suffixBranchMass u v X i.castSucc (Fin.snoc z a) (Fin.init v i) / p) /
          (suffixMass u v X i.castSucc (Fin.snoc z a) / p) =
        suffixBranchMass u v X i.castSucc (Fin.snoc z a) (v i.castSucc) /
          suffixMass u v X i.castSucc (Fin.snoc z a) := by
    rw [div_div_div_cancel_right₀ hpos.ne']
    rfl
  rw [hru, hrv]

end SuffixConditioning

section ReverseEncodingBound

/-- **Reverse-order encoding upper bound (symmetric Lemma 5 for `J'(x)`)**:
for any nonempty `A₀ ⊆ twoCubeFinset u v` on a non-degenerate two-cube (`∀ j, u j ≠ v j`) with
uniform distribution `X` and parameters `0 < κ < 1 / 2`, `1 / log₂(1 / κ) ≤ 1 / 2`,
`λ = H₂(1 / log₂(1 / κ))`, the number of `x ∈ A₀` with `|revGoodJ u v X κ x| ≤ n(α - 3λ)` is
at most `2^{n(α - 2λ)}`. -/
theorem card_badRevJ_le {n : ℕ} {u v : Fin n → ℤ} (huv : ∀ j : Fin n, u j ≠ v j)
    {A₀ : Finset (Fin n → ℤ)} (hAsub : A₀ ⊆ twoCubeFinset u v) (hA₀ne : A₀.Nonempty)
    (α : ℝ) {lam κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1 / 2)
    (hp1 : 1 / Real.logb 2 (1 / κ) ≤ 1 / 2)
    (hH : InformationTheory.binEntropyBase2 (1 / Real.logb 2 (1 / κ)) = lam) :
    ((A₀.filter fun x ↦
        ((revGoodJ u v (uniformFinsetPMF A₀ hA₀ne) κ x).card : ℝ) ≤
          (n : ℝ) * (α - 3 * lam)).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (α - 2 * lam)) := by
  classical
  let e : (Fin n → ℤ) → Fin n → ℤ := twoCubeToRevPmOne u v
  let B_rev : Finset (Fin n → ℤ) := A₀.image e
  have hBrev_sub : B_rev ⊆ pmOneFinset n := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    exact twoCubeToRevPmOne_mem u v x
  have hBrev_ne : B_rev.Nonempty := hA₀ne.image e
  let X := uniformFinsetPMF A₀ hA₀ne
  let Y_rev := uniformFinsetPMF B_rev hBrev_ne
  have he_inj : (A₀ : Set (Fin n → ℤ)).InjOn e :=
    (twoCubeToRevPmOne_injOn u v).mono (by exact_mod_cast hAsub)
  have hcard_eq : B_rev.card = A₀.card := Finset.card_image_of_injOn he_inj
  have hprob_eq : ∀ w ∈ twoCubeFinset u v,
      (Y_rev (e w)).toReal = (X w).toReal := by
    intro w hw
    rw [uniformFinsetPMF_toReal hBrev_ne (e w), uniformFinsetPMF_toReal hA₀ne w, hcard_eq]
    have hmem_iff : e w ∈ B_rev ↔ w ∈ A₀ := by
      refine ⟨fun h ↦ ?_, fun h ↦ Finset.mem_image_of_mem e h⟩
      rcases Finset.mem_image.mp h with ⟨w', hw', hww'⟩
      have heq := (twoCubeToRevPmOne_injOn u v) (Finset.mem_coe.mpr (hAsub hw'))
        (Finset.mem_coe.mpr hw) hww'
      exact heq ▸ hw'
    simp only [hmem_iff]
  have hbranch_eq : ∀ (j : Fin n) (x : Fin n → ℤ) (ε : ℤ),
      x ∈ twoCubeFinset u v → (ε = u j ∨ ε = v j) →
      suffixBranchMass u v X j x ε =
        prefixBranchMass Y_rev (Fin.rev j) (e x) (if ε = u j then 1 else -1) := by
    intro j x _ hx hε
    rw [suffixBranchMass_def, prefixBranchMass_def]
    refine Finset.sum_bij (fun w _ ↦ e w) ?_ ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw
      rw [Finset.mem_filter]
      refine ⟨twoCubeToRevPmOne_mem u v w, ?_, ?_⟩
      · intro i hi
        have hi_lt : j < Fin.rev i := by
          rw [← Fin.rev_rev j]
          exact Fin.rev_lt_rev.mpr hi
        have hwi := hw.2.1 (Fin.rev i) hi_lt
        simp only [e, twoCubeToRevPmOne_def]
        rw [hwi]
      · simp only [e, twoCubeToRevPmOne_def, Fin.rev_rev, hw.2.2]
    · intro w₁ hw₁ w₂ hw₂ hww
      exact twoCubeToRevPmOne_injOn u v
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hw₁).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hw₂).1) hww
    · intro z hz
      rw [Finset.mem_filter] at hz
      let w := revPmOneToTwoCube u v z
      have hw_cube : w ∈ twoCubeFinset u v := revPmOneToTwoCube_mem u v z
      have hew : e w = z := twoCubeToRevPmOne_rightInv huv hz.1
      refine ⟨w, Finset.mem_filter.mpr ⟨hw_cube, ?_, ?_⟩, hew⟩
      · intro i hi
        have hrev : Fin.rev i < Fin.rev j := Fin.rev_lt_rev.mpr hi
        have hzi := hz.2.1 (Fin.rev i) hrev
        have hxi_mem : x i = u i ∨ x i = v i := (mem_twoCubeFinset_iff.mp hx) i
        have hw_mem : w i = u i ∨ w i = v i := (mem_twoCubeFinset_iff.mp hw_cube) i
        rw [← hew] at hzi
        simp only [e, twoCubeToRevPmOne_def, Fin.rev_rev] at hzi
        rcases hxi_mem with hxu | hxv
        · by_cases hwu : w i = u i
          · exact hwu.trans hxu.symm
          · simp [hwu, hxu] at hzi
        · have hxne : x i ≠ u i := fun h ↦ huv i (h.symm.trans hxv)
          by_cases hwu : w i = u i
          · simp [hwu, hxne] at hzi
          · exact (hw_mem.resolve_left hwu).trans hxv.symm
      · have hzj := hz.2.2
        dsimp [w]
        rw [revPmOneToTwoCube_def]
        split_ifs at hzj with hεu
        · simp [hzj, hεu]
        · have hzm1 : z (Fin.rev j) = -1 := hzj
          simp [hzm1, hε.resolve_left hεu]
    · intro w hw
      exact (hprob_eq w (Finset.mem_filter.mp hw).1).symm
  have hcond_eq : ∀ (j : Fin n) (x : Fin n → ℤ), x ∈ twoCubeFinset u v →
      revCondMinProb u v X j x = condMinProb Y_rev (Fin.rev j) (e x) := by
    intro j x hx
    have h1 := hbranch_eq j x (u j) hx (Or.inl rfl)
    have hm1 := hbranch_eq j x (v j) hx (Or.inr rfl)
    have hne_vu : v j ≠ u j := (huv j).symm
    simp only [↓reduceIte, hne_vu] at h1 hm1
    rw [revCondMinProb_def, condMinProb_def, suffixMass_def, prefixMass_def, h1, hm1]
  have hJ_card : ∀ x ∈ twoCubeFinset u v,
      (revGoodJ u v X κ x).card = (goodJ Y_rev κ (e x)).card := by
    intro x hx
    refine Finset.card_bij (fun j _ ↦ Fin.rev j) ?_ ?_ ?_
    · intro j hj
      rw [mem_revGoodJ_iff, hcond_eq j x hx] at hj
      exact mem_goodJ_iff.mpr hj
    · intro j₁ _ j₂ _ hj
      exact Fin.rev_injective hj
    · intro k hk
      rw [mem_goodJ_iff] at hk
      refine ⟨Fin.rev k, mem_revGoodJ_iff.mpr ?_, Fin.rev_rev k⟩
      rwa [hcond_eq (Fin.rev k) x hx, Fin.rev_rev]
  have hfilt_le :
      (A₀.filter fun x ↦ ((revGoodJ u v X κ x).card : ℝ) ≤ (n : ℝ) * (α - 3 * lam)).card ≤
        (B_rev.filter fun z ↦
          ((goodJ Y_rev κ z).card : ℝ) ≤ (n : ℝ) * (α - 3 * lam)).card := by
    refine Finset.card_le_card_of_injOn e ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_image_of_mem e hx.1, ?_⟩
      rw [← hJ_card x (hAsub hx.1)]
      exact hx.2
    · exact he_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hbad := card_badJ_le hBrev_sub hBrev_ne α hκ0 hκ1 hp1 hH
  have hcardR :
      ((A₀.filter fun x ↦
          ((revGoodJ u v X κ x).card : ℝ) ≤ (n : ℝ) * (α - 3 * lam)).card : ℝ) ≤
        ((B_rev.filter fun z ↦
          ((goodJ Y_rev κ z).card : ℝ) ≤ (n : ℝ) * (α - 3 * lam)).card : ℝ) := by
    exact_mod_cast hfilt_le
  exact hcardR.trans hbad

end ReverseEncodingBound

end Papers.arxiv_1811_06510
