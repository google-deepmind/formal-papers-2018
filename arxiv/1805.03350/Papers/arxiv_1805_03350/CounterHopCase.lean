module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Jose Besa, William E. Devanny, David
   Eppstein, Michael T. Goodrich, Timothy Johnson, "Optimally Sorting Evolving Data",
   arXiv:1805.03350, https://arxiv.org/abs/1805.03350. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1805_03350.CounterEqBarrier

/-!
# Counter Maintenance: Open-vs-Closed Hop Characterization

This module defines the value-preserving index bijection `openToClosedEquiv` and proves the
structural Cartesian pairing comparison `open_closed_cartPair_structure` used for both the
`forwardHop` and `backwardHop` cases of Lemma 8 (`incdeccounterlemma`, Appendix B of
`main.tex`, `arXiv:1805.03350`).

## Main definitions

* `Papers.arxiv_1805_03350.openToClosedEquiv`: value-preserving bijection between open-shape
  and closed-shape arrays.

## Main results

* `open_closed_cartPair_structure`: exact transport of `isDeg3` and `cartPair` across a hop.
-/

public section

namespace Papers.arxiv_1805_03350

/-! ### Cases 2 & 3 (`forwardHop` and `backwardHop`): Open-vs-Closed Shape Characterization -/

/-- Value-preserving bijection `φ : Fin m ≃ Fin m` from an open-shape block `[x] ++ B ++ [y]`
(at indices `[k₀, k₀ + b + 1]`) to a closed-shape block `B ++ [x, y]`. -/
def openToClosedEquiv (m k₀ b : ℕ) (hbound : k₀ + b + 2 ≤ m) : Fin m ≃ Fin m where
  toFun i :=
    if h1 : i.val < k₀ then i
    else if h2 : i.val = k₀ then ⟨k₀ + b, by omega⟩
    else if h3 : i.val ≤ k₀ + b then ⟨i.val - 1, by omega⟩
    else i
  invFun j :=
    if h1 : j.val < k₀ then j
    else if h2 : j.val < k₀ + b then ⟨j.val + 1, by omega⟩
    else if h3 : j.val = k₀ + b then ⟨k₀, by omega⟩
    else j
  left_inv i := by
    apply Fin.ext
    by_cases h1 : i.val < k₀
    · simp [h1]
    · by_cases h2 : i.val = k₀
      · simp [h2]
      · by_cases h3 : i.val ≤ k₀ + b
        · have ha : ¬ (i.val - 1 < k₀) := by omega
          have hb : i.val - 1 < k₀ + b := by omega
          simp [h1, h2, h3, ha, hb]; omega
        · have ha : ¬ (i.val < k₀ + b) := by omega
          have hb : i.val ≠ k₀ + b := by omega
          simp [h1, h2, h3, ha, hb]
  right_inv j := by
    apply Fin.ext
    by_cases h1 : j.val < k₀
    · simp [h1]
    · by_cases h2 : j.val < k₀ + b
      · have ha : ¬ (j.val + 1 < k₀) := by omega
        have hb : j.val + 1 ≠ k₀ := by omega
        have hc : j.val + 1 ≤ k₀ + b := by omega
        simp [h1, h2, ha, hb, hc]
      · by_cases h3 : j.val = k₀ + b
        · simp [h3]
        · have ha : j.val ≠ k₀ := by omega
          have hb : ¬ (j.val ≤ k₀ + b) := by omega
          simp [h1, h2, h3, ha, hb]

theorem openToClosedEquiv_of_lt {m k₀ b : ℕ} (h : k₀ + b + 2 ≤ m) {i : Fin m} (hi : i.val < k₀) :
    openToClosedEquiv m k₀ b h i = i := by
  simp [openToClosedEquiv, hi]

theorem openToClosedEquiv_eq {m k₀ b : ℕ} (h : k₀ + b + 2 ≤ m) {i : Fin m} (hi : i.val = k₀) :
    openToClosedEquiv m k₀ b h i = ⟨k₀ + b, by omega⟩ := by
  apply Fin.ext; simp [openToClosedEquiv, hi]

theorem openToClosedEquiv_mid {m k₀ b : ℕ} (h : k₀ + b + 2 ≤ m) {i : Fin m}
    (h1 : k₀ < i.val) (h2 : i.val ≤ k₀ + b) :
    (openToClosedEquiv m k₀ b h i).val = i.val - 1 := by
  have ha : ¬ (i.val < k₀) := by omega
  have hb : i.val ≠ k₀ := by omega
  simp [openToClosedEquiv, ha, hb, h2]

theorem openToClosedEquiv_of_gt {m k₀ b : ℕ} (h : k₀ + b + 2 ≤ m) {i : Fin m}
    (hi : k₀ + b < i.val) : openToClosedEquiv m k₀ b h i = i := by
  have h1 : ¬ (i.val < k₀) := by omega
  have h2 : i.val ≠ k₀ := by omega
  have h3 : ¬ (i.val ≤ k₀ + b) := by omega
  simp [openToClosedEquiv, h1, h2, h3]

/-- Unified open-vs-closed `cartPair` structural theorem for `L₁`
(`pre ++ [v+1] ++ B ++ [v+2] ++ suf`) and `L₂` (`pre ++ B ++ [v+1, v+2] ++ suf`)
satisfying `L₂ ∘ φ = L₁`. -/
theorem open_closed_cartPair_structure {m k₀ b v : ℕ} {L₁ L₂ : Fin m → ℕ}
    (hk₀ : 1 ≤ k₀) (hs0 : k₀ + b + 2 < m)
    (hL₁ : Function.Injective L₁) (hL₂ : Function.Injective L₂)
    (hpre : L₁ ⟨k₀ - 1, by omega⟩ ≤ v)
    (hopen_x : L₁ ⟨k₀, by omega⟩ = v + 1)
    (hopen_y : L₁ ⟨k₀ + b + 1, by omega⟩ = v + 2)
    (hB : ∀ i : Fin m, k₀ < i.val → i.val ≤ k₀ + b → v + 3 ≤ L₁ i)
    (hφ : ∀ i : Fin m, L₂ (openToClosedEquiv m k₀ b (by omega) i) = L₁ i) :
    let φ := openToClosedEquiv m k₀ b (by omega)
    let x₁ : Fin m := ⟨k₀, by omega⟩
    let y₁ : Fin m := ⟨k₀ + b + 1, by omega⟩
    let x₂ : Fin m := ⟨k₀ + b, by omega⟩
    let y₂ : Fin m := ⟨k₀ + b + 1, by omega⟩
    let s₀ : Fin m := ⟨k₀ + b + 2, hs0⟩
    -- (1) Outside `{x₁, y₁}`: `isDeg3` and `cartPair` transport via `φ`.
    (∀ i : Fin m, i ≠ x₁ → i ≠ y₁ →
      (isDeg3 L₂ (φ i) ↔ isDeg3 L₁ i) ∧
      ∀ (hi : isDeg3 L₁ i) (hi' : isDeg3 L₂ (φ i)),
        cartPair L₂ (φ i) hi' = φ (cartPair L₁ i hi) ∧
        ((0 < b ∨ v + 3 ≤ L₁ s₀) → cartPair L₁ i hi ≠ x₁ ∧ cartPair L₁ i hi ≠ y₁) ∧
        (¬ (0 < b ∨ v + 3 ≤ L₁ s₀) → cartPair L₁ i hi ≠ x₁)) ∧
    -- (2) `x₁` is never deg-3 in `L₁`; `y₂` is never deg-3 in `L₂`.
    (¬ isDeg3 L₁ x₁) ∧ (¬ isDeg3 L₂ y₂) ∧
    -- (3) `y₁` in `L₁`: deg-3 iff `0 < b ∧ v + 3 ≤ L₁ s₀`, and its pair avoids `{x₁, y₁}`.
    (isDeg3 L₁ y₁ ↔ 0 < b ∧ v + 3 ≤ L₁ s₀) ∧
    -- (4) `x₂` in `L₂`: deg-3 iff `0 < b`; matches `φ (cartPair L₁ y₁)` if `v + 3 ≤ L₁ s₀`, else
    -- `y₂`.
    (isDeg3 L₂ x₂ ↔ 0 < b) ∧
    (∀ (hy₁ : isDeg3 L₁ y₁) (hx₂ : isDeg3 L₂ x₂),
      cartPair L₁ y₁ hy₁ ≠ x₁ ∧ cartPair L₁ y₁ hy₁ ≠ y₁ ∧
      cartPair L₂ x₂ hx₂ = φ (cartPair L₁ y₁ hy₁)) ∧
    (∀ (hx₂ : isDeg3 L₂ x₂), ¬ (v + 3 ≤ L₁ s₀) → cartPair L₂ x₂ hx₂ = y₂) := by
  intro φ x₁ y₁ x₂ y₂ s₀
  have hval_other : ∀ i : Fin m, i ≠ x₁ → i ≠ y₁ → L₁ i ≤ v ∨ v + 3 ≤ L₁ i := by
    intro i hi1 hi2
    have h1 : L₁ i ≠ v + 1 := fun h ↦ hi1 (hL₁ (h.trans hopen_x.symm))
    have h2 : L₁ i ≠ v + 2 := fun h ↦ hi2 (hL₁ (h.trans hopen_y.symm))
    omega
  have hφ_lt : ∀ i : Fin m, i.val < k₀ → φ i = i := fun i hi ↦ by
    apply Fin.ext; simp [φ, openToClosedEquiv, hi]
  have hφ_gt : ∀ i : Fin m, k₀ + b + 1 ≤ i.val → φ i = i := fun i hi ↦ by
    apply Fin.ext
    have h1 : ¬ (i.val < k₀) := by omega
    have h2 : i.val ≠ k₀ := by omega
    have h3 : ¬ (i.val ≤ k₀ + b) := by omega
    simp [φ, openToClosedEquiv, h1, h2, h3]
  have hφ_x₁ : φ x₁ = x₂ := by
    apply Fin.ext
    simp [φ, openToClosedEquiv, x₁, x₂]
  have hφ_y₁ : φ y₁ = y₂ := hφ_gt y₁ (by simp [y₁])
  have hφ_B : ∀ i : Fin m, k₀ < i.val → i.val ≤ k₀ + b → (φ i).val = i.val - 1 := fun i h1 h2 ↦ by
    have ha : ¬ (i.val < k₀) := by omega
    have hb : i.val ≠ k₀ := by omega
    simp [φ, openToClosedEquiv, ha, hb, h2]
  have hφ_symm_lt : ∀ j : Fin m, j.val < k₀ → φ.symm j = j := fun j hj ↦ by
    simpa using (congrArg φ.symm (hφ_lt j hj)).symm
  have hφ_symm_gt : ∀ j : Fin m, k₀ + b + 1 ≤ j.val → φ.symm j = j := fun j hj ↦ by
    simpa using (congrArg φ.symm (hφ_gt j hj)).symm
  have hL₂_pre : L₂ ⟨k₀ - 1, by omega⟩ ≤ v := by
    have := hφ ⟨k₀ - 1, by omega⟩; rw [hφ_lt _ (by dsimp; omega)] at this; omega
  have hL₂_x₂ : L₂ x₂ = v + 1 := by rw [← hφ_x₁, hφ x₁, hopen_x]
  have hL₂_y₂ : L₂ y₂ = v + 2 := by rw [← hφ_y₁, hφ y₁, hopen_y]
  have hL₂_B : ∀ j : Fin m, k₀ ≤ j.val → j.val < k₀ + b → v + 3 ≤ L₂ j := by
    intro j h1 h2
    let i : Fin m := ⟨j.val + 1, by omega⟩
    have hφi : φ i = j :=
      Fin.ext (by rw [hφ_B i (by dsimp [i]; omega) (by dsimp [i]; omega)]; rfl)
    rw [← hφi, hφ i]; exact hB i (by dsimp [i]; omega) (by dsimp [i]; omega)
  have hL₁_block : ∀ i : Fin m, k₀ ≤ i.val → i.val ≤ k₀ + b + 1 → v + 1 ≤ L₁ i := by
    intro i h1 h2
    by_cases he1 : i.val = k₀
    · rw [show i = x₁ from Fin.ext he1, hopen_x]
    · by_cases he2 : i.val = k₀ + b + 1
      · rw [show i = y₁ from Fin.ext he2, hopen_y]; omega
      · have := hB i (by omega) (by omega); omega
  have hL₂_block : ∀ j : Fin m, k₀ ≤ j.val → j.val ≤ k₀ + b + 1 → v + 1 ≤ L₂ j := by
    intro j h1 h2
    by_cases he1 : j.val = k₀ + b
    · rw [show j = x₂ from Fin.ext he1, hL₂_x₂]
    · by_cases he2 : j.val = k₀ + b + 1
      · rw [show j = y₂ from Fin.ext he2, hL₂_y₂]; omega
      · have := hL₂_B j h1 (by omega); omega
  have hφ_block_mem : ∀ i : Fin m, (k₀ ≤ (φ i).val ∧ (φ i).val ≤ k₀ + b + 1) ↔
      (k₀ ≤ i.val ∧ i.val ≤ k₀ + b + 1) := by
    intro i
    by_cases h1 : i.val < k₀
    · rw [hφ_lt i h1]
    · by_cases h2 : i.val = k₀
      · rw [show i = x₁ from Fin.ext h2, hφ_x₁]; simp [x₁, x₂]; omega
      · by_cases h3 : i.val ≤ k₀ + b
        · rw [hφ_B i (by omega) h3]; omega
        · rw [hφ_gt i (by omega)]
  -- Part (1): exact subtree transport via `φ` for all `i ∉ {x₁, y₁}`.
  have hpart1 : ∀ i : Fin m, i ≠ x₁ → i ≠ y₁ →
      leftSub L₂ (φ i) = (leftSub L₁ i).image φ ∧ rightSub L₂ (φ i) = (rightSub L₁ i).image φ := by
    intro i hi1 hi2
    by_cases hilt : i.val < k₀
    · have hφi : φ i = i := hφ_lt i hilt
      rw [hφi]
      have hL_eq : leftSub L₂ i = (leftSub L₁ i).image φ := by
        ext j; simp only [Finset.mem_image, mem_leftSub]
        constructor
        · rintro ⟨hji, hgt⟩
          have hjlt : j.val < k₀ := by simp only [Fin.lt_def] at hji; omega
          refine ⟨j, ⟨hji, fun z hz1 hz2 ↦ ?_⟩, hφ_lt j hjlt⟩
          have hzlt : z.val < k₀ := by simp only [Fin.lt_def] at hz2; omega
          have := hgt z hz1 hz2
          rwa [← hφ_lt i hilt, ← hφ_lt z hzlt, hφ i, hφ z] at this
        · rintro ⟨x, ⟨hxi, hgt⟩, rfl⟩
          have hxlt : x.val < k₀ := by simp only [Fin.lt_def] at hxi; omega
          rw [hφ_lt x hxlt]
          refine ⟨hxi, fun z hz1 hz2 ↦ ?_⟩
          have hzlt : z.val < k₀ := by simp only [Fin.lt_def] at hz2; omega
          rw [← hφ_lt i hilt, ← hφ_lt z hzlt, hφ i, hφ z]; exact hgt z hz1 hz2
      have hR_eq : rightSub L₂ i = (rightSub L₁ i).image φ := by
        rcases hval_other i hi1 hi2 with hile | hi3
        · ext j; simp only [Finset.mem_image, mem_rightSub]
          constructor
          · rintro ⟨hij, hgt⟩
            refine ⟨φ.symm j, ⟨?_, ?_⟩, φ.apply_symm_apply j⟩
            · by_cases hjlt : j.val < k₀
              · rwa [hφ_symm_lt j hjlt]
              · have : k₀ ≤ (φ.symm j).val := by
                  by_contra hlt'
                  have heq : j = φ.symm j := by
                    calc j = φ (φ.symm j) := (φ.apply_symm_apply j).symm
                      _ = φ.symm j := hφ_lt _ (not_le.mp hlt')
                  exact hjlt (by rw [heq]; exact not_le.mp hlt')
                simp only [Fin.lt_def]; omega
            · intro z hz1 hz2
              by_cases hzblk : k₀ ≤ z.val ∧ z.val ≤ k₀ + b + 1
              · have := hL₁_block z hzblk.1 hzblk.2; omega
              · have hφz : φ z = z := by
                  by_cases h1 : z.val < k₀
                  · exact hφ_lt z h1
                  · exact hφ_gt z (by omega)
                have hzj : z ≤ j := by
                  by_cases hjlt : j.val < k₀
                  · rwa [hφ_symm_lt j hjlt] at hz2
                  · by_cases h1 : z.val < k₀
                    · simp only [Fin.le_def]; omega
                    · have hzg : k₀ + b + 1 < z.val := by omega
                      have hφj_gt : k₀ + b + 1 < (φ.symm j).val := by
                        simp only [Fin.le_def] at hz2; omega
                      have hj_eq : j = φ.symm j := by
                        calc j = φ (φ.symm j) := (φ.apply_symm_apply j).symm
                          _ = φ.symm j := hφ_gt _ (by omega)
                      rwa [hj_eq]
                have := hgt z hz1 hzj
                rwa [← hφ_lt i hilt, ← hφz, hφ i, hφ z] at this
          · rintro ⟨x, ⟨hix, hgt⟩, rfl⟩
            refine ⟨?_, ?_⟩
            · by_cases hxlt : x.val < k₀
              · rwa [hφ_lt x hxlt]
              · have : k₀ ≤ (φ x).val := by
                  by_cases h1 : x.val ≤ k₀ + b + 1
                  · exact ((hφ_block_mem x).mpr ⟨not_lt.mp hxlt, h1⟩).1
                  · rw [hφ_gt x (by omega)]; omega
                simp only [Fin.lt_def]; omega
            · intro z hz1 hz2
              by_cases hzblk : k₀ ≤ z.val ∧ z.val ≤ k₀ + b + 1
              · rw [← hφ_lt i hilt, hφ i]; have := hL₂_block z hzblk.1 hzblk.2; omega
              · have hφz : φ z = z := by
                  by_cases h1 : z.val < k₀
                  · exact hφ_lt z h1
                  · exact hφ_gt z (by omega)
                have hzx : z ≤ x := by
                  by_cases hxlt : x.val < k₀
                  · rwa [hφ_lt x hxlt] at hz2
                  · by_cases h1 : z.val < k₀
                    · simp only [Fin.le_def]; omega
                    · have hzg : k₀ + b + 1 < z.val := by omega
                      have : k₀ + b + 1 < (φ x).val := by simp only [Fin.le_def] at hz2; omega
                      have hx_gt : k₀ + b + 1 < x.val := by
                        by_contra hle; exact absurd ((hφ_block_mem x).mpr ⟨not_lt.mp hxlt,
                          not_lt.mp hle⟩).2 (by omega)
                      rwa [hφ_gt x (by omega)] at hz2
                rw [← hφ_lt i hilt, ← hφz, hφ i, hφ z]; exact hgt z hz1 hzx
        · ext j; simp only [Finset.mem_image, mem_rightSub]
          have hstop₁ : ∀ x : Fin m, i < x → (∀ z, i < z → z ≤ x → L₁ i < L₁ z) → x.val < k₀ := by
            intro x _ hgt; by_contra hge
            have h1 : i < ⟨k₀ - 1, by omega⟩ := by
              have hne : i.val ≠ k₀ - 1 := fun hv ↦ by
                have := hpre; rw [show (⟨k₀ - 1, by omega⟩ : Fin m) =
                  i from Fin.ext hv.symm] at this; omega
              simp only [Fin.lt_def]; omega
            have := hgt ⟨k₀ - 1, by omega⟩ h1 (by simp only [Fin.le_def]; omega); omega
          have hstop₂ : ∀ x : Fin m, i < x → (∀ z, i < z → z ≤ x → L₂ i < L₂ z) → x.val < k₀ := by
            intro x _ hgt; by_contra hge
            have hL₂i : L₂ i = L₁ i := by
              have h' : L₂ (φ i) = L₁ i := hφ i
              rwa [hφi] at h'
            have h1 : i < ⟨k₀ - 1, by omega⟩ := by
              have hne : i.val ≠ k₀ - 1 := fun hv ↦ by
                have := hL₂_pre; rw [show (⟨k₀ - 1, by omega⟩ : Fin m) =
                  i from Fin.ext hv.symm] at this; omega
              simp only [Fin.lt_def]; omega
            have := hgt ⟨k₀ - 1, by omega⟩ h1 (by simp only [Fin.le_def]; omega); omega
          constructor
          · rintro ⟨hij, hgt⟩
            have hjlt := hstop₂ j hij hgt
            refine ⟨j, ⟨hij, fun z hz1 hz2 ↦ ?_⟩, hφ_lt j hjlt⟩
            have hzlt : z.val < k₀ := by simp only [Fin.le_def] at hz2; omega
            have := hgt z hz1 hz2
            rwa [← hφ_lt i hilt, ← hφ_lt z hzlt, hφ i, hφ z] at this
          · rintro ⟨x, ⟨hix, hgt⟩, rfl⟩
            have hxlt := hstop₁ x hix hgt
            rw [hφ_lt x hxlt]
            refine ⟨hix, fun z hz1 hz2 ↦ ?_⟩
            have hzlt : z.val < k₀ := by simp only [Fin.le_def] at hz2; omega
            rw [← hφ_lt i hilt, ← hφ_lt z hzlt, hφ i, hφ z]; exact hgt z hz1 hz2
      exact ⟨hL_eq, hR_eq⟩
    · by_cases hiB : i.val ≤ k₀ + b
      · -- `i ∈ B`: `k₀ < i.val ≤ k₀ + b`, `L₁ i ≥ v + 3`, subtrees stay inside `B`!
        have hik₀ : k₀ < i.val := by
          have : i.val ≠ k₀ := fun hv ↦ hi1 (Fin.ext hv); omega
        have hi3 : v + 3 ≤ L₁ i := hB i hik₀ hiB
        have hφi_val : (φ i).val = i.val - 1 := hφ_B i hik₀ hiB
        have hL_eq : leftSub L₂ (φ i) = (leftSub L₁ i).image φ := by
          ext j; simp only [Finset.mem_image, mem_leftSub]
          constructor
          · rintro ⟨hjφ, hgt⟩
            have hjk₀ : k₀ ≤ j.val := by
              by_contra hlt'
              have := hgt ⟨k₀ - 1, by omega⟩ (by simp only [Fin.le_def]; omega)
                (by simp only [Fin.lt_def]; omega)
              rw [hφ i] at this; omega
            have hjb : j.val < k₀ + b := by simp only [Fin.lt_def] at hjφ; omega
            let x : Fin m := ⟨j.val + 1, by omega⟩
            have hφx : φ x = j :=
              Fin.ext (by rw [hφ_B x (by dsimp [x]; omega) (by dsimp [x]; omega)]; rfl)
            refine ⟨x, ⟨by simp only [Fin.lt_def, x]; simp only [Fin.lt_def] at hjφ; omega,
              fun z hz1 hz2 ↦ ?_⟩, hφx⟩
            have hzk : k₀ < z.val := by simp only [Fin.le_def, x] at hz1; omega
            have hzb : z.val ≤ k₀ + b := by simp only [Fin.lt_def] at hz2; omega
            have hφz_v := hφ_B z hzk hzb
            have := hgt (φ z) (by simp only [Fin.le_def, x] at hz1 ⊢; omega)
              (by simp only [Fin.lt_def] at hz2 ⊢; omega)
            rwa [hφ i, hφ z] at this
          · rintro ⟨x, ⟨hxi, hgt⟩, rfl⟩
            have hxk : k₀ < x.val := by
              by_contra hle
              have := hgt x₁ (by simp only [Fin.le_def, x₁]; omega)
                (by simp only [Fin.lt_def, x₁]; omega)
              rw [hopen_x] at this; omega
            have hxb : x.val ≤ k₀ + b := by simp only [Fin.lt_def] at hxi; omega
            have hφx_v := hφ_B x hxk hxb
            refine ⟨by simp only [Fin.lt_def] at hxi ⊢; omega, fun z hz1 hz2 ↦ ?_⟩
            have hzk : k₀ ≤ z.val := by simp only [Fin.le_def] at hz1; omega
            have hzb : z.val < k₀ + b := by simp only [Fin.lt_def] at hz2; omega
            let w : Fin m := ⟨z.val + 1, by omega⟩
            have hφw : φ w = z :=
              Fin.ext (by rw [hφ_B w (by dsimp [w]; omega) (by dsimp [w]; omega)]; rfl)
            rw [← hφw, hφ i, hφ w]
            exact hgt w (by simp only [Fin.le_def, w] at hz1 ⊢; omega)
              (by simp only [Fin.lt_def, w] at hz2 ⊢; omega)
        have hR_eq : rightSub L₂ (φ i) = (rightSub L₁ i).image φ := by
          ext j; simp only [Finset.mem_image, mem_rightSub]
          constructor
          · rintro ⟨hφj, hgt⟩
            have hjb : j.val < k₀ + b := by
              by_contra hge
              have := hgt x₂ (by simp only [Fin.lt_def, x₂]; omega)
                (by simp only [Fin.le_def, x₂]; omega)
              rw [hφ i, hL₂_x₂] at this; omega
            have hjk₀ : k₀ ≤ j.val := by simp only [Fin.lt_def] at hφj; omega
            let x : Fin m := ⟨j.val + 1, by omega⟩
            have hφx : φ x = j :=
              Fin.ext (by rw [hφ_B x (by dsimp [x]; omega) (by dsimp [x]; omega)]; rfl)
            refine ⟨x, ⟨by simp only [Fin.lt_def, x]; simp only [Fin.lt_def] at hφj; omega,
              fun z hz1 hz2 ↦ ?_⟩, hφx⟩
            have hzk : k₀ < z.val := by simp only [Fin.lt_def] at hz1; omega
            have hzb : z.val ≤ k₀ + b := by simp only [Fin.le_def, x] at hz2; omega
            have hφz_v := hφ_B z hzk hzb
            have := hgt (φ z) (by simp only [Fin.lt_def] at hz1 ⊢; omega)
              (by simp only [Fin.le_def, x] at hz2 ⊢; omega)
            rwa [hφ i, hφ z] at this
          · rintro ⟨x, ⟨hix, hgt⟩, rfl⟩
            have hxb : x.val ≤ k₀ + b := by
              by_contra hgt'
              have := hgt y₁ (by simp only [Fin.lt_def, y₁]; omega)
                (by simp only [Fin.le_def, y₁]; omega)
              rw [hopen_y] at this; omega
            have hxk : k₀ < x.val := by simp only [Fin.lt_def] at hix; omega
            have hφx_v := hφ_B x hxk hxb
            refine ⟨by simp only [Fin.lt_def] at hix ⊢; omega, fun z hz1 hz2 ↦ ?_⟩
            have hzk : k₀ ≤ z.val := by simp only [Fin.lt_def] at hz1; omega
            have hzb : z.val < k₀ + b := by simp only [Fin.le_def] at hz2; omega
            let w : Fin m := ⟨z.val + 1, by omega⟩
            have hφw : φ w = z :=
              Fin.ext (by rw [hφ_B w (by dsimp [w]; omega) (by dsimp [w]; omega)]; rfl)
            rw [← hφw, hφ i, hφ w]
            exact hgt w (by simp only [Fin.lt_def, w] at hz1 ⊢; omega)
              (by simp only [Fin.le_def, w] at hz2 ⊢; omega)
        exact ⟨hL_eq, hR_eq⟩
      · -- `i ≥ k₀ + b + 2`: `φ i = i`, rightSub inside `suf`, leftSub crosses iff `L₁ i ≤ v`.
        have higt : k₀ + b + 2 ≤ i.val := by
          have : i.val ≠ k₀ + b + 1 := fun hv ↦ hi2 (Fin.ext hv); omega
        have hφi : φ i = i := hφ_gt i (by omega)
        rw [hφi]
        have hR_eq : rightSub L₂ i = (rightSub L₁ i).image φ := by
          ext j; simp only [Finset.mem_image, mem_rightSub]
          constructor
          · rintro ⟨hij, hgt⟩
            have hjgt : k₀ + b + 1 ≤ j.val := by simp only [Fin.lt_def] at hij; omega
            refine ⟨j, ⟨hij, fun z hz1 hz2 ↦ ?_⟩, hφ_gt j hjgt⟩
            have hzgt : k₀ + b + 1 ≤ z.val := by simp only [Fin.lt_def] at hz1; omega
            have := hgt z hz1 hz2
            rwa [← hφ_gt i (by omega), ← hφ_gt z hzgt, hφ i, hφ z] at this
          · rintro ⟨x, ⟨hix, hgt⟩, rfl⟩
            have hxgt : k₀ + b + 1 ≤ x.val := by simp only [Fin.lt_def] at hix; omega
            rw [hφ_gt x hxgt]
            refine ⟨hix, fun z hz1 hz2 ↦ ?_⟩
            have hzgt : k₀ + b + 1 ≤ z.val := by simp only [Fin.lt_def] at hz1; omega
            rw [← hφ_gt i (by omega), ← hφ_gt z hzgt, hφ i, hφ z]; exact hgt z hz1 hz2
        have hL_eq : leftSub L₂ i = (leftSub L₁ i).image φ := by
          rcases hval_other i hi1 hi2 with hile | hi3
          · ext j; simp only [Finset.mem_image, mem_leftSub]
            constructor
            · rintro ⟨hji, hgt⟩
              refine ⟨φ.symm j, ⟨?_, ?_⟩, φ.apply_symm_apply j⟩
              · by_cases hjgt : k₀ + b + 1 < j.val
                · rwa [hφ_symm_gt j (by omega)]
                · have : (φ.symm j).val ≤ k₀ + b + 1 := by
                    by_contra hgt'
                    have heq : j = φ.symm j := by
                      calc j = φ (φ.symm j) := (φ.apply_symm_apply j).symm
                        _ = φ.symm j := hφ_gt _ (by omega)
                    exact hjgt (by rw [heq]; omega)
                  simp only [Fin.lt_def]; omega
              · intro z hz1 hz2
                by_cases hzblk : k₀ ≤ z.val ∧ z.val ≤ k₀ + b + 1
                · have := hL₁_block z hzblk.1 hzblk.2; omega
                · have hφz : φ z = z := by
                    by_cases h1 : z.val < k₀
                    · exact hφ_lt z h1
                    · exact hφ_gt z (by omega)
                  have hjz : j ≤ z := by
                    by_cases hjgt : k₀ + b + 1 < j.val
                    · rwa [hφ_symm_gt j (by omega)] at hz1
                    · by_cases h1 : z.val < k₀
                      · have hlt_k : (φ.symm j).val < k₀ := by
                          simp only [Fin.le_def] at hz1; omega
                        have hj_eq : j = φ.symm j := by
                          calc j = φ (φ.symm j) := (φ.apply_symm_apply j).symm
                            _ = φ.symm j := hφ_lt _ hlt_k
                        rwa [hj_eq]
                      · simp only [Fin.le_def]; omega
                  have := hgt z hjz hz2
                  rwa [← hφ_gt i (by omega), ← hφz, hφ i, hφ z] at this
            · rintro ⟨x, ⟨hxi, hgt⟩, rfl⟩
              refine ⟨?_, ?_⟩
              · by_cases hxgt : k₀ + b + 1 < x.val
                · rwa [hφ_gt x (by omega)]
                · have : (φ x).val ≤ k₀ + b + 1 := by
                    by_cases h1 : x.val < k₀
                    · rw [hφ_lt x h1]; omega
                    · exact ((hφ_block_mem x).mpr ⟨not_lt.mp h1, not_lt.mp hxgt⟩).2
                  simp only [Fin.lt_def]; omega
              · intro z hz1 hz2
                by_cases hzblk : k₀ ≤ z.val ∧ z.val ≤ k₀ + b + 1
                · rw [← hφ_gt i (by omega), hφ i]; have := hL₂_block z hzblk.1 hzblk.2; omega
                · have hφz : φ z = z := by
                    by_cases h1 : z.val < k₀
                    · exact hφ_lt z h1
                    · exact hφ_gt z (by omega)
                  have hxz : x ≤ z := by
                    by_cases hxgt : k₀ + b + 1 < x.val
                    · rwa [hφ_gt x (by omega)] at hz1
                    · by_cases h1 : z.val < k₀
                      · have : (φ x).val < k₀ := by simp only [Fin.le_def] at hz1; omega
                        have hxlt : x.val < k₀ := by
                          by_contra hge
                          exact absurd ((hφ_block_mem x).mpr ⟨not_lt.mp hge,
                            not_lt.mp hxgt⟩).1 (by omega)
                        rwa [hφ_lt x hxlt] at hz1
                      · simp only [Fin.le_def]; omega
                  rw [← hφ_gt i (by omega), ← hφz, hφ i, hφ z]; exact hgt z hxz hz2
          · ext j; simp only [Finset.mem_image, mem_leftSub]
            have hstop₁ : ∀ x : Fin m, x < i → (∀ z, x ≤ z → z < i → L₁ i < L₁ z) →
                k₀ + b + 1 < x.val := by
              intro x _ hgt; by_contra hle
              have := hgt y₁ (by simp only [Fin.le_def, y₁]; omega)
                (by simp only [Fin.lt_def, y₁]; omega)
              rw [hopen_y] at this; omega
            have hstop₂ : ∀ x : Fin m, x < i → (∀ z, x ≤ z → z < i → L₂ i < L₂ z) →
                k₀ + b + 1 < x.val := by
              intro x _ hgt; by_contra hle
              have hL₂i : L₂ i = L₁ i := by
                have h' : L₂ (φ i) = L₁ i := hφ i
                rwa [hφi] at h'
              have := hgt y₂ (by simp only [Fin.le_def, y₂]; omega)
                (by simp only [Fin.lt_def, y₂]; omega)
              rw [hL₂_y₂] at this; omega
            constructor
            · rintro ⟨hji, hgt⟩
              have hjgt := hstop₂ j hji hgt
              refine ⟨j, ⟨hji, fun z hz1 hz2 ↦ ?_⟩, hφ_gt j (by omega)⟩
              have hzgt : k₀ + b + 1 ≤ z.val := by simp only [Fin.le_def] at hz1; omega
              have := hgt z hz1 hz2
              rwa [← hφ_gt i (by omega), ← hφ_gt z hzgt, hφ i, hφ z] at this
            · rintro ⟨x, ⟨hxi, hgt⟩, rfl⟩
              have hxgt := hstop₁ x hxi hgt
              rw [hφ_gt x (by omega)]
              refine ⟨hxi, fun z hz1 hz2 ↦ ?_⟩
              have hzgt : k₀ + b + 1 ≤ z.val := by simp only [Fin.le_def] at hz1; omega
              rw [← hφ_gt i (by omega), ← hφ_gt z hzgt, hφ i, hφ z]; exact hgt z hz1 hz2
        exact ⟨hL_eq, hR_eq⟩
  -- Helper: any subtree containing `x₁` also contains `y₁` (and an element `≥ v + 3` if `0 < b ∨ L₁
  -- s₀ ≥ v + 3`).
  have hno_x₁ : ∀ (i : Fin m) (hi1 : i ≠ x₁) (hi2 : i ≠ y₁) (hi : isDeg3 L₁ i),
      cartPair L₁ i hi ≠ x₁ ∧
      ((0 < b ∨ v + 3 ≤ L₁ s₀) → cartPair L₁ i hi ≠ y₁) := by
    intro i hi1 hi2 hi
    have hx₁_to_y₁ : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
        (s = leftSub L₁ i ∨ s = rightSub L₁ i) →
        (x₁ ∈ s → y₁ ∈ s) ∧
        ((x₁ ∈ s ∨ y₁ ∈ s) → (0 < b ∨ v + 3 ≤ L₁ s₀) → ∃ z ∈ s, v + 3 ≤ L₁ z) := by
      intro s hs hwhich
      have hLi_le : (x₁ ∈ s ∨ y₁ ∈ s) → L₁ i ≤ v := by
        intro hmem
        have hlt : L₁ i < v + 2 := by
          rcases hmem with hx | hy
          · rcases hwhich with rfl | rfl
            · have := leftSub_lt L₁ hx; rw [hopen_x] at this; omega
            · have := rightSub_lt L₁ hx; rw [hopen_x] at this; omega
          · rcases hwhich with rfl | rfl
            · have := leftSub_lt L₁ hy; rw [hopen_y] at this; omega
            · have := rightSub_lt L₁ hy; rw [hopen_y] at this; omega
        rcases hval_other i hi1 hi2 with h | h <;> omega
      have hnotB : (x₁ ∈ s ∨ y₁ ∈ s) → ¬ (k₀ ≤ i.val ∧ i.val ≤ k₀ + b + 1) := fun hmem hblk ↦ by
        have := hLi_le hmem; have := hL₁_block i hblk.1 hblk.2; omega
      have hxy : x₁ ∈ s → y₁ ∈ s := by
        intro hx
        have hle := hLi_le (Or.inl hx); have hnb := hnotB (Or.inl hx)
        rcases hwhich with rfl | rfl
        · rcases (mem_leftSub L₁ i x₁).mp hx with ⟨hxi, hgt⟩
          have hyi : y₁ < i := by simp only [Fin.lt_def, x₁, y₁] at hxi ⊢; omega
          rw [mem_leftSub]
          exact ⟨hyi, fun z hz1 hz2 ↦
            hgt z (le_trans (by simp only [Fin.le_def, x₁, y₁]; omega) hz1) hz2⟩
        · rcases (mem_rightSub L₁ i x₁).mp hx with ⟨hix, hgt⟩
          rw [mem_rightSub]
          refine ⟨lt_of_lt_of_le hix (by simp only [Fin.le_def, x₁, y₁]; omega), fun z hz1 hz2 ↦ ?_⟩
          by_cases hzx : z ≤ x₁
          · exact hgt z hz1 hzx
          · have h1 := hL₁_block z (by simp only [Fin.le_def, x₁] at hzx; omega)
              (by simp only [Fin.le_def, y₁] at hz2; omega)
            omega
      refine ⟨hxy, fun hmem hor ↦ ?_⟩
      have hle := hLi_le hmem; have hnb := hnotB hmem
      have hy_in : y₁ ∈ s := by
        rcases hmem with hx | hy
        · exact hxy hx
        · exact hy
      rcases hor with hb0 | hs3
      · let z : Fin m := ⟨k₀ + 1, by omega⟩
        refine ⟨z, ?_, hB z (by dsimp [z]; omega) (by dsimp [z]; omega)⟩
        rcases hwhich with rfl | rfl
        · rcases (mem_leftSub L₁ i y₁).mp hy_in with ⟨hyi, hgt⟩
          rw [mem_leftSub]
          refine ⟨by simp only [Fin.lt_def, y₁, z] at hyi ⊢; omega, fun w hw1 hw2 ↦ ?_⟩
          by_cases hwy : y₁ ≤ w
          · exact hgt w hwy hw2
          · have := hL₁_block w (by simp only [Fin.le_def, z] at hw1; omega)
              (by simp only [Fin.le_def, y₁] at hwy; omega)
            omega
        · rcases (mem_rightSub L₁ i y₁).mp hy_in with ⟨hiy, hgt⟩
          rw [mem_rightSub]
          exact ⟨by simp only [Fin.lt_def, y₁, z] at hiy ⊢; omega,
            fun w hw1 hw2 ↦ hgt w hw1 (le_trans hw2 (by simp only [Fin.le_def, y₁, z]; omega))⟩
      · refine ⟨s₀, ?_, hs3⟩
        rcases hwhich with rfl | rfl
        · rcases (mem_leftSub L₁ i y₁).mp hy_in with ⟨hyi, hgt⟩
          have hs0_lt : s₀ < i := by
            have hne : i ≠ s₀ := fun h ↦ by rw [h] at hle; omega
            have hval : i.val ≠ k₀ + b + 2 := fun hv ↦ hne (Fin.ext hv)
            simp only [Fin.lt_def, y₁, s₀] at hyi ⊢; omega
          rw [mem_leftSub]
          exact ⟨hs0_lt, fun w hw1 hw2 ↦ hgt w (le_trans (by simp [Fin.le_def, y₁, s₀]) hw1) hw2⟩
        · rcases (mem_rightSub L₁ i y₁).mp hy_in with ⟨hiy, hgt⟩
          rw [mem_rightSub]
          refine ⟨lt_trans hiy (by simp [Fin.lt_def, y₁, s₀]), fun w hw1 hw2 ↦ ?_⟩
          by_cases hwy : w ≤ y₁
          · exact hgt w hw1 hwy
          · have h1 : k₀ + b + 1 < w.val := Nat.lt_of_not_le (show ¬ w.val ≤ k₀ + b + 1 from hwy)
            have h2 : w.val ≤ k₀ + b + 2 := hw2
            have hweq : w = s₀ := Fin.ext (by dsimp [s₀]; omega)
            rw [hweq]; omega
    constructor
    · intro hcp
      rw [cartPair_eq] at hcp
      split_ifs at hcp
      · have hy := (hx₁_to_y₁ _ ((isDeg3_iff L₁ i).mp hi).1 (Or.inl rfl)).1
          (hcp ▸ argMaxOn_mem _ _)
        have hle := le_argMaxOn L₁ ((isDeg3_iff L₁ i).mp hi).1 hy
        rw [hcp, hopen_x, hopen_y] at hle; omega
      · have hy := (hx₁_to_y₁ _ ((isDeg3_iff L₁ i).mp hi).2 (Or.inr rfl)).1
          (hcp ▸ argMaxOn_mem _ _)
        have hle := le_argMaxOn L₁ ((isDeg3_iff L₁ i).mp hi).2 hy
        rw [hcp, hopen_x, hopen_y] at hle; omega
    · intro hor hcp
      rw [cartPair_eq] at hcp
      split_ifs at hcp
      · rcases (hx₁_to_y₁ _ ((isDeg3_iff L₁ i).mp hi).1 (Or.inl rfl)).2
          (Or.inr (hcp ▸ argMaxOn_mem _ _)) hor with ⟨z, hz, hz3⟩
        have hle := le_argMaxOn L₁ ((isDeg3_iff L₁ i).mp hi).1 hz
        rw [hcp, hopen_y] at hle; omega
      · rcases (hx₁_to_y₁ _ ((isDeg3_iff L₁ i).mp hi).2 (Or.inr rfl)).2
          (Or.inr (hcp ▸ argMaxOn_mem _ _)) hor with ⟨z, hz, hz3⟩
        have hle := le_argMaxOn L₁ ((isDeg3_iff L₁ i).mp hi).2 hz
        rw [hcp, hopen_y] at hle; omega
  -- Parts (2)-(4): exact subtrees of `x₁, y₁` in `L₁` and `x₂, y₂` in `L₂`.
  have hnot_x₁ : ¬ isDeg3 L₁ x₁ := by
    intro h
    rcases (leftSub_nonempty_iff L₁ x₁).mp ((isDeg3_iff L₁ x₁).mp h).1 with ⟨_, hlt⟩
    rw [hopen_x] at hlt; simp only [x₁] at hlt; omega
  have hnot_y₂ : ¬ isDeg3 L₂ y₂ := by
    intro h
    rcases (leftSub_nonempty_iff L₂ y₂).mp ((isDeg3_iff L₂ y₂).mp h).1 with ⟨_, hlt⟩
    have heq : (⟨y₂.val - 1, by omega⟩ : Fin m) = x₂ := Fin.ext (by simp [y₂, x₂])
    rw [heq, hL₂_x₂, hL₂_y₂] at hlt; omega
  have hLy₁_eq : leftSub L₁ y₁ = Finset.univ.filter fun z ↦ k₀ < z.val ∧ z.val ≤ k₀ + b := by
    ext z; simp only [mem_leftSub, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hzy, hgt⟩
      have hzk : k₀ < z.val := by
        by_contra hle
        have := hgt x₁ (by simp only [Fin.le_def, x₁]; omega)
          (by simp only [Fin.lt_def, x₁, y₁]; omega)
        rw [hopen_x, hopen_y] at this; omega
      simp only [Fin.lt_def, y₁] at hzy; omega
    · rintro ⟨h1, h2⟩
      refine ⟨by simp only [Fin.lt_def, y₁]; omega, fun w hw1 hw2 ↦ ?_⟩
      have hw1' : k₀ < w.val := by simp only [Fin.le_def] at hw1; omega
      have hw2' : w.val ≤ k₀ + b := by simp only [Fin.lt_def, y₁] at hw2; omega
      have := hB w hw1' hw2'; rw [hopen_y]; omega
  have hLx₂_eq : leftSub L₂ x₂ = (leftSub L₁ y₁).image φ := by
    rw [hLy₁_eq]
    ext z; simp only [mem_leftSub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hzx, hgt⟩
      have hzk : k₀ ≤ z.val := by
        by_contra hlt'
        have := hgt ⟨k₀ - 1, by omega⟩ (by simp only [Fin.le_def]; omega)
          (by simp only [Fin.lt_def, x₂]; omega)
        rw [hL₂_x₂] at this; omega
      have hzb : z.val < k₀ + b := by simp only [Fin.lt_def, x₂] at hzx; omega
      refine ⟨⟨z.val + 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
      apply Fin.ext; rw [hφ_B _ (by dsimp; omega) (by dsimp; omega)]; rfl
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      have hφw := hφ_B w hw1 hw2
      refine ⟨by simp only [Fin.lt_def, x₂]; omega, fun u hu1 hu2 ↦ ?_⟩
      have hu1' : k₀ ≤ u.val := by simp only [Fin.le_def] at hu1; omega
      have hu2' : u.val < k₀ + b := by simp only [Fin.lt_def, x₂] at hu2; omega
      have := hL₂_B u hu1' hu2'; rw [hL₂_x₂]; omega
  have hRy₁_ne : (rightSub L₁ y₁).Nonempty ↔ v + 3 ≤ L₁ s₀ := by
    rw [rightSub_nonempty_iff]
    constructor
    · rintro ⟨_, hlt⟩
      have hs0_eq : (⟨y₁.val + 1, by simp [y₁]; omega⟩ : Fin m) = s₀ := Fin.ext (by simp [y₁, s₀])
      rw [hs0_eq, hopen_y] at hlt
      have hs0_ne1 : s₀ ≠ x₁ := by intro h; have := congrArg Fin.val h; simp [s₀, x₁] at this; omega
      have hs0_ne2 : s₀ ≠ y₁ := by intro h; have := congrArg Fin.val h; simp [s₀, y₁] at this
      rcases hval_other s₀ hs0_ne1 hs0_ne2 with h | h <;> omega
    · intro hs3
      refine ⟨by simp [y₁]; omega, ?_⟩
      have hs0_eq : (⟨y₁.val + 1, by simp [y₁]; omega⟩ : Fin m) = s₀ := Fin.ext (by simp [y₁, s₀])
      rw [hs0_eq, hopen_y]; omega
  have hRx₂_eq : rightSub L₂ x₂ = {y₂} ∪ (rightSub L₁ y₁).image φ := by
    ext z; simp only [mem_rightSub, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨hxz, hgt⟩
      by_cases hzy : z = y₂
      · exact Or.inl hzy
      · right
        have hzgt : k₀ + b + 1 < z.val := by
          have hne : z.val ≠ k₀ + b + 1 := fun hv ↦ hzy (Fin.ext hv)
          simp only [Fin.lt_def, x₂] at hxz; omega
        refine ⟨z, ⟨by simp only [Fin.lt_def, y₁]; omega, fun w hw1 hw2 ↦ ?_⟩, hφ_gt z (by omega)⟩
        have hwgt : k₀ + b + 1 < w.val := by simp only [Fin.lt_def, y₁] at hw1; omega
        have hgtw := hgt w (by simp only [Fin.lt_def, x₂]; omega) hw2
        rw [← hφ_gt w (by omega), hφ w, hL₂_x₂] at hgtw
        have hw1' : w ≠ x₁ := fun h ↦ by rw [h] at hwgt; simp [x₁] at hwgt; omega
        have hw2' : w ≠ y₁ := fun h ↦ by rw [h] at hwgt; simp [y₁] at hwgt
        rw [hopen_y]; rcases hval_other w hw1' hw2' with h | h <;> omega
    · rintro (rfl | ⟨w, ⟨hyw, hgt⟩, rfl⟩)
      · refine ⟨by simp [Fin.lt_def, x₂, y₂], fun u hu1 hu2 ↦ ?_⟩
        have h1 : k₀ + b < u.val := hu1
        have h2 : u.val ≤ k₀ + b + 1 := hu2
        have hueq : u = y₂ := Fin.ext (by dsimp [y₂]; omega)
        rw [hueq, hL₂_x₂, hL₂_y₂]; omega
      · have hwgt : k₀ + b + 1 < w.val := by simp only [Fin.lt_def, y₁] at hyw; omega
        rw [hφ_gt w (by omega)]
        refine ⟨by simp only [Fin.lt_def, x₂]; omega, fun u hu1 hu2 ↦ ?_⟩
        by_cases huy : u = y₂
        · rw [huy, hL₂_x₂, hL₂_y₂]; omega
        · have hugt : k₀ + b + 1 < u.val := by
            have hne : u.val ≠ k₀ + b + 1 := fun hv ↦ huy (Fin.ext hv)
            simp only [Fin.lt_def, x₂] at hu1; omega
          have hgtu := hgt u (by simp only [Fin.lt_def, y₁]; omega) hu2
          rw [← hφ_gt u (by omega), hφ u, hL₂_x₂]; rw [hopen_y] at hgtu; omega
  have hLy₁_ne : (leftSub L₁ y₁).Nonempty ↔ 0 < b := by
    rw [hLy₁_eq]
    constructor
    · rintro ⟨z, hz⟩; rcases (Finset.mem_filter.mp hz).2 with ⟨h1, h2⟩; omega
    · intro hb0; exact ⟨⟨k₀ +
      1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩
  refine ⟨?_, hnot_x₁, hnot_y₂, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hi2
    rcases hpart1 i hi1 hi2 with ⟨hL_eq, hR_eq⟩
    refine ⟨by rw [isDeg3_iff, isDeg3_iff, hL_eq, hR_eq, Finset.image_nonempty,
      Finset.image_nonempty],
      fun hi hi' ↦ ?_⟩
    have hcp := cartPair_image_equiv hL₂ φ hφ hL_eq hR_eq hi hi'
    have hno := hno_x₁ i hi1 hi2 hi
    exact ⟨hcp, fun hor ↦ ⟨hno.1, hno.2 hor⟩, fun _ ↦ hno.1⟩
  · rw [isDeg3_iff, hLy₁_ne, hRy₁_ne]
  · rw [isDeg3_iff, hLx₂_eq, Finset.image_nonempty, hLy₁_ne, hRx₂_eq]
    exact ⟨fun h ↦ h.1, fun hb0 ↦ ⟨hb0, ⟨y₂, by simp⟩⟩⟩
  · intro hy₁ hx₂
    have hne1 : cartPair L₁ y₁ hy₁ ≠ x₁ := by
      have hlt := lt_cartPair L₁ y₁ hy₁; intro h; rw [h, hopen_x, hopen_y] at hlt; omega
    have hne2 : cartPair L₁ y₁ hy₁ ≠ y₁ := by
      have hlt := lt_cartPair L₁ y₁ hy₁; intro h; rw [h] at hlt; omega
    refine ⟨hne1, hne2, ?_⟩
    have hmL : argMaxOn L₂ (leftSub L₂ x₂) ((isDeg3_iff L₂ x₂).mp hx₂).1 =
        φ (argMaxOn L₁ (leftSub L₁ y₁) ((isDeg3_iff L₁ y₁).mp hy₁).1) :=
      argMaxOn_image_equiv hL₂ φ hφ ((isDeg3_iff L₁ y₁).mp hy₁).1
        ((isDeg3_iff L₂ x₂).mp hx₂).1 hLx₂_eq
    have hmR : argMaxOn L₂ (rightSub L₂ x₂) ((isDeg3_iff L₂ x₂).mp hx₂).2 =
        φ (argMaxOn L₁ (rightSub L₁ y₁) ((isDeg3_iff L₁ y₁).mp hy₁).2) := by
      let sR := (rightSub L₁ y₁).image φ
      have hsR_ne : sR.Nonempty := ((isDeg3_iff L₁ y₁).mp hy₁).2.image φ
      have hm_sR : argMaxOn L₂ sR hsR_ne =
          φ (argMaxOn L₁ (rightSub L₁ y₁) ((isDeg3_iff L₁ y₁).mp hy₁).2) :=
        argMaxOn_image_equiv hL₂ φ hφ ((isDeg3_iff L₁ y₁).mp hy₁).2 hsR_ne rfl
      have hsR_max3 : v + 3 ≤ L₂ (argMaxOn L₂ sR hsR_ne) := by
        rw [hm_sR, hφ]
        have hlt := rightSub_lt L₁ (argMaxOn_mem L₁ ((isDeg3_iff L₁ y₁).mp hy₁).2)
        rw [hopen_y] at hlt; omega
      have hsub : sR ⊆ rightSub L₂ x₂ := by rw [hRx₂_eq]; exact Finset.subset_union_right
      have := argMaxOn_insert_lt hL₂ hsR_ne ((isDeg3_iff L₂ x₂).mp hx₂).2 hsub (fun z hz hz_not ↦ by
        rw [hRx₂_eq] at hz
        rcases Finset.mem_union.mp hz with hy2 | hs
        · rw [Finset.mem_singleton.mp hy2, hL₂_y₂]; omega
        · exact absurd hs hz_not)
      rw [this, hm_sR]
    rw [cartPair_eq, cartPair_eq, hmL, hmR, hφ, hφ]
    split_ifs <;> rfl
  · intro hx₂ hnotS
    have hRy₁_emp : rightSub L₁ y₁ = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (fun h ↦ hnotS (hRy₁_ne.mp h))
    have hRx₂_sing : rightSub L₂ x₂ = {y₂} := by rw [hRx₂_eq, hRy₁_emp]; simp
    have hmR : argMaxOn L₂ (rightSub L₂ x₂) ((isDeg3_iff L₂ x₂).mp hx₂).2 = y₂ := by
      have hm : argMaxOn L₂ (rightSub L₂ x₂) ((isDeg3_iff L₂ x₂).mp hx₂).2 ∈ ({y₂} : Finset _) :=
        hRx₂_sing ▸ argMaxOn_mem L₂ ((isDeg3_iff L₂ x₂).mp hx₂).2
      exact Finset.mem_singleton.mp hm
    have hmL3 : v + 3 ≤ L₂ (argMaxOn L₂ (leftSub L₂ x₂) ((isDeg3_iff L₂ x₂).mp hx₂).1) := by
      have hm : argMaxOn L₂ (leftSub L₂ x₂) ((isDeg3_iff L₂ x₂).mp hx₂).1 ∈
          (leftSub L₁ y₁).image φ :=
        hLx₂_eq ▸ argMaxOn_mem L₂ ((isDeg3_iff L₂ x₂).mp hx₂).1
      rw [Finset.mem_image] at hm
      rcases hm with ⟨z, hz, hzeq⟩
      rw [← hzeq, hφ z]; rw [hLy₁_eq] at hz
      exact hB z (Finset.mem_filter.mp hz).2.1 (Finset.mem_filter.mp hz).2.2
    rw [cartPair_eq, hmR, hL₂_y₂]
    have hnot : ¬ (L₂ (argMaxOn L₂ (leftSub L₂ x₂) ((isDeg3_iff L₂ x₂).mp hx₂).1) < v + 2) := by
      omega
    simp [hnot]


end Papers.arxiv_1805_03350
