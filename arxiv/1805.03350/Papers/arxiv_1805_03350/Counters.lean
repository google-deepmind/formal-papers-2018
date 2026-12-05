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

public import Papers.arxiv_1805_03350.FrozenState

/-!
# Cartesian Tree Pairing, Counter Invariants, and Lemma 7 (`lem:counter-sums`)

This module formalizes the sentinel-extended Cartesian tree (`extVal`, `leftSub`, `rightSub`),
the Elder-Rule degree-3 pairing (`cartPair`), the right-to-left minima path (`isMinimaPath`,
`minimaMax`), **Invariant 1**, **Invariant 2**, and **Lemma 7** (`lem:counter-sums`) from
Section 4.1 and Appendix B of `main.tex` (`arXiv:1805.03350`).

## Main definitions

* `Papers.arxiv_1805_03350.extVal`: sentinel-extended array `L` with `L 0 = 0`,
  `L (k + 1) = (σ k).val + 1`, and `L (n + 1) = n + 1`.
* `Papers.arxiv_1805_03350.leftSub`, `rightSub`, `isDeg3`, `cartPair`: non-recursive Cartesian
  tree subtrees and Elder-Rule pairing on any array `L : Fin m → ℕ`.
* `Papers.arxiv_1805_03350.isMinimaPath`, `minimaMax`: right-to-left minima path and left-subtree
  maximum `M(k)`.
* `Papers.arxiv_1805_03350.Invariant1`, `Invariant2`: counter invariants on `(l, l', Inc, Dec)`.

## Main results

* `cartPair_rev`: left-right reversal symmetry of `cartPair` on any injective array.
* `invariant2_implies_invariant1`: **Invariant 2** implies **Invariant 1**.
* `inversions_le_sum_minima_sq`: `inversions σ ≤ ∑ k, (σ (M k) - σ k)^2`.
* `badInvCount_le_four_mul_of_counters`: **Lemma 7** (`lem:counter-sums`): under Invariant 1, if
  `∑ Inc^2 < κ` and `∑ Dec^2 < κ` (or `≤ κ`), then `B_t ≤ 4 * κ`.
-/

public section

namespace Papers.arxiv_1805_03350

/-! ### Sentinel-Extended Array (`extVal`) -/

/-- Embed `Fin n` into the interior indices `{1, ..., n}` of `Fin (n + 2)`. -/
def toExtIdx {n : ℕ} (k : Fin n) : Fin (n + 2) :=
  ⟨k.val + 1, by omega⟩

theorem toExtIdx_val {n : ℕ} (k : Fin n) : (toExtIdx k).val = k.val + 1 := by rfl

theorem toExtIdx_injective {n : ℕ} : Function.Injective (@toExtIdx n) := by
  intro a b h
  have hv : a.val + 1 = b.val + 1 := congrArg Fin.val h
  exact Fin.ext (by omega)

theorem toExtIdx_lt_iff {n : ℕ} (a b : Fin n) : toExtIdx a < toExtIdx b ↔ a < b := by
  simp only [Fin.lt_def, toExtIdx_val]; omega

theorem toExtIdx_le_iff {n : ℕ} (a b : Fin n) : toExtIdx a ≤ toExtIdx b ↔ a ≤ b := by
  simp only [Fin.le_def, toExtIdx_val]; omega

/-- Sentinel-extended value array `L : Fin (n + 2) → ℕ` for a permutation `σ : Equiv.Perm (Fin n)`:
`L 0 = 0` (`-∞` sentinel), `L (k + 1) = (σ k).val + 1`, and `L (n + 1) = n + 1` (`+∞` sentinel). -/
def extVal {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin (n + 2)) : ℕ :=
  if h0 : x.val = 0 then 0
  else if h1 : x.val ≤ n then (σ ⟨x.val - 1, by omega⟩).val + 1
  else n + 1

theorem extVal_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extVal σ ⟨0, by omega⟩ = 0 := by
  simp [extVal]

theorem extVal_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extVal σ ⟨n + 1, by omega⟩ = n + 1 := by
  simp [extVal]

theorem extVal_mid {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    extVal σ (toExtIdx k) = (σ k).val + 1 := by
  have h1 : k.val + 1 ≠ 0 := by omega
  have h2 : k.val + 1 ≤ n := by omega
  unfold extVal toExtIdx
  simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]

theorem extVal_le_last {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin (n + 2)) :
    extVal σ x ≤ n + 1 := by
  unfold extVal
  split_ifs with h0 h1
  · omega
  · have := (σ ⟨x.val - 1, by omega⟩).isLt; omega
  · omega

theorem extVal_eq_zero_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin (n + 2)) :
    extVal σ x = 0 ↔ x = ⟨0, by omega⟩ := by
  constructor
  · intro h
    unfold extVal at h
    by_cases h0 : x.val = 0
    · exact Fin.ext h0
    · by_cases h1 : x.val ≤ n
      · simp only [h0, h1, ↓reduceDIte] at h; omega
      · simp only [h0, h1, ↓reduceDIte] at h; omega
  · rintro rfl; exact extVal_zero σ

theorem extVal_eq_last_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin (n + 2)) :
    extVal σ x = n + 1 ↔ x = ⟨n + 1, by omega⟩ := by
  constructor
  · intro h
    unfold extVal at h
    by_cases h0 : x.val = 0
    · simp only [h0, ↓reduceDIte] at h; omega
    · by_cases h1 : x.val ≤ n
      · simp only [h0, h1, ↓reduceDIte] at h
        have := (σ ⟨x.val - 1, by omega⟩).isLt; omega
      · have := x.isLt; exact Fin.ext (by dsimp only; omega)
  · rintro rfl; exact extVal_last σ

theorem extVal_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) : Function.Injective (extVal σ) := by
  intro x y h
  by_cases hx0 : x.val = 0
  · have hxeq : x = ⟨0, by omega⟩ := Fin.ext hx0
    rw [hxeq, extVal_zero] at h
    exact hxeq.trans ((extVal_eq_zero_iff σ y).mp h.symm).symm
  · by_cases hx1 : x.val ≤ n
    · have hx_eq : x = toExtIdx ⟨x.val - 1, by omega⟩ := Fin.ext (by simp [toExtIdx]; omega)
      rw [hx_eq, extVal_mid] at h
      have hxl := (σ ⟨x.val - 1, by omega⟩).isLt
      by_cases hy0 : y.val = 0
      · have hyeq : y = ⟨0, by omega⟩ := Fin.ext hy0
        rw [hyeq, extVal_zero] at h; omega
      · by_cases hy1 : y.val ≤ n
        · have hy_eq : y = toExtIdx ⟨y.val - 1, by omega⟩ := Fin.ext (by simp [toExtIdx]; omega)
          rw [hy_eq, extVal_mid] at h
          have hσ : σ ⟨x.val - 1, by omega⟩ = σ ⟨y.val - 1, by omega⟩ := Fin.ext (by omega)
          have hidx := congrArg Fin.val (σ.injective hσ)
          dsimp only at hidx
          exact Fin.ext (by omega)
        · have hyeq : y = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only; have := y.isLt; omega)
          rw [hyeq, extVal_last] at h; omega
    · have hxeq : x = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only; have := x.isLt; omega)
      rw [hxeq, extVal_last] at h
      exact hxeq.trans ((extVal_eq_last_iff σ y).mp h.symm).symm

theorem extVal_mid_bounds {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    1 ≤ extVal σ (toExtIdx k) ∧ extVal σ (toExtIdx k) ≤ n := by
  rw [extVal_mid]
  have := (σ k).isLt
  omega

/-! ### Non-Recursive Cartesian Tree Subtrees and Elder-Rule Pairing -/

/-- Left subtree of index `a` in the min-Cartesian tree of array `L : Fin m → ℕ`. -/
def leftSub {m : ℕ} (L : Fin m → ℕ) (a : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun x ↦ x < a ∧ ∀ z : Fin m, x ≤ z → z < a → L a < L z

/-- Right subtree of index `a` in the min-Cartesian tree of array `L : Fin m → ℕ`. -/
def rightSub {m : ℕ} (L : Fin m → ℕ) (a : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun x ↦ a < x ∧ ∀ z : Fin m, a < z → z ≤ x → L a < L z

theorem mem_leftSub {m : ℕ} (L : Fin m → ℕ) (a x : Fin m) :
    x ∈ leftSub L a ↔ x < a ∧ ∀ z : Fin m, x ≤ z → z < a → L a < L z := by
  simp [leftSub]

theorem mem_rightSub {m : ℕ} (L : Fin m → ℕ) (a x : Fin m) :
    x ∈ rightSub L a ↔ a < x ∧ ∀ z : Fin m, a < z → z ≤ x → L a < L z := by
  simp [rightSub]

theorem leftSub_lt {m : ℕ} (L : Fin m → ℕ) {a x : Fin m} (hx : x ∈ leftSub L a) :
    L a < L x := by
  rcases (mem_leftSub L a x).mp hx with ⟨hxa, hgt⟩
  exact hgt x le_rfl hxa

theorem rightSub_lt {m : ℕ} (L : Fin m → ℕ) {a x : Fin m} (hx : x ∈ rightSub L a) :
    L a < L x := by
  rcases (mem_rightSub L a x).mp hx with ⟨hax, hgt⟩
  exact hgt x hax le_rfl

theorem leftSub_disjoint_rightSub {m : ℕ} (L : Fin m → ℕ) (a : Fin m) :
    Disjoint (leftSub L a) (rightSub L a) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  have hlt1 : x < a := ((mem_leftSub L a x).mp h1).1
  have hlt2 : a < x := ((mem_rightSub L a x).mp h2).1
  exact lt_asymm hlt1 hlt2

/-- Degree-three condition in the min-Cartesian tree of `L`: both left and right subtrees of `a`
are nonempty. -/
def isDeg3 {m : ℕ} (L : Fin m → ℕ) (a : Fin m) : Prop :=
  (leftSub L a).Nonempty ∧ (rightSub L a).Nonempty

theorem isDeg3_iff {m : ℕ} (L : Fin m → ℕ) (a : Fin m) :
    isDeg3 L a ↔ (leftSub L a).Nonempty ∧ (rightSub L a).Nonempty := by rfl

theorem leftSub_nonempty_iff {m : ℕ} (L : Fin m → ℕ) (a : Fin m) :
    (leftSub L a).Nonempty ↔ ∃ h : 0 < a.val, L a < L ⟨a.val - 1, by omega⟩ := by
  constructor
  · rintro ⟨x, hx⟩
    rcases (mem_leftSub L a x).mp hx with ⟨hxa, hgt⟩
    have ha0 : 0 < a.val := by simp only [Fin.lt_def] at hxa; omega
    refine ⟨ha0, hgt ⟨a.val - 1, by omega⟩ ?_ ?_⟩
    · simp only [Fin.le_def, Fin.lt_def] at hxa ⊢; omega
    · simp only [Fin.lt_def]; omega
  · rintro ⟨ha0, hlt⟩
    refine ⟨⟨a.val - 1, by omega⟩, (mem_leftSub L a _).mpr ⟨by simp only [Fin.lt_def]; omega, ?_⟩⟩
    intro z hz1 hz2
    have hzeq : z = ⟨a.val - 1, by omega⟩ := by
      apply Fin.ext; simp only [Fin.le_def, Fin.lt_def] at hz1 hz2; dsimp only at hz1 ⊢; omega
    rwa [hzeq]

theorem rightSub_nonempty_iff {m : ℕ} (L : Fin m → ℕ) (a : Fin m) :
    (rightSub L a).Nonempty ↔ ∃ h : a.val + 1 < m, L a < L ⟨a.val + 1, h⟩ := by
  constructor
  · rintro ⟨x, hx⟩
    rcases (mem_rightSub L a x).mp hx with ⟨hax, hgt⟩
    have ham : a.val + 1 < m := by have := x.isLt; simp only [Fin.lt_def] at hax; omega
    refine ⟨ham, hgt ⟨a.val + 1, ham⟩ ?_ ?_⟩
    · simp only [Fin.lt_def]; omega
    · simp only [Fin.le_def, Fin.lt_def] at hax ⊢; omega
  · rintro ⟨ham, hlt⟩
    refine ⟨⟨a.val + 1, ham⟩, (mem_rightSub L a _).mpr ⟨by simp only [Fin.lt_def]; omega, ?_⟩⟩
    intro z hz1 hz2
    have hzeq : z = ⟨a.val + 1, ham⟩ := by
      apply Fin.ext; simp only [Fin.le_def, Fin.lt_def] at hz1 hz2; dsimp only at hz2 ⊢; omega
    rwa [hzeq]

/-- Index maximizing `L` over a nonempty finite set `s`. -/
noncomputable def argMaxOn {m : ℕ} (L : Fin m → ℕ) (s : Finset (Fin m)) (hs : s.Nonempty) : Fin m :=
  Classical.choose (Finset.exists_max_image s L hs)

theorem argMaxOn_mem {m : ℕ} (L : Fin m → ℕ) {s : Finset (Fin m)} (hs : s.Nonempty) :
    argMaxOn L s hs ∈ s :=
  (Classical.choose_spec (Finset.exists_max_image s L hs)).1

theorem le_argMaxOn {m : ℕ} (L : Fin m → ℕ) {s : Finset (Fin m)} (hs : s.Nonempty)
    {x : Fin m} (hx : x ∈ s) : L x ≤ L (argMaxOn L s hs) :=
  (Classical.choose_spec (Finset.exists_max_image s L hs)).2 x hx

theorem argMaxOn_eq_of_forall_le {m : ℕ} {L : Fin m → ℕ} (hL : Function.Injective L)
    {s : Finset (Fin m)} (hs : s.Nonempty) {y : Fin m} (hy : y ∈ s)
    (hmax : ∀ x ∈ s, L x ≤ L y) : argMaxOn L s hs = y := by
  apply hL
  exact le_antisymm (hmax _ (argMaxOn_mem L hs)) (le_argMaxOn L hs hy)

/-- Elder-Rule pairing `P(a)` of a degree-3 node `a` in the Cartesian tree of `L`:
the smaller of the maximum elements in `leftSub L a` and `rightSub L a`. -/
noncomputable def cartPair {m : ℕ} (L : Fin m → ℕ) (a : Fin m) (ha : isDeg3 L a) : Fin m :=
  let mL := argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1
  let mR := argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2
  if L mL < L mR then mL else mR

theorem cartPair_eq {m : ℕ} (L : Fin m → ℕ) (a : Fin m) (ha : isDeg3 L a) :
    cartPair L a ha =
      if L (argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1) <
          L (argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2) then
        argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1
      else argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2 := by rfl

theorem cartPair_mem {m : ℕ} (L : Fin m → ℕ) (a : Fin m) (ha : isDeg3 L a) :
    cartPair L a ha ∈ leftSub L a ∪ rightSub L a := by
  rw [cartPair_eq]
  split_ifs
  · exact Finset.mem_union_left _ (argMaxOn_mem L ((isDeg3_iff L a).mp ha).1)
  · exact Finset.mem_union_right _ (argMaxOn_mem L ((isDeg3_iff L a).mp ha).2)

theorem lt_cartPair {m : ℕ} (L : Fin m → ℕ) (a : Fin m) (ha : isDeg3 L a) :
    L a < L (cartPair L a ha) := by
  rcases Finset.mem_union.mp (cartPair_mem L a ha) with hL | hR
  · exact leftSub_lt L hL
  · exact rightSub_lt L hR

theorem cartPair_val_eq_min {m : ℕ} (L : Fin m → ℕ) (a : Fin m) (ha : isDeg3 L a) :
    L (cartPair L a ha) =
      min (L (argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1))
        (L (argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2)) := by
  rw [cartPair_eq]
  split_ifs with h
  · exact (min_eq_left (le_of_lt h)).symm
  · exact (min_eq_right (le_of_not_gt h)).symm

/-! ### Left-Right Reversal Symmetry of `cartPair` -/

theorem mem_leftSub_rev_iff {m : ℕ} (L : Fin m → ℕ) (a x : Fin m) :
    x ∈ leftSub (fun i ↦ L i.rev) a ↔ x.rev ∈ rightSub L a.rev := by
  rw [mem_leftSub, mem_rightSub]
  constructor
  · rintro ⟨hxa, hgt⟩
    refine ⟨Fin.rev_lt_rev.mpr hxa, fun z hz1 hz2 ↦ ?_⟩
    have h1 : x ≤ z.rev := by
      have := Fin.rev_le_rev.mpr hz2; rwa [Fin.rev_rev] at this
    have h2 : z.rev < a := by
      have := Fin.rev_lt_rev.mpr hz1; rwa [Fin.rev_rev] at this
    simpa [Fin.rev_rev] using hgt z.rev h1 h2
  · rintro ⟨hax, hgt⟩
    refine ⟨Fin.rev_lt_rev.mp hax, fun z hz1 hz2 ↦ ?_⟩
    exact hgt z.rev (Fin.rev_lt_rev.mpr hz2) (Fin.rev_le_rev.mpr hz1)

theorem mem_rightSub_rev_iff {m : ℕ} (L : Fin m → ℕ) (a x : Fin m) :
    x ∈ rightSub (fun i ↦ L i.rev) a ↔ x.rev ∈ leftSub L a.rev := by
  have h := mem_leftSub_rev_iff (fun i ↦ L i.rev) a.rev x.rev
  simpa [Fin.rev_rev] using h.symm

theorem isDeg3_rev_iff {m : ℕ} (L : Fin m → ℕ) (a : Fin m) :
    isDeg3 (fun i ↦ L i.rev) a ↔ isDeg3 L a.rev := by
  rw [isDeg3_iff, isDeg3_iff]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨⟨y.rev, (mem_rightSub_rev_iff L a y).mp hy⟩,
           ⟨x.rev, (mem_leftSub_rev_iff L a x).mp hx⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨⟨y.rev, (mem_leftSub_rev_iff L a y.rev).mpr (by simpa using hy)⟩,
            ⟨x.rev, (mem_rightSub_rev_iff L a x.rev).mpr (by simpa using hx)⟩⟩

/-- Left-right reversal preserves `cartPair` up to `Fin.rev` on any injective array `L`. -/
theorem cartPair_rev {m : ℕ} {L : Fin m → ℕ} (hL : Function.Injective L) (a : Fin m)
    (ha : isDeg3 (fun i ↦ L i.rev) a) :
    cartPair (fun i ↦ L i.rev) a ha =
      (cartPair L a.rev ((isDeg3_rev_iff L a).mp ha)).rev := by
  let Lr : Fin m → ℕ := fun i ↦ L i.rev
  have hLr : Function.Injective Lr := fun x y h ↦ Fin.rev_injective (hL h)
  have ha' : isDeg3 L a.rev := (isDeg3_rev_iff L a).mp ha
  have hmL : argMaxOn Lr (leftSub Lr a) ha.1 = (argMaxOn L (rightSub L a.rev) ha'.2).rev := by
    apply argMaxOn_eq_of_forall_le hLr
    · exact (mem_leftSub_rev_iff L a _).mpr (by simpa using argMaxOn_mem L ha'.2)
    · intro x hx
      simpa [Lr] using le_argMaxOn L ha'.2 ((mem_leftSub_rev_iff L a x).mp hx)
  have hmR : argMaxOn Lr (rightSub Lr a) ha.2 = (argMaxOn L (leftSub L a.rev) ha'.1).rev := by
    apply argMaxOn_eq_of_forall_le hLr
    · exact (mem_rightSub_rev_iff L a _).mpr (by simpa using argMaxOn_mem L ha'.1)
    · intro x hx
      simpa [Lr] using le_argMaxOn L ha'.1 ((mem_rightSub_rev_iff L a x).mp hx)
  have hne : L (argMaxOn L (leftSub L a.rev) ha'.1) ≠
      L (argMaxOn L (rightSub L a.rev) ha'.2) := by
    intro heq
    have hidx := hL heq
    exact Finset.disjoint_left.mp (leftSub_disjoint_rightSub L a.rev)
      (argMaxOn_mem L ha'.1) (hidx ▸ argMaxOn_mem L ha'.2)
  change (if Lr (argMaxOn Lr (leftSub Lr a) ha.1) < Lr (argMaxOn Lr (rightSub Lr a) ha.2) then
      argMaxOn Lr (leftSub Lr a) ha.1 else argMaxOn Lr (rightSub Lr a) ha.2) =
    (if L (argMaxOn L (leftSub L a.rev) ha'.1) < L (argMaxOn L (rightSub L a.rev) ha'.2) then
      argMaxOn L (leftSub L a.rev) ha'.1 else argMaxOn L (rightSub L a.rev) ha'.2).rev
  rw [hmL, hmR]
  dsimp only [Lr]
  simp only [Fin.rev_rev]
  by_cases hlt : L (argMaxOn L (leftSub L a.rev) ha'.1) <
      L (argMaxOn L (rightSub L a.rev) ha'.2)
  · have hnot : ¬ (L (argMaxOn L (rightSub L a.rev) ha'.2) <
        L (argMaxOn L (leftSub L a.rev) ha'.1)) := not_lt_of_gt hlt
    simp [hlt, hnot]
  · have hgt : L (argMaxOn L (rightSub L a.rev) ha'.2) <
        L (argMaxOn L (leftSub L a.rev) ha'.1) :=
      lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
    simp [hlt, hgt]

/-! ### Specialization to `extVal σ` (`isDeg3At`, `cartPairFin`) -/

theorem isDeg3_extVal_bounds {n : ℕ} (σ : Equiv.Perm (Fin n)) {a : Fin (n + 2)}
    (ha : isDeg3 (extVal σ) a) : 1 ≤ a.val ∧ a.val ≤ n := by
  rcases (leftSub_nonempty_iff (extVal σ) a).mp ha.1 with ⟨h1, _⟩
  rcases (rightSub_nonempty_iff (extVal σ) a).mp ha.2 with ⟨h2, _⟩
  omega

theorem leftSub_extVal_mem_bounds {n : ℕ} (σ : Equiv.Perm (Fin n)) {a x : Fin (n + 2)}
    (ha : 1 ≤ a.val ∧ a.val ≤ n) (hx : x ∈ leftSub (extVal σ) a) :
    1 ≤ x.val ∧ x.val ≤ n := by
  have hxa : x < a := ((mem_leftSub _ _ _).mp hx).1
  have hlt : extVal σ a < extVal σ x := leftSub_lt _ hx
  have hx0 : x.val ≠ 0 := by
    intro h0
    have hxeq : x = ⟨0, by omega⟩ := Fin.ext h0
    rw [hxeq, extVal_zero] at hlt
    omega
  simp only [Fin.lt_def] at hxa
  omega

theorem cartPair_extVal_bounds {n : ℕ} (σ : Equiv.Perm (Fin n)) {a : Fin (n + 2)}
    (ha : isDeg3 (extVal σ) a) :
    1 ≤ (cartPair (extVal σ) a ha).val ∧ (cartPair (extVal σ) a ha).val ≤ n := by
  have hab := isDeg3_extVal_bounds σ ha
  have h1 := ((isDeg3_iff (extVal σ) a).mp ha).1
  have h2 := ((isDeg3_iff (extVal σ) a).mp ha).2
  have hmL_b := leftSub_extVal_mem_bounds σ hab (argMaxOn_mem (extVal σ) h1)
  have hmL_lt : extVal σ (argMaxOn (extVal σ) (leftSub (extVal σ) a) h1) ≤ n := by
    have heq : argMaxOn (extVal σ) (leftSub (extVal σ) a) h1 =
        toExtIdx ⟨(argMaxOn (extVal σ) (leftSub (extVal σ) a) h1).val - 1, by omega⟩ :=
      Fin.ext (by simp [toExtIdx]; omega)
    rw [heq]
    exact (extVal_mid_bounds σ _).2
  rw [cartPair_eq]
  split_ifs with hlt
  · exact hmL_b
  · have hmR_mem := argMaxOn_mem (extVal σ) h2
    have hax : a < argMaxOn (extVal σ) (rightSub (extVal σ) a) h2 :=
      ((mem_rightSub _ _ _).mp hmR_mem).1
    have hle : extVal σ (argMaxOn (extVal σ) (rightSub (extVal σ) a) h2) ≤ n := by omega
    have hne_last : argMaxOn (extVal σ) (rightSub (extVal σ) a) h2 ≠ ⟨n + 1, by omega⟩ := by
      intro hlast
      rw [hlast, extVal_last] at hle
      omega
    have hlt_n1 : (argMaxOn (extVal σ) (rightSub (extVal σ) a) h2).val ≠ n + 1 :=
      fun hv ↦ hne_last (Fin.ext hv)
    have his := (argMaxOn (extVal σ) (rightSub (extVal σ) a) h2).isLt
    simp only [Fin.lt_def] at hax
    omega

/-- Degree-three predicate at a real position `k : Fin n` in `extVal σ`. -/
def isDeg3At {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) : Prop :=
  isDeg3 (extVal σ) (toExtIdx k)

theorem isDeg3At_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    isDeg3At σ k ↔ isDeg3 (extVal σ) (toExtIdx k) := by rfl

/-- Real position `P(k) : Fin n` paired with a degree-3 position `k : Fin n` in `extVal σ`. -/
noncomputable def cartPairFin {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n)
    (hk : isDeg3At σ k) : Fin n :=
  ⟨(cartPair (extVal σ) (toExtIdx k) ((isDeg3At_iff σ k).mp hk)).val - 1, by
    have := cartPair_extVal_bounds σ ((isDeg3At_iff σ k).mp hk); omega⟩

theorem toExtIdx_cartPairFin {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) (hk : isDeg3At σ k) :
    toExtIdx (cartPairFin σ k hk) =
      cartPair (extVal σ) (toExtIdx k) ((isDeg3At_iff σ k).mp hk) := by
  have hb := cartPair_extVal_bounds σ ((isDeg3At_iff σ k).mp hk)
  apply Fin.ext
  rw [toExtIdx_val]
  unfold cartPairFin
  dsimp only
  omega

theorem lt_cartPairFin {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) (hk : isDeg3At σ k) :
    (σ k).val < (σ (cartPairFin σ k hk)).val := by
  have hlt := lt_cartPair (extVal σ) (toExtIdx k) ((isDeg3At_iff σ k).mp hk)
  rw [← toExtIdx_cartPairFin σ k hk, extVal_mid, extVal_mid] at hlt
  omega

/-- The identity permutation has no degree-three nodes in `extVal 1`. -/
theorem not_isDeg3At_one {n : ℕ} (k : Fin n) : ¬ isDeg3At (1 : Equiv.Perm (Fin n)) k := by
  intro hk
  rcases (leftSub_nonempty_iff (extVal 1) (toExtIdx k)).mp hk.1 with ⟨hpos, hlt⟩
  have heq : (⟨(toExtIdx k).val - 1, by omega⟩ : Fin (n + 2)) =
      if hk0 : k.val = 0 then ⟨0, by omega⟩ else toExtIdx ⟨k.val - 1, by omega⟩ := by
    apply Fin.ext; split_ifs with hk0 <;> simp [toExtIdx] <;> omega
  rw [heq, extVal_mid] at hlt
  split_ifs at hlt with hk0
  · rw [extVal_zero] at hlt; omega
  · rw [extVal_mid] at hlt
    simp only [Equiv.Perm.coe_one, id_eq] at hlt
    omega

/-! ### Right-to-Left Minima Path and `minimaMax` (`M(k)`) -/

/-- Position `k : Fin n` lies on the right-to-left minima path of `σ` if `σ k < σ j` for all
`j > k`. -/
def isMinimaPath {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) : Prop :=
  ∀ j : Fin n, k < j → σ k < σ j

theorem isMinimaPath_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    isMinimaPath σ k ↔ ∀ j : Fin n, k < j → σ k < σ j := by rfl

theorem isMinimaPath_rightSub_last {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : Fin n}
    (hk : isMinimaPath σ k) :
    (⟨n + 1, by omega⟩ : Fin (n + 2)) ∈ rightSub (extVal σ) (toExtIdx k) := by
  rw [mem_rightSub]
  refine ⟨by simp only [Fin.lt_def, toExtIdx]; omega, fun z hz1 hz2 ↦ ?_⟩
  by_cases hlast : z.val = n + 1
  · have hzeq : z = ⟨n + 1, by omega⟩ := Fin.ext hlast
    rw [hzeq, extVal_last, extVal_mid]
    have := (σ k).isLt; omega
  · have hzm : z.val ≤ n := by have := z.isLt; omega
    have hz1' : k.val + 1 < z.val := by simpa [Fin.lt_def, toExtIdx] using hz1
    have hzeq : z = toExtIdx ⟨z.val - 1, by omega⟩ := Fin.ext (by simp [toExtIdx]; omega)
    rw [hzeq, extVal_mid, extVal_mid]
    have hlt := hk ⟨z.val - 1, by omega⟩ (by simp only [Fin.lt_def]; omega)
    simp only [Fin.lt_def] at hlt; omega

/-- Left-subtree maximum `M(k)` for a minima-path index `k` (`M(k) = k` when `k` is not on the
minima path or has an empty left subtree, matching `main.tex:642`). -/
noncomputable def minimaMax {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) : Fin n := by
  classical
  exact if h : isMinimaPath σ k ∧ (leftSub (extVal σ) (toExtIdx k)).Nonempty then
    ⟨(argMaxOn (extVal σ) (leftSub (extVal σ) (toExtIdx k)) h.2).val - 1, by
      have hb := leftSub_extVal_mem_bounds σ (by simp [toExtIdx])
        (argMaxOn_mem (extVal σ) h.2)
      omega⟩
  else k

theorem minimaMax_eq_self_of_not {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : Fin n}
    (h : ¬ (isMinimaPath σ k ∧ (leftSub (extVal σ) (toExtIdx k)).Nonempty)) :
    minimaMax σ k = k := by
  unfold minimaMax
  exact dite_eq_right_of_eq_false (eq_false h)

theorem toExtIdx_minimaMax {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : Fin n}
    (hmin : isMinimaPath σ k) (hl : (leftSub (extVal σ) (toExtIdx k)).Nonempty) :
    toExtIdx (minimaMax σ k) = argMaxOn (extVal σ) (leftSub (extVal σ) (toExtIdx k)) hl := by
  have h : isMinimaPath σ k ∧ (leftSub (extVal σ) (toExtIdx k)).Nonempty := ⟨hmin, hl⟩
  have hb := leftSub_extVal_mem_bounds σ (by simp [toExtIdx])
    (argMaxOn_mem (extVal σ) hl)
  have hval : minimaMax σ k =
      ⟨(argMaxOn (extVal σ) (leftSub (extVal σ) (toExtIdx k)) hl).val - 1, by omega⟩ := by
    unfold minimaMax
    exact dite_eq_left_of_eq_true (eq_true h)
  apply Fin.ext
  rw [toExtIdx_val, hval]
  dsimp only
  omega

/-- Every minima-path node with a nonempty left subtree is degree-3 and has `P(k) = M(k)`. -/
theorem cartPairFin_eq_minimaMax {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : Fin n}
    (hmin : isMinimaPath σ k) (hl : (leftSub (extVal σ) (toExtIdx k)).Nonempty) :
    ∃ hk : isDeg3At σ k, cartPairFin σ k hk = minimaMax σ k := by
  have hr : (rightSub (extVal σ) (toExtIdx k)).Nonempty :=
    ⟨⟨n + 1, by omega⟩, isMinimaPath_rightSub_last σ hmin⟩
  have hk : isDeg3At σ k := ⟨hl, hr⟩
  refine ⟨hk, toExtIdx_injective ?_⟩
  rw [toExtIdx_cartPairFin, toExtIdx_minimaMax σ hmin hl, cartPair_eq]
  have hmR : argMaxOn (extVal σ) (rightSub (extVal σ) (toExtIdx k)) hr = ⟨n + 1, by omega⟩ :=
    argMaxOn_eq_of_forall_le (extVal_injective σ) hr (isMinimaPath_rightSub_last σ hmin)
      (fun x _ ↦ by rw [extVal_last]; exact extVal_le_last σ x)
  have hmL_lt : extVal σ (argMaxOn (extVal σ) (leftSub (extVal σ) (toExtIdx k)) hl) <
      extVal σ (argMaxOn (extVal σ) (rightSub (extVal σ) (toExtIdx k)) hr) := by
    rw [hmR, extVal_last, ← toExtIdx_minimaMax σ hmin hl, extVal_mid]
    have := (σ (minimaMax σ k)).isLt; omega
  simp [hmL_lt]

/-- Left subtrees of distinct right-to-left minima are pairwise disjoint. -/
theorem leftSub_disjoint_of_minimaPath {n : ℕ} (σ : Equiv.Perm (Fin n)) {k₁ k₂ : Fin n}
    (h1 : isMinimaPath σ k₁) (h2 : isMinimaPath σ k₂) (hne : k₁ ≠ k₂) :
    Disjoint (leftSub (extVal σ) (toExtIdx k₁)) (leftSub (extVal σ) (toExtIdx k₂)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hσ : σ k₁ < σ k₂ := h1 k₂ hlt
    have hx_lt : x < toExtIdx k₁ := ((mem_leftSub _ _ _).mp hx1).1
    have hgt := ((mem_leftSub _ _ _).mp hx2).2 (toExtIdx k₁) (le_of_lt hx_lt)
      ((toExtIdx_lt_iff k₁ k₂).mpr hlt)
    rw [extVal_mid, extVal_mid] at hgt
    simp only [Fin.lt_def] at hσ; omega
  · have hσ : σ k₂ < σ k₁ := h2 k₁ hlt
    have hx_lt : x < toExtIdx k₂ := ((mem_leftSub _ _ _).mp hx2).1
    have hgt := ((mem_leftSub _ _ _).mp hx1).2 (toExtIdx k₂) (le_of_lt hx_lt)
      ((toExtIdx_lt_iff k₂ k₁).mpr hlt)
    rw [extVal_mid, extVal_mid] at hgt
    simp only [Fin.lt_def] at hσ; omega

/-- `minimaMax σ` is injective on the set of minima-path indices with nonempty left subtrees. -/
theorem minimaMax_injOn {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Set.InjOn (minimaMax σ)
      {k : Fin n | isMinimaPath σ k ∧ (leftSub (extVal σ) (toExtIdx k)).Nonempty} := by
  intro k₁ hk₁ k₂ hk₂ heq
  by_contra hne
  have hm1 : toExtIdx (minimaMax σ k₁) ∈ leftSub (extVal σ) (toExtIdx k₁) := by
    rw [toExtIdx_minimaMax σ hk₁.1 hk₁.2]; exact argMaxOn_mem _ hk₁.2
  have hm2 : toExtIdx (minimaMax σ k₂) ∈ leftSub (extVal σ) (toExtIdx k₂) := by
    rw [toExtIdx_minimaMax σ hk₂.1 hk₂.2]; exact argMaxOn_mem _ hk₂.2
  rw [← heq] at hm2
  exact Finset.disjoint_left.mp (leftSub_disjoint_of_minimaPath σ hk₁.1 hk₂.1 hne) hm1 hm2

/-! ### Invariant 1, Invariant 2, and Lemma 7 (`lem:counter-sums`) -/

/-- **Invariant 1 (`main.tex:649-651`)**: for every minima-path index `k`,
`σ(M(k)) - σ(k) ≤ Inc(l[M(k)]) + Dec(l[k])`. -/
def Invariant1 {n : ℕ} (l l' : Equiv.Perm (Fin n)) (Inc Dec : Fin n → ℕ) : Prop :=
  let σ := relativePerm l l'
  ∀ k : Fin n, isMinimaPath σ k →
    (σ (minimaMax σ k)).val - (σ k).val ≤ Inc (l (minimaMax σ k)) + Dec (l k)

/-- **Invariant 2 (`main.tex:868-870`)**: for every degree-three node `k` in the Cartesian tree of
`σ = relativePerm l l'`, `σ(P(k)) - σ(k) ≤ Inc(l[P(k)]) + Dec(l[k])`. -/
def Invariant2 {n : ℕ} (l l' : Equiv.Perm (Fin n)) (Inc Dec : Fin n → ℕ) : Prop :=
  let σ := relativePerm l l'
  ∀ (k : Fin n) (hk : isDeg3At σ k),
    (σ (cartPairFin σ k hk)).val - (σ k).val ≤ Inc (l (cartPairFin σ k hk)) + Dec (l k)

theorem invariant1_iff {n : ℕ} (l l' : Equiv.Perm (Fin n)) (Inc Dec : Fin n → ℕ) :
    Invariant1 l l' Inc Dec ↔
      ∀ k : Fin n, isMinimaPath (relativePerm l l') k →
        (relativePerm l l' (minimaMax (relativePerm l l') k)).val - (relativePerm l l' k).val ≤
          Inc (l (minimaMax (relativePerm l l') k)) + Dec (l k) := by rfl

theorem invariant2_iff {n : ℕ} (l l' : Equiv.Perm (Fin n)) (Inc Dec : Fin n → ℕ) :
    Invariant2 l l' Inc Dec ↔
      ∀ (k : Fin n) (hk : isDeg3At (relativePerm l l') k),
        (relativePerm l l' (cartPairFin (relativePerm l l') k hk)).val -
            (relativePerm l l' k).val ≤
          Inc (l (cartPairFin (relativePerm l l') k hk)) + Dec (l k) := by rfl

/-- **Invariant 2 implies Invariant 1** (`main.tex:872`). -/
theorem invariant2_implies_invariant1 {n : ℕ} {l l' : Equiv.Perm (Fin n)} {Inc Dec : Fin n → ℕ}
    (h2 : Invariant2 l l' Inc Dec) : Invariant1 l l' Inc Dec := by
  intro k hmin
  by_cases hl : (leftSub (extVal (relativePerm l l')) (toExtIdx k)).Nonempty
  · obtain ⟨hk, hpair⟩ := cartPairFin_eq_minimaMax (relativePerm l l') hmin hl
    have hbound := h2 k hk
    rwa [hpair] at hbound
  · have hnot : ¬ (isMinimaPath (relativePerm l l') k ∧
        (leftSub (extVal (relativePerm l l')) (toExtIdx k)).Nonempty) := fun h ↦ hl h.2
    rw [minimaMax_eq_self_of_not _ hnot, Nat.sub_self]
    exact Nat.zero_le _

/-- At the start of a round (`frozenFinalPerm s = 1`), Invariant 2 holds vacuously for any
counters (in particular `Inc = 0, Dec = 0`). -/
theorem invariant2_of_relativePerm_one {n : ℕ} {l l' : Equiv.Perm (Fin n)}
    (h1 : relativePerm l l' = 1) (Inc Dec : Fin n → ℕ) : Invariant2 l l' Inc Dec := by
  intro k hk
  rw [h1] at hk
  exact absurd hk (not_isDeg3At_one k)

/-- Every inversion `(p, q)` blames the right-to-left minimum `k > p` with smallest `σ k`, yielding
`inversions σ ≤ ∑ k, (σ (M k) - σ k)^2` (`main.tex:634-642`). -/
theorem inversions_le_sum_minima_sq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    inversions σ ≤ ∑ k : Fin n, ((σ (minimaMax σ k)).val - (σ k).val) ^ 2 := by
  classical
  -- For each inversion `(p, q)`, blame the minima-path index `k = argmin_{j > p} σ j`.
  have hblame_exists : ∀ pq ∈ inversionSet σ,
      ∃ k : Fin n, isMinimaPath σ k ∧ (leftSub (extVal σ) (toExtIdx k)).Nonempty ∧
        (σ k).val ≤ (σ pq.2).val ∧ (σ pq.2).val < (σ pq.1).val ∧
        (σ pq.1).val ≤ (σ (minimaMax σ k)).val := by
    intro pq hpq
    rcases mem_inversionSet.mp hpq with ⟨hlt, hσlt⟩
    let T : Finset (Fin n) := Finset.univ.filter fun j ↦ pq.1 < j
    have hTne : T.Nonempty := ⟨pq.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    obtain ⟨k, hkT, hkmin⟩ := Finset.exists_min_image T (fun j ↦ (σ j).val) hTne
    have hpk : pq.1 < k := (Finset.mem_filter.mp hkT).2
    have hmin : isMinimaPath σ k := by
      intro j hkj
      have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hpk hkj⟩
      have hle : (σ k).val ≤ (σ j).val := hkmin j hjT
      have hne : σ k ≠ σ j := fun h ↦ ne_of_lt hkj (σ.injective h)
      have hne_val : (σ k).val ≠ (σ j).val := fun h ↦ hne (Fin.ext h)
      simp only [Fin.lt_def]; omega
    have hkq : (σ k).val ≤ (σ pq.2).val :=
      hkmin pq.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hp_mem : toExtIdx pq.1 ∈ leftSub (extVal σ) (toExtIdx k) := by
      rw [mem_leftSub]
      refine ⟨(toExtIdx_lt_iff pq.1 k).mpr hpk, fun z hz1 hz2 ↦ ?_⟩
      have hz_pos : 1 ≤ z.val := by simp only [Fin.le_def, toExtIdx] at hz1; omega
      have hz_le : z.val ≤ n := by simp only [Fin.lt_def, toExtIdx] at hz2; omega
      have hzeq : z = toExtIdx ⟨z.val - 1, by omega⟩ := Fin.ext (by simp [toExtIdx]; omega)
      rw [hzeq, extVal_mid, extVal_mid]
      by_cases hzp : (⟨z.val - 1, by omega⟩ : Fin n) = pq.1
      · rw [hzp]; simp only [Fin.lt_def] at hσlt; omega
      · have hgt_p : pq.1 < ⟨z.val - 1, by omega⟩ := by
          have : z.val - 1 ≠ pq.1.val := fun hv ↦ hzp (Fin.ext hv)
          simp only [Fin.le_def, Fin.lt_def, toExtIdx] at hz1 ⊢; omega
        have hlt_k : (⟨z.val - 1, by omega⟩ : Fin n) < k := by
          simp only [Fin.lt_def, toExtIdx] at hz2 ⊢; omega
        have hjT : (⟨z.val - 1, by omega⟩ : Fin n) ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_p⟩
        have hle := hkmin _ hjT
        have hne : (σ k).val ≠ (σ ⟨z.val - 1, by omega⟩).val := fun hv ↦
          ne_of_lt hlt_k (σ.injective (Fin.ext hv.symm))
        omega
    have hl : (leftSub (extVal σ) (toExtIdx k)).Nonempty := ⟨toExtIdx pq.1, hp_mem⟩
    have hp_le : (σ pq.1).val ≤ (σ (minimaMax σ k)).val := by
      have hmax := le_argMaxOn (extVal σ) hl hp_mem
      rw [← toExtIdx_minimaMax σ hmin hl, extVal_mid, extVal_mid] at hmax
      omega
    refine ⟨k, hmin, hl, hkq, Fin.lt_def.mp hσlt, hp_le⟩
  -- Embed `inversionSet σ` into `Σ k : Fin n, Ico (σ k) (σ (M k)) ×ˢ Ioc (σ k) (σ (M k))`.
  let box : Fin n → Finset (ℕ × ℕ) := fun k ↦
    Finset.Ico (σ k).val (σ (minimaMax σ k)).val ×ˢ Finset.Ioc (σ k).val (σ (minimaMax σ k)).val
  rw [inversions_eq_card_inversionSet]
  have hcard_box : ∀ k : Fin n, (box k).card = ((σ (minimaMax σ k)).val - (σ k).val) ^ 2 := by
    intro k
    simp only [box, Finset.card_product, Nat.card_Ico, Nat.card_Ioc, sq]
  simp_rw [← hcard_box, ← Finset.card_sigma]
  have hchoose : ∀ pq : Fin n × Fin n, pq ∈ inversionSet σ →
      ∃ y ∈ Finset.univ.sigma box, y.2 = ((σ pq.2).val, (σ pq.1).val) := by
    intro pq hpq
    rcases hblame_exists pq hpq with ⟨k, _, _, hkq, hqp, hpM⟩
    refine ⟨⟨k, ((σ pq.2).val, (σ pq.1).val)⟩, ?_, rfl⟩
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_univ k, ?_⟩
    simp only [box, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  choose f hf_mem hf_snd using fun (pq : {x // x ∈ inversionSet σ}) ↦ hchoose pq.1 pq.2
  have hcard_att : (inversionSet σ).card = (inversionSet σ).attach.card :=
    (Finset.card_attach).symm
  rw [hcard_att]
  refine Finset.card_le_card_of_injOn (fun pq ↦ f pq) (fun pq _ ↦ hf_mem pq) ?_
  intro pq₁ _ pq₂ _ heq
  have hsnd : (f pq₁).2 = (f pq₂).2 := congrArg Sigma.snd heq
  rw [hf_snd pq₁, hf_snd pq₂] at hsnd
  have h2 : pq₁.1.2 = pq₂.1.2 := σ.injective (Fin.ext (Prod.mk.inj hsnd).1)
  have h1 : pq₁.1.1 = pq₂.1.1 := σ.injective (Fin.ext (Prod.mk.inj hsnd).2)
  exact Subtype.ext (Prod.ext h1 h2)

/-- Core algebraic form of **Lemma 7 (`lem:counter-sums`)**: under Invariant 1 on
`(l, l', Inc, Dec)`, `inversions (relativePerm l l') ≤ 2 * ∑ Inc^2 + 2 * ∑ Dec^2`. -/
theorem inversions_le_two_mul_sum_sq_of_invariant1 {n : ℕ} {l l' : Equiv.Perm (Fin n)}
    {Inc Dec : Fin n → ℕ} (h1 : Invariant1 l l' Inc Dec) :
    inversions (relativePerm l l') ≤
      2 * (∑ x : Fin n, (Inc x) ^ 2) + 2 * (∑ x : Fin n, (Dec x) ^ 2) := by
  classical
  set σ := relativePerm l l'
  let S : Finset (Fin n) := Finset.univ.filter fun k ↦
    isMinimaPath σ k ∧ (leftSub (extVal σ) (toExtIdx k)).Nonempty
  have hsum_S : ∑ k : Fin n, ((σ (minimaMax σ k)).val - (σ k).val) ^ 2 =
      ∑ k ∈ S, ((σ (minimaMax σ k)).val - (σ k).val) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ ?_
    have hnot : ¬ (isMinimaPath σ k ∧ (leftSub (extVal σ) (toExtIdx k)).Nonempty) := by
      simpa [S] using hkS
    rw [minimaMax_eq_self_of_not σ hnot, Nat.sub_self, zero_pow (by norm_num)]
  have hle1 : ∑ k ∈ S, ((σ (minimaMax σ k)).val - (σ k).val) ^ 2 ≤
      ∑ k ∈ S, (Inc (l (minimaMax σ k)) + Dec (l k)) ^ 2 := by
    refine Finset.sum_le_sum fun k hkS ↦ ?_
    have hmin : isMinimaPath σ k := (Finset.mem_filter.mp hkS).2.1
    exact Nat.pow_le_pow_left (h1 k hmin) 2
  have hle2 : ∑ k ∈ S, (Inc (l (minimaMax σ k)) + Dec (l k)) ^ 2 ≤
      2 * (∑ k ∈ S, (Inc (l (minimaMax σ k))) ^ 2) + 2 * (∑ k ∈ S, (Dec (l k)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsq : (Inc (l (minimaMax σ k)) + Dec (l k)) ^ 2 ≤
        2 * (Inc (l (minimaMax σ k))) ^ 2 + 2 * (Dec (l k)) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((Inc (l (minimaMax σ k)) : ℤ) - (Dec (l k) : ℤ))]
    exact hsq
  have hinc_le : ∑ k ∈ S, (Inc (l (minimaMax σ k))) ^ 2 ≤ ∑ x : Fin n, (Inc x) ^ 2 := by
    have hinj : Set.InjOn (fun k ↦ l (minimaMax σ k)) (S : Set (Fin n)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hM : minimaMax σ k₁ = minimaMax σ k₂ := l.injective heq
      have hk₁' : isMinimaPath σ k₁ ∧ (leftSub (extVal σ) (toExtIdx k₁)).Nonempty := by
        simpa [S] using hk₁
      have hk₂' : isMinimaPath σ k₂ ∧ (leftSub (extVal σ) (toExtIdx k₂)).Nonempty := by
        simpa [S] using hk₂
      exact minimaMax_injOn σ hk₁' hk₂' hM
    rw [← Finset.sum_image (f := fun x ↦ (Inc x) ^ 2) hinj]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hdec_le : ∑ k ∈ S, (Dec (l k)) ^ 2 ≤ ∑ x : Fin n, (Dec x) ^ 2 := by
    have hsub : ∑ k ∈ S, (Dec (l k)) ^ 2 ≤ ∑ k : Fin n, (Dec (l k)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hperm : ∑ k : Fin n, (Dec (l k)) ^ 2 = ∑ x : Fin n, (Dec x) ^ 2 :=
      Equiv.sum_comp l (fun x ↦ (Dec x) ^ 2)
    omega
  calc inversions σ
    _ ≤ ∑ k : Fin n, ((σ (minimaMax σ k)).val - (σ k).val) ^ 2 := inversions_le_sum_minima_sq σ
    _ = ∑ k ∈ S, ((σ (minimaMax σ k)).val - (σ k).val) ^ 2 := hsum_S
    _ ≤ ∑ k ∈ S, (Inc (l (minimaMax σ k)) + Dec (l k)) ^ 2 := hle1
    _ ≤ 2 * (∑ k ∈ S, (Inc (l (minimaMax σ k))) ^ 2) + 2 * (∑ k ∈ S, (Dec (l k)) ^ 2) := hle2
    _ ≤ 2 * (∑ x : Fin n, (Inc x) ^ 2) + 2 * (∑ x : Fin n, (Dec x) ^ 2) := by omega

/-- **Lemma 7 (`lem:counter-sums`)** (real threshold form, matching `main.tex:654-656`):
if `Invariant1` holds for `(frozenFinalList s, s.l', Inc, Dec)` and both counter squared norms
are `< κ`, then `badInvCount s ≤ 4 * κ`. -/
theorem badInvCount_le_four_mul_of_counters {n : ℕ} {s : InsState n} {Inc Dec : Fin n → ℕ}
    {κ : ℝ} (h1 : Invariant1 (frozenFinalList s) s.l' Inc Dec)
    (hInc : (∑ k : Fin n, ((Inc (frozenFinalList s k) : ℕ) : ℝ) ^ 2) < κ)
    (hDec : (∑ k : Fin n, ((Dec (frozenFinalList s k) : ℕ) : ℝ) ^ 2) < κ) :
    (badInvCount s : ℝ) ≤ 4 * κ := by
  have hinv := inversions_le_two_mul_sum_sq_of_invariant1 h1
  have hfp : frozenFinalPerm s = relativePerm (frozenFinalList s) s.l' :=
    Equiv.ext fun i ↦ by rw [frozenFinalPerm_apply, relativePerm_apply]
  rw [badInvCount_eq_inversions_frozenFinalPerm, hfp]
  have hperm_inc : ∑ x : Fin n, ((Inc x : ℕ) : ℝ) ^ 2 =
      ∑ k : Fin n, ((Inc (frozenFinalList s k) : ℕ) : ℝ) ^ 2 :=
    (Equiv.sum_comp (frozenFinalList s) (fun x ↦ ((Inc x : ℕ) : ℝ) ^ 2)).symm
  have hperm_dec : ∑ x : Fin n, ((Dec x : ℕ) : ℝ) ^ 2 =
      ∑ k : Fin n, ((Dec (frozenFinalList s k) : ℕ) : ℝ) ^ 2 :=
    (Equiv.sum_comp (frozenFinalList s) (fun x ↦ ((Dec x : ℕ) : ℝ) ^ 2)).symm
  have hreal : (inversions (relativePerm (frozenFinalList s) s.l') : ℝ) ≤
      2 * (∑ x : Fin n, ((Inc x : ℕ) : ℝ) ^ 2) + 2 * (∑ x : Fin n, ((Dec x : ℕ) : ℝ) ^ 2) := by
    have hcast : ((inversions (relativePerm (frozenFinalList s) s.l') : ℕ) : ℝ) ≤
        ((2 * (∑ x : Fin n, (Inc x) ^ 2) + 2 * (∑ x : Fin n, (Dec x) ^ 2) : ℕ) : ℝ) := by
      exact_mod_cast hinv
    push_cast at hcast
    exact hcast
  linarith

/-- Natural-number form of **Lemma 7 (`lem:counter-sums`)**. -/
theorem badInvCount_le_two_mul_sum_sq {n : ℕ} {s : InsState n} {Inc Dec : Fin n → ℕ}
    (h1 : Invariant1 (frozenFinalList s) s.l' Inc Dec) :
    badInvCount s ≤ 2 * (∑ x : Fin n, (Inc x) ^ 2) + 2 * (∑ x : Fin n, (Dec x) ^ 2) := by
  have hfp : frozenFinalPerm s = relativePerm (frozenFinalList s) s.l' :=
    Equiv.ext fun i ↦ by rw [frozenFinalPerm_apply, relativePerm_apply]
  rw [badInvCount_eq_inversions_frozenFinalPerm, hfp]
  exact inversions_le_two_mul_sum_sq_of_invariant1 h1

end Papers.arxiv_1805_03350
