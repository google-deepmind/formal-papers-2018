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

public import Papers.arxiv_1805_03350.Counters

/-!
# Counter Maintenance: Barrier Subcase of Unchanged Frozen List

This module defines the one-step counter updates `stepInc`/`stepDec`, general `argMaxOn` lemmas,
and proves the barrier subcase (`eq_case_lt_barrier`) of `FrozenTransition.eq` for Lemma 8
(`incdeccounterlemma`) of `main.tex` (`arXiv:1805.03350`).

## Main definitions

* `Papers.arxiv_1805_03350.stepInc`, `stepDec`: one-step counter increment with optional swap.

## Main results

* `eq_case_lt_barrier`: maintenance of the Cartesian pairing inequality when a smaller element
  separates the two swapped values.
-/

public section

namespace Papers.arxiv_1805_03350

/-! ### One-Step Counter Update and General `argMaxOn` Helpers -/

/-- Increment `Inc u` by 1 and optionally exchange `u` and `w`. -/
def stepInc {α : Type*} [DecidableEq α] (Inc : α → ℕ) (u w : α) (doSwap : Bool) : α → ℕ :=
  (Function.update Inc u (Inc u + 1)) ∘ if doSwap then Equiv.swap u w else (1 : Equiv.Perm α)

/-- Increment `Dec w` by 1 and optionally exchange `u` and `w`. -/
def stepDec {α : Type*} [DecidableEq α] (Dec : α → ℕ) (u w : α) (doSwap : Bool) : α → ℕ :=
  (Function.update Dec w (Dec w + 1)) ∘ if doSwap then Equiv.swap u w else (1 : Equiv.Perm α)

theorem stepInc_false_apply {α : Type*} [DecidableEq α] (Inc : α → ℕ) (u w x : α) :
    stepInc Inc u w false x = if x = u then Inc u + 1 else Inc x := by
  unfold stepInc
  by_cases h : x = u
  · subst x; simp
  · simp [h]

theorem stepInc_true_apply {α : Type*} [DecidableEq α] (Inc : α → ℕ) {u w : α} (huw : u ≠ w)
    (x : α) :
    stepInc Inc u w true x =
      if x = u then Inc w else if x = w then Inc u + 1 else Inc x := by
  unfold stepInc
  by_cases hxu : x = u
  · subst x; simp [Ne.symm huw]
  · by_cases hxw : x = w
    · subst x; simp [Ne.symm huw]
    · simp [hxu, hxw, Equiv.swap_apply_of_ne_of_ne hxu hxw]

theorem stepDec_false_apply {α : Type*} [DecidableEq α] (Dec : α → ℕ) (u w x : α) :
    stepDec Dec u w false x = if x = w then Dec w + 1 else Dec x := by
  unfold stepDec
  by_cases h : x = w
  · subst x; simp
  · simp [h]

theorem stepDec_true_apply {α : Type*} [DecidableEq α] (Dec : α → ℕ) {u w : α} (huw : u ≠ w)
    (x : α) :
    stepDec Dec u w true x =
      if x = u then Dec w + 1 else if x = w then Dec u else Dec x := by
  unfold stepDec
  by_cases hxu : x = u
  · subst x; simp
  · by_cases hxw : x = w
    · subst x; simp [huw, Ne.symm huw]
    · simp [hxu, hxw, Equiv.swap_apply_of_ne_of_ne hxu hxw]

theorem argMaxOn_congr_eq {m : ℕ} {L L' : Fin m → ℕ} (hL' : Function.Injective L')
    {s s' : Finset (Fin m)} (hs : s.Nonempty) (hs' : s'.Nonempty) (hseq : s' = s)
    (hval : ∀ x ∈ s, L' x = L x) : argMaxOn L' s' hs' = argMaxOn L s hs := by
  subst hseq
  apply argMaxOn_eq_of_forall_le hL' hs' (argMaxOn_mem L hs)
  intro x hx
  rw [hval x hx, hval _ (argMaxOn_mem L hs)]
  exact le_argMaxOn L hs hx

theorem argMaxOn_image_equiv {m : ℕ} {L L' : Fin m → ℕ} (hL' : Function.Injective L')
    (φ : Fin m ≃ Fin m) (hφ : ∀ i, L' (φ i) = L i)
    {s s' : Finset (Fin m)} (hs : s.Nonempty) (hs' : s'.Nonempty)
    (hseq : s' = s.image φ) : argMaxOn L' s' hs' = φ (argMaxOn L s hs) := by
  apply argMaxOn_eq_of_forall_le hL' hs'
  · rw [hseq]; exact Finset.mem_image_of_mem φ (argMaxOn_mem L hs)
  · intro x hx
    rw [hseq] at hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    rw [hφ y, hφ _]
    exact le_argMaxOn L hs hy

theorem cartPair_image_equiv {m : ℕ} {L L' : Fin m → ℕ} (hL' : Function.Injective L')
    (φ : Fin m ≃ Fin m) (hφ : ∀ i, L' (φ i) = L i) {a a' : Fin m}
    (hL_eq : leftSub L' a' = (leftSub L a).image φ)
    (hR_eq : rightSub L' a' = (rightSub L a).image φ)
    (ha : isDeg3 L a) (ha' : isDeg3 L' a') :
    cartPair L' a' ha' = φ (cartPair L a ha) := by
  have hmL := argMaxOn_image_equiv hL' φ hφ ((isDeg3_iff L a).mp ha).1
    ((isDeg3_iff L' a').mp ha').1 hL_eq
  have hmR := argMaxOn_image_equiv hL' φ hφ ((isDeg3_iff L a).mp ha).2
    ((isDeg3_iff L' a').mp ha').2 hR_eq
  rw [cartPair_eq, cartPair_eq, hmL, hmR, hφ, hφ]
  split_ifs <;> rfl

theorem argMaxOn_eq_of_swap_one_mem {m : ℕ} {L L' : Fin m → ℕ} {v : ℕ} {p q : Fin m}
    (hL : Function.Injective L) (hL' : Function.Injective L')
    (hLp : L p = v + 1) (hLq : L q = v + 2)
    (hL'p : L' p = v + 2) (hL'q : L' q = v + 1)
    (hother : ∀ x, x ≠ p → x ≠ q → L' x = L x)
    {s : Finset (Fin m)} (hs : s.Nonempty) (hnot : ¬ (p ∈ s ∧ q ∈ s)) :
    argMaxOn L' s hs = argMaxOn L s hs := by
  have hord : ∀ x ∈ s, ∀ y ∈ s, L x ≤ L y ↔ L' x ≤ L' y := by
    intro x hx y hy
    have hval_other : ∀ z, z ≠ p → z ≠ q → L z ≤ v ∨ v + 3 ≤ L z := by
      intro z hzp hzq
      have h1 : L z ≠ v + 1 := fun h ↦ hzp (hL (h.trans hLp.symm))
      have h2 : L z ≠ v + 2 := fun h ↦ hzq (hL (h.trans hLq.symm))
      omega
    by_cases hxp : x = p
    · subst x
      by_cases hyp : y = p
      · subst y; simp
      · have hyq : y ≠ q := fun h ↦ hnot ⟨hx, h ▸ hy⟩
        rw [hother y hyp hyq, hLp, hL'p]
        rcases hval_other y hyp hyq with h | h <;> omega
    · by_cases hxq : x = q
      · subst x
        by_cases hyq : y = q
        · subst y; simp
        · have hyp : y ≠ p := fun h ↦ hnot ⟨h ▸ hy, hx⟩
          rw [hother y hyp hyq, hLq, hL'q]
          rcases hval_other y hyp hyq with h | h <;> omega
      · rw [hother x hxp hxq]
        by_cases hyp : y = p
        · subst y; rw [hLp, hL'p]; rcases hval_other x hxp hxq with h | h <;> omega
        · by_cases hyq : y = q
          · subst y; rw [hLq, hL'q]; rcases hval_other x hxp hxq with h | h <;> omega
          · rw [hother y hyp hyq]
  apply argMaxOn_eq_of_forall_le hL' hs (argMaxOn_mem L hs)
  intro x hx
  exact (hord x hx _ (argMaxOn_mem L hs)).mp (le_argMaxOn L hs hx)

theorem argMaxOn_eq_of_swap_both_mem_large {m : ℕ} {L L' : Fin m → ℕ} {v : ℕ} {p q : Fin m}
    (hL' : Function.Injective L')
    (hLp : L p = v + 1) (hLq : L q = v + 2)
    (hL'p : L' p = v + 2) (hL'q : L' q = v + 1)
    (hother : ∀ x, x ≠ p → x ≠ q → L' x = L x)
    {s : Finset (Fin m)} (hs : s.Nonempty) (hlarge : ∃ y ∈ s, v + 3 ≤ L y) :
    argMaxOn L' s hs = argMaxOn L s hs ∧ v + 3 ≤ L (argMaxOn L s hs) := by
  rcases hlarge with ⟨y, hy, hy3⟩
  have hm3 : v + 3 ≤ L (argMaxOn L s hs) := le_trans hy3 (le_argMaxOn L hs hy)
  have hmp : argMaxOn L s hs ≠ p := fun h ↦ by rw [h, hLp] at hm3; omega
  have hmq : argMaxOn L s hs ≠ q := fun h ↦ by rw [h, hLq] at hm3; omega
  refine ⟨?_, hm3⟩
  apply argMaxOn_eq_of_forall_le hL' hs (argMaxOn_mem L hs)
  intro x hx
  rw [hother _ hmp hmq]
  by_cases hxp : x = p
  · subst hxp; rw [hL'p]; omega
  · by_cases hxq : x = q
    · subst hxq; rw [hL'q]; omega
    · rw [hother x hxp hxq]; exact le_argMaxOn L hs hx

theorem argMaxOn_swap_both_mem_small {m : ℕ} {L L' : Fin m → ℕ} {v : ℕ} {p q : Fin m}
    (hL : Function.Injective L) (hL' : Function.Injective L')
    (hLp : L p = v + 1) (hLq : L q = v + 2)
    (hL'p : L' p = v + 2) (hL'q : L' q = v + 1)
    (hother : ∀ x, x ≠ p → x ≠ q → L' x = L x)
    {s : Finset (Fin m)} (hs : s.Nonempty) (hp : p ∈ s) (hq : q ∈ s)
    (hsmall : ∀ y ∈ s, L y ≤ v + 2) :
    argMaxOn L s hs = q ∧ argMaxOn L' s hs = p := by
  constructor
  · apply argMaxOn_eq_of_forall_le hL hs hq
    intro x hx; rw [hLq]; exact hsmall x hx
  · apply argMaxOn_eq_of_forall_le hL' hs hp
    intro x hx
    rw [hL'p]
    by_cases hxp : x = p
    · subst hxp; omega
    · by_cases hxq : x = q
      · subst hxq; omega
      · rw [hother x hxp hxq]; exact hsmall x hx

theorem argMaxOn_insert_lt {m : ℕ} {L : Fin m → ℕ} (hL : Function.Injective L)
    {s t : Finset (Fin m)} (hs : s.Nonempty) (ht : t.Nonempty)
    (hsub : s ⊆ t) (hrest : ∀ x ∈ t, x ∉ s → L x ≤ L (argMaxOn L s hs)) :
    argMaxOn L t ht = argMaxOn L s hs := by
  apply argMaxOn_eq_of_forall_le hL ht (hsub (argMaxOn_mem L hs))
  intro x hx
  by_cases hxs : x ∈ s
  · exact le_argMaxOn L hs hxs
  · exact hrest x hx hxs

/-! ### Case 1 (`FrozenTransition.eq`): Array Unchanged, Only Two Values Swapped -/

/-- Subcase E1 of `eq`: there is a barrier `z` strictly between `p < q` with `L z ≤ v`. -/
theorem eq_case_lt_barrier {m : ℕ} {L L' : Fin m → ℕ} {v : ℕ} {p q : Fin m}
    (hL : Function.Injective L) (hL' : Function.Injective L') (hpq : p < q)
    (hLp : L p = v + 1) (hLq : L q = v + 2)
    (hL'p : L' p = v + 2) (hL'q : L' q = v + 1)
    (hother : ∀ x, x ≠ p → x ≠ q → L' x = L x)
    (hbarrier : ∃ z : Fin m, p < z ∧ z < q ∧ L z ≤ v) :
    ∃ (swapInc swapDec : Bool), ∀ (Inc Dec : Fin m → ℕ),
      (∀ a (ha : isDeg3 L a), L (cartPair L a ha) - L a ≤ Inc (cartPair L a ha) + Dec a) →
      (∀ a (ha' : isDeg3 L' a), L' (cartPair L' a ha') - L' a ≤
        stepInc Inc p q swapInc (cartPair L' a ha') + stepDec Dec p q swapDec a) := by
  classical
  have hpne : p ≠ q := ne_of_lt hpq
  have hval_other : ∀ z, z ≠ p → z ≠ q → L z ≤ v ∨ v + 3 ≤ L z := by
    intro z hzp hzq
    have h1 : L z ≠ v + 1 := fun h ↦ hzp (hL (h.trans hLp.symm))
    have h2 : L z ≠ v + 2 := fun h ↦ hzq (hL (h.trans hLq.symm))
    omega
  -- Pick `c` minimizing `L` on the open interval `(p, q)`.
  let I : Finset (Fin m) := Finset.univ.filter fun z ↦ p < z ∧ z < q
  have hIne : I.Nonempty := by
    rcases hbarrier with ⟨z, hz1, hz2, _⟩
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1, hz2⟩⟩
  obtain ⟨c, hcI, hcmin⟩ := Finset.exists_min_image I L hIne
  have hpc : p < c := (Finset.mem_filter.mp hcI).2.1
  have hcq : c < q := (Finset.mem_filter.mp hcI).2.2
  have hLc_le : L c ≤ v := by
    rcases hbarrier with ⟨z, hz1, hz2, hzv⟩
    exact le_trans (hcmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1, hz2⟩)) hzv
  have hcp : c ≠ p := ne_of_gt hpc
  have hcq_ne : c ≠ q := ne_of_lt hcq
  have hL'c : L' c = L c := hother c hcp hcq_ne
  have hsub_eq_le : ∀ a : Fin m, L a ≤ v →
      leftSub L' a = leftSub L a ∧ rightSub L' a = rightSub L a := by
    intro a ha_le
    have hap : a ≠ p := fun h ↦ by rw [h, hLp] at ha_le; omega
    have haq : a ≠ q := fun h ↦ by rw [h, hLq] at ha_le; omega
    have hL'a : L' a = L a := hother a hap haq
    have hcmp : ∀ z : Fin m, L' a < L' z ↔ L a < L z := by
      intro z; rw [hL'a]
      by_cases hzp : z = p
      · subst hzp; rw [hLp, hL'p]; omega
      · by_cases hzq : z = q
        · subst hzq; rw [hLq, hL'q]; omega
        · rw [hother z hzp hzq]
    constructor <;> (ext x; simp only [mem_leftSub, mem_rightSub, hcmp])
  have hsub_eq_ge3 : ∀ a : Fin m, v + 3 ≤ L a →
      leftSub L' a = leftSub L a ∧ rightSub L' a = rightSub L a ∧
      (∀ x ∈ leftSub L a ∪ rightSub L a, x ≠ p ∧ x ≠ q) := by
    intro a ha3
    have hap : a ≠ p := fun h ↦ by rw [h, hLp] at ha3; omega
    have haq : a ≠ q := fun h ↦ by rw [h, hLq] at ha3; omega
    have hL'a : L' a = L a := hother a hap haq
    have hcmp : ∀ z : Fin m, L' a < L' z ↔ L a < L z := by
      intro z; rw [hL'a]
      by_cases hzp : z = p
      · subst hzp; rw [hLp, hL'p]; omega
      · by_cases hzq : z = q
        · subst hzq; rw [hLq, hL'q]; omega
        · rw [hother z hzp hzq]
    refine ⟨by ext x; simp only [mem_leftSub, hcmp], by ext x; simp only [mem_rightSub, hcmp], ?_⟩
    intro x hx
    have hlt : L a < L x := by
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact leftSub_lt L h1
      · exact rightSub_lt L h2
    exact ⟨fun h ↦ by rw [h, hLp] at hlt; omega, fun h ↦ by rw [h, hLq] at hlt; omega⟩
  have hsub_p : leftSub L' p = leftSub L p ∧ rightSub L' p = rightSub L p ∧
      (∀ x ∈ leftSub L p ∪ rightSub L p, x ≠ p ∧ x ≠ q) := by
    have hL_p : leftSub L' p = leftSub L p := by
      ext x; simp only [mem_leftSub]
      refine and_congr_right fun hxp ↦ forall_congr' fun z ↦ forall_congr' fun _ ↦
        forall_congr' fun hzp ↦ ?_
      have hz_ne_p : z ≠ p := ne_of_lt hzp
      have hz_ne_q : z ≠ q := ne_of_lt (lt_trans hzp hpq)
      rw [hother z hz_ne_p hz_ne_q, hLp, hL'p]
      rcases hval_other z hz_ne_p hz_ne_q with h | h <;> omega
    have hR_p : rightSub L' p = rightSub L p := by
      ext x; simp only [mem_rightSub]
      constructor
      · rintro ⟨hpx, hgt⟩
        have hxc : x < c := by
          by_contra hge
          have hcx : c ≤ x := le_of_not_gt hge
          have := hgt c hpc hcx
          rw [hL'p, hL'c] at this; omega
        refine ⟨hpx, fun z hz1 hz2 ↦ ?_⟩
        have hzp : z ≠ p := ne_of_gt hz1
        have hzq : z ≠ q := ne_of_lt (lt_trans (lt_of_le_of_lt hz2 hxc) hcq)
        have hgt' := hgt z hz1 hz2
        rw [hother z hzp hzq, hL'p] at hgt'
        rw [hLp]; rcases hval_other z hzp hzq with h | h <;> omega
      · rintro ⟨hpx, hgt⟩
        have hxc : x < c := by
          by_contra hge
          have hcx : c ≤ x := le_of_not_gt hge
          have := hgt c hpc hcx
          rw [hLp] at this; omega
        refine ⟨hpx, fun z hz1 hz2 ↦ ?_⟩
        have hzp : z ≠ p := ne_of_gt hz1
        have hzq : z ≠ q := ne_of_lt (lt_trans (lt_of_le_of_lt hz2 hxc) hcq)
        have hgt' := hgt z hz1 hz2
        rw [hLp] at hgt'
        rw [hother z hzp hzq, hL'p]; rcases hval_other z hzp hzq with h | h <;> omega
    refine ⟨hL_p, hR_p, fun x hx ↦ ?_⟩
    rcases Finset.mem_union.mp hx with h1 | h2
    · have hxp : x < p := ((mem_leftSub _ _ _).mp h1).1
      exact ⟨ne_of_lt hxp, ne_of_lt (lt_trans hxp hpq)⟩
    · rcases (mem_rightSub _ _ _).mp h2 with ⟨hpx, hgt⟩
      have hxc : x < c := by
        by_contra hge; have := hgt c hpc (le_of_not_gt hge); rw [hLp] at this; omega
      exact ⟨ne_of_gt hpx, ne_of_lt (lt_trans hxc hcq)⟩
  have hsub_q : leftSub L' q = leftSub L q ∧ rightSub L' q = rightSub L q ∧
      (∀ x ∈ leftSub L q ∪ rightSub L q, x ≠ p ∧ x ≠ q) := by
    have hR_q : rightSub L' q = rightSub L q := by
      ext x; simp only [mem_rightSub]
      refine and_congr_right fun hqx ↦ forall_congr' fun z ↦ forall_congr' fun hqz ↦
        forall_congr' fun _ ↦ ?_
      have hzp : z ≠ p := ne_of_gt (lt_trans hpq hqz)
      have hzq : z ≠ q := ne_of_gt hqz
      rw [hother z hzp hzq, hLq, hL'q]
      rcases hval_other z hzp hzq with h | h <;> omega
    have hL_q : leftSub L' q = leftSub L q := by
      ext x; simp only [mem_leftSub]
      constructor
      · rintro ⟨hxq, hgt⟩
        have hcx : c < x := by
          by_contra hle; have := hgt c (le_of_not_gt hle) hcq; rw [hL'q, hL'c] at this; omega
        refine ⟨hxq, fun z hz1 hz2 ↦ ?_⟩
        have hzp : z ≠ p := ne_of_gt (lt_trans hpc (lt_of_lt_of_le hcx hz1))
        have hzq : z ≠ q := ne_of_lt hz2
        have hgt' := hgt z hz1 hz2
        rw [hother z hzp hzq, hL'q] at hgt'
        rw [hLq]; rcases hval_other z hzp hzq with h | h <;> omega
      · rintro ⟨hxq, hgt⟩
        have hcx : c < x := by
          by_contra hle; have := hgt c (le_of_not_gt hle) hcq; rw [hLq] at this; omega
        refine ⟨hxq, fun z hz1 hz2 ↦ ?_⟩
        have hzp : z ≠ p := ne_of_gt (lt_trans hpc (lt_of_lt_of_le hcx hz1))
        have hzq : z ≠ q := ne_of_lt hz2
        have hgt' := hgt z hz1 hz2
        rw [hLq] at hgt'
        rw [hother z hzp hzq, hL'q]; rcases hval_other z hzp hzq with h | h <;> omega
    refine ⟨hL_q, hR_q, fun x hx ↦ ?_⟩
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases (mem_leftSub _ _ _).mp h1 with ⟨hxq, hgt⟩
      have hcx : c < x := by
        by_contra hle; have := hgt c (le_of_not_gt hle) hcq; rw [hLq] at this; omega
      exact ⟨ne_of_gt (lt_trans hpc hcx), ne_of_lt hxq⟩
    · have hqx : q < x := ((mem_rightSub _ _ _).mp h2).1
      exact ⟨ne_of_gt (lt_trans hpq hqx), ne_of_gt hqx⟩
  have hp_in_c : p ∈ leftSub L c := by
    rw [mem_leftSub]
    refine ⟨hpc, fun z hz1 hz2 ↦ ?_⟩
    by_cases hzp : z = p
    · subst hzp; rw [hLp]; omega
    · have hpz : p < z := lt_of_le_of_ne hz1 (Ne.symm hzp)
      have hzI : z ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpz, lt_trans hz2 hcq⟩
      exact lt_of_le_of_ne (hcmin z hzI) (fun h ↦ ne_of_lt hz2 (hL h).symm)
  have hq_in_c : q ∈ rightSub L c := by
    rw [mem_rightSub]
    refine ⟨hcq, fun z hz1 hz2 ↦ ?_⟩
    by_cases hzq : z = q
    · subst hzq; rw [hLq]; omega
    · have hzq_lt : z < q := lt_of_le_of_ne hz2 hzq
      have hzI : z ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hpc hz1, hzq_lt⟩
      exact lt_of_le_of_ne (hcmin z hzI) (fun h ↦ ne_of_gt hz1 (hL h).symm)
  -- For `a ∉ {c} ∪ leftSub L c ∪ rightSub L c` with `L a ≤ v`, `p` and `q` lie in the same subtree.
  have hsame_side : ∀ a : Fin m, L a ≤ v → a ≠ c → a ∉ leftSub L c → a ∉ rightSub L c →
      ((p ∈ leftSub L a ↔ q ∈ leftSub L a) ∧ (p ∈ rightSub L a ↔ q ∈ rightSub L a) ∧
       (p ∈ leftSub L a → leftSub L c ∪ rightSub L c ⊆ leftSub L a) ∧
       (p ∈ rightSub L a → leftSub L c ∪ rightSub L c ⊆ rightSub L a)) := by
    intro a ha_le hac hnotL hnotR
    have hnot_between : ¬ (p < a ∧ a < q) := by
      rintro ⟨hpa, haq⟩
      have haI : a ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa, haq⟩
      have hca_lt : L c < L a := lt_of_le_of_ne (hcmin a haI) (fun h ↦ hac (hL h).symm)
      rcases lt_or_gt_of_ne hac with hac' | hca'
      · apply hnotL
        rw [mem_leftSub]
        refine ⟨hac', fun z hz1 hz2 ↦ ?_⟩
        have hzI : z ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hpa hz1,
          lt_trans hz2 hcq⟩
        exact lt_of_le_of_ne (hcmin z hzI) (fun h ↦ ne_of_lt hz2 (hL h).symm)
      · apply hnotR
        rw [mem_rightSub]
        refine ⟨hca', fun z hz1 hz2 ↦ ?_⟩
        have hzI : z ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hpc hz1,
          lt_of_le_of_lt hz2 haq⟩
        exact lt_of_le_of_ne (hcmin z hzI) (fun h ↦ ne_of_gt hz1 (hL h).symm)
    have hL_imp : p ∈ leftSub L a → L a < L c ∧ q < a ∧
        leftSub L c ∪ rightSub L c ⊆ leftSub L a := by
      intro hpa_mem
      rcases (mem_leftSub L a p).mp hpa_mem with ⟨hpa, hgt⟩
      have hqa : q < a := by
        have ha_ne_q : a ≠ q := fun h ↦ by rw [h, hLq] at ha_le; omega
        by_contra hle; exact hnot_between ⟨hpa, lt_of_le_of_ne (le_of_not_gt hle) ha_ne_q⟩
      have hca : c < a := lt_trans hcq hqa
      have hLac : L a < L c := hgt c (le_of_lt hpc) hca
      refine ⟨hLac, hqa, fun x hx ↦ ?_⟩
      rw [mem_leftSub]
      rcases Finset.mem_union.mp hx with hxL | hxR
      · rcases (mem_leftSub L c x).mp hxL with ⟨hxc, hgtx⟩
        refine ⟨lt_trans hxc hca, fun z hz1 hz2 ↦ ?_⟩
        by_cases hzc : z < c
        · exact lt_trans hLac (hgtx z hz1 hzc)
        · exact hgt z (le_trans (le_of_lt hpc) (le_of_not_gt hzc)) hz2
      · rcases (mem_rightSub L c x).mp hxR with ⟨hcx, hgtx⟩
        have hxa : x < a := by
          by_contra hge
          have hax : a ≤ x := le_of_not_gt hge
          have := hgtx a hca hax
          omega
        refine ⟨hxa, fun z hz1 hz2 ↦ ?_⟩
        have hcz : c < z := lt_of_lt_of_le hcx hz1
        by_cases hzx : z ≤ x
        · exact lt_trans hLac (hgtx z hcz hzx)
        · exact hgt z (le_of_lt (lt_trans hpc hcz)) hz2
    have hR_imp : q ∈ rightSub L a → L a < L c ∧ a < p ∧
        leftSub L c ∪ rightSub L c ⊆ rightSub L a := by
      intro hqa_mem
      rcases (mem_rightSub L a q).mp hqa_mem with ⟨haq, hgt⟩
      have hap : a < p := by
        have ha_ne_p : a ≠ p := fun h ↦ by rw [h, hLp] at ha_le; omega
        by_contra hge; exact hnot_between ⟨lt_of_le_of_ne (le_of_not_gt hge) (Ne.symm ha_ne_p), haq⟩
      have hac' : a < c := lt_trans hap hpc
      have hLac : L a < L c := hgt c hac' (le_of_lt hcq)
      refine ⟨hLac, hap, fun x hx ↦ ?_⟩
      rw [mem_rightSub]
      rcases Finset.mem_union.mp hx with hxL | hxR
      · rcases (mem_leftSub L c x).mp hxL with ⟨hxc, hgtx⟩
        have hax : a < x := by
          by_contra hle
          have := hgtx a (le_of_not_gt hle) hac'
          omega
        refine ⟨hax, fun z hz1 hz2 ↦ ?_⟩
        by_cases hxz : x ≤ z
        · exact lt_trans hLac (hgtx z hxz (lt_of_le_of_lt hz2 hxc))
        · exact hgt z hz1 (le_trans (le_of_lt (lt_of_le_of_lt hz2 hxc)) (le_of_lt hcq))
      · rcases (mem_rightSub L c x).mp hxR with ⟨hcx, hgtx⟩
        refine ⟨lt_trans hac' hcx, fun z hz1 hz2 ↦ ?_⟩
        by_cases hcz : c < z
        · exact lt_trans hLac (hgtx z hcz hz2)
        · exact hgt z hz1 (le_trans (le_of_not_gt hcz) (le_of_lt hcq))
    have hq_to_p_L : q ∈ leftSub L a → p ∈ leftSub L a := by
      intro hqa_mem
      rcases (mem_leftSub L a q).mp hqa_mem with ⟨hqa, hgt⟩
      have hLac : L a < L c := by
        by_contra hge
        have hLca : L c < L a := lt_of_le_of_ne (le_of_not_gt hge) (fun h ↦ hac (hL h).symm)
        apply hnotR
        rw [mem_rightSub]
        refine ⟨lt_trans hcq hqa, fun z hz1 hz2 ↦ ?_⟩
        by_cases hzq : z < q
        · have hzI : z ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hpc hz1, hzq⟩
          exact lt_of_le_of_ne (hcmin z hzI) (fun h ↦ ne_of_gt hz1 (hL h).symm)
        · by_cases hza : z = a
          · subst z; exact hLca
          · exact lt_trans hLca (hgt z (le_of_not_gt hzq) (lt_of_le_of_ne hz2 hza))
      rw [mem_leftSub]
      refine ⟨lt_trans hpq hqa, fun z hz1 hz2 ↦ ?_⟩
      by_cases hzq : z < q
      · by_cases hzp : z = p
        · subst z; rw [hLp]; omega
        · by_cases hzc : z = c
          · subst z; exact hLac
          · have hzI : z ∈ I := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, lt_of_le_of_ne hz1 (Ne.symm hzp), hzq⟩
            exact lt_of_lt_of_le hLac (hcmin z hzI)
      · exact hgt z (le_of_not_gt hzq) hz2
    have hp_to_q_R : p ∈ rightSub L a → q ∈ rightSub L a := by
      intro hpa_mem
      rcases (mem_rightSub L a p).mp hpa_mem with ⟨hap, hgt⟩
      have hLac : L a < L c := by
        by_contra hge
        have hLca : L c < L a := lt_of_le_of_ne (le_of_not_gt hge) (fun h ↦ hac (hL h).symm)
        apply hnotL
        rw [mem_leftSub]
        refine ⟨lt_trans hap hpc, fun z hz1 hz2 ↦ ?_⟩
        by_cases hzp : p < z
        · have hzI : z ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzp, lt_trans hz2 hcq⟩
          exact lt_of_le_of_ne (hcmin z hzI) (fun h ↦ ne_of_lt hz2 (hL h).symm)
        · by_cases hza : z = a
          · subst z; exact hLca
          · exact lt_trans hLca (hgt z (lt_of_le_of_ne hz1 (Ne.symm hza)) (le_of_not_gt hzp))
      rw [mem_rightSub]
      refine ⟨lt_trans hap hpq, fun z hz1 hz2 ↦ ?_⟩
      by_cases hzp : p < z
      · by_cases hzq : z = q
        · subst z; rw [hLq]; omega
        · by_cases hzc : z = c
          · subst z; exact hLac
          · have hzI : z ∈ I := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hzp, lt_of_le_of_ne hz2 hzq⟩
            exact lt_of_lt_of_le hLac (hcmin z hzI)
      · exact hgt z hz1 (le_of_not_gt hzp)
    refine ⟨⟨fun hp ↦ (hL_imp hp).2.2 (Finset.mem_union_right _ hq_in_c), hq_to_p_L⟩,
      ⟨hp_to_q_R, fun hq ↦ (hR_imp hq).2.2 (Finset.mem_union_left _ hp_in_c)⟩,
      fun hp ↦ (hL_imp hp).2.2,
      fun hp ↦ (hR_imp (hp_to_q_R hp)).2.2⟩
  -- For `a ∈ leftSub L c`, `q ∉ leftSub L a ∪ rightSub L a` and `leftSub L a ∪ rightSub L a ⊆
  -- leftSub L c`.
  have hdesc_L : ∀ a ∈ leftSub L c,
      leftSub L a ∪ rightSub L a ⊆ leftSub L c ∧ q ∉ leftSub L a ∧ q ∉ rightSub L a := by
    intro a ha
    rcases (mem_leftSub L c a).mp ha with ⟨hac, hgtc⟩
    have hLca : L c < L a := leftSub_lt L ha
    have hsub : leftSub L a ∪ rightSub L a ⊆ leftSub L c := by
      intro x hx
      rw [mem_leftSub]
      rcases Finset.mem_union.mp hx with hxL | hxR
      · rcases (mem_leftSub L a x).mp hxL with ⟨hxa, hgta⟩
        refine ⟨lt_trans hxa hac, fun z hz1 hz2 ↦ ?_⟩
        by_cases hza : z < a
        · exact lt_trans hLca (hgta z hz1 hza)
        · exact hgtc z (le_of_not_gt hza) hz2
      · rcases (mem_rightSub L a x).mp hxR with ⟨hax, hgta⟩
        have hxc : x < c := by
          by_contra hge
          have := hgta c hac (le_of_not_gt hge); omega
        refine ⟨hxc, fun z hz1 hz2 ↦ hgtc z (le_trans (le_of_lt hax) hz1) hz2⟩
    have hq_not_c : q ∉ leftSub L c := fun hq ↦ lt_asymm hcq ((mem_leftSub L c q).mp hq).1
    exact ⟨hsub, fun h ↦ hq_not_c (hsub (Finset.mem_union_left _ h)),
      fun h ↦ hq_not_c (hsub (Finset.mem_union_right _ h))⟩
  have hdesc_R : ∀ a ∈ rightSub L c,
      leftSub L a ∪ rightSub L a ⊆ rightSub L c ∧ p ∉ leftSub L a ∧ p ∉ rightSub L a := by
    intro a ha
    rcases (mem_rightSub L c a).mp ha with ⟨hca, hgtc⟩
    have hLca : L c < L a := rightSub_lt L ha
    have hsub : leftSub L a ∪ rightSub L a ⊆ rightSub L c := by
      intro x hx
      rw [mem_rightSub]
      rcases Finset.mem_union.mp hx with hxL | hxR
      · rcases (mem_leftSub L a x).mp hxL with ⟨hxa, hgta⟩
        have hcx : c < x := by
          by_contra hle; have := hgta c (le_of_not_gt hle) hca; omega
        refine ⟨hcx, fun z hz1 hz2 ↦ hgtc z hz1 (le_trans hz2 (le_of_lt hxa))⟩
      · rcases (mem_rightSub L a x).mp hxR with ⟨hax, hgta⟩
        refine ⟨lt_trans hca hax, fun z hz1 hz2 ↦ ?_⟩
        by_cases haz : a < z
        · exact lt_trans hLca (hgta z haz hz2)
        · exact hgtc z hz1 (le_of_not_gt haz)
    have hp_not_c : p ∉ rightSub L c := fun hp ↦ lt_asymm hpc ((mem_rightSub L c p).mp hp).1
    exact ⟨hsub, fun h ↦ hp_not_c (hsub (Finset.mem_union_left _ h)),
      fun h ↦ hp_not_c (hsub (Finset.mem_union_right _ h))⟩
  -- Split on whether `leftSub L c ∪ rightSub L c` contains any element `≥ v + 3`.
  by_cases hbig : ∃ y ∈ leftSub L c ∪ rightSub L c, v + 3 ≤ L y
  · -- Case E1b: NO counter swaps (`swapInc = false, swapDec = false`).
    refine ⟨false, false, fun Inc Dec hInv a ha' ↦ ?_⟩
    by_cases hap : a = p
    · subst a
      have ha : isDeg3 L p := by
        rw [isDeg3_iff] at ha' ⊢; rwa [hsub_p.1, hsub_p.2.1] at ha'
      have hpair : cartPair L' p ha' = cartPair L p ha := by
        rw [cartPair_eq, cartPair_eq]
        have hmL := argMaxOn_congr_eq hL' ((isDeg3_iff L p).mp ha).1
          ((isDeg3_iff L' p).mp ha').1 hsub_p.1
          (fun x hx ↦ hother x (hsub_p.2.2 x (Finset.mem_union_left _ hx)).1
            (hsub_p.2.2 x (Finset.mem_union_left _ hx)).2)
        have hmR := argMaxOn_congr_eq hL' ((isDeg3_iff L p).mp ha).2
          ((isDeg3_iff L' p).mp ha').2 hsub_p.2.1
          (fun x hx ↦ hother x (hsub_p.2.2 x (Finset.mem_union_right _ hx)).1
            (hsub_p.2.2 x (Finset.mem_union_right _ hx)).2)
        rw [hmL, hmR]
        have h1 := hsub_p.2.2 _
          (Finset.mem_union_left _ (argMaxOn_mem L ((isDeg3_iff L p).mp ha).1))
        have h2 := hsub_p.2.2 _
          (Finset.mem_union_right _ (argMaxOn_mem L ((isDeg3_iff L p).mp ha).2))
        rw [hother _ h1.1 h1.2, hother _ h2.1 h2.2]
      have hp_ne := hsub_p.2.2 (cartPair L p ha) (cartPair_mem L p ha)
      rw [hpair, hother _ hp_ne.1 hp_ne.2, stepInc_false_apply, stepDec_false_apply]
      have hb := hInv p ha
      simp only [hp_ne.1, hpne, ↓reduceIte]; omega
    · by_cases haq : a = q
      · subst a
        have ha : isDeg3 L q := by
          rw [isDeg3_iff] at ha' ⊢; rwa [hsub_q.1, hsub_q.2.1] at ha'
        have hpair : cartPair L' q ha' = cartPair L q ha := by
          rw [cartPair_eq, cartPair_eq]
          have hmL := argMaxOn_congr_eq hL' ((isDeg3_iff L q).mp ha).1
            ((isDeg3_iff L' q).mp ha').1 hsub_q.1
            (fun x hx ↦ hother x (hsub_q.2.2 x (Finset.mem_union_left _ hx)).1
              (hsub_q.2.2 x (Finset.mem_union_left _ hx)).2)
          have hmR := argMaxOn_congr_eq hL' ((isDeg3_iff L q).mp ha).2
            ((isDeg3_iff L' q).mp ha').2 hsub_q.2.1
            (fun x hx ↦ hother x (hsub_q.2.2 x (Finset.mem_union_right _ hx)).1
              (hsub_q.2.2 x (Finset.mem_union_right _ hx)).2)
          rw [hmL, hmR]
          have h1 := hsub_q.2.2 _
            (Finset.mem_union_left _ (argMaxOn_mem L ((isDeg3_iff L q).mp ha).1))
          have h2 := hsub_q.2.2 _
            (Finset.mem_union_right _ (argMaxOn_mem L ((isDeg3_iff L q).mp ha).2))
          rw [hother _ h1.1 h1.2, hother _ h2.1 h2.2]
        have hq_ne := hsub_q.2.2 (cartPair L q ha) (cartPair_mem L q ha)
        rw [hpair, hother _ hq_ne.1 hq_ne.2, stepInc_false_apply, stepDec_false_apply]
        have hb := hInv q ha
        have hlt := lt_cartPair L q ha
        simp only [hq_ne.1, ↓reduceIte]; omega
      · rcases hval_other a hap haq with ha_le | ha3
        · have hs := hsub_eq_le a ha_le
          have ha : isDeg3 L a := by rw [isDeg3_iff] at ha' ⊢; rwa [hs.1, hs.2] at ha'
          have hL'a : L' a = L a := hother a hap haq
          have hpair_same : cartPair L' a ha' = cartPair L a ha := by
            by_cases hac : a = c
            · subst a
              have hnotL : ¬ (p ∈ leftSub L c ∧ q ∈ leftSub L c) := fun h ↦
                lt_asymm hcq ((mem_leftSub L c q).mp h.2).1
              have hnotR : ¬ (p ∈ rightSub L c ∧ q ∈ rightSub L c) := fun h ↦
                lt_asymm hpc ((mem_rightSub L c p).mp h.1).1
              have hmL : argMaxOn L' (leftSub L' c) ((isDeg3_iff L' c).mp ha').1 =
                  argMaxOn L (leftSub L c) ((isDeg3_iff L c).mp ha).1 := by
                have := argMaxOn_eq_of_swap_one_mem hL hL' hLp hLq hL'p hL'q hother
                  ((isDeg3_iff L c).mp ha).1 hnotL
                convert this using 2; exact hs.1
              have hmR : argMaxOn L' (rightSub L' c) ((isDeg3_iff L' c).mp ha').2 =
                  argMaxOn L (rightSub L c) ((isDeg3_iff L c).mp ha).2 := by
                have := argMaxOn_eq_of_swap_one_mem hL hL' hLp hLq hL'p hL'q hother
                  ((isDeg3_iff L c).mp ha).2 hnotR
                convert this using 2; exact hs.2
              rw [cartPair_eq, cartPair_eq, hmL, hmR]
              set mL := argMaxOn L (leftSub L c) ((isDeg3_iff L c).mp ha).1
              set mR := argMaxOn L (rightSub L c) ((isDeg3_iff L c).mp ha).2
              have hcmp_m : L' mL < L' mR ↔ L mL < L mR := by
                rcases hbig with ⟨y, hy, hy3⟩
                rcases Finset.mem_union.mp hy with hyL | hyR
                · have h3 : v + 3 ≤ L mL :=
                  le_trans hy3 (le_argMaxOn L ((isDeg3_iff L c).mp ha).1 hyL)
                  have h1 : mL ≠ p := fun h ↦ by rw [h, hLp] at h3; omega
                  have h2 : mL ≠ q := fun h ↦ by rw [h, hLq] at h3; omega
                  rw [hother mL h1 h2]
                  by_cases hrp : mR = p
                  · rw [hrp, hLp, hL'p]; omega
                  · by_cases hrq : mR = q
                    · rw [hrq, hLq, hL'q]; omega
                    · rw [hother mR hrp hrq]
                · have h3 : v + 3 ≤ L mR :=
                  le_trans hy3 (le_argMaxOn L ((isDeg3_iff L c).mp ha).2 hyR)
                  have h1 : mR ≠ p := fun h ↦ by rw [h, hLp] at h3; omega
                  have h2 : mR ≠ q := fun h ↦ by rw [h, hLq] at h3; omega
                  rw [hother mR h1 h2]
                  by_cases hlp : mL = p
                  · rw [hlp, hLp, hL'p]; omega
                  · by_cases hlq : mL = q
                    · rw [hlq, hLq, hL'q]; omega
                    · rw [hother mL hlp hlq]
              simp only [hcmp_m]
            · by_cases haL : a ∈ leftSub L c
              · have hd := hdesc_L a haL
                have hnotL : ¬ (p ∈ leftSub L a ∧ q ∈ leftSub L a) := fun h ↦ hd.2.1 h.2
                have hnotR : ¬ (p ∈ rightSub L a ∧ q ∈ rightSub L a) := fun h ↦ hd.2.2 h.2
                have hmL : argMaxOn L' (leftSub L' a) ((isDeg3_iff L' a).mp ha').1 =
                    argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1 := by
                  have := argMaxOn_eq_of_swap_one_mem hL hL' hLp hLq hL'p hL'q hother
                    ((isDeg3_iff L a).mp ha).1 hnotL
                  convert this using 2; exact hs.1
                have hmR : argMaxOn L' (rightSub L' a) ((isDeg3_iff L' a).mp ha').2 =
                    argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2 := by
                  have := argMaxOn_eq_of_swap_one_mem hL hL' hLp hLq hL'p hL'q hother
                    ((isDeg3_iff L a).mp ha).2 hnotR
                  convert this using 2; exact hs.2
                rw [cartPair_eq, cartPair_eq, hmL, hmR]
                set mL := argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1
                set mR := argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2
                have hmL_mem : mL ∈ leftSub L a := argMaxOn_mem _ _
                have hmR_mem : mR ∈ rightSub L a := argMaxOn_mem _ _
                have hqL : mL ≠ q := fun h ↦ hd.2.1 (h ▸ hmL_mem)
                have hqR : mR ≠ q := fun h ↦ hd.2.2 (h ▸ hmR_mem)
                have hcmp : L' mL < L' mR ↔ L mL < L mR := by
                  by_cases hpL : mL = p
                  · have hpR : mR ≠ p := fun h ↦
                      Finset.disjoint_left.mp (leftSub_disjoint_rightSub L a)
                        (hpL ▸ hmL_mem) (h ▸ hmR_mem)
                    rw [hpL, hLp, hL'p, hother mR hpR hqR]
                    rcases hval_other mR hpR hqR with h | h <;> omega
                  · rw [hother mL hpL hqL]
                    by_cases hpR : mR = p
                    · rw [hpR, hLp, hL'p]; rcases hval_other mL hpL hqL with h | h <;> omega
                    · rw [hother mR hpR hqR]
                simp only [hcmp]
              · by_cases haR : a ∈ rightSub L c
                · have hd := hdesc_R a haR
                  have hnotL : ¬ (p ∈ leftSub L a ∧ q ∈ leftSub L a) := fun h ↦ hd.2.1 h.1
                  have hnotR : ¬ (p ∈ rightSub L a ∧ q ∈ rightSub L a) := fun h ↦ hd.2.2 h.1
                  have hmL : argMaxOn L' (leftSub L' a) ((isDeg3_iff L' a).mp ha').1 =
                      argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1 := by
                    have := argMaxOn_eq_of_swap_one_mem hL hL' hLp hLq hL'p hL'q hother
                      ((isDeg3_iff L a).mp ha).1 hnotL
                    convert this using 2; exact hs.1
                  have hmR : argMaxOn L' (rightSub L' a) ((isDeg3_iff L' a).mp ha').2 =
                      argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2 := by
                    have := argMaxOn_eq_of_swap_one_mem hL hL' hLp hLq hL'p hL'q hother
                      ((isDeg3_iff L a).mp ha).2 hnotR
                    convert this using 2; exact hs.2
                  rw [cartPair_eq, cartPair_eq, hmL, hmR]
                  set mL := argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1
                  set mR := argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2
                  have hmL_mem : mL ∈ leftSub L a := argMaxOn_mem _ _
                  have hmR_mem : mR ∈ rightSub L a := argMaxOn_mem _ _
                  have hpL : mL ≠ p := fun h ↦ hd.2.1 (h ▸ hmL_mem)
                  have hpR : mR ≠ p := fun h ↦ hd.2.2 (h ▸ hmR_mem)
                  have hcmp : L' mL < L' mR ↔ L mL < L mR := by
                    by_cases hqL : mL = q
                    · have hqR : mR ≠ q := fun h ↦
                        Finset.disjoint_left.mp (leftSub_disjoint_rightSub L a)
                          (hqL ▸ hmL_mem) (h ▸ hmR_mem)
                      rw [hqL, hLq, hL'q, hother mR hpR hqR]
                      rcases hval_other mR hpR hqR with h | h <;> omega
                    · rw [hother mL hpL hqL]
                      by_cases hqR : mR = q
                      · rw [hqR, hLq, hL'q]; rcases hval_other mL hpL hqL with h | h <;> omega
                      · rw [hother mR hpR hqR]
                  simp only [hcmp]
                · have hss := hsame_side a ha_le hac haL haR
                  have hmL : argMaxOn L' (leftSub L' a) ((isDeg3_iff L' a).mp ha').1 =
                      argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1 ∧
                      argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1 ≠ p ∧
                      argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1 ≠ q := by
                    by_cases hpL : p ∈ leftSub L a
                    · rcases hbig with ⟨y, hy, hy3⟩
                      have hyL := hss.2.2.1 hpL hy
                      have hbigL := argMaxOn_eq_of_swap_both_mem_large hL' hLp hLq hL'p hL'q
                        hother ((isDeg3_iff L a).mp ha).1 ⟨y, hyL, hy3⟩
                      refine ⟨by convert hbigL.1 using 2; exact hs.1,
                        fun h ↦ by rw [h, hLp] at hbigL; omega,
                        fun h ↦ by rw [h, hLq] at hbigL; omega⟩
                    · have hqL : q ∉ leftSub L a := fun h ↦ hpL (hss.1.mpr h)
                      refine ⟨argMaxOn_congr_eq hL' ((isDeg3_iff L a).mp ha).1
                        ((isDeg3_iff L' a).mp ha').1 hs.1 (fun x hx ↦ hother x
                          (fun h ↦ hpL (h ▸ hx)) (fun h ↦ hqL (h ▸ hx))),
                        fun h ↦ hpL (h ▸ argMaxOn_mem _ _),
                        fun h ↦ hqL (h ▸ argMaxOn_mem _ _)⟩
                  have hmR : argMaxOn L' (rightSub L' a) ((isDeg3_iff L' a).mp ha').2 =
                      argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2 ∧
                      argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2 ≠ p ∧
                      argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2 ≠ q := by
                    by_cases hpR : p ∈ rightSub L a
                    · rcases hbig with ⟨y, hy, hy3⟩
                      have hyR := hss.2.2.2 hpR hy
                      have hbigR := argMaxOn_eq_of_swap_both_mem_large hL' hLp hLq hL'p hL'q
                        hother ((isDeg3_iff L a).mp ha).2 ⟨y, hyR, hy3⟩
                      refine ⟨by convert hbigR.1 using 2; exact hs.2,
                        fun h ↦ by rw [h, hLp] at hbigR; omega,
                        fun h ↦ by rw [h, hLq] at hbigR; omega⟩
                    · have hqR : q ∉ rightSub L a := fun h ↦ hpR (hss.2.1.mpr h)
                      refine ⟨argMaxOn_congr_eq hL' ((isDeg3_iff L a).mp ha).2
                        ((isDeg3_iff L' a).mp ha').2 hs.2 (fun x hx ↦ hother x
                          (fun h ↦ hpR (h ▸ hx)) (fun h ↦ hqR (h ▸ hx))),
                        fun h ↦ hpR (h ▸ argMaxOn_mem _ _),
                        fun h ↦ hqR (h ▸ argMaxOn_mem _ _)⟩
                  rw [cartPair_eq, cartPair_eq, hmL.1, hmR.1, hother _ hmL.2.1 hmL.2.2,
                    hother _ hmR.2.1 hmR.2.2]
          rw [hpair_same, hL'a, stepInc_false_apply, stepDec_false_apply]
          have hb := hInv a ha
          by_cases hcp' : cartPair L a ha = p
          · rw [hcp', hLp] at hb; rw [hcp', hL'p]; simp only [haq, ↓reduceIte]; omega
          · by_cases hcq' : cartPair L a ha = q
            · rw [hcq', hLq] at hb; rw [hcq', hL'q]; simp only [Ne.symm hpne, haq,
              ↓reduceIte]; omega
            · rw [hother _ hcp' hcq']; simp only [hcp', haq, ↓reduceIte]; exact hb
        · have hs := hsub_eq_ge3 a ha3
          have ha : isDeg3 L a := by rw [isDeg3_iff] at ha' ⊢; rwa [hs.1, hs.2.1] at ha'
          have hpair : cartPair L' a ha' = cartPair L a ha := by
            rw [cartPair_eq, cartPair_eq]
            have hmL := argMaxOn_congr_eq hL' ((isDeg3_iff L a).mp ha).1
              ((isDeg3_iff L' a).mp ha').1 hs.1
              (fun x hx ↦ hother x (hs.2.2 x (Finset.mem_union_left _ hx)).1
                (hs.2.2 x (Finset.mem_union_left _ hx)).2)
            have hmR := argMaxOn_congr_eq hL' ((isDeg3_iff L a).mp ha).2
              ((isDeg3_iff L' a).mp ha').2 hs.2.1
              (fun x hx ↦ hother x (hs.2.2 x (Finset.mem_union_right _ hx)).1
                (hs.2.2 x (Finset.mem_union_right _ hx)).2)
            rw [hmL, hmR]
            have h1 := hs.2.2 _
              (Finset.mem_union_left _ (argMaxOn_mem L ((isDeg3_iff L a).mp ha).1))
            have h2 := hs.2.2 _
              (Finset.mem_union_right _ (argMaxOn_mem L ((isDeg3_iff L a).mp ha).2))
            rw [hother _ h1.1 h1.2, hother _ h2.1 h2.2]
          have hne := hs.2.2 (cartPair L a ha) (cartPair_mem L a ha)
          rw [hpair, hother _ hne.1 hne.2, hother a hap haq, stepInc_false_apply,
            stepDec_false_apply]
          simp only [hne.1, haq, ↓reduceIte]
          exact hInv a ha
  · -- Case E1a: `∀ y ∈ leftSub L c ∪ rightSub L c, L y ≤ v + 2`. Swap `Inc(p) ↔ Inc(q)`!
    push Not at hbig
    have hsmall : ∀ y ∈ leftSub L c ∪ rightSub L c, L y ≤ v + 2 := fun y hy ↦ by
      have := hbig y hy; omega
    refine ⟨true, false, fun Inc Dec hInv a ha' ↦ ?_⟩
    by_cases hap : a = p
    · subst a
      have ha : isDeg3 L p := by rw [isDeg3_iff] at ha' ⊢; rwa [hsub_p.1, hsub_p.2.1] at ha'
      have hpair : cartPair L' p ha' = cartPair L p ha := by
        rw [cartPair_eq, cartPair_eq]
        have hmL := argMaxOn_congr_eq hL' ((isDeg3_iff L p).mp ha).1
          ((isDeg3_iff L' p).mp ha').1 hsub_p.1
          (fun x hx ↦ hother x (hsub_p.2.2 x (Finset.mem_union_left _ hx)).1
            (hsub_p.2.2 x (Finset.mem_union_left _ hx)).2)
        have hmR := argMaxOn_congr_eq hL' ((isDeg3_iff L p).mp ha).2
          ((isDeg3_iff L' p).mp ha').2 hsub_p.2.1
          (fun x hx ↦ hother x (hsub_p.2.2 x (Finset.mem_union_right _ hx)).1
            (hsub_p.2.2 x (Finset.mem_union_right _ hx)).2)
        rw [hmL, hmR]
        have h1 := hsub_p.2.2 _
          (Finset.mem_union_left _ (argMaxOn_mem L ((isDeg3_iff L p).mp ha).1))
        have h2 := hsub_p.2.2 _
          (Finset.mem_union_right _ (argMaxOn_mem L ((isDeg3_iff L p).mp ha).2))
        rw [hother _ h1.1 h1.2, hother _ h2.1 h2.2]
      have hp_ne := hsub_p.2.2 (cartPair L p ha) (cartPair_mem L p ha)
      rw [hpair, hother _ hp_ne.1 hp_ne.2, stepInc_true_apply Inc hpne, stepDec_false_apply]
      have hb := hInv p ha
      simp only [hp_ne.1, hp_ne.2, hpne, ↓reduceIte]; omega
    · by_cases haq : a = q
      · subst a
        have ha : isDeg3 L q := by rw [isDeg3_iff] at ha' ⊢; rwa [hsub_q.1, hsub_q.2.1] at ha'
        have hpair : cartPair L' q ha' = cartPair L q ha := by
          rw [cartPair_eq, cartPair_eq]
          have hmL := argMaxOn_congr_eq hL' ((isDeg3_iff L q).mp ha).1
            ((isDeg3_iff L' q).mp ha').1 hsub_q.1
            (fun x hx ↦ hother x (hsub_q.2.2 x (Finset.mem_union_left _ hx)).1
              (hsub_q.2.2 x (Finset.mem_union_left _ hx)).2)
          have hmR := argMaxOn_congr_eq hL' ((isDeg3_iff L q).mp ha).2
            ((isDeg3_iff L' q).mp ha').2 hsub_q.2.1
            (fun x hx ↦ hother x (hsub_q.2.2 x (Finset.mem_union_right _ hx)).1
              (hsub_q.2.2 x (Finset.mem_union_right _ hx)).2)
          rw [hmL, hmR]
          have h1 := hsub_q.2.2 _
            (Finset.mem_union_left _ (argMaxOn_mem L ((isDeg3_iff L q).mp ha).1))
          have h2 := hsub_q.2.2 _
            (Finset.mem_union_right _ (argMaxOn_mem L ((isDeg3_iff L q).mp ha).2))
          rw [hother _ h1.1 h1.2, hother _ h2.1 h2.2]
        have hq_ne := hsub_q.2.2 (cartPair L q ha) (cartPair_mem L q ha)
        rw [hpair, hother _ hq_ne.1 hq_ne.2, stepInc_true_apply Inc hpne, stepDec_false_apply]
        have hb := hInv q ha
        have hlt := lt_cartPair L q ha
        simp only [hq_ne.1, hq_ne.2, ↓reduceIte]; omega
      · rcases hval_other a hap haq with ha_le | ha3
        · have hs := hsub_eq_le a ha_le
          have ha : isDeg3 L a := by rw [isDeg3_iff] at ha' ⊢; rwa [hs.1, hs.2] at ha'
          have hL'a : L' a = L a := hother a hap haq
          by_cases hac : a = c
          · subst a
            have hmL : argMaxOn L (leftSub L c) ((isDeg3_iff L c).mp ha).1 = p := by
              apply argMaxOn_eq_of_forall_le hL _ hp_in_c
              intro x hx
              have hle2 := hsmall x (Finset.mem_union_left _ hx)
              by_cases hxp : x = p
              · subst hxp; exact le_rfl
              · have hxq : x ≠ q := fun h ↦ lt_asymm hcq ((mem_leftSub L c q).mp (h ▸ hx)).1
                rcases hval_other x hxp hxq with h | h <;> omega
            have hmR : argMaxOn L (rightSub L c) ((isDeg3_iff L c).mp ha).2 = q := by
              apply argMaxOn_eq_of_forall_le hL _ hq_in_c
              intro x hx; rw [hLq]; exact hsmall x (Finset.mem_union_right _ hx)
            have hmL' : argMaxOn L' (leftSub L' c) ((isDeg3_iff L' c).mp ha').1 = p := by
              have hnotL : ¬ (p ∈ leftSub L c ∧ q ∈ leftSub L c) := fun h ↦
                lt_asymm hcq ((mem_leftSub L c q).mp h.2).1
              have h := argMaxOn_eq_of_swap_one_mem hL hL' hLp hLq hL'p hL'q hother
                ((isDeg3_iff L c).mp ha).1 hnotL
              rw [hmL] at h; convert h using 2; exact hs.1
            have hmR' : argMaxOn L' (rightSub L' c) ((isDeg3_iff L' c).mp ha').2 = q := by
              have hnotR : ¬ (p ∈ rightSub L c ∧ q ∈ rightSub L c) := fun h ↦
                lt_asymm hpc ((mem_rightSub L c p).mp h.1).1
              have h := argMaxOn_eq_of_swap_one_mem hL hL' hLp hLq hL'p hL'q hother
                ((isDeg3_iff L c).mp ha).2 hnotR
              rw [hmR] at h; convert h using 2; exact hs.2
            have hp_old : cartPair L c ha = p := by
              rw [cartPair_eq, hmL, hmR, hLp, hLq]; simp
            have hp_new : cartPair L' c ha' = q := by
              rw [cartPair_eq, hmL', hmR', hL'p, hL'q]; simp
            have hb := hInv c ha
            rw [hp_old, hLp] at hb
            rw [hp_new, hL'q, hL'c, stepInc_true_apply Inc hpne, stepDec_false_apply]
            simp only [Ne.symm hpne, haq, ↓reduceIte]; omega
          · by_cases haL : a ∈ leftSub L c
            · have hd := hdesc_L a haL
              have hnotL : ¬ (p ∈ leftSub L a ∧ q ∈ leftSub L a) := fun h ↦ hd.2.1 h.2
              have hnotR : ¬ (p ∈ rightSub L a ∧ q ∈ rightSub L a) := fun h ↦ hd.2.2 h.2
              have hmL : argMaxOn L' (leftSub L' a) ((isDeg3_iff L' a).mp ha').1 =
                  argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1 := by
                have := argMaxOn_eq_of_swap_one_mem hL hL' hLp hLq hL'p hL'q hother
                  ((isDeg3_iff L a).mp ha).1 hnotL
                convert this using 2; exact hs.1
              have hmR : argMaxOn L' (rightSub L' a) ((isDeg3_iff L' a).mp ha').2 =
                  argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2 := by
                have := argMaxOn_eq_of_swap_one_mem hL hL' hLp hLq hL'p hL'q hother
                  ((isDeg3_iff L a).mp ha).2 hnotR
                convert this using 2; exact hs.2
              have hne_p : ∀ x ∈ leftSub L a ∪ rightSub L a, x ≠ p → L x ≤ v := by
                intro x hx hxp
                have hxq : x ≠ q := fun h ↦ by
                  rcases Finset.mem_union.mp hx with h1 | h2
                  · exact hd.2.1 (h ▸ h1)
                  · exact hd.2.2 (h ▸ h2)
                have hle2 := hsmall x (Finset.mem_union_left _ (hd.1 hx))
                rcases hval_other x hxp hxq with h | h <;> omega
              have hpair_eq : cartPair L' a ha' = cartPair L a ha ∧
                  cartPair L a ha ≠ p ∧ cartPair L a ha ≠ q := by
                rw [cartPair_eq, cartPair_eq, hmL, hmR]
                set mL := argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1
                set mR := argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2
                have hmL_mem : mL ∈ leftSub L a := argMaxOn_mem _ _
                have hmR_mem : mR ∈ rightSub L a := argMaxOn_mem _ _
                have hmLq : mL ≠ q := fun h ↦ hd.2.1 (h ▸ hmL_mem)
                have hmRq : mR ≠ q := fun h ↦ hd.2.2 (h ▸ hmR_mem)
                by_cases hmpL : mL = p
                · have hmpR : mR ≠ p := fun h ↦
                    Finset.disjoint_left.mp (leftSub_disjoint_rightSub L a)
                      (hmpL ▸ hmL_mem) (h ▸ hmR_mem)
                  have hRle : L mR ≤ v := hne_p mR (Finset.mem_union_right _ hmR_mem) hmpR
                  rw [hmpL, hLp, hL'p, hother mR hmpR hmRq]
                  have h1 : ¬ (v + 1 < L mR) := by omega
                  have h2 : ¬ (v + 2 < L mR) := by omega
                  simp only [h1, h2, ↓reduceIte]
                  exact ⟨trivial, hmpR, hmRq⟩
                · by_cases hmpR : mR = p
                  · have hLle : L mL ≤ v := hne_p mL (Finset.mem_union_left _ hmL_mem) hmpL
                    rw [hmpR, hLp, hL'p, hother mL hmpL hmLq]
                    have h1 : L mL < v + 1 := by omega
                    have h2 : L mL < v + 2 := by omega
                    simp only [h1, h2, ↓reduceIte]
                    exact ⟨trivial, hmpL, hmLq⟩
                  · rw [hother mL hmpL hmLq, hother mR hmpR hmRq]
                    by_cases hcmp : L mL < L mR
                    · simp only [hcmp, ↓reduceIte]; exact ⟨trivial, hmpL, hmLq⟩
                    · simp only [hcmp, ↓reduceIte]; exact ⟨trivial, hmpR, hmRq⟩
              rw [hpair_eq.1, hother _ hpair_eq.2.1 hpair_eq.2.2, hL'a,
                stepInc_true_apply Inc hpne, stepDec_false_apply]
              simp only [hpair_eq.2.1, hpair_eq.2.2, haq, ↓reduceIte]
              exact hInv a ha
            · by_cases haR : a ∈ rightSub L c
              · have hd := hdesc_R a haR
                have hnotL : ¬ (p ∈ leftSub L a ∧ q ∈ leftSub L a) := fun h ↦ hd.2.1 h.1
                have hnotR : ¬ (p ∈ rightSub L a ∧ q ∈ rightSub L a) := fun h ↦ hd.2.2 h.1
                have hmL : argMaxOn L' (leftSub L' a) ((isDeg3_iff L' a).mp ha').1 =
                    argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1 := by
                  have := argMaxOn_eq_of_swap_one_mem hL hL' hLp hLq hL'p hL'q hother
                    ((isDeg3_iff L a).mp ha).1 hnotL
                  convert this using 2; exact hs.1
                have hmR : argMaxOn L' (rightSub L' a) ((isDeg3_iff L' a).mp ha').2 =
                    argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2 := by
                  have := argMaxOn_eq_of_swap_one_mem hL hL' hLp hLq hL'p hL'q hother
                    ((isDeg3_iff L a).mp ha).2 hnotR
                  convert this using 2; exact hs.2
                have hne_q : ∀ x ∈ leftSub L a ∪ rightSub L a, x ≠ q → L x ≤ v := by
                  intro x hx hxq
                  have hxp : x ≠ p := fun h ↦ by
                    rcases Finset.mem_union.mp hx with h1 | h2
                    · exact hd.2.1 (h ▸ h1)
                    · exact hd.2.2 (h ▸ h2)
                  have hle2 := hsmall x (Finset.mem_union_right _ (hd.1 hx))
                  rcases hval_other x hxp hxq with h | h <;> omega
                have hpair_eq : cartPair L' a ha' = cartPair L a ha ∧
                    cartPair L a ha ≠ p ∧ cartPair L a ha ≠ q := by
                  rw [cartPair_eq, cartPair_eq, hmL, hmR]
                  set mL := argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1
                  set mR := argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2
                  have hmL_mem : mL ∈ leftSub L a := argMaxOn_mem _ _
                  have hmR_mem : mR ∈ rightSub L a := argMaxOn_mem _ _
                  have hmLp : mL ≠ p := fun h ↦ hd.2.1 (h ▸ hmL_mem)
                  have hmRp : mR ≠ p := fun h ↦ hd.2.2 (h ▸ hmR_mem)
                  by_cases hmqL : mL = q
                  · have hmqR : mR ≠ q := fun h ↦
                      Finset.disjoint_left.mp (leftSub_disjoint_rightSub L a)
                        (hmqL ▸ hmL_mem) (h ▸ hmR_mem)
                    have hRle : L mR ≤ v := hne_q mR (Finset.mem_union_right _ hmR_mem) hmqR
                    rw [hmqL, hLq, hL'q, hother mR hmRp hmqR]
                    have h1 : ¬ (v + 2 < L mR) := by omega
                    have h2 : ¬ (v + 1 < L mR) := by omega
                    simp only [h1, h2, ↓reduceIte]
                    exact ⟨trivial, hmRp, hmqR⟩
                  · by_cases hmqR : mR = q
                    · have hLle : L mL ≤ v := hne_q mL (Finset.mem_union_left _ hmL_mem) hmqL
                      rw [hmqR, hLq, hL'q, hother mL hmLp hmqL]
                      have h1 : L mL < v + 2 := by omega
                      have h2 : L mL < v + 1 := by omega
                      simp only [h1, h2, ↓reduceIte]
                      exact ⟨trivial, hmLp, hmqL⟩
                    · rw [hother mL hmLp hmqL, hother mR hmRp hmqR]
                      by_cases hcmp : L mL < L mR
                      · simp only [hcmp, ↓reduceIte]; exact ⟨trivial, hmLp, hmqL⟩
                      · simp only [hcmp, ↓reduceIte]; exact ⟨trivial, hmRp, hmqR⟩
                rw [hpair_eq.1, hother _ hpair_eq.2.1 hpair_eq.2.2, hL'a,
                  stepInc_true_apply Inc hpne, stepDec_false_apply]
                simp only [hpair_eq.2.1, hpair_eq.2.2, haq, ↓reduceIte]
                exact hInv a ha
              · -- Ancestor `a`: both `p` and `q` in the same subtree (or neither).
                have hss := hsame_side a ha_le hac haL haR
                have hsub_tr : ∀ (s s' : Finset (Fin m)) (hs_ne : s.Nonempty)
                  (hs'_ne : s'.Nonempty),
                    s' = s → (p ∈ s ↔ q ∈ s) →
                    (argMaxOn L' s' hs'_ne = argMaxOn L s hs_ne ∧
                      argMaxOn L s hs_ne ≠ p ∧ argMaxOn L s hs_ne ≠ q) ∨
                    (argMaxOn L s hs_ne = q ∧ argMaxOn L' s' hs'_ne = p) := by
                  intro s s' hs_ne hs'_ne hseq hpq_iff
                  by_cases hps : p ∈ s
                  · have hqs : q ∈ s := hpq_iff.mp hps
                    by_cases hlg : ∃ y ∈ s, v + 3 ≤ L y
                    · have hbig' := argMaxOn_eq_of_swap_both_mem_large hL' hLp hLq hL'p hL'q
                        hother hs_ne hlg
                      left
                      refine ⟨by subst hseq; exact hbig'.1,
                        fun h ↦ by rw [h, hLp] at hbig'; omega,
                        fun h ↦ by rw [h, hLq] at hbig'; omega⟩
                    · push Not at hlg
                      have hsm := argMaxOn_swap_both_mem_small hL hL' hLp hLq hL'p hL'q hother
                        hs_ne hps hqs (fun y hy ↦ by have := hlg y hy; omega)
                      right; exact ⟨hsm.1, by subst hseq; exact hsm.2⟩
                  · have hqs : q ∉ s := fun h ↦ hps (hpq_iff.mpr h)
                    left
                    refine ⟨argMaxOn_congr_eq hL' hs_ne hs'_ne hseq
                        (fun x hx ↦ hother x (fun h ↦ hps (h ▸ hx)) (fun h ↦ hqs (h ▸ hx))),
                      fun h ↦ hps (h ▸ argMaxOn_mem _ _),
                      fun h ↦ hqs (h ▸ argMaxOn_mem _ _)⟩
                have hLtr := hsub_tr _ _ ((isDeg3_iff L a).mp ha).1
                  ((isDeg3_iff L' a).mp ha').1 hs.1 hss.1
                have hRtr := hsub_tr _ _ ((isDeg3_iff L a).mp ha).2
                  ((isDeg3_iff L' a).mp ha').2 hs.2 hss.2.1
                have hb := hInv a ha
                rw [cartPair_eq] at hb ⊢
                rw [hL'a, stepDec_false_apply]
                simp only [haq, ↓reduceIte]
                set mL := argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1
                set mR := argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2
                rcases hLtr with ⟨hLeq, hLp_ne, hLq_ne⟩ | ⟨hLq_eq, hLp'_eq⟩
                · rcases hRtr with ⟨hReq, hRp_ne, hRq_ne⟩ | ⟨hRq_eq, hRp'_eq⟩
                  · rw [hLeq, hReq, hother mL hLp_ne hLq_ne, hother mR hRp_ne hRq_ne]
                    by_cases hcmp : L mL < L mR
                    · simp only [hcmp, ↓reduceIte] at hb ⊢
                      rw [hother mL hLp_ne hLq_ne, stepInc_true_apply Inc hpne]
                      simp only [hLp_ne, hLq_ne, ↓reduceIte]; exact hb
                    · simp only [hcmp, ↓reduceIte] at hb ⊢
                      rw [hother mR hRp_ne hRq_ne, stepInc_true_apply Inc hpne]
                      simp only [hRp_ne, hRq_ne, ↓reduceIte]; exact hb
                  · rw [hLeq, hRp'_eq, hother mL hLp_ne hLq_ne, hL'p]
                    rw [hRq_eq, hLq] at hb
                    by_cases hcmp : L mL < v + 2
                    · simp only [hcmp, ↓reduceIte] at hb ⊢
                      rw [hother mL hLp_ne hLq_ne, stepInc_true_apply Inc hpne]
                      simp only [hLp_ne, hLq_ne, ↓reduceIte]; exact hb
                    · simp only [hcmp, ↓reduceIte] at hb ⊢
                      rw [hL'p, stepInc_true_apply Inc hpne]; rw [hLq] at hb
                      simp only [↓reduceIte]; exact hb
                · rcases hRtr with ⟨hReq, hRp_ne, hRq_ne⟩ | ⟨hRq_eq, _⟩
                  · rw [hLp'_eq, hReq, hother mR hRp_ne hRq_ne, hL'p]
                    rw [hLq_eq, hLq] at hb
                    by_cases hcmp : v + 2 < L mR
                    · simp only [hcmp, ↓reduceIte] at hb ⊢
                      rw [hL'p, stepInc_true_apply Inc hpne]; rw [hLq] at hb
                      simp only [↓reduceIte]; exact hb
                    · simp only [hcmp, ↓reduceIte] at hb ⊢
                      rw [hother mR hRp_ne hRq_ne, stepInc_true_apply Inc hpne]
                      simp only [hRp_ne, hRq_ne, ↓reduceIte]; exact hb
                  · have hmL_mem : mL ∈ leftSub L a := argMaxOn_mem _ _
                    have hmR_mem : mR ∈ rightSub L a := argMaxOn_mem _ _
                    exact absurd (hRq_eq ▸ hmR_mem)
                      (Finset.disjoint_left.mp (leftSub_disjoint_rightSub L a)
                        (hLq_eq ▸ hmL_mem))
        · have hs := hsub_eq_ge3 a ha3
          have ha : isDeg3 L a := by rw [isDeg3_iff] at ha' ⊢; rwa [hs.1, hs.2.1] at ha'
          have hpair : cartPair L' a ha' = cartPair L a ha := by
            rw [cartPair_eq, cartPair_eq]
            have hmL := argMaxOn_congr_eq hL' ((isDeg3_iff L a).mp ha).1
              ((isDeg3_iff L' a).mp ha').1 hs.1
              (fun x hx ↦ hother x (hs.2.2 x (Finset.mem_union_left _ hx)).1
                (hs.2.2 x (Finset.mem_union_left _ hx)).2)
            have hmR := argMaxOn_congr_eq hL' ((isDeg3_iff L a).mp ha).2
              ((isDeg3_iff L' a).mp ha').2 hs.2.1
              (fun x hx ↦ hother x (hs.2.2 x (Finset.mem_union_right _ hx)).1
                (hs.2.2 x (Finset.mem_union_right _ hx)).2)
            rw [hmL, hmR]
            have h1 := hs.2.2 _
              (Finset.mem_union_left _ (argMaxOn_mem L ((isDeg3_iff L a).mp ha).1))
            have h2 := hs.2.2 _
              (Finset.mem_union_right _ (argMaxOn_mem L ((isDeg3_iff L a).mp ha).2))
            rw [hother _ h1.1 h1.2, hother _ h2.1 h2.2]
          have hne := hs.2.2 (cartPair L a ha) (cartPair_mem L a ha)
          rw [hpair, hother _ hne.1 hne.2, hother a hap haq, stepInc_true_apply Inc hpne,
            stepDec_false_apply]
          simp only [hne.1, hne.2, haq, ↓reduceIte]
          exact hInv a ha

end Papers.arxiv_1805_03350
