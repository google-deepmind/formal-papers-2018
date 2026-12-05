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
# Counter Maintenance: Full Unchanged-List Case (`FrozenTransition.eq`)

This module proves the no-barrier subcase (`eq_case_lt_no_barrier`) and combines it with
`eq_case_lt_barrier` and reversal symmetry (`cartPair_rev`) to prove `eq_case_general` for
Lemma 8 (`incdeccounterlemma`, Appendix B of `main.tex`,
`arXiv:1805.03350`).

## Main results

* `eq_case_general`: single-step counter maintenance when two consecutive values swap in place.
-/

public section

namespace Papers.arxiv_1805_03350

/-- Subcase E2 of `eq`: `p < q` and every element strictly between `p` and `q` has `L z ≥ v + 3`. -/
private lemma eq_case_lt_no_barrier {m : ℕ} {L L' : Fin m → ℕ} {v : ℕ} {p q : Fin m}
    (hL : Function.Injective L) (hL' : Function.Injective L') (hpq : p < q)
    (hLp : L p = v + 1) (hLq : L q = v + 2)
    (hL'p : L' p = v + 2) (hL'q : L' q = v + 1)
    (hother : ∀ x, x ≠ p → x ≠ q → L' x = L x)
    (hmid : ∀ z : Fin m, p < z → z < q → v + 3 ≤ L z) :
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
  -- Define the three blocks `A`, `B`, `C` of `≥ v + 3` elements surrounding `p` and `q`.
  let A : Finset (Fin m) := leftSub L p
  let B : Finset (Fin m) := Finset.univ.filter fun z ↦ p < z ∧ z < q
  let C : Finset (Fin m) := rightSub L q
  have hA_ge3 : ∀ x ∈ A, v + 3 ≤ L x := fun x hx ↦ by
    have hlt := leftSub_lt L hx
    have hxp : x ≠ p := ne_of_lt ((mem_leftSub L p x).mp hx).1
    have hxq : x ≠ q := ne_of_lt (lt_trans ((mem_leftSub L p x).mp hx).1 hpq)
    rcases hval_other x hxp hxq with h | h <;> omega
  have hB_ge3 : ∀ x ∈ B, v + 3 ≤ L x := fun x hx ↦
    hmid x (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2
  have hC_ge3 : ∀ x ∈ C, v + 3 ≤ L x := fun x hx ↦ by
    have hlt := rightSub_lt L hx
    have hxq : x ≠ q := ne_of_gt ((mem_rightSub L q x).mp hx).1
    have hxp : x ≠ p := ne_of_gt (lt_trans hpq ((mem_rightSub L q x).mp hx).1)
    rcases hval_other x hxp hxq with h | h <;> omega
  -- Exact subtree identities for `p` and `q` in `L` and `L'`.
  have hLp_L' : leftSub L' p = A := by
    ext x; simp only [A, mem_leftSub]
    refine and_congr_right fun hxp ↦ forall_congr' fun z ↦ forall_congr' fun _ ↦
      forall_congr' fun hzp ↦ ?_
    have hz1 : z ≠ p := ne_of_lt hzp
    have hz2 : z ≠ q := ne_of_lt (lt_trans hzp hpq)
    rw [hother z hz1 hz2, hLp, hL'p]; rcases hval_other z hz1 hz2 with h | h <;> omega
  have hRp_L' : rightSub L' p = B := by
    ext x; simp only [B, mem_rightSub, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hpx, hgt⟩
      refine ⟨hpx, ?_⟩
      by_contra hge
      have := hgt q hpq (le_of_not_gt hge); rw [hL'p, hL'q] at this; omega
    · rintro ⟨hpx, hxq⟩
      refine ⟨hpx, fun z hz1 hz2 ↦ ?_⟩
      have hzq : z < q := lt_of_le_of_lt hz2 hxq
      have hz1' : z ≠ p := ne_of_gt hz1
      have hz2' : z ≠ q := ne_of_lt hzq
      rw [hother z hz1' hz2', hL'p]; have := hmid z hz1 hzq; omega
  have hLq_L : leftSub L q = B := by
    ext x; simp only [B, mem_leftSub, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxq, hgt⟩
      refine ⟨?_, hxq⟩
      by_contra hle
      have := hgt p (le_of_not_gt hle) hpq; rw [hLp, hLq] at this; omega
    · rintro ⟨hpx, hxq⟩
      refine ⟨hxq, fun z hz1 hz2 ↦ ?_⟩
      have hpz : p < z := lt_of_lt_of_le hpx hz1
      rw [hLq]; have := hmid z hpz hz2; omega
  have hRq_L' : rightSub L' q = C := by
    ext x; simp only [C, mem_rightSub]
    refine and_congr_right fun hqx ↦ forall_congr' fun z ↦ forall_congr' fun hqz ↦
      forall_congr' fun _ ↦ ?_
    have hz1 : z ≠ p := ne_of_gt (lt_trans hpq hqz)
    have hz2 : z ≠ q := ne_of_gt hqz
    rw [hother z hz1 hz2, hLq, hL'q]; rcases hval_other z hz1 hz2 with h | h <;> omega
  have hRp_L : rightSub L p = B ∪ {q} ∪ C := by
    ext x
    simp only [mem_rightSub, Finset.mem_union, Finset.mem_singleton, B, C, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hpx, hgt⟩
      rcases lt_trichotomy x q with hxq | rfl | hqx
      · exact Or.inl (Or.inl ⟨hpx, hxq⟩)
      · exact Or.inl (Or.inr rfl)
      · right
        refine ⟨hqx, fun z hz1 hz2 ↦ ?_⟩
        have hgtz := hgt z (lt_trans hpq hz1) hz2
        have hzp : z ≠ p := ne_of_gt (lt_trans hpq hz1)
        have hzq : z ≠ q := ne_of_gt hz1
        rw [hLp] at hgtz; rw [hLq]; rcases hval_other z hzp hzq with h | h <;> omega
    · rintro ((⟨hpx, hxq⟩ | hxq) | ⟨hqx, hgt⟩)
      · refine ⟨hpx, fun z hz1 hz2 ↦ ?_⟩
        have := hmid z hz1 (lt_of_le_of_lt hz2 hxq); rw [hLp]; omega
      · subst x; refine ⟨hpq, fun z hz1 hz2 ↦ ?_⟩
        by_cases hzq : z = q
        · subst z; rw [hLp, hLq]; omega
        · have := hmid z hz1 (lt_of_le_of_ne hz2 hzq); rw [hLp]; omega
      · refine ⟨lt_trans hpq hqx, fun z hz1 hz2 ↦ ?_⟩
        rcases lt_trichotomy z q with hzq | rfl | hqz
        · have := hmid z hz1 hzq; rw [hLp]; omega
        · rw [hLp, hLq]; omega
        · have := hgt z hqz hz2; rw [hLp, hLq] at *; omega
  have hLq_L' : leftSub L' q = A ∪ {p} ∪ B := by
    ext x
    simp only [mem_leftSub, Finset.mem_union, Finset.mem_singleton, A, B, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxq, hgt⟩
      rcases lt_trichotomy x p with hxp | rfl | hpx
      · left; left
        refine ⟨hxp, fun z hz1 hz2 ↦ ?_⟩
        have hgtz := hgt z hz1 (lt_trans hz2 hpq)
        have hzp : z ≠ p := ne_of_lt hz2
        have hzq : z ≠ q := ne_of_lt (lt_trans hz2 hpq)
        rw [hother z hzp hzq, hL'q] at hgtz
        rw [hLp]; rcases hval_other z hzp hzq with h | h <;> omega
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hpx, hxq⟩
    · rintro ((⟨hxp, hgt⟩ | hxp) | ⟨hpx, hxq⟩)
      · refine ⟨lt_trans hxp hpq, fun z hz1 hz2 ↦ ?_⟩
        rcases lt_trichotomy z p with hzp | rfl | hpz
        · have h1 := hgt z hz1 hzp
          have hz1' : z ≠ p := ne_of_lt hzp
          have hz2' : z ≠ q := ne_of_lt (lt_trans hzp hpq)
          rw [hother z hz1' hz2', hL'q]; rw [hLp] at h1; omega
        · rw [hL'p, hL'q]; omega
        · have hz1' : z ≠ p := ne_of_gt hpz
          have hz2' : z ≠ q := ne_of_lt hz2
          rw [hother z hz1' hz2', hL'q]; have := hmid z hpz hz2; omega
      · subst x; refine ⟨hpq, fun z hz1 hz2 ↦ ?_⟩
        by_cases hzp : z = p
        · subst z; rw [hL'p, hL'q]; omega
        · have hpz : p < z := lt_of_le_of_ne hz1 (Ne.symm hzp)
          have hz2' : z ≠ q := ne_of_lt hz2
          rw [hother z hzp hz2', hL'q]; have := hmid z hpz hz2; omega
      · refine ⟨hxq, fun z hz1 hz2 ↦ ?_⟩
        have hpz : p < z := lt_of_lt_of_le hpx hz1
        have hz1' : z ≠ p := ne_of_gt hpz
        have hz2' : z ≠ q := ne_of_lt hz2
        rw [hother z hz1' hz2', hL'q]; have := hmid z hpz hz2; omega
  -- Helper handling all `a ≠ p, q` for any `(swapInc, swapDec)` with `swapInc = false` (or
  -- `A=B=C=∅`).
  have h_other_nodes : ∀ (swapInc swapDec : Bool) (Inc Dec : Fin m → ℕ),
      (∀ a (ha : isDeg3 L a), L (cartPair L a ha) - L a ≤ Inc (cartPair L a ha) + Dec a) →
      (A.Nonempty ∨ B.Nonempty ∨ C.Nonempty → swapInc = false) →
      (¬ (A.Nonempty ∨ B.Nonempty ∨ C.Nonempty) → swapInc = true) →
      ∀ a (ha' : isDeg3 L' a), a ≠ p → a ≠ q →
        L' (cartPair L' a ha') - L' a ≤
          stepInc Inc p q swapInc (cartPair L' a ha') + stepDec Dec p q swapDec a := by
    intro swapInc swapDec Inc Dec hInv hsw_ne hsw_e a ha' hap haq
    have hDec_a : stepDec Dec p q swapDec a = Dec a := by
      cases swapDec
      · rw [stepDec_false_apply]; simp [haq]
      · rw [stepDec_true_apply Dec hpne]; simp [hap, haq]
    have hInc_other : ∀ x, x ≠ p → x ≠ q → stepInc Inc p q swapInc x = Inc x := by
      intro x hxp hxq
      cases swapInc
      · rw [stepInc_false_apply]; simp [hxp]
      · rw [stepInc_true_apply Inc hpne]; simp [hxp, hxq]
    rcases hval_other a hap haq with ha_le | ha3
    · have hL'a : L' a = L a := hother a hap haq
      have hcmp : ∀ z : Fin m, L' a < L' z ↔ L a < L z := by
        intro z; rw [hL'a]
        by_cases hzp : z = p
        · subst z; rw [hLp, hL'p]; omega
        · by_cases hzq : z = q
          · subst z; rw [hLq, hL'q]; omega
          · rw [hother z hzp hzq]
      have hsL : leftSub L' a = leftSub L a := by ext x; simp only [mem_leftSub, hcmp]
      have hsR : rightSub L' a = rightSub L a := by ext x; simp only [mem_rightSub, hcmp]
      have ha : isDeg3 L a := by rw [isDeg3_iff] at ha' ⊢; rwa [hsL, hsR] at ha'
      have hnot_mid : ¬ (p < a ∧ a < q) := fun h ↦ by have := hmid a h.1 h.2; omega
      have hpq_L : p ∈ leftSub L a ↔ q ∈ leftSub L a := by
        constructor
        · intro hpa
          rcases (mem_leftSub L a p).mp hpa with ⟨hpa', hgt⟩
          have hqa : q < a := by
            by_contra hle; exact hnot_mid ⟨hpa', lt_of_le_of_ne (le_of_not_gt hle) haq⟩
          rw [mem_leftSub]; exact ⟨hqa, fun z hz1 hz2 ↦ hgt z (le_trans (le_of_lt hpq) hz1) hz2⟩
        · intro hqa
          rcases (mem_leftSub L a q).mp hqa with ⟨hqa', hgt⟩
          rw [mem_leftSub]
          refine ⟨lt_trans hpq hqa', fun z hz1 hz2 ↦ ?_⟩
          by_cases hzq : z < q
          · by_cases hzp : z = p
            · subst z; rw [hLp]; omega
            · have := hmid z (lt_of_le_of_ne hz1 (Ne.symm hzp)) hzq; omega
          · exact hgt z (le_of_not_gt hzq) hz2
      have hpq_R : p ∈ rightSub L a ↔ q ∈ rightSub L a := by
        constructor
        · intro hpa
          rcases (mem_rightSub L a p).mp hpa with ⟨hap', hgt⟩
          rw [mem_rightSub]
          refine ⟨lt_trans hap' hpq, fun z hz1 hz2 ↦ ?_⟩
          by_cases hzp : p < z
          · by_cases hzq : z = q
            · subst z; rw [hLq]; omega
            · have := hmid z hzp (lt_of_le_of_ne hz2 hzq); omega
          · exact hgt z hz1 (le_of_not_gt hzp)
        · intro hqa
          rcases (mem_rightSub L a q).mp hqa with ⟨haq', hgt⟩
          have hap' : a < p := by
            by_contra hge; exact hnot_mid ⟨lt_of_le_of_ne (le_of_not_gt hge) (Ne.symm hap), haq'⟩
          rw [mem_rightSub]; exact ⟨hap', fun z hz1 hz2 ↦ hgt z hz1 (le_trans hz2 (le_of_lt hpq))⟩
      -- If `p ∈ leftSub L a`, then `A ∪ B ∪ C ⊆ leftSub L a` (and similarly for `rightSub L a`).
      have hABC_L : p ∈ leftSub L a → A ∪ B ∪ C ⊆ leftSub L a := by
        intro hpa x hx
        rcases (mem_leftSub L a p).mp hpa with ⟨hpa', hgtp⟩
        have hqa := hpq_L.mp hpa
        rcases (mem_leftSub L a q).mp hqa with ⟨hqa', hgtq⟩
        rw [mem_leftSub]
        rcases Finset.mem_union.mp hx with hxAB | hxC
        · rcases Finset.mem_union.mp hxAB with hxA | hxB
          · rcases (mem_leftSub L p x).mp hxA with ⟨hxp, hgtA⟩
            refine ⟨lt_trans hxp hpa', fun z hz1 hz2 ↦ ?_⟩
            by_cases hzp : z < p
            · have := hgtA z hz1 hzp; rw [hLp] at this; omega
            · exact hgtp z (le_of_not_gt hzp) hz2
          · rcases (Finset.mem_filter.mp hxB).2 with ⟨hpx, hxq⟩
            exact ⟨lt_trans hxq hqa', fun z hz1 hz2 ↦ hgtp z (le_trans (le_of_lt hpx) hz1) hz2⟩
        · rcases (mem_rightSub L q x).mp hxC with ⟨hqx, hgtC⟩
          have hxa : x < a := by
            by_contra hge
            have := hgtC a hqa' (le_of_not_gt hge); rw [hLq] at this; omega
          refine ⟨hxa, fun z hz1 hz2 ↦ ?_⟩
          by_cases hzx : z ≤ x
          · have := hgtC z (lt_of_lt_of_le hqx hz1) hzx; rw [hLq] at this; omega
          · exact hgtq z (le_trans (le_of_lt hqx) hz1) hz2
      have hABC_R : p ∈ rightSub L a → A ∪ B ∪ C ⊆ rightSub L a := by
        intro hpa x hx
        rcases (mem_rightSub L a p).mp hpa with ⟨hap', hgtp⟩
        have hqa := hpq_R.mp hpa
        rcases (mem_rightSub L a q).mp hqa with ⟨haq', hgtq⟩
        rw [mem_rightSub]
        rcases Finset.mem_union.mp hx with hxAB | hxC
        · rcases Finset.mem_union.mp hxAB with hxA | hxB
          · rcases (mem_leftSub L p x).mp hxA with ⟨hxp, hgtA⟩
            have hax : a < x := by
              by_contra hle; have := hgtA a (le_of_not_gt hle) hap'; rw [hLp] at this; omega
            refine ⟨hax, fun z hz1 hz2 ↦ ?_⟩
            by_cases hxz : x ≤ z
            · have := hgtA z hxz (lt_of_le_of_lt hz2 hxp); rw [hLp] at this; omega
            · exact hgtp z hz1 (le_trans hz2 (le_of_lt hxp))
          · rcases (Finset.mem_filter.mp hxB).2 with ⟨hpx, hxq⟩
            exact ⟨lt_trans hap' hpx, fun z hz1 hz2 ↦ hgtq z hz1 (le_trans hz2 (le_of_lt hxq))⟩
        · rcases (mem_rightSub L q x).mp hxC with ⟨hqx, hgtC⟩
          refine ⟨lt_trans haq' hqx, fun z hz1 hz2 ↦ ?_⟩
          by_cases hqz : q < z
          · have := hgtC z hqz hz2; rw [hLq] at this; omega
          · exact hgtq z hz1 (le_of_not_gt hqz)
      by_cases hABC : A.Nonempty ∨ B.Nonempty ∨ C.Nonempty
      · have hex3 : ∃ y ∈ A ∪ B ∪ C, v + 3 ≤ L y := by
          rcases hABC with ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, hy⟩
          · exact ⟨y, Finset.mem_union_left _ (Finset.mem_union_left _ hy), hA_ge3 y hy⟩
          · exact ⟨y, Finset.mem_union_left _ (Finset.mem_union_right _ hy), hB_ge3 y hy⟩
          · exact ⟨y, Finset.mem_union_right _ hy, hC_ge3 y hy⟩
        have hmL : argMaxOn L' (leftSub L' a) ((isDeg3_iff L' a).mp ha').1 =
            argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1 ∧
            argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1 ≠ p ∧
            argMaxOn L (leftSub L a) ((isDeg3_iff L a).mp ha).1 ≠ q := by
          by_cases hpL : p ∈ leftSub L a
          · rcases hex3 with ⟨y, hy, hy3⟩
            have hbig' := argMaxOn_eq_of_swap_both_mem_large hL' hLp hLq hL'p hL'q hother
              ((isDeg3_iff L a).mp ha).1 ⟨y, hABC_L hpL hy, hy3⟩
            refine ⟨by convert hbig'.1 using 2,
              fun h ↦ by rw [h, hLp] at hbig'; omega,
              fun h ↦ by rw [h, hLq] at hbig'; omega⟩
          · have hqL : q ∉ leftSub L a := fun h ↦ hpL (hpq_L.mpr h)
            refine ⟨argMaxOn_congr_eq hL' ((isDeg3_iff L a).mp ha).1
              ((isDeg3_iff L' a).mp ha').1 hsL (fun x hx ↦ hother x
                (fun h ↦ hpL (h ▸ hx)) (fun h ↦ hqL (h ▸ hx))),
              fun h ↦ hpL (h ▸ argMaxOn_mem _ _), fun h ↦ hqL (h ▸ argMaxOn_mem _ _)⟩
        have hmR : argMaxOn L' (rightSub L' a) ((isDeg3_iff L' a).mp ha').2 =
            argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2 ∧
            argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2 ≠ p ∧
            argMaxOn L (rightSub L a) ((isDeg3_iff L a).mp ha).2 ≠ q := by
          by_cases hpR : p ∈ rightSub L a
          · rcases hex3 with ⟨y, hy, hy3⟩
            have hbig' := argMaxOn_eq_of_swap_both_mem_large hL' hLp hLq hL'p hL'q hother
              ((isDeg3_iff L a).mp ha).2 ⟨y, hABC_R hpR hy, hy3⟩
            refine ⟨by convert hbig'.1 using 2,
              fun h ↦ by rw [h, hLp] at hbig'; omega,
              fun h ↦ by rw [h, hLq] at hbig'; omega⟩
          · have hqR : q ∉ rightSub L a := fun h ↦ hpR (hpq_R.mpr h)
            refine ⟨argMaxOn_congr_eq hL' ((isDeg3_iff L a).mp ha).2
              ((isDeg3_iff L' a).mp ha').2 hsR (fun x hx ↦ hother x
                (fun h ↦ hpR (h ▸ hx)) (fun h ↦ hqR (h ▸ hx))),
              fun h ↦ hpR (h ▸ argMaxOn_mem _ _), fun h ↦ hqR (h ▸ argMaxOn_mem _ _)⟩
        have hpair_eq : cartPair L' a ha' = cartPair L a ha ∧
            cartPair L a ha ≠ p ∧ cartPair L a ha ≠ q := by
          rw [cartPair_eq, cartPair_eq, hmL.1, hmR.1, hother _ hmL.2.1 hmL.2.2,
            hother _ hmR.2.1 hmR.2.2]
          split_ifs
          · exact ⟨rfl, hmL.2.1, hmL.2.2⟩
          · exact ⟨rfl, hmR.2.1, hmR.2.2⟩
        rw [hpair_eq.1, hother _ hpair_eq.2.1 hpair_eq.2.2, hL'a,
          hInc_other _ hpair_eq.2.1 hpair_eq.2.2, hDec_a]
        exact hInv a ha
      · have hsw := hsw_e hABC
        subst hsw
        have hsub_tr : ∀ (s s' : Finset (Fin m)) (hs_ne : s.Nonempty) (hs'_ne : s'.Nonempty),
            s' = s → (p ∈ s ↔ q ∈ s) →
            (argMaxOn L' s' hs'_ne = argMaxOn L s hs_ne ∧
              argMaxOn L s hs_ne ≠ p ∧ argMaxOn L s hs_ne ≠ q) ∨
            (argMaxOn L s hs_ne = q ∧ argMaxOn L' s' hs'_ne = p) := by
          intro s s' hs_ne hs'_ne hseq hpq_iff
          by_cases hps : p ∈ s
          · have hqs : q ∈ s := hpq_iff.mp hps
            by_cases hlg : ∃ y ∈ s, v + 3 ≤ L y
            · have hbig' := argMaxOn_eq_of_swap_both_mem_large hL' hLp hLq hL'p hL'q hother
                hs_ne hlg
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
              fun h ↦ hps (h ▸ argMaxOn_mem _ _), fun h ↦ hqs (h ▸ argMaxOn_mem _ _)⟩
        have hLtr := hsub_tr _ _ ((isDeg3_iff L a).mp ha).1 ((isDeg3_iff L' a).mp ha').1 hsL hpq_L
        have hRtr := hsub_tr _ _ ((isDeg3_iff L a).mp ha).2 ((isDeg3_iff L' a).mp ha').2 hsR hpq_R
        have hb := hInv a ha
        rw [cartPair_eq] at hb ⊢
        rw [hL'a, hDec_a]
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
    · -- `v + 3 ≤ L a`: subtrees contain only elements `≥ v + 4`, completely unchanged.
      have hL'a : L' a = L a := hother a hap haq
      have hcmp : ∀ z : Fin m, L' a < L' z ↔ L a < L z := by
        intro z; rw [hL'a]
        by_cases hzp : z = p
        · subst z; rw [hLp, hL'p]; omega
        · by_cases hzq : z = q
          · subst z; rw [hLq, hL'q]; omega
          · rw [hother z hzp hzq]
      have hsL : leftSub L' a = leftSub L a := by ext x; simp only [mem_leftSub, hcmp]
      have hsR : rightSub L' a = rightSub L a := by ext x; simp only [mem_rightSub, hcmp]
      have ha : isDeg3 L a := by rw [isDeg3_iff] at ha' ⊢; rwa [hsL, hsR] at ha'
      have hne_pq : ∀ x ∈ leftSub L a ∪ rightSub L a, x ≠ p ∧ x ≠ q := fun x hx ↦ by
        have hlt : L a < L x := by
          rcases Finset.mem_union.mp hx with h1 | h2
          · exact leftSub_lt L h1
          · exact rightSub_lt L h2
        exact ⟨fun h ↦ by rw [h, hLp] at hlt; omega, fun h ↦ by rw [h, hLq] at hlt; omega⟩
      have hpair : cartPair L' a ha' = cartPair L a ha := by
        rw [cartPair_eq, cartPair_eq]
        have hmL := argMaxOn_congr_eq hL' ((isDeg3_iff L a).mp ha).1
          ((isDeg3_iff L' a).mp ha').1 hsL
          (fun x hx ↦ hother x (hne_pq x (Finset.mem_union_left _ hx)).1
            (hne_pq x (Finset.mem_union_left _ hx)).2)
        have hmR := argMaxOn_congr_eq hL' ((isDeg3_iff L a).mp ha).2
          ((isDeg3_iff L' a).mp ha').2 hsR
          (fun x hx ↦ hother x (hne_pq x (Finset.mem_union_right _ hx)).1
            (hne_pq x (Finset.mem_union_right _ hx)).2)
        rw [hmL, hmR]
        have h1 := hne_pq _ (Finset.mem_union_left _ (argMaxOn_mem L ((isDeg3_iff L a).mp ha).1))
        have h2 := hne_pq _ (Finset.mem_union_right _ (argMaxOn_mem L ((isDeg3_iff L a).mp ha).2))
        rw [hother _ h1.1 h1.2, hother _ h2.1 h2.2]
      have hne := hne_pq (cartPair L a ha) (cartPair_mem L a ha)
      rw [hpair, hother _ hne.1 hne.2, hL'a, hInc_other _ hne.1 hne.2, hDec_a]
      exact hInv a ha
  -- Now split on the 8 nonempty/empty combinations of `(A, B, C)` for `a ∈ {p, q}`!
  have hA_ne_pq : ∀ x ∈ A, x ≠ p ∧ x ≠ q := fun x hx ↦
    ⟨fun h ↦ by have := hA_ge3 x hx; rw [h, hLp] at this; omega,
     fun h ↦ by have := hA_ge3 x hx; rw [h, hLq] at this; omega⟩
  have hB_ne_pq : ∀ x ∈ B, x ≠ p ∧ x ≠ q := fun x hx ↦
    ⟨fun h ↦ by have := hB_ge3 x hx; rw [h, hLp] at this; omega,
     fun h ↦ by have := hB_ge3 x hx; rw [h, hLq] at this; omega⟩
  have hC_ne_pq : ∀ x ∈ C, x ≠ p ∧ x ≠ q := fun x hx ↦
    ⟨fun h ↦ by have := hC_ge3 x hx; rw [h, hLp] at this; omega,
     fun h ↦ by have := hC_ge3 x hx; rw [h, hLq] at this; omega⟩
  by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty <;> by_cases hC : C.Nonempty
  · -- Case 8: `(A ≠ ∅, B ≠ ∅, C ≠ ∅)`.
    have hp_L : isDeg3 L p := (isDeg3_iff L p).mpr ⟨hA, by rw [hRp_L]; exact ⟨q, by simp⟩⟩
    have hq_L : isDeg3 L q := (isDeg3_iff L q).mpr ⟨by rw [hLq_L]; exact hB, hC⟩
    have hp_L' : isDeg3 L' p :=
      (isDeg3_iff L' p).mpr ⟨by rw [hLp_L']; exact hA, by rw [hRp_L']; exact hB⟩
    have hq_L' : isDeg3 L' q :=
      (isDeg3_iff L' q).mpr ⟨by rw [hLq_L']; exact ⟨p, by simp⟩, by rw [hRq_L']; exact hC⟩
    let mA := argMaxOn L A hA
    let mB := argMaxOn L B hB
    let mC := argMaxOn L C hC
    have hmA_ne := hA_ne_pq mA (argMaxOn_mem L hA)
    have hmB_ne := hB_ne_pq mB (argMaxOn_mem L hB)
    have hmC_ne := hC_ne_pq mC (argMaxOn_mem L hC)
    have hmA3 := hA_ge3 mA (argMaxOn_mem L hA)
    have hmB3 := hB_ge3 mB (argMaxOn_mem L hB)
    have hmC3 := hC_ge3 mC (argMaxOn_mem L hC)
    -- Compute all 4 `cartPair`s in terms of `mA, mB, mC`.
    have hm_Lp : argMaxOn L (leftSub L p) ((isDeg3_iff L p).mp hp_L).1 = mA := rfl
    have hm_Lq : argMaxOn L (leftSub L q) ((isDeg3_iff L q).mp hq_L).1 = mB := by
      apply argMaxOn_eq_of_forall_le hL _ (by rw [hLq_L]; exact argMaxOn_mem L hB)
      intro x hx; rw [hLq_L] at hx; exact le_argMaxOn L hB hx
    have hm_Rq : argMaxOn L (rightSub L q) ((isDeg3_iff L q).mp hq_L).2 = mC := rfl
    have hm_Rp : argMaxOn L (rightSub L p) ((isDeg3_iff L p).mp hp_L).2 =
        if L mB < L mC then mC else mB := by
      split_ifs with hBC
      · have hmC_mem : mC ∈ rightSub L p := by
          rw [hRp_L]; exact Finset.mem_union_right _ (argMaxOn_mem L hC)
        apply argMaxOn_eq_of_forall_le hL _ hmC_mem
        intro x hx; rw [hRp_L] at hx
        rcases Finset.mem_union.mp hx with h1 | hC'
        · rcases Finset.mem_union.mp h1 with hB' | hq'
          · exact le_trans (le_argMaxOn L hB hB') (le_of_lt hBC)
          · rw [Finset.mem_singleton.mp hq', hLq]; omega
        · exact le_argMaxOn L hC hC'
      · have hmB_mem : mB ∈ rightSub L p := by
          rw [hRp_L]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (argMaxOn_mem L hB))
        apply argMaxOn_eq_of_forall_le hL _ hmB_mem
        intro x hx; rw [hRp_L] at hx
        rcases Finset.mem_union.mp hx with h1 | hC'
        · rcases Finset.mem_union.mp h1 with hB' | hq'
          · exact le_argMaxOn L hB hB'
          · rw [Finset.mem_singleton.mp hq', hLq]; omega
        · exact le_trans (le_argMaxOn L hC hC') (le_of_not_gt hBC)
    have hm'_Lp : argMaxOn L' (leftSub L' p) ((isDeg3_iff L' p).mp hp_L').1 = mA :=
      argMaxOn_congr_eq hL' hA _ hLp_L' (fun x hx ↦ hother x (hA_ne_pq x hx).1 (hA_ne_pq x hx).2)
    have hm'_Rp : argMaxOn L' (rightSub L' p) ((isDeg3_iff L' p).mp hp_L').2 = mB :=
      argMaxOn_congr_eq hL' hB _ hRp_L' (fun x hx ↦ hother x (hB_ne_pq x hx).1 (hB_ne_pq x hx).2)
    have hm'_Rq : argMaxOn L' (rightSub L' q) ((isDeg3_iff L' q).mp hq_L').2 = mC :=
      argMaxOn_congr_eq hL' hC _ hRq_L' (fun x hx ↦ hother x (hC_ne_pq x hx).1 (hC_ne_pq x hx).2)
    have hm'_Lq : argMaxOn L' (leftSub L' q) ((isDeg3_iff L' q).mp hq_L').1 =
        if L mA < L mB then mB else mA := by
      split_ifs with hAB
      · have hmB_mem : mB ∈ leftSub L' q := by
          rw [hLq_L']; exact Finset.mem_union_right _ (argMaxOn_mem L hB)
        apply argMaxOn_eq_of_forall_le hL' _ hmB_mem
        intro x hx; rw [hLq_L'] at hx; rw [hother mB hmB_ne.1 hmB_ne.2]
        rcases Finset.mem_union.mp hx with h1 | hB'
        · rcases Finset.mem_union.mp h1 with hA' | hp'
          · rw [hother x (hA_ne_pq x hA').1 (hA_ne_pq x hA').2]
            exact le_trans (le_argMaxOn L hA hA') (le_of_lt hAB)
          · rw [Finset.mem_singleton.mp hp', hL'p]; omega
        · rw [hother x (hB_ne_pq x hB').1 (hB_ne_pq x hB').2]; exact le_argMaxOn L hB hB'
      · have hmA_mem : mA ∈ leftSub L' q := by
          rw [hLq_L']
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (argMaxOn_mem L hA))
        apply argMaxOn_eq_of_forall_le hL' _ hmA_mem
        intro x hx; rw [hLq_L'] at hx; rw [hother mA hmA_ne.1 hmA_ne.2]
        rcases Finset.mem_union.mp hx with h1 | hB'
        · rcases Finset.mem_union.mp h1 with hA' | hp'
          · rw [hother x (hA_ne_pq x hA').1 (hA_ne_pq x hA').2]; exact le_argMaxOn L hA hA'
          · rw [Finset.mem_singleton.mp hp', hL'p]; omega
        · rw [hother x (hB_ne_pq x hB').1 (hB_ne_pq x hB').2]
          exact le_trans (le_argMaxOn L hB hB') (le_of_not_gt hAB)
    -- Swap `Dec` iff `cartPair L' q hq_L' = cartPair L p hp_L` (equivalently `L mB < L mA ∧ L mB <
    -- L mC`).
    by_cases hexch : L mB < L mA ∧ L mB < L mC
    · refine ⟨false, true, fun Inc Dec hInv a ha' ↦ ?_⟩
      by_cases hap : a = p
      · subst a
        have hP_old : cartPair L q hq_L = mB := by
          rw [cartPair_eq, hm_Lq, hm_Rq]; simp [hexch.2]
        have hP_new : cartPair L' p ha' = mB := by
          rw [cartPair_eq, hm'_Lp, hm'_Rp, hother mA hmA_ne.1 hmA_ne.2,
            hother mB hmB_ne.1 hmB_ne.2]
          have : ¬ (L mA < L mB) := by omega
          simp [this]
        have hb := hInv q hq_L; rw [hP_old, hLq] at hb
        rw [hP_new, hother mB hmB_ne.1 hmB_ne.2, hL'p, stepInc_false_apply,
          stepDec_true_apply Dec hpne]
        simp only [hmB_ne.1, ↓reduceIte]; omega
      · by_cases haq : a = q
        · subst a
          have hP_old : cartPair L p hp_L = if L mA < L mC then mA else mC := by
            rw [cartPair_eq, hm_Lp, hm_Rp]
            have h1 : L mB < L mC := hexch.2
            simp only [h1, ↓reduceIte]
          have hP_new : cartPair L' q ha' = if L mA < L mC then mA else mC := by
            rw [cartPair_eq, hm'_Lq, hm'_Rq]
            have h1 : ¬ (L mA < L mB) := by omega
            simp only [h1, ↓reduceIte, hother mA hmA_ne.1 hmA_ne.2, hother mC hmC_ne.1 hmC_ne.2]
          have hb := hInv p hp_L; rw [hP_old, hLp] at hb
          rw [hP_new, hL'q, stepDec_true_apply Dec hpne]
          simp only [Ne.symm hpne, ↓reduceIte]
          by_cases hAC : L mA < L mC
          · simp only [hAC, ↓reduceIte] at hb ⊢
            rw [hother mA hmA_ne.1 hmA_ne.2, stepInc_false_apply]
            simp only [hmA_ne.1, ↓reduceIte]; exact hb
          · simp only [hAC, ↓reduceIte] at hb ⊢
            rw [hother mC hmC_ne.1 hmC_ne.2, stepInc_false_apply]
            simp only [hmC_ne.1, ↓reduceIte]; exact hb
        · exact h_other_nodes false true Inc Dec hInv (fun _ ↦ rfl) (fun h ↦ absurd (Or.inl hA) h)
            a ha' hap haq
    · -- No exchange: `cartPair L' p = cartPair L p` and `cartPair L' q = cartPair L q`.
      refine ⟨false, false, fun Inc Dec hInv a ha' ↦ ?_⟩
      by_cases hap : a = p
      · subst a
        have hpair : cartPair L' p ha' = cartPair L p hp_L ∧
            (cartPair L p hp_L = mA ∨ cartPair L p hp_L = mB) := by
          rw [cartPair_eq, cartPair_eq, hm_Lp, hm_Rp, hm'_Lp, hm'_Rp,
            hother mA hmA_ne.1 hmA_ne.2, hother mB hmB_ne.1 hmB_ne.2]
          by_cases hAB : L mA < L mB
          · by_cases hBC : L mB < L mC
            · have hAC : L mA < L mC := lt_trans hAB hBC
              simp [hAB, hBC, hAC]
            · simp [hAB, hBC]
          · have hCB : ¬ (L mB < L mC) := by
              intro hBC; exact hexch ⟨by
                have hne : mA ≠ mB := fun h ↦
                  lt_asymm ((mem_leftSub L p mA).mp (argMaxOn_mem L hA)).1
                    (h ▸ (Finset.mem_filter.mp (argMaxOn_mem L hB)).2.1)
                have hneL : L mA ≠ L mB := fun h ↦ hne (hL h)
                omega, hBC⟩
            simp [hAB, hCB]
        have hb := hInv p hp_L; rw [hLp] at hb
        rw [hpair.1, hL'p, stepInc_false_apply, stepDec_false_apply]
        rcases hpair.2 with h | h
        · rw [h] at hb ⊢; rw [hother mA hmA_ne.1 hmA_ne.2]
          simp only [hmA_ne.1, hpne, ↓reduceIte]; omega
        · rw [h] at hb ⊢; rw [hother mB hmB_ne.1 hmB_ne.2]
          simp only [hmB_ne.1, hpne, ↓reduceIte]; omega
      · by_cases haq : a = q
        · subst a
          have hpair : cartPair L' q ha' = cartPair L q hq_L ∧
              (cartPair L q hq_L = mB ∨ cartPair L q hq_L = mC) := by
            rw [cartPair_eq, cartPair_eq, hm_Lq, hm_Rq, hm'_Lq, hm'_Rq,
              hother mC hmC_ne.1 hmC_ne.2]
            by_cases hAB : L mA < L mB
            · simp only [hAB, ↓reduceIte, hother mB hmB_ne.1 hmB_ne.2]
              split_ifs <;> simp
            · have hCB : ¬ (L mB < L mC) := by
                intro hBC; exact hexch ⟨by
                  have hne : mA ≠ mB := fun h ↦
                    lt_asymm ((mem_leftSub L p mA).mp (argMaxOn_mem L hA)).1
                      (h ▸ (Finset.mem_filter.mp (argMaxOn_mem L hB)).2.1)
                  have hneL : L mA ≠ L mB := fun h ↦ hne (hL h)
                  omega, hBC⟩
              have hCA : ¬ (L mA < L mC) := by
                have hne : mB ≠ mC := fun h ↦ by
                  have hmC_mem : mC ∈ rightSub L q := argMaxOn_mem L hC
                  rw [← h] at hmC_mem
                  exact lt_asymm (Finset.mem_filter.mp (argMaxOn_mem L hB)).2.2
                    ((mem_rightSub L q mB).mp hmC_mem).1
                have : L mC ≤ L mB := le_of_not_gt hCB
                omega
              simp [hAB, hCB, hCA, hother mA hmA_ne.1 hmA_ne.2]
          have hb := hInv q hq_L; rw [hLq] at hb
          rw [hpair.1, hL'q, stepInc_false_apply, stepDec_false_apply]
          rcases hpair.2 with h | h
          · rw [h] at hb ⊢; rw [hother mB hmB_ne.1 hmB_ne.2]
            simp only [hmB_ne.1, ↓reduceIte]; omega
          · rw [h] at hb ⊢; rw [hother mC hmC_ne.1 hmC_ne.2]
            simp only [hmC_ne.1, ↓reduceIte]; omega
        · exact h_other_nodes false false Inc Dec hInv (fun _ ↦ rfl)
            (fun h ↦ absurd (Or.inl hA) h) a ha' hap haq
  · -- Case 7: `(A ≠ ∅, B ≠ ∅, C = ∅)`.
    refine ⟨false, false, fun Inc Dec hInv a ha' ↦ ?_⟩
    by_cases hap : a = p
    · subst a
      have hp_L : isDeg3 L p := (isDeg3_iff L p).mpr ⟨hA, by rw [hRp_L]; exact ⟨q, by simp⟩⟩
      let mA := argMaxOn L A hA
      let mB := argMaxOn L B hB
      have hmA_ne := hA_ne_pq mA (argMaxOn_mem L hA)
      have hmB_ne := hB_ne_pq mB (argMaxOn_mem L hB)
      have hmB3 := hB_ge3 mB (argMaxOn_mem L hB)
      have hC_empty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
      have hm_Rp : argMaxOn L (rightSub L p) ((isDeg3_iff L p).mp hp_L).2 = mB := by
        have hmB_mem : mB ∈ rightSub L p := by
          rw [hRp_L]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (argMaxOn_mem L hB))
        apply argMaxOn_eq_of_forall_le hL _ hmB_mem
        intro x hx; rw [hRp_L, hC_empty, Finset.union_empty] at hx
        rcases Finset.mem_union.mp hx with hB' | hq'
        · exact le_argMaxOn L hB hB'
        · rw [Finset.mem_singleton.mp hq', hLq]; omega
      have hm'_Lp : argMaxOn L' (leftSub L' p) ((isDeg3_iff L' p).mp ha').1 = mA :=
        argMaxOn_congr_eq hL' hA _ hLp_L' (fun x hx ↦ hother x (hA_ne_pq x hx).1 (hA_ne_pq x hx).2)
      have hm'_Rp : argMaxOn L' (rightSub L' p) ((isDeg3_iff L' p).mp ha').2 = mB :=
        argMaxOn_congr_eq hL' hB _ hRp_L' (fun x hx ↦ hother x (hB_ne_pq x hx).1 (hB_ne_pq x hx).2)
      have hpair : cartPair L' p ha' = cartPair L p hp_L := by
        rw [cartPair_eq, cartPair_eq, hm_Rp, hm'_Lp, hm'_Rp,
          hother mA hmA_ne.1 hmA_ne.2, hother mB hmB_ne.1 hmB_ne.2]
      have hb := hInv p hp_L; rw [hLp] at hb
      have hm_Lp : argMaxOn L (leftSub L p) ((isDeg3_iff L p).mp hp_L).1 = mA := rfl
      rw [hpair, hL'p, stepDec_false_apply]
      rw [cartPair_eq, hm_Lp, hm_Rp] at hb ⊢
      by_cases hAB : L mA < L mB
      · simp only [hAB, ↓reduceIte] at hb ⊢
        rw [hother mA hmA_ne.1 hmA_ne.2, stepInc_false_apply]
        simp only [hmA_ne.1, hpne, ↓reduceIte]; omega
      · simp only [hAB, ↓reduceIte] at hb ⊢
        rw [hother mB hmB_ne.1 hmB_ne.2, stepInc_false_apply]
        simp only [hmB_ne.1, hpne, ↓reduceIte]; omega
    · by_cases haq : a = q
      · subst a
        have hR := ((isDeg3_iff L' q).mp ha').2; rw [hRq_L'] at hR; exact absurd hR hC
      · exact h_other_nodes false false Inc Dec hInv (fun _ ↦ rfl)
          (fun h ↦ absurd (Or.inl hA) h) a ha' hap haq
  · -- Case 4: `(A ≠ ∅, B = ∅, C ≠ ∅)`. Swap `Dec(p) ↔ Dec(q)`!
    refine ⟨false, true, fun Inc Dec hInv a ha' ↦ ?_⟩
    have hB_empty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    by_cases hap : a = p
    · subst a
      have hR := ((isDeg3_iff L' p).mp ha').2; rw [hRp_L'] at hR; exact absurd hR hB
    · by_cases haq : a = q
      · subst a
        have hp_L : isDeg3 L p := (isDeg3_iff L p).mpr ⟨hA, by rw [hRp_L]; exact ⟨q, by simp⟩⟩
        let mA := argMaxOn L A hA
        let mC := argMaxOn L C hC
        have hmA_ne := hA_ne_pq mA (argMaxOn_mem L hA)
        have hmC_ne := hC_ne_pq mC (argMaxOn_mem L hC)
        have hmA3 := hA_ge3 mA (argMaxOn_mem L hA)
        have hmC3 := hC_ge3 mC (argMaxOn_mem L hC)
        have hm_Rp : argMaxOn L (rightSub L p) ((isDeg3_iff L p).mp hp_L).2 = mC := by
          apply argMaxOn_eq_of_forall_le hL _
            (by rw [hRp_L]; exact Finset.mem_union_right _ (argMaxOn_mem L hC))
          intro x hx; rw [hRp_L, hB_empty, Finset.empty_union] at hx
          rcases Finset.mem_union.mp hx with hq' | hC'
          · rw [Finset.mem_singleton.mp hq', hLq]; omega
          · exact le_argMaxOn L hC hC'
        have hm'_Lq : argMaxOn L' (leftSub L' q) ((isDeg3_iff L' q).mp ha').1 = mA := by
          have hmA_mem : mA ∈ leftSub L' q := by
            rw [hLq_L']
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (argMaxOn_mem L hA))
          apply argMaxOn_eq_of_forall_le hL' _ hmA_mem
          intro x hx; rw [hLq_L', hB_empty, Finset.union_empty] at hx
          rw [hother mA hmA_ne.1 hmA_ne.2]
          rcases Finset.mem_union.mp hx with hA' | hp'
          · rw [hother x (hA_ne_pq x hA').1 (hA_ne_pq x hA').2]; exact le_argMaxOn L hA hA'
          · rw [Finset.mem_singleton.mp hp', hL'p]; omega
        have hm'_Rq : argMaxOn L' (rightSub L' q) ((isDeg3_iff L' q).mp ha').2 = mC :=
          argMaxOn_congr_eq hL' hC _ hRq_L'
            (fun x hx ↦ hother x (hC_ne_pq x hx).1 (hC_ne_pq x hx).2)
        have hpair : cartPair L' q ha' = cartPair L p hp_L := by
          rw [cartPair_eq, cartPair_eq, hm_Rp, hm'_Lq, hm'_Rq,
            hother mA hmA_ne.1 hmA_ne.2, hother mC hmC_ne.1 hmC_ne.2]
        have hb := hInv p hp_L; rw [hLp] at hb
        have hm_Lp : argMaxOn L (leftSub L p) ((isDeg3_iff L p).mp hp_L).1 = mA := rfl
        rw [hpair, hL'q, stepDec_true_apply Dec hpne]
        simp only [Ne.symm hpne, ↓reduceIte]
        rw [cartPair_eq, hm_Lp, hm_Rp] at hb ⊢
        by_cases hAC : L mA < L mC
        · simp only [hAC, ↓reduceIte] at hb ⊢
          rw [hother mA hmA_ne.1 hmA_ne.2, stepInc_false_apply]
          simp only [hmA_ne.1, ↓reduceIte]; exact hb
        · simp only [hAC, ↓reduceIte] at hb ⊢
          rw [hother mC hmC_ne.1 hmC_ne.2, stepInc_false_apply]
          simp only [hmC_ne.1, ↓reduceIte]; exact hb
      · exact h_other_nodes false true Inc Dec hInv (fun _ ↦ rfl)
          (fun h ↦ absurd (Or.inl hA) h) a ha' hap haq
  · -- Case 3: `(A ≠ ∅, B = ∅, C = ∅)`. Neither `p` nor `q` is deg-3 in `L'`.
    refine ⟨false, false, fun Inc Dec hInv a ha' ↦ ?_⟩
    by_cases hap : a = p
    · subst a; have hR := ((isDeg3_iff L' p).mp ha').2; rw [hRp_L'] at hR; exact absurd hR hB
    · by_cases haq : a = q
      · subst a; have hR := ((isDeg3_iff L' q).mp ha').2; rw [hRq_L'] at hR; exact absurd hR hC
      · exact h_other_nodes false false Inc Dec hInv (fun _ ↦ rfl)
          (fun h ↦ absurd (Or.inl hA) h) a ha' hap haq
  · -- Case 6: `(A = ∅, B ≠ ∅, C ≠ ∅)`.
    refine ⟨false, false, fun Inc Dec hInv a ha' ↦ ?_⟩
    have hA_empty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    by_cases hap : a = p
    · subst a; have hL1 := ((isDeg3_iff L' p).mp ha').1; rw [hLp_L'] at hL1; exact absurd hL1 hA
    · by_cases haq : a = q
      · subst a
        have hq_L : isDeg3 L q := (isDeg3_iff L q).mpr ⟨by rw [hLq_L]; exact hB, hC⟩
        let mB := argMaxOn L B hB
        let mC := argMaxOn L C hC
        have hmB_ne := hB_ne_pq mB (argMaxOn_mem L hB)
        have hmC_ne := hC_ne_pq mC (argMaxOn_mem L hC)
        have hmB3 := hB_ge3 mB (argMaxOn_mem L hB)
        have hm_Lq : argMaxOn L (leftSub L q) ((isDeg3_iff L q).mp hq_L).1 = mB := by
          apply argMaxOn_eq_of_forall_le hL _ (by rw [hLq_L]; exact argMaxOn_mem L hB)
          intro x hx; rw [hLq_L] at hx; exact le_argMaxOn L hB hx
        have hm'_Lq : argMaxOn L' (leftSub L' q) ((isDeg3_iff L' q).mp ha').1 = mB := by
          apply argMaxOn_eq_of_forall_le hL' _
            (by rw [hLq_L']; exact Finset.mem_union_right _ (argMaxOn_mem L hB))
          intro x hx; rw [hLq_L', hA_empty, Finset.empty_union] at hx
          rw [hother mB hmB_ne.1 hmB_ne.2]
          rcases Finset.mem_union.mp hx with hp' | hB'
          · rw [Finset.mem_singleton.mp hp', hL'p]; omega
          · rw [hother x (hB_ne_pq x hB').1 (hB_ne_pq x hB').2]; exact le_argMaxOn L hB hB'
        have hm'_Rq : argMaxOn L' (rightSub L' q) ((isDeg3_iff L' q).mp ha').2 = mC :=
          argMaxOn_congr_eq hL' hC _ hRq_L'
            (fun x hx ↦ hother x (hC_ne_pq x hx).1 (hC_ne_pq x hx).2)
        have hpair : cartPair L' q ha' = cartPair L q hq_L := by
          rw [cartPair_eq, cartPair_eq, hm_Lq, hm'_Lq, hm'_Rq,
            hother mB hmB_ne.1 hmB_ne.2, hother mC hmC_ne.1 hmC_ne.2]
        have hb := hInv q hq_L; rw [hLq] at hb
        have hm_Rq : argMaxOn L (rightSub L q) ((isDeg3_iff L q).mp hq_L).2 = mC := rfl
        rw [hpair, hL'q, stepDec_false_apply]
        rw [cartPair_eq, hm_Lq, hm_Rq] at hb ⊢
        by_cases hBC : L mB < L mC
        · simp only [hBC, ↓reduceIte] at hb ⊢
          rw [hother mB hmB_ne.1 hmB_ne.2, stepInc_false_apply]
          simp only [hmB_ne.1, ↓reduceIte]; omega
        · simp only [hBC, ↓reduceIte] at hb ⊢
          rw [hother mC hmC_ne.1 hmC_ne.2, stepInc_false_apply]
          simp only [hmC_ne.1, ↓reduceIte]; omega
      · exact h_other_nodes false false Inc Dec hInv (fun _ ↦ rfl)
          (fun h ↦ absurd (Or.inr (Or.inl hB)) h) a ha' hap haq
  · -- Case 5: `(A = ∅, B ≠ ∅, C = ∅)`. Neither `p` nor `q` is deg-3 in `L'`.
    refine ⟨false, false, fun Inc Dec hInv a ha' ↦ ?_⟩
    by_cases hap : a = p
    · subst a; have hL1 := ((isDeg3_iff L' p).mp ha').1; rw [hLp_L'] at hL1; exact absurd hL1 hA
    · by_cases haq : a = q
      · subst a; have hR := ((isDeg3_iff L' q).mp ha').2; rw [hRq_L'] at hR; exact absurd hR hC
      · exact h_other_nodes false false Inc Dec hInv (fun _ ↦ rfl)
          (fun h ↦ absurd (Or.inr (Or.inl hB)) h) a ha' hap haq
  · -- Case 2: `(A = ∅, B = ∅, C ≠ ∅)`. New pair `(q, p)` has gap `1`.
    refine ⟨false, false, fun Inc Dec hInv a ha' ↦ ?_⟩
    have hA_empty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hB_empty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    by_cases hap : a = p
    · subst a; have hL1 := ((isDeg3_iff L' p).mp ha').1; rw [hLp_L'] at hL1; exact absurd hL1 hA
    · by_cases haq : a = q
      · subst a
        have hLq_sing : leftSub L' q = {p} := by rw [hLq_L', hA_empty, hB_empty]; simp
        have hm'_Lq : argMaxOn L' (leftSub L' q) ((isDeg3_iff L' q).mp ha').1 = p := by
          have hm : argMaxOn L' (leftSub L' q) ((isDeg3_iff L' q).mp ha').1 ∈ ({p} : Finset _) :=
            hLq_sing ▸ argMaxOn_mem L' ((isDeg3_iff L' q).mp ha').1
          exact Finset.mem_singleton.mp hm
        have hm'_Rq_3 :
            v + 3 ≤ L' (argMaxOn L' (rightSub L' q) ((isDeg3_iff L' q).mp ha').2) := by
          have hm : argMaxOn L' (rightSub L' q) ((isDeg3_iff L' q).mp ha').2 ∈ C :=
            hRq_L' ▸ argMaxOn_mem L' ((isDeg3_iff L' q).mp ha').2
          rw [hother _ (hC_ne_pq _ hm).1 (hC_ne_pq _ hm).2]; exact hC_ge3 _ hm
        have hpair : cartPair L' q ha' = p := by
          rw [cartPair_eq, hm'_Lq, hL'p]
          have : v + 2 < L' (argMaxOn L' (rightSub L' q) ((isDeg3_iff L' q).mp ha').2) := by omega
          simp [this]
        rw [hpair, hL'p, hL'q, stepInc_false_apply, stepDec_false_apply]
        simp only [↓reduceIte]; omega
      · exact h_other_nodes false false Inc Dec hInv (fun _ ↦ rfl)
          (fun h ↦ absurd (Or.inr (Or.inr hC)) h) a ha' hap haq
  · -- Case 1: `(A = ∅, B = ∅, C = ∅)`. Swap `Inc(p) ↔ Inc(q)`!
    refine ⟨true, false, fun Inc Dec hInv a ha' ↦ ?_⟩
    by_cases hap : a = p
    · subst a; have hL1 := ((isDeg3_iff L' p).mp ha').1; rw [hLp_L'] at hL1; exact absurd hL1 hA
    · by_cases haq : a = q
      · subst a; have hR := ((isDeg3_iff L' q).mp ha').2; rw [hRq_L'] at hR; exact absurd hR hC
      · exact h_other_nodes true false Inc Dec hInv
          (fun h ↦ by rcases h with h | h | h <;> tauto)
          (fun _ ↦ rfl) a ha' hap haq

/-- Unified `eq` case for arbitrary `p ≠ q` via left-right reversal symmetry (`cartPair_rev`). -/
theorem eq_case_general {m : ℕ} {L L' : Fin m → ℕ} {v : ℕ} {p q : Fin m}
    (hL : Function.Injective L) (hL' : Function.Injective L') (hpq : p ≠ q)
    (hLp : L p = v + 1) (hLq : L q = v + 2)
    (hL'p : L' p = v + 2) (hL'q : L' q = v + 1)
    (hother : ∀ x, x ≠ p → x ≠ q → L' x = L x) :
    ∃ (swapInc swapDec : Bool), ∀ (Inc Dec : Fin m → ℕ),
      (∀ a (ha : isDeg3 L a), L (cartPair L a ha) - L a ≤ Inc (cartPair L a ha) + Dec a) →
      (∀ a (ha' : isDeg3 L' a), L' (cartPair L' a ha') - L' a ≤
        stepInc Inc p q swapInc (cartPair L' a ha') + stepDec Dec p q swapDec a) := by
  have hlt_case : ∀ {M M' : Fin m → ℕ} {a b : Fin m},
      Function.Injective M → Function.Injective M' → a < b →
      M a = v + 1 → M b = v + 2 → M' a = v + 2 → M' b = v + 1 →
      (∀ x, x ≠ a → x ≠ b → M' x = M x) →
      ∃ (swapInc swapDec : Bool), ∀ (Inc Dec : Fin m → ℕ),
        (∀ x (hx : isDeg3 M x), M (cartPair M x hx) - M x ≤ Inc (cartPair M x hx) + Dec x) →
        (∀ x (hx' : isDeg3 M' x), M' (cartPair M' x hx') - M' x ≤
          stepInc Inc a b swapInc (cartPair M' x hx') + stepDec Dec a b swapDec x) := by
    intro M M' a b hM hM' hab hMa hMb hM'a hM'b hoth
    by_cases hbar : ∃ z : Fin m, a < z ∧ z < b ∧ M z ≤ v
    · exact eq_case_lt_barrier hM hM' hab hMa hMb hM'a hM'b hoth hbar
    · push Not at hbar
      refine eq_case_lt_no_barrier hM hM' hab hMa hMb hM'a hM'b hoth fun z hz1 hz2 ↦ ?_
      have hza : z ≠ a := ne_of_gt hz1
      have hzb : z ≠ b := ne_of_lt hz2
      have h1 : M z ≠ v + 1 := fun h ↦ hza (hM (h.trans hMa.symm))
      have h2 : M z ≠ v + 2 := fun h ↦ hzb (hM (h.trans hMb.symm))
      have h3 := hbar z hz1 hz2
      omega
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact hlt_case hL hL' hlt hLp hLq hL'p hL'q hother
  · let Lr : Fin m → ℕ := fun i ↦ L i.rev
    let L'r : Fin m → ℕ := fun i ↦ L' i.rev
    have hLr : Function.Injective Lr := fun x y h ↦ Fin.rev_injective (hL h)
    have hL'r : Function.Injective L'r := fun x y h ↦ Fin.rev_injective (hL' h)
    have hrev_lt : p.rev < q.rev := Fin.rev_lt_rev.mpr hgt
    obtain ⟨si, sd, hspec⟩ := hlt_case hLr hL'r hrev_lt (by simp [Lr, hLp]) (by simp [Lr, hLq])
      (by simp [L'r, hL'p]) (by simp [L'r, hL'q])
      (fun x hxp hxq ↦ hother x.rev (fun h ↦ hxp (by rw [← Fin.rev_rev x, h]))
        (fun h ↦ hxq (by rw [← Fin.rev_rev x, h])))
    refine ⟨si, sd, fun Inc Dec hInv a ha' ↦ ?_⟩
    have hInv_r : ∀ x (hx : isDeg3 Lr x),
        Lr (cartPair Lr x hx) - Lr x ≤ Inc (cartPair Lr x hx).rev + Dec x.rev := by
      intro x hx
      have hpair := cartPair_rev hL x hx
      have hx' := (isDeg3_rev_iff L x).mp hx
      have hb := hInv x.rev hx'
      simpa [Lr, hpair, Fin.rev_rev] using hb
    have har' : isDeg3 L'r a.rev := (isDeg3_rev_iff L' a.rev).mpr (by simpa using ha')
    have hres := hspec (fun i ↦ Inc i.rev) (fun i ↦ Dec i.rev) hInv_r a.rev har'
    have hpair' := cartPair_rev hL' a.rev har'
    have hstep_inc : ∀ y : Fin m,
        stepInc (fun i ↦ Inc i.rev) p.rev q.rev si y.rev = stepInc Inc p q si y := by
      intro y
      cases si
      · rw [stepInc_false_apply, stepInc_false_apply]
        by_cases hyp : y = p <;> simp [hyp, Fin.rev_eq_iff]
      · rw [stepInc_true_apply _ (ne_of_lt hrev_lt), stepInc_true_apply _ hpq]
        by_cases hyp : y = p
        · subst y; simp
        · by_cases hyq : y = q
          · subst y; simp [Ne.symm hpq, Fin.rev_eq_iff]
          · have h1 : y.rev ≠ p.rev := fun h ↦ hyp (Fin.rev_injective h)
            have h2 : y.rev ≠ q.rev := fun h ↦ hyq (Fin.rev_injective h)
            simp [hyp, hyq, h1, h2]
    have hstep_dec : ∀ y : Fin m,
        stepDec (fun i ↦ Dec i.rev) p.rev q.rev sd y.rev = stepDec Dec p q sd y := by
      intro y
      cases sd
      · rw [stepDec_false_apply, stepDec_false_apply]
        by_cases hyq : y = q <;> simp [hyq, Fin.rev_eq_iff]
      · rw [stepDec_true_apply _ (ne_of_lt hrev_lt), stepDec_true_apply _ hpq]
        by_cases hyp : y = p
        · subst y; simp
        · by_cases hyq : y = q
          · subst y; simp [Ne.symm hpq, Fin.rev_eq_iff]
          · have h1 : y.rev ≠ p.rev := fun h ↦ hyp (Fin.rev_injective h)
            have h2 : y.rev ≠ q.rev := fun h ↦ hyq (Fin.rev_injective h)
            simp [hyp, hyq, h1, h2]
    have hcp_idx : ∀ {x y : Fin m} (hxy : x = y) (hx : isDeg3 L' x) (hy : isDeg3 L' y),
        cartPair L' x hx = cartPair L' y hy := fun hxy _ _ ↦ by subst hxy; rfl
    have hcart_rev : cartPair L'r a.rev har' = (cartPair L' a ha').rev := by
      rw [hpair', hcp_idx (Fin.rev_rev a) _ ha']
    have hL'_eq : L'r (cartPair L'r a.rev har') - L'r a.rev = L' (cartPair L' a ha') - L' a := by
      rw [hcart_rev]
      dsimp only [L'r]
      rw [Fin.rev_rev, Fin.rev_rev]
    rw [hL'_eq, hcart_rev, hstep_inc, hstep_dec] at hres
    exact hres


end Papers.arxiv_1805_03350
