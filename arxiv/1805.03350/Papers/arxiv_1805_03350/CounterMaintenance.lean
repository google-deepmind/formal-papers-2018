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

public import Papers.arxiv_1805_03350.CounterEqCase
public import Papers.arxiv_1805_03350.CounterHopCase
public import Papers.arxiv_1805_03350.FrozenTransition
public import Papers.arxiv_1805_03350.BallsAndBins

/-!
# Counter Maintenance Strategy and Lemma 8 (`incdeccounterlemma`)

This module proves **Lemma 8** (`incdeccounterlemma`, Appendix B of
`main.tex`, `arXiv:1805.03350`) and connects the resulting adaptive
counter process to `adaptiveCount` and `ballsBinsProb` in `BallsAndBins.lean`.

## Main definitions

* `Papers.arxiv_1805_03350.roundHitInc`, `roundHitDec`, `roundPermInc`, `roundPermDec`:
  adaptive forbidden-bin injections and post-step transpositions along an insertion-sort round.
* `Papers.arxiv_1805_03350.roundIncCount`, `roundDecCount`: `Inc` and `Dec` counter vectors.

## Main results

* `exists_counter_swaps_of_frozenTransition`: single-step maintenance of **Invariant 2** across
  all three cases of `FrozenTransition`.
* `roundCount_invariant2`, `exists_counter_maintenance_strategy`: **Lemma 8**
  (`incdeccounterlemma`) maintaining **Invariant 2** and **Invariant 1** throughout a round.
* `badInvCount_round_tail_prob`: tail bound on `max_{k ≤ m} B_k` via `ballsBinsProb`.
-/

public section

namespace Papers.arxiv_1805_03350

/-! ### Bridging `extVal` and `FrozenTransition` to Single-Step `Invariant2` Maintenance -/

private lemma relativePerm_apply_eq_rank {n : ℕ} (l l' : Equiv.Perm (Fin n)) (k : Fin n) :
    (relativePerm l l' k).val = (l'.symm (l k)).val := by
  rw [relativePerm_apply]

/-- Core single-step maintenance theorem (**Lemma 8** single-step engine):
for any `FrozenTransition` induced by a random swap `r`, there exist booleans `(swapInc, swapDec)`
(depending only on `(l, l_next, l', r)`, independent of `(Inc, Dec)`) such that incrementing
`Inc(u)` and `Dec(w)` and optionally swapping `(u, w)` preserves **Invariant 2**. -/
theorem exists_counter_swaps_of_frozenTransition {n : ℕ}
    {l l_next l' : Equiv.Perm (Fin n)} {r : Fin (n - 1)}
    (htr : FrozenTransition (fun x ↦ (l'.symm x).val) r.val
      (l' ⟨r.val, by omega⟩) (l' ⟨r.val + 1, by omega⟩)
      (List.ofFn l) (List.ofFn l_next)) :
    ∃ (swapInc swapDec : Bool), ∀ Inc Dec : Fin n → ℕ,
      Invariant2 l l' Inc Dec →
      Invariant2 l_next (l' * adjSwap r)
        (stepInc Inc (l' ⟨r.val, by omega⟩) (l' ⟨r.val + 1, by omega⟩) swapInc)
        (stepDec Dec (l' ⟨r.val, by omega⟩) (l' ⟨r.val + 1, by omega⟩) swapDec) := by
  set u : Fin n := l' ⟨r.val, by omega⟩
  set w : Fin n := l' ⟨r.val + 1, by omega⟩
  set l'' : Equiv.Perm (Fin n) := l' * adjSwap r
  have huw : u ≠ w := fun h ↦ by
    have := congrArg Fin.val (l'.injective h); dsimp only at this; omega
  have hrank_u : (l'.symm u).val = r.val := by simp [u]
  have hrank_w : (l'.symm w).val = r.val + 1 := by simp [w]
  have hrank'_eq : ∀ x : Fin n, (l''.symm x).val = (adjSwap r (l'.symm x)).val := fun x ↦
    congrArg Fin.val (mul_adjSwap_symm_apply l' r x)
  have hrank'_u : (l''.symm u).val = r.val + 1 := by
    rw [hrank'_eq]; simp [u, InsState.adjSwap_apply_left]
  have hrank'_w : (l''.symm w).val = r.val := by
    rw [hrank'_eq]; simp [w, InsState.adjSwap_apply_right]
  have hrank'_other : ∀ x : Fin n, x ≠ u → x ≠ w → (l''.symm x).val = (l'.symm x).val := by
    intro x hxu hxw
    rw [hrank'_eq]
    have h1 : (l'.symm x).val ≠ r.val := fun hv ↦ hxu (by
      have : l'.symm x = ⟨r.val, by omega⟩ := Fin.ext hv
      simpa [u] using congrArg l' this)
    have h2 : (l'.symm x).val ≠ r.val + 1 := fun hv ↦ hxw (by
      have : l'.symm x = ⟨r.val + 1, by omega⟩ := Fin.ext hv
      simpa [w] using congrArg l' this)
    rw [InsState.adjSwap_apply_of_ne r h1 h2]
  set σ := relativePerm l l'
  set σ' := relativePerm l_next l''
  set L := extVal σ
  set L' := extVal σ'
  -- Helper to lift an item function `f : Fin n → ℕ` to `Fin (n + 2) → ℕ` via permutation `π`.
  let liftF : Equiv.Perm (Fin n) → (Fin n → ℕ) → Fin (n + 2) → ℕ := fun π f x ↦
    if h : 1 ≤ x.val ∧ x.val ≤ n then f (π ⟨x.val - 1, by omega⟩) else 0
  have hlift_mid : ∀ (π : Equiv.Perm (Fin n)) (f : Fin n → ℕ) (k : Fin n),
      liftF π f (toExtIdx k) = f (π k) := by
    intro π f k
    have h : 1 ≤ (toExtIdx k).val ∧ (toExtIdx k).val ≤ n := by rw [toExtIdx_val]; omega
    dsimp only [liftF]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    have hval : (⟨(toExtIdx k).val - 1, by omega⟩ : Fin n) = k :=
      Fin.ext (by simp [toExtIdx_val])
    exact congrArg (fun x ↦ f (π x)) hval
  have hInv_to_ext : ∀ (Inc Dec : Fin n → ℕ), Invariant2 l l' Inc Dec →
      ∀ a (ha : isDeg3 L a), L (cartPair L a ha) - L a ≤
        liftF l Inc (cartPair L a ha) + liftF l Dec a := by
    intro Inc Dec hInv a ha
    have hab := isDeg3_extVal_bounds σ ha
    let k : Fin n := ⟨a.val - 1, by omega⟩
    have ha_eq : a = toExtIdx k := Fin.ext (by rw [toExtIdx_val]; dsimp [k]; omega)
    have h_eq : ∀ {a₁ a₂ : Fin (n + 2)} (h : a₁ = a₂) (h1 : isDeg3 L a₁) (h2 : isDeg3 L a₂),
        L (cartPair L a₁ h1) - L a₁ ≤ liftF l Inc (cartPair L a₁ h1) + liftF l Dec a₁ ↔
        L (cartPair L a₂ h2) - L a₂ ≤ liftF l Inc (cartPair L a₂ h2) + liftF l Dec a₂ := by
      intro a₁ a₂ h _ _; subst h; rfl
    have hk : isDeg3At σ k := (isDeg3At_iff σ k).mpr (by rwa [← ha_eq])
    have hk_ext : isDeg3 L (toExtIdx k) := (isDeg3At_iff σ k).mp hk
    rw [h_eq ha_eq ha hk_ext]
    have hb := (invariant2_iff l l' Inc Dec).mp hInv k hk
    have hcp := toExtIdx_cartPairFin σ k hk
    dsimp only [L]
    rw [← hcp, extVal_mid, extVal_mid, hlift_mid, hlift_mid]
    dsimp only [σ] at hb ⊢
    omega
  generalize hl_eq : List.ofFn l = xs at htr
  generalize hl'_eq : List.ofFn l_next = ys at htr
  cases htr with
  | eq =>
    -- Case 1: `List.ofFn l_next = List.ofFn l`, hence `l_next = l`.
    have hl_same : l_next = l := by
      have hlist : List.ofFn l = List.ofFn l_next := hl_eq.trans hl'_eq.symm
      apply Equiv.ext; intro k
      have := congrArg (fun zs ↦ zs[k.val]?) hlist
      simpa using this.symm
    subst l_next
    let p : Fin (n + 2) := toExtIdx (l.symm u)
    let q : Fin (n + 2) := toExtIdx (l.symm w)
    have hpq : p ≠ q := fun h ↦ huw (l.symm.injective (toExtIdx_injective h))
    have hLp : L p = r.val + 1 := by
      simp only [L, p, extVal_mid, σ, relativePerm_apply, Equiv.apply_symm_apply, hrank_u]
    have hLq : L q = r.val + 2 := by
      simp only [L, q, extVal_mid, σ, relativePerm_apply, Equiv.apply_symm_apply, hrank_w]
    have hL'p : L' p = r.val + 2 := by
      simp only [L', p, extVal_mid, σ', relativePerm_apply, Equiv.apply_symm_apply, hrank'_u]
    have hL'q : L' q = r.val + 1 := by
      simp only [L', q, extVal_mid, σ', relativePerm_apply, Equiv.apply_symm_apply, hrank'_w]
    have hother : ∀ x : Fin (n + 2), x ≠ p → x ≠ q → L' x = L x := by
      intro x hxp hxq
      by_cases hx0 : x.val = 0
      · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0]
        dsimp only [L, L']; rw [extVal_zero, extVal_zero]
      · by_cases hx1 : x.val ≤ n
        · let k : Fin n := ⟨x.val - 1, by omega⟩
          have hxe : x = toExtIdx k := Fin.ext (by simp [toExtIdx_val, k]; omega)
          rw [hxe]; dsimp only [L, L']; rw [extVal_mid, extVal_mid]
          have h1 : l k ≠ u := fun h ↦ hxp (by rw [hxe]; exact congrArg toExtIdx (by simp [← h]))
          have h2 : l k ≠ w := fun h ↦ hxq (by rw [hxe]; exact congrArg toExtIdx (by simp [← h]))
          simp only [σ, σ', relativePerm_apply, hrank'_other (l k) h1 h2]
        · rw [show x = ⟨n + 1, by omega⟩ from Fin.ext (by have := x.isLt; dsimp; omega)]
          dsimp only [L, L']; rw [extVal_last, extVal_last]
    obtain ⟨si, sd, hspec⟩ := eq_case_general (extVal_injective σ) (extVal_injective σ') hpq
      hLp hLq hL'p hL'q hother
    refine ⟨si, sd, fun Inc Dec hInv ↦ (invariant2_iff _ _ _ _).mpr fun k hk' ↦ ?_⟩
    have hk'_ext : isDeg3 L' (toExtIdx k) := (isDeg3At_iff σ' k).mp hk'
    have hres := hspec (liftF l Inc) (liftF l Dec) (hInv_to_ext Inc Dec hInv) (toExtIdx k) hk'_ext
    have hcp := toExtIdx_cartPairFin σ' k hk'
    rw [← hcp, extVal_mid, extVal_mid] at hres
    have hlift_inc : ∀ j : Fin n,
        stepInc (liftF l Inc) p q si (toExtIdx j) = stepInc Inc u w si (l j) := by
      intro j
      cases si
      · rw [stepInc_false_apply, stepInc_false_apply, hlift_mid, hlift_mid]
        have hiff : toExtIdx j = p ↔ l j = u := by
          simp only [p, toExtIdx_injective.eq_iff, Equiv.eq_symm_apply]
        by_cases h : l j = u
        · simp [h, hiff.mpr h]
        · simp [h, mt hiff.mp h]
      · rw [stepInc_true_apply _ hpq, stepInc_true_apply _ huw, hlift_mid, hlift_mid, hlift_mid]
        have hiff1 : toExtIdx j = p ↔ l j = u := by
          simp only [p, toExtIdx_injective.eq_iff, Equiv.eq_symm_apply]
        have hiff2 : toExtIdx j = q ↔ l j = w := by
          simp only [q, toExtIdx_injective.eq_iff, Equiv.eq_symm_apply]
        by_cases h1 : l j = u
        · simp [h1, hiff1.mpr h1]
        · by_cases h2 : l j = w
          · simp [h2, hiff2.mpr h2, Ne.symm hpq, Ne.symm huw]
          · simp [h1, h2, mt hiff1.mp h1, mt hiff2.mp h2]
    have hlift_dec : ∀ j : Fin n,
        stepDec (liftF l Dec) p q sd (toExtIdx j) = stepDec Dec u w sd (l j) := by
      intro j
      cases sd
      · rw [stepDec_false_apply, stepDec_false_apply, hlift_mid, hlift_mid]
        have hiff : toExtIdx j = q ↔ l j = w := by
          simp only [q, toExtIdx_injective.eq_iff, Equiv.eq_symm_apply]
        by_cases h : l j = w
        · simp [h, hiff.mpr h]
        · simp [h, mt hiff.mp h]
      · rw [stepDec_true_apply _ hpq, stepDec_true_apply _ huw, hlift_mid, hlift_mid, hlift_mid]
        have hiff1 : toExtIdx j = p ↔ l j = u := by
          simp only [p, toExtIdx_injective.eq_iff, Equiv.eq_symm_apply]
        have hiff2 : toExtIdx j = q ↔ l j = w := by
          simp only [q, toExtIdx_injective.eq_iff, Equiv.eq_symm_apply]
        by_cases h1 : l j = u
        · simp [h1, hiff1.mpr h1]
        · by_cases h2 : l j = w
          · simp [h2, hiff2.mpr h2, Ne.symm hpq, Ne.symm huw]
          · simp [h1, h2, mt hiff1.mp h1, mt hiff2.mp h2]
    rw [hlift_inc, hlift_dec] at hres
    dsimp only [σ'] at hres ⊢
    omega
  | forwardHop pre B suf hB hpre =>
    have hlen : pre.length + B.length + 2 + suf.length = n := by
      have h := congrArg List.length hl_eq
      simp only [List.length_ofFn, List.length_append, List.length_singleton] at h; omega
    let k₀ : ℕ := pre.length + 1
    let b : ℕ := B.length
    have hk₀ : 1 ≤ k₀ := by omega
    have hs0 : k₀ + b + 2 < n + 2 := by omega
    let φ := openToClosedEquiv (n + 2) k₀ b (by omega)
    let x₁ : Fin (n + 2) := ⟨k₀, by omega⟩
    let y₁ : Fin (n + 2) := ⟨k₀ + b + 1, by omega⟩
    let x₂ : Fin (n + 2) := ⟨k₀ + b, by omega⟩
    let y₂ : Fin (n + 2) := ⟨k₀ + b + 1, by omega⟩
    let s₀ : Fin (n + 2) := ⟨k₀ + b + 2, hs0⟩
    -- Compute item correspondence between `l` and `l_next`.
    have hl_item : ∀ j : Fin n, l j =
        (pre ++ [u] ++ B ++ [w] ++ suf)[j.val]'(by simp; omega) := fun j ↦ by
      have h := congrArg (fun ys ↦ ys[j.val]?) hl_eq
      rw [List.getElem?_ofFn] at h
      simp only [j.isLt, ↓reduceDIte] at h
      rw [List.getElem?_eq_getElem (by simp; omega), Option.some.injEq] at h
      exact h
    have hl'_item : ∀ j : Fin n, l_next j =
        (pre ++ B ++ [w, u] ++ suf)[j.val]'(by simp; omega) := fun j ↦ by
      have h := congrArg (fun ys ↦ ys[j.val]?) hl'_eq
      rw [List.getElem?_ofFn] at h
      simp only [j.isLt, ↓reduceDIte] at h
      rw [List.getElem?_eq_getElem (by simp; omega), Option.some.injEq] at h
      exact h
    have hl_x₁ : l ⟨pre.length, by omega⟩ = u := by
      rw [hl_item]; simp [List.append_assoc]
    have hl_y₁ : l ⟨pre.length + b + 1, by omega⟩ = w := by
      rw [hl_item]
      have hrew : pre ++ [u] ++ B ++ [w] ++ suf = (pre ++ [u] ++ B) ++ ([w] ++ suf) := by
        simp [List.append_assoc]
      simp only [hrew]
      rw [List.getElem_append_right (by simp [b]; omega)]
      have hsub : pre.length + b + 1 - (pre ++ [u] ++ B).length = 0 := by simp [b]
      simp only [hsub, List.cons_append, List.nil_append, List.getElem_cons_zero]
    have hl'_x₂ : l_next ⟨pre.length + b, by omega⟩ = w := by
      rw [hl'_item]
      have hrew : pre ++ B ++ [w, u] ++ suf = (pre ++ B) ++ (w :: u :: suf) := by
        simp [List.append_assoc]
      simp only [hrew]
      rw [List.getElem_append_right (by simp [b])]
      simp [b]
    have hl'_y₂ : l_next ⟨pre.length + b + 1, by omega⟩ = u := by
      rw [hl'_item]
      have hrew : pre ++ B ++ [w, u] ++ suf = (pre ++ B) ++ (w :: u :: suf) := by
        simp [List.append_assoc]
      simp only [hrew]
      rw [List.getElem_append_right (by simp [b])]
      have hsub : pre.length + b + 1 - (pre ++ B).length = 1 := by simp [b]
      simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
    have hl_same_item : ∀ (i : Fin (n + 2)), (hi1 : 1 ≤ i.val) → (hin : i.val ≤ n) →
        (hix : i ≠ x₁) → (hiy : i ≠ y₁) →
        1 ≤ (φ i).val ∧ (φ i).val ≤ n ∧
        l_next ⟨(φ i).val - 1, by
          dsimp only [φ]
          by_cases h1 : i.val < k₀
          · rw [openToClosedEquiv_of_lt _ h1]; omega
          · by_cases h2 : i.val = k₀
            · exact absurd (Fin.ext (by dsimp [x₁]; exact h2)) hix
            · by_cases h3 : i.val ≤ k₀ + b
              · rw [openToClosedEquiv_mid _ (by omega) h3]; omega
              · rw [openToClosedEquiv_of_gt _ (by omega)]; omega⟩ = l ⟨i.val - 1, by omega⟩ := by
      intro i hi1 hin hix hiy
      by_cases h1 : i.val < k₀
      · have hφi : φ i = i := openToClosedEquiv_of_lt _ h1
        refine ⟨by rw [hφi]; omega, by rw [hφi]; omega, ?_⟩
        rw [hl_item, hl'_item]
        have hltp : i.val - 1 < pre.length := by omega
        have hrew1 : pre ++ [u] ++ B ++ [w] ++ suf = pre ++ ([u] ++ B ++ [w] ++ suf) := by
          simp [List.append_assoc]
        have hrew2 : pre ++ B ++ [w, u] ++ suf = pre ++ (B ++ [w, u] ++ suf) := by
          simp [List.append_assoc]
        simp only [hφi, hrew1, hrew2]
        rw [List.getElem_append_left hltp, List.getElem_append_left hltp]
      · by_cases h2 : i.val = k₀
        · exact absurd (Fin.ext (by dsimp [x₁]; exact h2)) hix
        · by_cases h3 : i.val ≤ k₀ + b
          · have hφi : (φ i).val = i.val - 1 := openToClosedEquiv_mid _ (by omega) h3
            refine ⟨by omega, by omega, ?_⟩
            rw [hl_item, hl'_item]
            dsimp only [k₀, b] at h1 h2 h3
            have hrew1 : pre ++ [u] ++ B ++ [w] ++ suf = (pre ++ [u]) ++ (B ++ ([w] ++ suf)) := by
              simp [List.append_assoc]
            have hrew2 : pre ++ B ++ [w, u] ++ suf = pre ++ (B ++ ([w, u] ++ suf)) := by
              simp [List.append_assoc]
            simp only [hφi, hrew1, hrew2]
            conv_lhs =>
              rw [List.getElem_append_right (by omega),
                List.getElem_append_left (by omega)]
            conv_rhs =>
              rw [List.getElem_append_right (by simp; omega),
                List.getElem_append_left (by simp; omega)]
            congr 1; simp; omega
          · have hφi : φ i = i := openToClosedEquiv_of_gt _ (by omega)
            have hgt : k₀ + b + 2 ≤ i.val := by
              have : i.val ≠ k₀ + b + 1 := fun hv ↦ hiy (Fin.ext (by dsimp [y₁]; exact hv)); omega
            refine ⟨by rw [hφi]; omega, by rw [hφi]; omega, ?_⟩
            rw [hl_item, hl'_item]
            simp only [hφi]
            rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            congr 1; simp
    -- Check all hypotheses of `open_closed_cartPair_structure`.
    have hL_pre : L ⟨k₀ - 1, by omega⟩ ≤ r.val := by
      by_cases hp0 : pre.length = 0
      · have heq : (⟨k₀ - 1, by omega⟩ : Fin (n + 2)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp [k₀]; omega)
        rw [heq]; dsimp only [L]; rw [extVal_zero]; omega
      · have heq : (⟨k₀ - 1, by omega⟩ : Fin (n + 2)) = toExtIdx ⟨pre.length - 1, by omega⟩ :=
          Fin.ext (by simp [toExtIdx_val, k₀]; omega)
        rw [heq]; simp only [L, extVal_mid, σ, relativePerm_apply]
        have hlast : l ⟨pre.length - 1, by omega⟩ =
          pre.getLast (List.ne_nil_of_length_pos (by omega)) := by
          rw [hl_item]
          have hrew : pre ++ [u] ++ B ++ [w] ++ suf = pre ++ ([u] ++ B ++ [w] ++ suf) := by
            simp [List.append_assoc]
          simp only [hrew]
          rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
        rw [hlast]
        have := hpre (List.ne_nil_of_length_pos (by omega)); omega
    have hL_x₁ : L x₁ = r.val + 1 := by
      have hx : x₁ = toExtIdx ⟨pre.length, by omega⟩ := Fin.ext (by simp [x₁, toExtIdx_val, k₀])
      rw [hx]; simp only [L, extVal_mid, σ, relativePerm_apply, hl_x₁, hrank_u]
    have hL_y₁ : L y₁ = r.val + 2 := by
      have hy : y₁ = toExtIdx ⟨pre.length + b + 1, by omega⟩ :=
        Fin.ext (by simp [y₁, toExtIdx_val, k₀]; omega)
      rw [hy]; simp only [L, extVal_mid, σ, relativePerm_apply, hl_y₁, hrank_w]
    have hL_B : ∀ i : Fin (n + 2), k₀ < i.val → i.val ≤ k₀ + b → r.val + 3 ≤ L i := by
      intro i h1 h2
      have hi : i = toExtIdx ⟨i.val - 1, by omega⟩ := Fin.ext (by simp [toExtIdx_val]; omega)
      rw [hi]; simp only [L, extVal_mid, σ, relativePerm_apply]
      have hmem : l ⟨i.val - 1, by omega⟩ ∈ B := by
        rw [hl_item]
        have hrew : pre ++ [u] ++ B ++ [w] ++ suf = (pre ++ [u]) ++ (B ++ ([w] ++ suf)) := by
          simp [List.append_assoc]
        simp only [hrew]
        rw [List.getElem_append_right (by simp; omega),
          List.getElem_append_left (by simp; omega)]
        exact List.getElem_mem _
      have := hB _ hmem; omega
    have hL'_φ : ∀ i : Fin (n + 2), L' (φ i) = L i := by
      intro i
      by_cases hi0 : i.val = 0
      · have h1 : i = ⟨0, by omega⟩ := Fin.ext hi0
        have h2 : φ i = ⟨0, by omega⟩ := (openToClosedEquiv_of_lt _ (by omega)).trans h1
        rw [h2, h1]; dsimp only [L, L']; rw [extVal_zero, extVal_zero]
      · by_cases hin : i.val ≤ n
        · by_cases hix : i = x₁
          · rw [hix]
            have hφx : φ x₁ = toExtIdx ⟨pre.length + b, by omega⟩ := by
              dsimp only [φ]
              rw [openToClosedEquiv_eq _ (by rfl : x₁.val = k₀)]
              exact Fin.ext (by simp [toExtIdx_val, k₀]; omega)
            rw [hφx, hL_x₁]
            simp only [L', extVal_mid, σ', relativePerm_apply, hl'_x₂, hrank'_w]
          · by_cases hiy : i = y₁
            · rw [hiy]
              have hφy : φ y₁ = toExtIdx ⟨pre.length + b + 1, by omega⟩ := by
                dsimp only [φ]
                rw [openToClosedEquiv_of_gt _ (by dsimp [y₁]; omega)]
                exact Fin.ext (by simp [y₁, toExtIdx_val, k₀]; omega)
              rw [hφy, hL_y₁]
              simp only [L', extVal_mid, σ', relativePerm_apply, hl'_y₂, hrank'_u]
            · rcases hl_same_item i (by omega) hin hix hiy with ⟨hφ1, hφn, hitem⟩
              have hi_eq : i = toExtIdx ⟨i.val - 1, by omega⟩ :=
                Fin.ext (by simp [toExtIdx_val]; omega)
              have hφi_eq : φ i = toExtIdx ⟨(φ i).val - 1, by omega⟩ :=
                Fin.ext (by simp [toExtIdx_val]; omega)
              have hlu : l ⟨i.val - 1, by omega⟩ ≠ u := by
                intro heq; apply hix; apply Fin.ext
                have := l.injective (heq.trans hl_x₁.symm)
                have hv := congrArg Fin.val this; dsimp only at hv; simp [x₁, k₀]; omega
              have hlw : l ⟨i.val - 1, by omega⟩ ≠ w := by
                intro heq; apply hiy; apply Fin.ext
                have := l.injective (heq.trans hl_y₁.symm)
                have hv := congrArg Fin.val this; dsimp only at hv; simp [y₁, k₀]; omega
              conv_lhs => rw [hφi_eq]
              conv_rhs => rw [hi_eq]
              simp only [L, L', extVal_mid, σ, σ', relativePerm_apply]
              rw [hitem, hrank'_other _ hlu hlw]
        · have h1 : i = ⟨n + 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          have h2 : φ i = ⟨n + 1, by omega⟩ := (openToClosedEquiv_of_gt _ (by omega)).trans h1
          rw [h2, h1]; dsimp only [L, L']; rw [extVal_last, extVal_last]
    have hstruct :=
      open_closed_cartPair_structure hk₀ hs0 (extVal_injective σ) (extVal_injective σ')
      hL_pre hL_x₁ hL_y₁ hL_B hL'_φ
    rcases hstruct with ⟨h_ext, _, hnot_y₂, hdeg_y₁, hdeg_x₂, hpair_y₁, hpair_x₂_noS⟩
    have hcp'_congr : ∀ {a₁ a₂ : Fin (n + 2)} (h : a₁ = a₂)
        (h1 : isDeg3 L' a₁) (h2 : isDeg3 L' a₂),
        cartPair L' a₁ h1 = cartPair L' a₂ h2 := fun h _ _ ↦ by subst h; rfl
    by_cases hBS : 0 < b ∨ r.val + 3 ≤ L s₀
    · -- NO swap (`swapInc = false, swapDec = false`).
      refine ⟨false, false, fun Inc Dec hInv ↦ (invariant2_iff _ _ _ _).mpr fun k hk' ↦ ?_⟩
      let j : Fin (n + 2) := toExtIdx k
      have hj' : isDeg3 L' j := (isDeg3At_iff σ' k).mp hk'
      have hj_ne_y₂ : j ≠ y₂ := fun h ↦ hnot_y₂ (by change isDeg3 L' y₂; rwa [← h])
      by_cases hj_x₂ : j = x₂
      · -- `j = x₂` (item `w`).
        have hk_w : l_next k = w := by
          have hk_eq : k = ⟨pre.length + b, by omega⟩ :=
            Fin.ext (by
              have := congrArg Fin.val hj_x₂
              simp only [j, toExtIdx_val, x₂, k₀] at this; dsimp at this ⊢; omega)
          rw [hk_eq, hl'_x₂]
        have hx₂_deg : isDeg3 L' x₂ := by rw [← hj_x₂]; exact hj'
        by_cases hS : r.val + 3 ≤ L s₀
        · have hb0 : 0 < b := hdeg_x₂.mp hx₂_deg
          have hy₁ : isDeg3 L y₁ := hdeg_y₁.mpr ⟨hb0, hS⟩
          rcases hpair_y₁ hy₁ hx₂_deg with ⟨hne1, hne2, hcp_eq⟩
          have hcp_b : 1 ≤ (cartPair L y₁ hy₁).val ∧ (cartPair L y₁ hy₁).val ≤ n :=
            cartPair_extVal_bounds σ hy₁
          have hcp_same := hl_same_item (cartPair L y₁ hy₁) hcp_b.1 hcp_b.2 hne1 hne2
          have hP_item : l_next (cartPairFin σ' k hk') =
            l ⟨(cartPair L y₁ hy₁).val - 1, by omega⟩ := by
            have h1 : toExtIdx (cartPairFin σ' k hk') = φ (cartPair L y₁ hy₁) := by
              rw [toExtIdx_cartPairFin]
              change cartPair L' j hj' = φ (cartPair L y₁ hy₁)
              exact (hcp'_congr hj_x₂ hj' hx₂_deg).trans hcp_eq
            have hidx : cartPairFin σ' k hk' = ⟨(φ (cartPair L y₁ hy₁)).val - 1, by omega⟩ :=
              Fin.ext (by
                have := congrArg Fin.val h1; simp only [toExtIdx_val] at this; dsimp; omega)
            rw [hidx]; exact hcp_same.2.2
          have hP_ne_u : l ⟨(cartPair L y₁ hy₁).val - 1, by omega⟩ ≠ u := fun h ↦ hne1 (by
            apply Fin.ext
            have hv : (cartPair L y₁ hy₁).val - 1 = pre.length :=
              congrArg Fin.val (l.injective (h.trans hl_x₁.symm))
            change (cartPair L y₁ hy₁).val = k₀; omega)
          have hP_ne_w : l ⟨(cartPair L y₁ hy₁).val - 1, by omega⟩ ≠ w := fun h ↦ hne2 (by
            apply Fin.ext
            have hv : (cartPair L y₁ hy₁).val - 1 = pre.length + b + 1 :=
              congrArg Fin.val (l.injective (h.trans hl_y₁.symm))
            change (cartPair L y₁ hy₁).val = k₀ + b + 1; omega)
          have hy_ext : toExtIdx ⟨pre.length + b + 1, by omega⟩ = y₁ :=
            Fin.ext (by simp [toExtIdx_val, y₁, k₀]; omega)
          have hdeg_old : isDeg3At σ ⟨pre.length + b + 1, by omega⟩ := by
            rw [isDeg3At_iff, hy_ext]; exact hy₁
          have hb_old := (invariant2_iff _ _ _ _).mp hInv ⟨pre.length + b + 1, by omega⟩ hdeg_old
          have hcp_old : toExtIdx (cartPairFin σ ⟨pre.length + b + 1, by omega⟩ hdeg_old) =
              cartPair L y₁ hy₁ := by
            rw [toExtIdx_cartPairFin]
            congr 1
          have hP_old_eq : cartPairFin σ ⟨pre.length + b + 1, by omega⟩ hdeg_old =
              ⟨(cartPair L y₁ hy₁).val - 1, by omega⟩ :=
            Fin.ext (by
              have := congrArg Fin.val hcp_old; simp only [toExtIdx_val] at this; dsimp; omega)
          rw [hP_old_eq, hl_y₁, relativePerm_apply, relativePerm_apply, hl_y₁, hrank_w] at hb_old
          rw [relativePerm_apply, relativePerm_apply, hk_w, hP_item, hrank'_w,
            hrank'_other _ hP_ne_u hP_ne_w, stepInc_false_apply, stepDec_false_apply]
          simp only [hP_ne_u, ↓reduceIte]; omega
        · -- `B ≠ [] ∧ ¬ S`: new pair `(x₂, y₂)` = `(w, u)`, gap `1`.
          have hcp_y₂ : cartPair L' j hj' = y₂ :=
            (hcp'_congr hj_x₂ hj' hx₂_deg).trans (hpair_x₂_noS hx₂_deg hS)
          have hP_u : l_next (cartPairFin σ' k hk') = u := by
            have h1 := toExtIdx_cartPairFin σ' k hk'
            change toExtIdx (cartPairFin σ' k hk') = cartPair L' j hj' at h1
            rw [hcp_y₂] at h1
            have hidx : cartPairFin σ' k hk' = ⟨pre.length + b + 1, by omega⟩ :=
              Fin.ext (by
                have := congrArg Fin.val h1
                simp only [toExtIdx_val, y₂, k₀] at this; dsimp at this ⊢; omega)
            rw [hidx, hl'_y₂]
          rw [relativePerm_apply, relativePerm_apply, hk_w, hP_u, hrank'_w, hrank'_u,
            stepInc_false_apply, stepDec_false_apply]
          simp only [↓reduceIte]; omega
      · -- `j ∉ {x₂, y₂}`, so `i := φ.symm j ∉ {x₁, y₁}`!
        let i : Fin (n + 2) := φ.symm j
        have hφi : φ i = j := φ.apply_symm_apply j
        have hix₁ : i ≠ x₁ := fun h ↦ hj_x₂ (by
          rw [← hφi, h]; dsimp only [φ, x₂]; exact openToClosedEquiv_eq _ (by rfl : x₁.val = k₀))
        have hiy₁ : i ≠ y₁ := fun h ↦ hj_ne_y₂ (by
          rw [← hφi, h]; dsimp only [φ, y₂]
          exact openToClosedEquiv_of_gt _ (by dsimp [y₁]; omega))
        have hφi_deg : isDeg3 L' (φ i) := by rw [hφi]; exact hj'
        have hi_deg : isDeg3 L i := ((h_ext i hix₁ hiy₁).1).mp hφi_deg
        have hi_b := isDeg3_extVal_bounds σ hi_deg
        have hi_same := hl_same_item i hi_b.1 hi_b.2 hix₁ hiy₁
        have hk_item : l_next k = l ⟨i.val - 1, by omega⟩ := by
          have hk_eq : k = ⟨(φ i).val - 1, by omega⟩ :=
            Fin.ext (by
              have := congrArg Fin.val hφi; simp only [j, toExtIdx_val] at this; dsimp; omega)
          exact (congrArg l_next hk_eq).trans hi_same.2.2
        rcases (h_ext i hix₁ hiy₁).2 hi_deg hφi_deg with ⟨hcp_eq, hcp_ne, _⟩
        rcases hcp_ne hBS with ⟨hcp1, hcp2⟩
        have hcp_b : 1 ≤ (cartPair L i hi_deg).val ∧ (cartPair L i hi_deg).val ≤ n :=
          cartPair_extVal_bounds σ hi_deg
        have hcp_same := hl_same_item (cartPair L i hi_deg) hcp_b.1 hcp_b.2 hcp1 hcp2
        have hP_item : l_next (cartPairFin σ' k hk') =
          l ⟨(cartPair L i hi_deg).val - 1, by omega⟩ := by
          have h1 : toExtIdx (cartPairFin σ' k hk') = φ (cartPair L i hi_deg) := by
            rw [toExtIdx_cartPairFin]
            change cartPair L' j hj' = φ (cartPair L i hi_deg)
            exact (hcp'_congr hφi.symm hj' hφi_deg).trans hcp_eq
          have hidx : cartPairFin σ' k hk' = ⟨(φ (cartPair L i hi_deg)).val - 1, by omega⟩ :=
            Fin.ext (by
              have := congrArg Fin.val h1; simp only [toExtIdx_val] at this; dsimp; omega)
          rw [hidx]; exact hcp_same.2.2
        have hitem_ne_u : l ⟨i.val - 1, by omega⟩ ≠ u := fun h ↦ hix₁ (by
          apply Fin.ext; have := l.injective (h.trans hl_x₁.symm)
          have hv := congrArg Fin.val this; dsimp only at hv; simp [x₁, k₀]; omega)
        have hitem_ne_w : l ⟨i.val - 1, by omega⟩ ≠ w := fun h ↦ hiy₁ (by
          apply Fin.ext; have := l.injective (h.trans hl_y₁.symm)
          have hv := congrArg Fin.val this; dsimp only at hv; simp [y₁, k₀]; omega)
        have hP_ne_u : l ⟨(cartPair L i hi_deg).val - 1, by omega⟩ ≠ u := fun h ↦ hcp1 (by
          apply Fin.ext
          have hv : (cartPair L i hi_deg).val - 1 = pre.length :=
            congrArg Fin.val (l.injective (h.trans hl_x₁.symm))
          change (cartPair L i hi_deg).val = k₀; omega)
        have hP_ne_w : l ⟨(cartPair L i hi_deg).val - 1, by omega⟩ ≠ w := fun h ↦ hcp2 (by
          apply Fin.ext
          have hv : (cartPair L i hi_deg).val - 1 = pre.length + b + 1 :=
            congrArg Fin.val (l.injective (h.trans hl_y₁.symm))
          change (cartPair L i hi_deg).val = k₀ + b + 1; omega)
        have hi_eq : toExtIdx ⟨i.val - 1, by omega⟩ = i :=
          Fin.ext (by simp [toExtIdx_val]; omega)
        have hdeg_old : isDeg3At σ ⟨i.val - 1, by omega⟩ := by
          rw [isDeg3At_iff, hi_eq]; exact hi_deg
        have hb_old := (invariant2_iff _ _ _ _).mp hInv ⟨i.val - 1, by omega⟩ hdeg_old
        have hcp_old : cartPairFin σ ⟨i.val - 1, by omega⟩ hdeg_old =
            ⟨(cartPair L i hi_deg).val - 1, by omega⟩ := by
          have h1 := toExtIdx_cartPairFin σ ⟨i.val - 1, by omega⟩ hdeg_old
          have h2 : cartPair L (toExtIdx ⟨i.val - 1, by omega⟩) ((isDeg3At_iff σ _).mp hdeg_old) =
              cartPair L i hi_deg := by congr 1
          rw [h2] at h1
          exact Fin.ext (by
            have := congrArg Fin.val h1; simp only [toExtIdx_val] at this; dsimp; omega)
        rw [hcp_old, relativePerm_apply, relativePerm_apply] at hb_old
        rw [relativePerm_apply, relativePerm_apply, hk_item, hP_item,
          hrank'_other _ hitem_ne_u hitem_ne_w, hrank'_other _ hP_ne_u hP_ne_w,
          stepInc_false_apply, stepDec_false_apply]
        simp only [hP_ne_u, hitem_ne_w, ↓reduceIte]; exact hb_old
    · -- `B = [] ∧ ¬ S`: swap `Inc(u) ↔ Inc(w)` (`swapInc = true, swapDec = false`).
      refine ⟨true, false, fun Inc Dec hInv ↦ (invariant2_iff _ _ _ _).mpr fun k hk' ↦ ?_⟩
      let j : Fin (n + 2) := toExtIdx k
      have hj' : isDeg3 L' j := (isDeg3At_iff σ' k).mp hk'
      have hj_ne_y₂ : j ≠ y₂ := fun h ↦ hnot_y₂ (by change isDeg3 L' y₂; rwa [← h])
      have hj_ne_x₂ : j ≠ x₂ :=
        fun h ↦ hBS (Or.inl (hdeg_x₂.mp (by change isDeg3 L' x₂; rwa [← h])))
      let i : Fin (n + 2) := φ.symm j
      have hφi : φ i = j := φ.apply_symm_apply j
      have hix₁ : i ≠ x₁ := fun h ↦ hj_ne_x₂ (by
        rw [← hφi, h]; dsimp only [φ, x₂]; exact openToClosedEquiv_eq _ (by rfl : x₁.val = k₀))
      have hiy₁ : i ≠ y₁ := fun h ↦ hj_ne_y₂ (by
        rw [← hφi, h]; dsimp only [φ, y₂]
        exact openToClosedEquiv_of_gt _ (by dsimp [y₁]; omega))
      have hφi_deg : isDeg3 L' (φ i) := by rw [hφi]; exact hj'
      have hi_deg : isDeg3 L i := ((h_ext i hix₁ hiy₁).1).mp hφi_deg
      have hi_b := isDeg3_extVal_bounds σ hi_deg
      have hi_same := hl_same_item i hi_b.1 hi_b.2 hix₁ hiy₁
      have hk_item : l_next k = l ⟨i.val - 1, by omega⟩ := by
        have hk_eq : k = ⟨(φ i).val - 1, by omega⟩ :=
          Fin.ext (by
            have := congrArg Fin.val hφi; simp only [j, toExtIdx_val] at this; dsimp; omega)
        exact (congrArg l_next hk_eq).trans hi_same.2.2
      rcases (h_ext i hix₁ hiy₁).2 hi_deg hφi_deg with ⟨hcp_eq, _, hcp_ne_x₁⟩
      have hcp1 : cartPair L i hi_deg ≠ x₁ := hcp_ne_x₁ hBS
      have hcp_b0 : 1 ≤ (cartPair L i hi_deg).val ∧ (cartPair L i hi_deg).val ≤ n :=
        cartPair_extVal_bounds σ hi_deg
      have hitem_ne_u : l ⟨i.val - 1, by omega⟩ ≠ u := fun h ↦ hix₁ (by
        apply Fin.ext; have := l.injective (h.trans hl_x₁.symm)
        have hv := congrArg Fin.val this; dsimp only at hv; simp [x₁, k₀]; omega)
      have hitem_ne_w : l ⟨i.val - 1, by omega⟩ ≠ w := fun h ↦ hiy₁ (by
        apply Fin.ext; have := l.injective (h.trans hl_y₁.symm)
        have hv := congrArg Fin.val this; dsimp only at hv; simp [y₁, k₀]; omega)
      have hi_eq : toExtIdx ⟨i.val - 1, by omega⟩ = i :=
        Fin.ext (by simp [toExtIdx_val]; omega)
      have hdeg_old : isDeg3At σ ⟨i.val - 1, by omega⟩ := by
        rw [isDeg3At_iff, hi_eq]; exact hi_deg
      have hb_old := (invariant2_iff _ _ _ _).mp hInv ⟨i.val - 1, by omega⟩ hdeg_old
      have hcp_old : cartPairFin σ ⟨i.val - 1, by omega⟩ hdeg_old =
          ⟨(cartPair L i hi_deg).val - 1, by omega⟩ := by
        have h1 := toExtIdx_cartPairFin σ ⟨i.val - 1, by omega⟩ hdeg_old
        have h2 : cartPair L (toExtIdx ⟨i.val - 1, by omega⟩) ((isDeg3At_iff σ _).mp hdeg_old) =
            cartPair L i hi_deg := by congr 1
        rw [h2] at h1
        exact Fin.ext (by
          have := congrArg Fin.val h1; simp only [toExtIdx_val] at this; dsimp; omega)
      rw [hcp_old, relativePerm_apply, relativePerm_apply] at hb_old
      by_cases hcp_y₁ : cartPair L i hi_deg = y₁
      · -- Paired with `y₁` (`w`) before, now paired with `φ y₁ = y₂` (`u`) after!
        have hP_u : l_next (cartPairFin σ' k hk') = u := by
          have h1 : toExtIdx (cartPairFin σ' k hk') = y₂ := by
            rw [toExtIdx_cartPairFin]
            change cartPair L' j hj' = y₂
            have h2 : cartPair L' j hj' = φ (cartPair L i hi_deg) :=
              (hcp'_congr hφi.symm hj' hφi_deg).trans hcp_eq
            rw [h2, hcp_y₁]; dsimp only [φ, y₂]
            exact openToClosedEquiv_of_gt _ (by dsimp [y₁]; omega)
          have hidx : cartPairFin σ' k hk' = ⟨pre.length + b + 1, by omega⟩ :=
            Fin.ext (by
              have := congrArg Fin.val h1
              simp only [toExtIdx_val, y₂, k₀] at this; dsimp at this ⊢; omega)
          rw [hidx, hl'_y₂]
        have hcp_b := cartPair_extVal_bounds σ hi_deg
        have h_old_w : l ⟨(cartPair L i hi_deg).val - 1, by omega⟩ = w := by
          have hv : (cartPair L i hi_deg).val - 1 = pre.length + b + 1 := by
            rw [hcp_y₁]; simp [y₁, k₀]; omega
          have hidx : (⟨(cartPair L i hi_deg).val - 1, by omega⟩ : Fin n) =
              ⟨pre.length + b + 1, by omega⟩ := Fin.ext hv
          rw [hidx, hl_y₁]
        rw [h_old_w, hrank_w] at hb_old
        rw [relativePerm_apply, relativePerm_apply, hk_item, hP_u, hrank'_u,
          hrank'_other _ hitem_ne_u hitem_ne_w, stepInc_true_apply Inc huw, stepDec_false_apply]
        simp only [hitem_ne_w, ↓reduceIte]; exact hb_old
      · have hcp_b := cartPair_extVal_bounds σ hi_deg
        have hcp_same := hl_same_item (cartPair L i hi_deg) hcp_b.1 hcp_b.2 hcp1 hcp_y₁
        have hP_item : l_next (cartPairFin σ' k hk') =
          l ⟨(cartPair L i hi_deg).val - 1, by omega⟩ := by
          have h1 : toExtIdx (cartPairFin σ' k hk') = φ (cartPair L i hi_deg) := by
            rw [toExtIdx_cartPairFin]
            change cartPair L' j hj' = φ (cartPair L i hi_deg)
            exact (hcp'_congr hφi.symm hj' hφi_deg).trans hcp_eq
          have hidx : cartPairFin σ' k hk' = ⟨(φ (cartPair L i hi_deg)).val - 1, by omega⟩ :=
            Fin.ext (by
              have := congrArg Fin.val h1
              simp only [toExtIdx_val] at this; dsimp at this ⊢; omega)
          rw [hidx]; exact hcp_same.2.2
        have hP_ne_u : l ⟨(cartPair L i hi_deg).val - 1, by omega⟩ ≠ u := fun h ↦ hcp1 (by
          apply Fin.ext; have := l.injective (h.trans hl_x₁.symm)
          have hv := congrArg Fin.val this; dsimp only at hv; simp [x₁, k₀]; omega)
        have hP_ne_w : l ⟨(cartPair L i hi_deg).val - 1, by omega⟩ ≠ w := fun h ↦ hcp_y₁ (by
          apply Fin.ext; have := l.injective (h.trans hl_y₁.symm)
          have hv := congrArg Fin.val this; dsimp only at hv; simp [y₁, k₀]; omega)
        rw [relativePerm_apply, relativePerm_apply, hk_item, hP_item,
          hrank'_other _ hitem_ne_u hitem_ne_w, hrank'_other _ hP_ne_u hP_ne_w,
          stepInc_true_apply Inc huw, stepDec_false_apply]
        simp only [hP_ne_u, hP_ne_w, hitem_ne_w, ↓reduceIte]; exact hb_old
  | backwardHop pre B suf hB hpre =>
    -- Case 3: `L` is closed-shape (`pre ++ B ++ [u, w] ++ suf`) and `L'` is open-shape (`pre ++ [w]
    -- ++ B ++ [u] ++ suf`).
    have hlen : pre.length + B.length + 2 + suf.length = n := by
      have h := congrArg List.length hl_eq
      simp only [List.length_ofFn, List.length_append, List.length_cons,
        List.length_nil] at h; omega
    let k₀ : ℕ := pre.length + 1
    let b : ℕ := B.length
    have hk₀ : 1 ≤ k₀ := by omega
    have hs0 : k₀ + b + 2 < n + 2 := by omega
    let φ := openToClosedEquiv (n + 2) k₀ b (by omega)
    let x₁ : Fin (n + 2) := ⟨k₀, by omega⟩
    let y₁ : Fin (n + 2) := ⟨k₀ + b + 1, by omega⟩
    let x₂ : Fin (n + 2) := ⟨k₀ + b, by omega⟩
    let y₂ : Fin (n + 2) := ⟨k₀ + b + 1, by omega⟩
    let s₀ : Fin (n + 2) := ⟨k₀ + b + 2, hs0⟩
    have hl_item : ∀ j : Fin n, l j =
        (pre ++ B ++ [u, w] ++ suf)[j.val]'(by simp; omega) := fun j ↦ by
      have h := congrArg (fun ys ↦ ys[j.val]?) hl_eq
      rw [List.getElem?_ofFn] at h
      simp only [j.isLt, ↓reduceDIte] at h
      rw [List.getElem?_eq_getElem (by simp; omega), Option.some.injEq] at h
      exact h
    have hl'_item : ∀ j : Fin n, l_next j =
        (pre ++ [w] ++ B ++ [u] ++ suf)[j.val]'(by simp; omega) := fun j ↦ by
      have h := congrArg (fun ys ↦ ys[j.val]?) hl'_eq
      rw [List.getElem?_ofFn] at h
      simp only [j.isLt, ↓reduceDIte] at h
      rw [List.getElem?_eq_getElem (by simp; omega), Option.some.injEq] at h
      exact h
    have hl_x₂ : l ⟨pre.length + b, by omega⟩ = u := by
      rw [hl_item]
      have hrew : pre ++ B ++ [u, w] ++ suf = (pre ++ B) ++ (u :: w :: suf) := by
        simp [List.append_assoc]
      simp only [hrew]; rw [List.getElem_append_right (by simp [b])]; simp [b]
    have hl_y₂ : l ⟨pre.length + b + 1, by omega⟩ = w := by
      rw [hl_item]
      have hrew : pre ++ B ++ [u, w] ++ suf = (pre ++ B) ++ (u :: w :: suf) := by
        simp [List.append_assoc]
      simp only [hrew]; rw [List.getElem_append_right (by simp [b])]
      have hsub : pre.length + b + 1 - (pre ++ B).length = 1 := by simp [b]
      simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
    have hl'_x₁ : l_next ⟨pre.length, by omega⟩ = w := by
      rw [hl'_item]; simp [List.append_assoc]
    have hl'_y₁ : l_next ⟨pre.length + b + 1, by omega⟩ = u := by
      rw [hl'_item]
      have hrew : pre ++ [w] ++ B ++ [u] ++ suf = (pre ++ [w] ++ B) ++ ([u] ++ suf) := by
        simp [List.append_assoc]
      simp only [hrew]; rw [List.getElem_append_right (by simp [b]; omega)]
      have hsub : pre.length + b + 1 - (pre ++ [w] ++ B).length = 0 := by simp [b]
      simp only [hsub, List.cons_append, List.nil_append, List.getElem_cons_zero]
    have hl_same_item : ∀ (i : Fin (n + 2)), (hi1 : 1 ≤ i.val) → (hin : i.val ≤ n) →
        (hix : i ≠ x₁) → (hiy : i ≠ y₁) →
        1 ≤ (φ i).val ∧ (φ i).val ≤ n ∧
        l ⟨(φ i).val - 1, by
          dsimp only [φ]
          by_cases h1 : i.val < k₀
          · rw [openToClosedEquiv_of_lt _ h1]; omega
          · by_cases h2 : i.val = k₀
            · exact absurd (Fin.ext (by dsimp [x₁]; exact h2)) hix
            · by_cases h3 : i.val ≤ k₀ + b
              · rw [openToClosedEquiv_mid _ (by omega) h3]; omega
              · rw [openToClosedEquiv_of_gt _ (by omega)]; omega⟩ =
          l_next ⟨i.val - 1, by omega⟩ := by
      intro i hi1 hin hix hiy
      by_cases h1 : i.val < k₀
      · have hφi : φ i = i := openToClosedEquiv_of_lt _ h1
        refine ⟨by rw [hφi]; omega, by rw [hφi]; omega, ?_⟩
        rw [hl_item, hl'_item]
        have hltp : i.val - 1 < pre.length := by omega
        have hrew1 : pre ++ B ++ [u, w] ++ suf = pre ++ (B ++ [u, w] ++ suf) := by
          simp [List.append_assoc]
        have hrew2 : pre ++ [w] ++ B ++ [u] ++ suf = pre ++ ([w] ++ B ++ [u] ++ suf) := by
          simp [List.append_assoc]
        simp only [hφi, hrew1, hrew2]
        rw [List.getElem_append_left hltp, List.getElem_append_left hltp]
      · by_cases h2 : i.val = k₀
        · exact absurd (Fin.ext (by dsimp [x₁]; exact h2)) hix
        · by_cases h3 : i.val ≤ k₀ + b
          · have hφi : (φ i).val = i.val - 1 := openToClosedEquiv_mid _ (by omega) h3
            refine ⟨by omega, by omega, ?_⟩
            rw [hl_item, hl'_item]
            dsimp only [k₀, b] at h1 h2 h3
            have hrew1 : pre ++ B ++ [u, w] ++ suf = pre ++ (B ++ ([u, w] ++ suf)) := by
              simp [List.append_assoc]
            have hrew2 : pre ++ [w] ++ B ++ [u] ++ suf = (pre ++ [w]) ++ (B ++ ([u] ++ suf)) := by
              simp [List.append_assoc]
            simp only [hφi, hrew1, hrew2]
            conv_lhs =>
              rw [List.getElem_append_right (by omega),
                List.getElem_append_left (by omega)]
            conv_rhs =>
              rw [List.getElem_append_right (by simp; omega),
                List.getElem_append_left (by simp; omega)]
            congr 1; simp; omega
          · have hφi : φ i = i := openToClosedEquiv_of_gt _ (by omega)
            have hgt : k₀ + b + 2 ≤ i.val := by
              have : i.val ≠ k₀ + b + 1 := fun hv ↦ hiy (Fin.ext (by dsimp [y₁]; exact hv)); omega
            refine ⟨by rw [hφi]; omega, by rw [hφi]; omega, ?_⟩
            rw [hl_item, hl'_item]
            simp only [hφi]
            rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            congr 1; simp
    -- Apply `open_closed_cartPair_structure` with `L₁ := L'` (open!) and `L₂ := L` (closed!).
    have hL'_pre : L' ⟨k₀ - 1, by omega⟩ ≤ r.val := by
      by_cases hp0 : pre.length = 0
      · have heq : (⟨k₀ - 1, by omega⟩ : Fin (n + 2)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp [k₀]; omega)
        rw [heq]; dsimp only [L']; rw [extVal_zero]; omega
      · have heq : (⟨k₀ - 1, by omega⟩ : Fin (n + 2)) = toExtIdx ⟨pre.length - 1, by omega⟩ :=
          Fin.ext (by simp [toExtIdx_val, k₀]; omega)
        rw [heq]; simp only [L', extVal_mid, σ', relativePerm_apply]
        have hlast : l_next ⟨pre.length - 1, by omega⟩ =
            pre.getLast (List.ne_nil_of_length_pos (by omega)) := by
          rw [hl'_item]
          have hrew : pre ++ [w] ++ B ++ [u] ++ suf = pre ++ ([w] ++ B ++ [u] ++ suf) := by
            simp [List.append_assoc]
          simp only [hrew]
          rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
        rw [hlast]
        have hlt := hpre (List.ne_nil_of_length_pos (by omega))
        have hne_u : pre.getLast _ ≠ u := fun h ↦ by rw [h, hrank_u] at hlt; omega
        have hne_w : pre.getLast _ ≠ w := fun h ↦ by rw [h, hrank_w] at hlt; omega
        rw [hrank'_other _ hne_u hne_w]; omega
    have hL'_x₁ : L' x₁ = r.val + 1 := by
      have hx : x₁ = toExtIdx ⟨pre.length, by omega⟩ := Fin.ext (by simp [x₁, toExtIdx_val, k₀])
      rw [hx]; simp only [L', extVal_mid, σ', relativePerm_apply, hl'_x₁, hrank'_w]
    have hL'_y₁ : L' y₁ = r.val + 2 := by
      have hy : y₁ = toExtIdx ⟨pre.length + b + 1, by omega⟩ :=
        Fin.ext (by simp [y₁, toExtIdx_val, k₀]; omega)
      rw [hy]; simp only [L', extVal_mid, σ', relativePerm_apply, hl'_y₁, hrank'_u]
    have hL'_B : ∀ i : Fin (n + 2), k₀ < i.val → i.val ≤ k₀ + b → r.val + 3 ≤ L' i := by
      intro i h1 h2
      have hi : i = toExtIdx ⟨i.val - 1, by omega⟩ := Fin.ext (by simp [toExtIdx_val]; omega)
      rw [hi]; simp only [L', extVal_mid, σ', relativePerm_apply]
      have hmem : l_next ⟨i.val - 1, by omega⟩ ∈ B := by
        rw [hl'_item]
        have hrew : pre ++ [w] ++ B ++ [u] ++ suf = (pre ++ [w]) ++ (B ++ ([u] ++ suf)) := by
          simp [List.append_assoc]
        simp only [hrew]
        rw [List.getElem_append_right (by simp; omega),
          List.getElem_append_left (by simp; omega)]
        exact List.getElem_mem _
      have hge := hB _ hmem
      have hne_u : l_next ⟨i.val - 1, by omega⟩ ≠ u := fun h ↦ by rw [h, hrank_u] at hge; omega
      have hne_w : l_next ⟨i.val - 1, by omega⟩ ≠ w := fun h ↦ by rw [h, hrank_w] at hge; omega
      rw [hrank'_other _ hne_u hne_w]; omega
    have hL_φ : ∀ i : Fin (n + 2), L (φ i) = L' i := by
      intro i
      by_cases hi0 : i.val = 0
      · have h1 : i = ⟨0, by omega⟩ := Fin.ext hi0
        have h2 : φ i = ⟨0, by omega⟩ := (openToClosedEquiv_of_lt _ (by omega)).trans h1
        rw [h2, h1]; dsimp only [L, L']; rw [extVal_zero, extVal_zero]
      · by_cases hin : i.val ≤ n
        · by_cases hix : i = x₁
          · rw [hix]
            have hφx : φ x₁ = toExtIdx ⟨pre.length + b, by omega⟩ := by
              dsimp only [φ]
              rw [openToClosedEquiv_eq _ (by rfl : x₁.val = k₀)]
              exact Fin.ext (by simp [toExtIdx_val, k₀]; omega)
            rw [hφx, hL'_x₁]
            simp only [L, extVal_mid, σ, relativePerm_apply, hl_x₂, hrank_u]
          · by_cases hiy : i = y₁
            · rw [hiy]
              have hφy : φ y₁ = toExtIdx ⟨pre.length + b + 1, by omega⟩ := by
                dsimp only [φ]
                rw [openToClosedEquiv_of_gt _ (by dsimp [y₁]; omega)]
                exact Fin.ext (by simp [y₁, toExtIdx_val, k₀]; omega)
              rw [hφy, hL'_y₁]
              simp only [L, extVal_mid, σ, relativePerm_apply, hl_y₂, hrank_w]
            · rcases hl_same_item i (by omega) hin hix hiy with ⟨hφ1, hφn, hitem⟩
              have hi_eq : i = toExtIdx ⟨i.val - 1, by omega⟩ :=
                Fin.ext (by simp [toExtIdx_val]; omega)
              have hφi_eq : φ i = toExtIdx ⟨(φ i).val - 1, by omega⟩ :=
                Fin.ext (by simp [toExtIdx_val]; omega)
              have hlu : l_next ⟨i.val - 1, by omega⟩ ≠ u := fun heq ↦ hiy (by
                apply Fin.ext; have := l_next.injective (heq.trans hl'_y₁.symm)
                have hv := congrArg Fin.val this; dsimp only at hv; simp [y₁, k₀]; omega)
              have hlw : l_next ⟨i.val - 1, by omega⟩ ≠ w := fun heq ↦ hix (by
                apply Fin.ext; have := l_next.injective (heq.trans hl'_x₁.symm)
                have hv := congrArg Fin.val this; dsimp only at hv; simp [x₁, k₀]; omega)
              conv_lhs => rw [hφi_eq]
              conv_rhs => rw [hi_eq]
              simp only [L, L', extVal_mid, σ, σ', relativePerm_apply]
              rw [hitem, hrank'_other _ hlu hlw]
        · have h1 : i = ⟨n + 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          have h2 : φ i = ⟨n + 1, by omega⟩ := (openToClosedEquiv_of_gt _ (by omega)).trans h1
          rw [h2, h1]; dsimp only [L, L']; rw [extVal_last, extVal_last]
    have hstruct :=
      open_closed_cartPair_structure hk₀ hs0 (extVal_injective σ') (extVal_injective σ)
      hL'_pre hL'_x₁ hL'_y₁ hL'_B hL_φ
    rcases hstruct with ⟨h_ext, hnot_x₁, _, hdeg_y₁, hdeg_x₂, hpair_y₁, _⟩
    have hcp'_congr : ∀ {a₁ a₂ : Fin (n + 2)} (h : a₁ = a₂)
        (h1 : isDeg3 L' a₁) (h2 : isDeg3 L' a₂),
        cartPair L' a₁ h1 = cartPair L' a₂ h2 := fun h _ _ ↦ by subst h; rfl
    by_cases hBS : 0 < b ∨ r.val + 3 ≤ L' s₀
    · -- NO swap (`swapInc = false, swapDec = false`).
      refine ⟨false, false, fun Inc Dec hInv ↦ (invariant2_iff _ _ _ _).mpr fun k hk' ↦ ?_⟩
      let i : Fin (n + 2) := toExtIdx k
      have hi' : isDeg3 L' i := (isDeg3At_iff σ' k).mp hk'
      have hi_ne_x₁ : i ≠ x₁ := fun h ↦ hnot_x₁ (by change isDeg3 L' x₁; rwa [← h])
      by_cases hi_y₁ : i = y₁
      · -- `i = y₁` (item `u`): deg-3 iff `0 < b ∧ L' s₀ ≥ r + 3`; was `x₂` in `L`, gap drops by 1.
        have hy₁_deg : isDeg3 L' y₁ := by rw [← hi_y₁]; exact hi'
        have hbS := hdeg_y₁.mp hy₁_deg
        have hx₂ : isDeg3 L x₂ := hdeg_x₂.mpr hbS.1
        rcases hpair_y₁ hy₁_deg hx₂ with ⟨hne1, hne2, hcp_eq⟩
        have hcp_b : 1 ≤ (cartPair L' y₁ hy₁_deg).val ∧ (cartPair L' y₁ hy₁_deg).val ≤ n :=
          cartPair_extVal_bounds σ' hy₁_deg
        have hcp_same := hl_same_item (cartPair L' y₁ hy₁_deg) hcp_b.1 hcp_b.2 hne1 hne2
        have hk_u : l_next k = u := by
          have hk_eq : k = ⟨pre.length + b + 1, by omega⟩ :=
            Fin.ext (by
              have := congrArg Fin.val hi_y₁
              simp only [i, toExtIdx_val, y₁, k₀] at this; dsimp at this ⊢; omega)
          rw [hk_eq, hl'_y₁]
        have hP_item : l ⟨(φ (cartPair L' y₁ hy₁_deg)).val - 1, by omega⟩ =
            l_next (cartPairFin σ' k hk') := by
          have h1 : cartPairFin σ' k hk' = ⟨(cartPair L' y₁ hy₁_deg).val - 1, by omega⟩ := by
            have h2 := toExtIdx_cartPairFin σ' k hk'
            change toExtIdx (cartPairFin σ' k hk') = cartPair L' i hi' at h2
            rw [hcp'_congr hi_y₁ hi' hy₁_deg] at h2
            exact Fin.ext (by
              have := congrArg Fin.val h2; simp only [toExtIdx_val] at this; dsimp; omega)
          rw [h1]; exact hcp_same.2.2
        have hP_ne_u : l_next (cartPairFin σ' k hk') ≠ u := fun h ↦ hne2 (by
          apply Fin.ext
          have h1 := toExtIdx_cartPairFin σ' k hk'
          change toExtIdx (cartPairFin σ' k hk') = cartPair L' i hi' at h1
          rw [hcp'_congr hi_y₁ hi' hy₁_deg] at h1
          have hv : (cartPairFin σ' k hk').val = pre.length + b + 1 :=
            congrArg Fin.val (l_next.injective (h.trans hl'_y₁.symm))
          have hv1 : (cartPairFin σ' k hk').val + 1 = (cartPair L' y₁ hy₁_deg).val := by
            simpa [toExtIdx_val] using congrArg Fin.val h1
          change (cartPair L' y₁ hy₁_deg).val = k₀ + b + 1; omega)
        have hP_ne_w : l_next (cartPairFin σ' k hk') ≠ w := fun h ↦ hne1 (by
          apply Fin.ext
          have h1 := toExtIdx_cartPairFin σ' k hk'
          change toExtIdx (cartPairFin σ' k hk') = cartPair L' i hi' at h1
          rw [hcp'_congr hi_y₁ hi' hy₁_deg] at h1
          have hv : (cartPairFin σ' k hk').val = pre.length :=
            congrArg Fin.val (l_next.injective (h.trans hl'_x₁.symm))
          have hv1 : (cartPairFin σ' k hk').val + 1 = (cartPair L' y₁ hy₁_deg).val := by
            simpa [toExtIdx_val] using congrArg Fin.val h1
          change (cartPair L' y₁ hy₁_deg).val = k₀; omega)
        have hx_ext : toExtIdx ⟨pre.length + b, by omega⟩ = x₂ :=
          Fin.ext (by simp [toExtIdx_val, x₂, k₀]; omega)
        have hdeg_old : isDeg3At σ ⟨pre.length + b, by omega⟩ := by
          rw [isDeg3At_iff, hx_ext]; exact hx₂
        have hb_old := (invariant2_iff _ _ _ _).mp hInv ⟨pre.length + b, by omega⟩ hdeg_old
        have hcp_old : cartPairFin σ ⟨pre.length + b, by omega⟩ hdeg_old =
            ⟨(φ (cartPair L' y₁ hy₁_deg)).val - 1, by omega⟩ := by
          have h1 := toExtIdx_cartPairFin σ ⟨pre.length + b, by omega⟩ hdeg_old
          have h2 : cartPair L (toExtIdx ⟨pre.length + b, by omega⟩)
              ((isDeg3At_iff σ _).mp hdeg_old) = cartPair L x₂ hx₂ := by congr 1
          rw [h2, hcp_eq] at h1
          change toExtIdx _ = φ (cartPair L' y₁ hy₁_deg) at h1
          exact Fin.ext (by
            have := congrArg Fin.val h1; simp only [toExtIdx_val] at this; dsimp; omega)
        rw [hcp_old, relativePerm_apply, relativePerm_apply, hP_item, hl_x₂, hrank_u] at hb_old
        dsimp only [σ'] at hb_old hP_ne_u hP_ne_w
        rw [relativePerm_apply, relativePerm_apply, hk_u, hrank'_u,
          hrank'_other _ hP_ne_u hP_ne_w, stepInc_false_apply, stepDec_false_apply]
        simp only [hP_ne_u, huw, ↓reduceIte]; omega
      · -- `i ∉ {x₁, y₁}`: `isDeg3 L (φ i)` and `cartPair L (φ i) = φ (cartPair L' i)`.
        have hi_b := isDeg3_extVal_bounds σ' hi'
        have hi_same := hl_same_item i hi_b.1 hi_b.2 hi_ne_x₁ hi_y₁
        have hφi_deg : isDeg3 L (φ i) := ((h_ext i hi_ne_x₁ hi_y₁).1).mpr hi'
        rcases (h_ext i hi_ne_x₁ hi_y₁).2 hi' hφi_deg with ⟨hcp_eq, hcp_ne, _⟩
        rcases hcp_ne hBS with ⟨hcp1, hcp2⟩
        have hcp_b : 1 ≤ (cartPair L' i hi').val ∧ (cartPair L' i hi').val ≤ n :=
          cartPair_extVal_bounds σ' hi'
        have hcp_same := hl_same_item (cartPair L' i hi') hcp_b.1 hcp_b.2 hcp1 hcp2
        have hk_item : l ⟨(φ i).val - 1, by omega⟩ = l_next k := by
          have hk_eq : k = ⟨i.val - 1, by omega⟩ := Fin.ext (by simp [i, toExtIdx_val])
          exact hi_same.2.2.trans (congrArg l_next hk_eq.symm)
        have hP_item : l ⟨(φ (cartPair L' i hi')).val - 1, by omega⟩ =
            l_next (cartPairFin σ' k hk') := by
          have h1 : cartPairFin σ' k hk' = ⟨(cartPair L' i hi').val - 1, by omega⟩ := by
            have h2 := toExtIdx_cartPairFin σ' k hk'
            change toExtIdx (cartPairFin σ' k hk') = cartPair L' i hi' at h2
            exact Fin.ext (by
              have := congrArg Fin.val h2; simp only [toExtIdx_val] at this; dsimp; omega)
          rw [h1]; exact hcp_same.2.2
        have hitem_ne_u : l_next k ≠ u := fun h ↦ hi_y₁ (by
          apply Fin.ext; have hv := congrArg Fin.val (l_next.injective (h.trans hl'_y₁.symm))
          simp [i, toExtIdx_val, y₁, k₀] at hv ⊢; omega)
        have hitem_ne_w : l_next k ≠ w := fun h ↦ hi_ne_x₁ (by
          apply Fin.ext; have hv := congrArg Fin.val (l_next.injective (h.trans hl'_x₁.symm))
          simp [i, toExtIdx_val, x₁, k₀] at hv ⊢; omega)
        have hP_ne_u : l_next (cartPairFin σ' k hk') ≠ u := fun h ↦ hcp2 (by
          apply Fin.ext
          have h1 := toExtIdx_cartPairFin σ' k hk'
          have hv := congrArg Fin.val (l_next.injective (h.trans hl'_y₁.symm))
          have hv1 := congrArg Fin.val h1; simp [toExtIdx_val, k₀, i] at hv hv1 ⊢; omega)
        have hP_ne_w : l_next (cartPairFin σ' k hk') ≠ w := fun h ↦ hcp1 (by
          apply Fin.ext
          have h1 := toExtIdx_cartPairFin σ' k hk'
          have hv := congrArg Fin.val (l_next.injective (h.trans hl'_x₁.symm))
          have hv1 := congrArg Fin.val h1; simp [toExtIdx_val, k₀, i] at hv hv1 ⊢; omega)
        have hφ_eq : toExtIdx ⟨(φ i).val - 1, by omega⟩ = φ i :=
          Fin.ext (by simp [toExtIdx_val]; omega)
        have hdeg_old : isDeg3At σ ⟨(φ i).val - 1, by omega⟩ := by
          rw [isDeg3At_iff, hφ_eq]; exact hφi_deg
        have hb_old := (invariant2_iff _ _ _ _).mp hInv ⟨(φ i).val - 1, by omega⟩ hdeg_old
        have hcp_old : cartPairFin σ ⟨(φ i).val - 1, by omega⟩ hdeg_old =
            ⟨(φ (cartPair L' i hi')).val - 1, by omega⟩ := by
          have h1 := toExtIdx_cartPairFin σ ⟨(φ i).val - 1, by omega⟩ hdeg_old
          have h2 : cartPair L (toExtIdx ⟨(φ i).val - 1, by omega⟩)
              ((isDeg3At_iff σ _).mp hdeg_old) = cartPair L (φ i) hφi_deg := by congr 1
          rw [h2, hcp_eq] at h1
          change toExtIdx _ = φ (cartPair L' i hi') at h1
          exact Fin.ext (by
            have := congrArg Fin.val h1; simp only [toExtIdx_val] at this; dsimp; omega)
        rw [hcp_old, relativePerm_apply, relativePerm_apply, hk_item, hP_item] at hb_old
        dsimp only [σ'] at hb_old hP_ne_u hP_ne_w
        rw [relativePerm_apply, relativePerm_apply, hrank'_other _ hitem_ne_u hitem_ne_w,
          hrank'_other _ hP_ne_u hP_ne_w, stepInc_false_apply, stepDec_false_apply]
        simp only [hP_ne_u, hitem_ne_w, ↓reduceIte]; omega
    · -- `B = [] ∧ ¬ S`: swap `Inc(u) ↔ Inc(w)` (`swapInc = true, swapDec = false`).
      refine ⟨true, false, fun Inc Dec hInv ↦ (invariant2_iff _ _ _ _).mpr fun k hk' ↦ ?_⟩
      let i : Fin (n + 2) := toExtIdx k
      have hi' : isDeg3 L' i := (isDeg3At_iff σ' k).mp hk'
      have hi_ne_x₁ : i ≠ x₁ := fun h ↦ hnot_x₁ (by change isDeg3 L' x₁; rwa [← h])
      have hi_ne_y₁ : i ≠ y₁ :=
        fun h ↦ hBS (Or.inl (hdeg_y₁.mp (by change isDeg3 L' y₁; rwa [← h])).1)
      have hi_b := isDeg3_extVal_bounds σ' hi'
      have hi_same := hl_same_item i hi_b.1 hi_b.2 hi_ne_x₁ hi_ne_y₁
      have hφi_deg : isDeg3 L (φ i) := ((h_ext i hi_ne_x₁ hi_ne_y₁).1).mpr hi'
      rcases (h_ext i hi_ne_x₁ hi_ne_y₁).2 hi' hφi_deg with ⟨hcp_eq, _, hcp_ne_x₁⟩
      have hcp1 : cartPair L' i hi' ≠ x₁ := hcp_ne_x₁ hBS
      have hk_item : l ⟨(φ i).val - 1, by omega⟩ = l_next k := by
        have hk_eq : k = ⟨i.val - 1, by omega⟩ := Fin.ext (by simp [i, toExtIdx_val])
        exact hi_same.2.2.trans (congrArg l_next hk_eq.symm)
      have hitem_ne_u : l_next k ≠ u := fun h ↦ hi_ne_y₁ (by
        apply Fin.ext; have hv := congrArg Fin.val (l_next.injective (h.trans hl'_y₁.symm))
        simp [i, toExtIdx_val, y₁, k₀] at hv ⊢; omega)
      have hitem_ne_w : l_next k ≠ w := fun h ↦ hi_ne_x₁ (by
        apply Fin.ext; have hv := congrArg Fin.val (l_next.injective (h.trans hl'_x₁.symm))
        simp [i, toExtIdx_val, x₁, k₀] at hv ⊢; omega)
      have hφ_eq : toExtIdx ⟨(φ i).val - 1, by omega⟩ = φ i :=
        Fin.ext (by simp [toExtIdx_val]; omega)
      have hdeg_old : isDeg3At σ ⟨(φ i).val - 1, by omega⟩ := by
        rw [isDeg3At_iff, hφ_eq]; exact hφi_deg
      have hb_old := (invariant2_iff _ _ _ _).mp hInv ⟨(φ i).val - 1, by omega⟩ hdeg_old
      have hφ_cp_b : 1 ≤ (φ (cartPair L' i hi')).val ∧ (φ (cartPair L' i hi')).val ≤ n := by
        have hb := cartPair_extVal_bounds σ hφi_deg
        change 1 ≤ (cartPair L (φ i) hφi_deg).val ∧ (cartPair L (φ i) hφi_deg).val ≤ n at hb
        rwa [hcp_eq] at hb
      have hcp_old : cartPairFin σ ⟨(φ i).val - 1, by omega⟩ hdeg_old =
          ⟨(φ (cartPair L' i hi')).val - 1, by omega⟩ := by
        have h1 := toExtIdx_cartPairFin σ ⟨(φ i).val - 1, by omega⟩ hdeg_old
        have h2 : cartPair L (toExtIdx ⟨(φ i).val - 1, by omega⟩)
            ((isDeg3At_iff σ _).mp hdeg_old) = cartPair L (φ i) hφi_deg := by congr 1
        rw [h2, hcp_eq] at h1
        change toExtIdx _ = φ (cartPair L' i hi') at h1
        exact Fin.ext (by
          have := congrArg Fin.val h1; simp only [toExtIdx_val] at this; dsimp; omega)
      rw [hcp_old, relativePerm_apply, relativePerm_apply, hk_item] at hb_old
      by_cases hcp_y₁ : cartPair L' i hi' = y₁
      · -- Paired with `y₂` (`w`) before, now paired with `y₁` (`u`) after!
        have hP_u : l_next (cartPairFin σ' k hk') = u := by
          have h1 := toExtIdx_cartPairFin σ' k hk'
          change toExtIdx (cartPairFin σ' k hk') = cartPair L' i hi' at h1
          rw [hcp_y₁] at h1
          have hidx : cartPairFin σ' k hk' = ⟨pre.length + b + 1, by omega⟩ :=
            Fin.ext (by
              have := congrArg Fin.val h1
              simp only [toExtIdx_val, y₁, k₀] at this; dsimp at this ⊢; omega)
          rw [hidx, hl'_y₁]
        have h_old_w : l ⟨(φ (cartPair L' i hi')).val - 1, by omega⟩ = w := by
          have hv : (φ (cartPair L' i hi')).val - 1 = pre.length + b + 1 := by
            rw [hcp_y₁]; dsimp only [φ]
            rw [openToClosedEquiv_of_gt _ (by dsimp [y₁]; omega)]
            simp [y₁, k₀]; omega
          have hidx : (⟨(φ (cartPair L' i hi')).val - 1, by omega⟩ : Fin n) =
              ⟨pre.length + b + 1, by omega⟩ := Fin.ext hv
          rw [hidx, hl_y₂]
        rw [h_old_w, hrank_w] at hb_old
        dsimp only [σ'] at hP_u hb_old
        rw [relativePerm_apply, relativePerm_apply, hP_u, hrank'_u,
          hrank'_other _ hitem_ne_u hitem_ne_w, stepInc_true_apply Inc huw, stepDec_false_apply]
        simp only [hitem_ne_w, ↓reduceIte]; omega
      · have hcp_b : 1 ≤ (cartPair L' i hi').val ∧ (cartPair L' i hi').val ≤ n :=
          cartPair_extVal_bounds σ' hi'
        have hcp_same := hl_same_item (cartPair L' i hi') hcp_b.1 hcp_b.2 hcp1 hcp_y₁
        have hP_item : l ⟨(φ (cartPair L' i hi')).val - 1, by omega⟩ =
            l_next (cartPairFin σ' k hk') := by
          have h1 : cartPairFin σ' k hk' = ⟨(cartPair L' i hi').val - 1, by omega⟩ := by
            have h2 := toExtIdx_cartPairFin σ' k hk'
            change toExtIdx (cartPairFin σ' k hk') = cartPair L' i hi' at h2
            exact Fin.ext (by
              have := congrArg Fin.val h2; simp only [toExtIdx_val] at this; dsimp; omega)
          rw [h1]; exact hcp_same.2.2
        have hP_ne_u : l_next (cartPairFin σ' k hk') ≠ u := fun h ↦ hcp_y₁ (by
          apply Fin.ext
          have h1 := toExtIdx_cartPairFin σ' k hk'
          change toExtIdx (cartPairFin σ' k hk') = cartPair L' i hi' at h1
          have hv : (cartPairFin σ' k hk').val = pre.length + b + 1 :=
            congrArg Fin.val (l_next.injective (h.trans hl'_y₁.symm))
          have hv1 : (cartPairFin σ' k hk').val + 1 = (cartPair L' i hi').val := by
            simpa [toExtIdx_val] using congrArg Fin.val h1
          change (cartPair L' i hi').val = k₀ + b + 1; omega)
        have hP_ne_w : l_next (cartPairFin σ' k hk') ≠ w := fun h ↦ hcp1 (by
          apply Fin.ext
          have h1 := toExtIdx_cartPairFin σ' k hk'
          change toExtIdx (cartPairFin σ' k hk') = cartPair L' i hi' at h1
          have hv : (cartPairFin σ' k hk').val = pre.length :=
            congrArg Fin.val (l_next.injective (h.trans hl'_x₁.symm))
          have hv1 : (cartPairFin σ' k hk').val + 1 = (cartPair L' i hi').val := by
            simpa [toExtIdx_val] using congrArg Fin.val h1
          change (cartPair L' i hi').val = k₀; omega)
        rw [hP_item] at hb_old
        dsimp only [σ'] at hb_old hP_ne_u hP_ne_w
        rw [relativePerm_apply, relativePerm_apply, hrank'_other _ hitem_ne_u hitem_ne_w,
          hrank'_other _ hP_ne_u hP_ne_w, stepInc_true_apply Inc huw, stepDec_false_apply]
        simp only [hP_ne_u, hP_ne_w, hitem_ne_w, ↓reduceIte]; omega

/-! ### Lemma 8 (`incdeccounterlemma`) and Adaptive Counter Coupling -/

/-- Choose the deterministic `Inc` counter transposition for transitioning from state `s` under
random swap `r`. -/
private noncomputable def stateSwapInc {n : ℕ} (s : InsState n) (r : Fin (n - 1)) : Bool :=
  Classical.choose (exists_counter_swaps_of_frozenTransition
    (frozenList_randomSwap_transition s r))

/-- Choose the deterministic `Dec` counter transposition for transitioning from state `s` under
random swap `r`. -/
private noncomputable def stateSwapDec {n : ℕ} (s : InsState n) (r : Fin (n - 1)) : Bool :=
  Classical.choose (Classical.choose_spec (exists_counter_swaps_of_frozenTransition
    (frozenList_randomSwap_transition s r)))

private lemma stateSwap_spec {n : ℕ} (s : InsState n) (r : Fin (n - 1)) (Inc Dec : Fin n → ℕ)
    (hInv : Invariant2 (frozenFinalList s) s.l' Inc Dec) :
    Invariant2 (frozenFinalList (s.randomSwap r)) (s.randomSwap r).l'
      (stepInc Inc (s.l' ⟨r.val, by omega⟩) (s.l' ⟨r.val + 1, by omega⟩) (stateSwapInc s r))
      (stepDec Dec (s.l' ⟨r.val, by omega⟩) (s.l' ⟨r.val + 1, by omega⟩) (stateSwapDec s r)) := by
  unfold stateSwapInc stateSwapDec
  simpa [InsState.randomSwap_l'] using
    Classical.choose_spec (Classical.choose_spec (exists_counter_swaps_of_frozenTransition
      (frozenList_randomSwap_transition s r))) Inc Dec hInv

/-- Forbidden-bin injection `r ↦ s_t.l' r` for the `Inc` counter at step `t`. -/
def roundHitInc {n : ℕ} (s₀ : InsState n) (t : ℕ) (ω_pre : Fin t → Fin (n - 1)) :
    Fin (n - 1) ↪ Fin n where
  toFun r :=
    (s₀.run (InsState.extendSwaps s₀.two_le ω_pre) t).l' ⟨r.val, by omega⟩
  inj' r₁ r₂ h := by
    have := (s₀.run (InsState.extendSwaps s₀.two_le ω_pre) t).l'.injective h
    exact Fin.ext (by simpa using congrArg Fin.val this)

/-- Forbidden-bin injection `r ↦ s_t.l' (r + 1)` for the `Dec` counter at step `t`. -/
def roundHitDec {n : ℕ} (s₀ : InsState n) (t : ℕ) (ω_pre : Fin t → Fin (n - 1)) :
    Fin (n - 1) ↪ Fin n where
  toFun r :=
    (s₀.run (InsState.extendSwaps s₀.two_le ω_pre) t).l' ⟨r.val + 1, by omega⟩
  inj' r₁ r₂ h := by
    have := (s₀.run (InsState.extendSwaps s₀.two_le ω_pre) t).l'.injective h
    exact Fin.ext (by have := congrArg Fin.val this; dsimp only at this; omega)

/-- Adaptive `Inc` counter transposition at step `t`. -/
noncomputable def roundPermInc {n : ℕ} (s₀ : InsState n) (t : ℕ)
    (ω_step : Fin (t + 1) → Fin (n - 1)) : Equiv.Perm (Fin n) :=
  let ω_pre : Fin t → Fin (n - 1) := fun k ↦ ω_step ⟨k.val, by omega⟩
  let s_t := s₀.run (InsState.extendSwaps s₀.two_le ω_pre) t
  let r := ω_step ⟨t, Nat.lt_succ_self t⟩
  if stateSwapInc s_t.compStep r then
    Equiv.swap (s_t.l' ⟨r.val, by omega⟩) (s_t.l' ⟨r.val + 1, by omega⟩)
  else 1

/-- Adaptive `Dec` counter transposition at step `t`. -/
noncomputable def roundPermDec {n : ℕ} (s₀ : InsState n) (t : ℕ)
    (ω_step : Fin (t + 1) → Fin (n - 1)) : Equiv.Perm (Fin n) :=
  let ω_pre : Fin t → Fin (n - 1) := fun k ↦ ω_step ⟨k.val, by omega⟩
  let s_t := s₀.run (InsState.extendSwaps s₀.two_le ω_pre) t
  let r := ω_step ⟨t, Nat.lt_succ_self t⟩
  if stateSwapDec s_t.compStep r then
    Equiv.swap (s_t.l' ⟨r.val, by omega⟩) (s_t.l' ⟨r.val + 1, by omega⟩)
  else 1

/-- `Inc` counter vector after `m` steps starting from `s₀` under swap sequence `ω`. -/
noncomputable def roundIncCount {n : ℕ} (s₀ : InsState n) (m : ℕ)
    (ω : Fin m → Fin (n - 1)) : Fin n → ℕ :=
  adaptiveCount m (fun t _ ↦ roundHitInc s₀ t) (fun t _ ↦ roundPermInc s₀ t) ω

/-- `Dec` counter vector after `m` steps starting from `s₀` under swap sequence `ω`. -/
noncomputable def roundDecCount {n : ℕ} (s₀ : InsState n) (m : ℕ)
    (ω : Fin m → Fin (n - 1)) : Fin n → ℕ :=
  adaptiveCount m (fun t _ ↦ roundHitDec s₀ t) (fun t _ ↦ roundPermDec s₀ t) ω

private lemma roundIncCount_succ_eq_stepInc {n : ℕ} (s₀ : InsState n) (m : ℕ)
    (ω : Fin (m + 1) → Fin (n - 1)) :
    let ω_pre : Fin m → Fin (n - 1) := fun j ↦ ω ⟨j.val, by omega⟩
    let s_m := s₀.run (InsState.extendSwaps s₀.two_le ω_pre) m
    let r := ω ⟨m, Nat.lt_succ_self m⟩
    roundIncCount s₀ (m + 1) ω =
      stepInc (roundIncCount s₀ m ω_pre)
        (s_m.compStep.l' ⟨r.val, by omega⟩) (s_m.compStep.l' ⟨r.val + 1, by omega⟩)
        (stateSwapInc s_m.compStep r) := by
  intro ω_pre s_m r
  set u := s_m.l' ⟨r.val, by omega⟩
  set w := s_m.l' ⟨r.val + 1, by omega⟩
  funext x
  rw [roundIncCount, adaptiveCount_succ]
  simp only [Function.comp_apply, InsState.compStep_l']
  change Function.update (roundIncCount s₀ m ω_pre) (roundHitInc s₀ m ω_pre r)
      (roundIncCount s₀ m ω_pre (roundHitInc s₀ m ω_pre r) + 1) (roundPermInc s₀ m ω x) =
    stepInc (roundIncCount s₀ m ω_pre) u w (stateSwapInc s_m.compStep r) x
  have hu : roundHitInc s₀ m ω_pre r = u := rfl
  have hperm : roundPermInc s₀ m ω =
      if stateSwapInc s_m.compStep r then Equiv.swap u w else 1 := rfl
  have hne : u ≠ w := fun h ↦ by
    have := congrArg Fin.val (s_m.l'.injective h); dsimp only at this; omega
  rw [hu, hperm]
  cases hsw : stateSwapInc s_m.compStep r
  · rw [stepInc_false_apply]
    by_cases hx : x = u
    · subst x; simp
    · simp [hx]
  · rw [stepInc_true_apply _ hne]
    simp only [↓reduceIte]
    by_cases hx1 : x = u
    · subst x; simp [Ne.symm hne]
    · by_cases hx2 : x = w
      · subst x; simp [hx1]
      · simp [hx1, hx2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]

private lemma roundDecCount_succ_eq_stepDec {n : ℕ} (s₀ : InsState n) (m : ℕ)
    (ω : Fin (m + 1) → Fin (n - 1)) :
    let ω_pre : Fin m → Fin (n - 1) := fun j ↦ ω ⟨j.val, by omega⟩
    let s_m := s₀.run (InsState.extendSwaps s₀.two_le ω_pre) m
    let r := ω ⟨m, Nat.lt_succ_self m⟩
    roundDecCount s₀ (m + 1) ω =
      stepDec (roundDecCount s₀ m ω_pre)
        (s_m.compStep.l' ⟨r.val, by omega⟩) (s_m.compStep.l' ⟨r.val + 1, by omega⟩)
        (stateSwapDec s_m.compStep r) := by
  intro ω_pre s_m r
  set u := s_m.l' ⟨r.val, by omega⟩
  set w := s_m.l' ⟨r.val + 1, by omega⟩
  funext x
  rw [roundDecCount, adaptiveCount_succ]
  simp only [Function.comp_apply, InsState.compStep_l']
  change Function.update (roundDecCount s₀ m ω_pre) (roundHitDec s₀ m ω_pre r)
      (roundDecCount s₀ m ω_pre (roundHitDec s₀ m ω_pre r) + 1) (roundPermDec s₀ m ω x) =
    stepDec (roundDecCount s₀ m ω_pre) u w (stateSwapDec s_m.compStep r) x
  have hw : roundHitDec s₀ m ω_pre r = w := rfl
  have hperm : roundPermDec s₀ m ω =
      if stateSwapDec s_m.compStep r then Equiv.swap u w else 1 := rfl
  have hne : u ≠ w := fun h ↦ by
    have := congrArg Fin.val (s_m.l'.injective h); dsimp only at this; omega
  rw [hw, hperm]
  cases hsw : stateSwapDec s_m.compStep r
  · rw [stepDec_false_apply]
    by_cases hx : x = w
    · subst x; simp
    · simp [hx]
  · rw [stepDec_true_apply _ hne]
    simp only [↓reduceIte]
    by_cases hx1 : x = u
    · subst x; simp
    · by_cases hx2 : x = w
      · subst x; simp [hx1, hne]
      · simp [hx1, hx2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]

/-- **Lemma 8 (`incdeccounterlemma`, `main.tex:669-671`)**:
Starting at round start (`s₀.atRoundStart`), `roundIncCount` and `roundDecCount` increment `Inc(u)`
and `Dec(w)` and exchange at most one counter pair `(u, w)` on each step, maintaining
**Invariant 2** (and therefore **Invariant 1**) at every step `k` before round completion. -/
theorem roundCount_invariant2 {n : ℕ} {s₀ : InsState n} (hstart : s₀.atRoundStart)
    (m : ℕ) (ω : Fin m → Fin (n - 1))
    (hno_fin : ∀ j < m,
      (s₀.run (InsState.extendSwaps s₀.two_le ω) j).compFinishesRound = false) :
    Invariant2
      (frozenFinalList (s₀.run (InsState.extendSwaps s₀.two_le ω) m))
      (s₀.run (InsState.extendSwaps s₀.two_le ω) m).l'
      (roundIncCount s₀ m ω) (roundDecCount s₀ m ω) := by
  induction m with
  | zero =>
    rw [InsState.run_zero]
    have hfp : relativePerm (frozenFinalList s₀) s₀.l' = 1 := by
      have h1 := frozenFinalPerm_atRoundStart hstart
      exact Equiv.ext fun i ↦ by
        rw [relativePerm_apply, ← frozenFinalPerm_apply, h1]
    exact invariant2_of_relativePerm_one hfp _ _
  | succ m ih =>
    let ω_pre : Fin m → Fin (n - 1) := fun j ↦ ω ⟨j.val, by omega⟩
    have hpre_eq : ∀ j ≤ m,
        s₀.run (InsState.extendSwaps s₀.two_le ω_pre) j =
          s₀.run (InsState.extendSwaps s₀.two_le ω) j := fun j hj ↦
      InsState.run_congr s₀ j fun i hi ↦ by
        rw [InsState.extendSwaps_of_lt _ _ (lt_of_lt_of_le hi hj),
          InsState.extendSwaps_of_lt _ _ (by omega)]
    have hInv_prev : Invariant2
        (frozenFinalList (s₀.run (InsState.extendSwaps s₀.two_le ω_pre) m))
        (s₀.run (InsState.extendSwaps s₀.two_le ω_pre) m).l'
        (roundIncCount s₀ m ω_pre) (roundDecCount s₀ m ω_pre) :=
      ih ω_pre fun j hj ↦ by rw [hpre_eq j (le_of_lt hj)]; exact hno_fin j (by omega)
    set s_m := s₀.run (InsState.extendSwaps s₀.two_le ω_pre) m
    have hsm_eq : s_m = s₀.run (InsState.extendSwaps s₀.two_le ω) m :=
      hpre_eq m le_rfl
    have hnf : s_m.compFinishesRound = false := hsm_eq ▸ hno_fin m (Nat.lt_succ_self m)
    have hInv_comp : Invariant2 (frozenFinalList s_m.compStep) s_m.compStep.l'
        (roundIncCount s₀ m ω_pre) (roundDecCount s₀ m ω_pre) := by
      rw [frozenFinalList_compStep_of_not_finishes hnf, InsState.compStep_l']
      exact hInv_prev
    let r : Fin (n - 1) := ω ⟨m, Nat.lt_succ_self m⟩
    have hstep := stateSwap_spec s_m.compStep r
      (roundIncCount s₀ m ω_pre) (roundDecCount s₀ m ω_pre) hInv_comp
    have hnext_eq : s₀.run (InsState.extendSwaps s₀.two_le ω) (m + 1) =
        s_m.compStep.randomSwap r := by
      rw [InsState.run_succ, ← hsm_eq, InsState.extendSwaps_of_lt _ _ (Nat.lt_succ_self m)]
      exact InsState.ext (by simp) (by simp [r]) (by simp) (by simp)
    rw [hnext_eq, roundIncCount_succ_eq_stepInc s₀ m ω, roundDecCount_succ_eq_stepDec s₀ m ω]
    exact hstep

/-- Corollary of **Lemma 8**: Invariant 1 holds along the round trajectory. -/
theorem exists_counter_maintenance_strategy {n : ℕ} {s₀ : InsState n} (hstart : s₀.atRoundStart)
    (m : ℕ) (ω : Fin m → Fin (n - 1))
    (hno_fin : ∀ j < m,
      (s₀.run (InsState.extendSwaps s₀.two_le ω) j).compFinishesRound = false) :
    Invariant1
      (frozenFinalList (s₀.run (InsState.extendSwaps s₀.two_le ω) m))
      (s₀.run (InsState.extendSwaps s₀.two_le ω) m).l'
      (roundIncCount s₀ m ω) (roundDecCount s₀ m ω) :=
  invariant2_implies_invariant1 (roundCount_invariant2 hstart m ω hno_fin)

/-- Monotonicity of `∑ C_t^2` along any `adaptiveCount` process: adding a ball strictly increases
the sum of squares and permuting bin labels preserves it. -/
theorem adaptiveCount_sum_sq_mono {n : ℕ}
    (hit : ∀ t, (Fin t → Fin (n - 1)) → Fin (n - 1) ↪ Fin n)
    (perm : ∀ t, (Fin (t + 1) → Fin (n - 1)) → Equiv.Perm (Fin n))
    {k m : ℕ} (hkm : k ≤ m) (ω : Fin m → Fin (n - 1)) :
    ∑ x : Fin n,
        (adaptiveCount k (fun t _ ↦ hit t) (fun t _ ↦ perm t)
          (fun j : Fin k ↦ ω ⟨j.val, by omega⟩) x) ^ 2 ≤
      ∑ x : Fin n, (adaptiveCount m (fun t _ ↦ hit t) (fun t _ ↦ perm t) ω x) ^ 2 := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact le_rfl
    · have hkm' : k ≤ m := by omega
      let ω_pre : Fin m → Fin (n - 1) := fun j ↦ ω ⟨j.val, by omega⟩
      have hprev := ih hkm' ω_pre
      refine hprev.trans ?_
      set prev := adaptiveCount m (fun t _ ↦ hit t) (fun t _ ↦ perm t) ω_pre
      set x₀ := hit m ω_pre (ω ⟨m, Nat.lt_succ_self m⟩)
      set π := perm m ω
      have hstep_eq : ∑ x : Fin n,
            (adaptiveCount (m + 1) (fun t _ ↦ hit t) (fun t _ ↦ perm t) ω x) ^ 2 =
          ∑ x : Fin n, (Function.update prev x₀ (prev x₀ + 1) x) ^ 2 := by
        have hcomp := Equiv.sum_comp π (fun x ↦ (Function.update prev x₀ (prev x₀ + 1) x) ^ 2)
        refine Eq.trans ?_ hcomp
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [adaptiveCount_succ]
        rfl
      rw [hstep_eq]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hx : x = x₀
      · subst hx; simp only [Function.update_self]
        exact Nat.pow_le_pow_left (Nat.le_succ _) 2
      · simp [hx]

/-- Direct probabilistic tail bound on `badInvCount` throughout the first `m` steps of a round:
combining Lemmas 7 & 8, monotonicity of `∑ C_t^2`, and adaptive stochastic domination
(`adaptive_forbidden_bin_stoch_dom`). -/
theorem badInvCount_round_tail_prob {n : ℕ} {s₀ : InsState n} (hstart : s₀.atRoundStart)
    (m κ : ℕ) :
    swapProb n m s₀.two_le (fun ω ↦
      ∃ k ≤ m,
        (∀ j < k,
          (s₀.run (InsState.extendSwaps s₀.two_le ω) j).compFinishesRound = false) ∧
        4 * κ ≤ badInvCount (s₀.run (InsState.extendSwaps s₀.two_le ω) k)) ≤
      2 * ballsBinsProb m (n - 1) (by have := s₀.two_le; omega)
        (fun η ↦ κ ≤ ∑ i : Fin (n - 1), (binCount η i) ^ 2) := by
  have hsub : ∀ ω : Fin m → Fin (n - 1),
      (∃ k ≤ m,
        (∀ j < k,
          (s₀.run (InsState.extendSwaps s₀.two_le ω) j).compFinishesRound = false) ∧
        4 * κ ≤ badInvCount (s₀.run (InsState.extendSwaps s₀.two_le ω) k)) →
      (κ ≤ ∑ x : Fin n, (roundIncCount s₀ m ω x) ^ 2) ∨
      (κ ≤ ∑ x : Fin n, (roundDecCount s₀ m ω x) ^ 2) := by
    intro ω ⟨k, hkm, hnf, hbad⟩
    let ω_k : Fin k → Fin (n - 1) := fun j ↦ ω ⟨j.val, by omega⟩
    have hrun_eq : ∀ j ≤ k,
        s₀.run (InsState.extendSwaps s₀.two_le ω_k) j =
          s₀.run (InsState.extendSwaps s₀.two_le ω) j := fun j hj ↦
      InsState.run_congr s₀ j fun i hi ↦ by
        rw [InsState.extendSwaps_of_lt _ _ (lt_of_lt_of_le hi hj),
          InsState.extendSwaps_of_lt _ _ (by omega)]
    have h1 := exists_counter_maintenance_strategy hstart k ω_k fun j hj ↦ by
      rw [hrun_eq j (le_of_lt hj)]; exact hnf j hj
    have h7 := badInvCount_le_two_mul_sum_sq h1
    rw [hrun_eq k le_rfl] at h7
    have hmono_inc := adaptiveCount_sum_sq_mono (roundHitInc s₀) (roundPermInc s₀) hkm ω
    have hmono_dec := adaptiveCount_sum_sq_mono (roundHitDec s₀) (roundPermDec s₀) hkm ω
    change ∑ x : Fin n, (roundIncCount s₀ k ω_k x) ^ 2 ≤
      ∑ x : Fin n, (roundIncCount s₀ m ω x) ^ 2 at hmono_inc
    change ∑ x : Fin n, (roundDecCount s₀ k ω_k x) ^ 2 ≤
      ∑ x : Fin n, (roundDecCount s₀ m ω x) ^ 2 at hmono_dec
    by_contra hnot
    push Not at hnot
    omega
  have hmono := swapProb_mono (hn := s₀.two_le) hsub
  have hunion := swapProb_or_le (hn := s₀.two_le)
    (P := fun ω ↦ κ ≤ ∑ x : Fin n, (roundIncCount s₀ m ω x) ^ 2)
    (Q := fun ω ↦ κ ≤ ∑ x : Fin n, (roundDecCount s₀ m ω x) ^ 2)
  have hdom_inc : swapProb n m s₀.two_le
      (fun ω ↦ κ ≤ ∑ x : Fin n, (roundIncCount s₀ m ω x) ^ 2) ≤
      ballsBinsProb m (n - 1) (by have := s₀.two_le; omega)
        (fun η ↦ κ ≤ ∑ i : Fin (n - 1), (binCount η i) ^ 2) :=
    adaptive_forbidden_bin_stoch_dom s₀.two_le
      (m := m) (fun t _ ↦ roundHitInc s₀ t) (fun t _ ↦ roundPermInc s₀ t) κ
  have hdom_dec : swapProb n m s₀.two_le
      (fun ω ↦ κ ≤ ∑ x : Fin n, (roundDecCount s₀ m ω x) ^ 2) ≤
      ballsBinsProb m (n - 1) (by have := s₀.two_le; omega)
        (fun η ↦ κ ≤ ∑ i : Fin (n - 1), (binCount η i) ^ 2) :=
    adaptive_forbidden_bin_stoch_dom s₀.two_le
      (m := m) (fun t _ ↦ roundHitDec s₀ t) (fun t _ ↦ roundPermDec s₀ t) κ
  linarith

end Papers.arxiv_1805_03350
