module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erhard Aichinger, Florian Aichinger, "Dickson's Lemma, Higman's Theorem and Beyond: a survey of
some basic results in order theory", arXiv:1812.03024, https://arxiv.org/abs/1812.03024. Original
paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1812_03024.OrderBasics

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Dickson's Ordering and Upward Closed Subsets of `ℕ^m`

This module formalizes Section 4 (and Theorem 1.1) of Erhard Aichinger and Florian Aichinger,
*Dickson's Lemma, Higman's Theorem and Beyond: a survey of some basic results in order theory*
(`arXiv:1812.03024`), giving the direct Ramsey-theoretic proofs of Dickson's Lemma and Maclagan's
theorem on upward closed subsets of `(ℕ^m, ≤)`:

1. **Dickson's Lemma (`dickson_no_desc_no_antichain`)**: for every `m : ℕ`, the coordinatewise
   partial order on `Fin m → ℕ` has no descending chain and no antichain, proved directly by
   coloring `2`-element subsets of `ℕ` with `Fin m → Bool` via Infinite Ramsey.
2. **Height-function encoding (`upwardClosedHeight`)**: for `m ≥ 1` (i.e. `Fin (m + 1) → ℕ`),
   every upward closed subset `F : UpwardClosed (Fin (m + 1) → ℕ)` is encoded by the antitone
   height function `Φ_F : (Fin m → ℕ) → WithTop ℕ` mapping `a` to the least `c : ℕ` with
   `Fin.snoc a c ∈ F` (or `⊤` if none exists), satisfying `F ≤ G ↔ ∀ a, Φ_G a ≤ Φ_F a`.
3. **Antichain-freeness of `U(ℕ^m, ≤)` (`dickson_upwardClosed_no_asc_no_antichain`)**: for every
   `m : ℕ`, `(UpwardClosed (Fin m → ℕ), ⊆)` has no ascending chain and no antichain, proved
   directly via `3`-subset Infinite Ramsey coloring on `Φ_{F_i}`.

## Main declarations

- `Papers.arxiv_1812_03024.natVec_no_descendingChain`: `(Fin m → ℕ, ≤)` has no infinite descending
  chain.
- `Papers.arxiv_1812_03024.dickson_no_desc_no_antichain`: Theorem 1.1(1), `(Fin m → ℕ, ≤)` has no
  descending chain and no antichain.
- `Papers.arxiv_1812_03024.upwardClosedHeight`,
  `Papers.arxiv_1812_03024.upwardClosedHeight_le_coe_iff`,
  `Papers.arxiv_1812_03024.upwardClosedHeight_anti`,
  `Papers.arxiv_1812_03024.upwardClosed_le_iff_height_ge`: height-function encoding
  `Φ_F : (Fin m → ℕ) → WithTop ℕ` of upward closed subsets of `Fin (m + 1) → ℕ`.
- `Papers.arxiv_1812_03024.dickson_upwardClosed_no_asc_no_antichain`: Theorem 1.1(2),
  `(U(Fin m → ℕ, ≤), ⊆)` has no ascending chain and no antichain.
- `Papers.arxiv_1812_03024.dickson_thm`: combined statement of Theorem 1.1 for all `m : ℕ`.
-/

public section

namespace Papers.arxiv_1812_03024

section DicksonBase

/-- `(Fin m → ℕ, ≤)` has no infinite descending chain. -/
theorem natVec_no_descendingChain (m : ℕ) :
    ¬ ∃ a : ℕ → (Fin m → ℕ), IsDescendingChain a := by
  rintro ⟨a, ha⟩
  have hsum : ∀ i : ℕ, ∑ k : Fin m, a (i + 1) k < ∑ k : Fin m, a i k := by
    intro i
    obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp (ha i)
    have hex : ∃ k : Fin m, a (i + 1) k < a i k := by
      by_contra h
      push Not at h
      exact hne (funext fun k ↦ le_antisymm (hle k) (h k))
    obtain ⟨k, hk⟩ := hex
    exact Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨k, Finset.mem_univ k, hk⟩
  exact exists_no_desc_no_antichain_nat.1 ⟨fun i ↦ ∑ k : Fin m, a i k, hsum⟩

/-- **Dickson's Lemma (Direct Ramsey Proof)** (Theorem 1.1(1)): for every `m : ℕ`,
`(Fin m → ℕ, ≤)` has no descending chain and no antichain. -/
theorem dickson_no_desc_no_antichain (m : ℕ) :
    (¬ ∃ a : ℕ → (Fin m → ℕ), IsDescendingChain a) ∧
      (¬ ∃ a : ℕ → (Fin m → ℕ), IsAntichainSeq a) := by
  refine ⟨natVec_no_descendingChain m, ?_⟩
  rintro ⟨a, ha⟩
  classical
  let color : (Fin 2 → ℕ) → (Fin m → Bool) := fun v k ↦ decide (a (v 0) k ≤ a (v 1) k)
  obtain ⟨C, t, ht, hmono⟩ := exists_strictMono_tuple_color color
  have hpair {i j : ℕ} (hij : i < j) (k : Fin m) : decide (a (t i) k ≤ a (t j) k) = C k := by
    let v : Fin 2 → ℕ := fun r ↦ if r.1 = 0 then i else j
    have hv : StrictMono v := fun r s hrs ↦ by
      have hr : r.1 = 0 := by omega
      have hs : s.1 ≠ 0 := by omega
      simpa only [v, hr, hs, ↓reduceIte] using hij
    have heq := congrFun (hmono v hv) k
    simpa only [color, Function.comp_apply, v, Fin.val_zero, ↓reduceIte, Fin.val_one,
      one_ne_zero] using heq
  have hCtrue : ∀ k : Fin m, C k = true := by
    intro k
    by_contra hfalse
    have hCf : C k = false := Bool.eq_false_iff.mpr hfalse
    have hdesc : IsDescendingChain (fun i ↦ a (t i) k) := by
      intro i
      have h := hpair (Nat.lt_succ_self i) k
      rw [hCf, decide_eq_false_iff_not, not_le] at h
      exact h
    exact exists_no_desc_no_antichain_nat.1 ⟨_, hdesc⟩
  have hle : a (t 0) ≤ a (t 1) := by
    intro k
    have h := hpair Nat.zero_lt_one k
    rw [hCtrue k, decide_eq_true_eq] at h
    exact h
  exact (ht Nat.zero_lt_one).ne (ha (t 0) (t 1) hle)

end DicksonBase

section HeightEncoding

/-- For an upward closed subset `F : UpwardClosed (Fin (m + 1) → ℕ)` and a vector `a : Fin m → ℕ`,
`upwardClosedHeight F a` is the least `c : ℕ` with `Fin.snoc a c ∈ F`, or `⊤` (`∞`) when no such
`c` exists. -/
@[expose] noncomputable def upwardClosedHeight {m : ℕ} (F : UpwardClosed (Fin (m + 1) → ℕ))
    (a : Fin m → ℕ) : WithTop ℕ := by
  classical
  exact if h : ∃ c : ℕ, Fin.snoc (α := fun _ ↦ ℕ) a c ∈ F then (Nat.find h : WithTop ℕ) else ⊤

/-- Definitional characterization of `upwardClosedHeight`. -/
theorem upwardClosedHeight_def {m : ℕ} (F : UpwardClosed (Fin (m + 1) → ℕ)) (a : Fin m → ℕ) :
    upwardClosedHeight F a =
      (by
        classical
        exact if h : ∃ c : ℕ, Fin.snoc (α := fun _ ↦ ℕ) a c ∈ F then
          (Nat.find h : WithTop ℕ)
        else ⊤) :=
  rfl

/-- `upwardClosedHeight F a ≤ (c : WithTop ℕ)` if and only if `Fin.snoc a c ∈ F`. -/
@[grind =]
theorem upwardClosedHeight_le_coe_iff {m : ℕ} {F : UpwardClosed (Fin (m + 1) → ℕ)}
    {a : Fin m → ℕ} {c : ℕ} :
    upwardClosedHeight F a ≤ (c : WithTop ℕ) ↔ Fin.snoc (α := fun _ ↦ ℕ) a c ∈ F := by
  classical
  rw [upwardClosedHeight_def]
  split_ifs with h
  · rw [WithTop.coe_le_coe]
    constructor
    · intro hle
      have hvec : Fin.snoc (α := fun _ ↦ ℕ) a (Nat.find h) ≤ Fin.snoc (α := fun _ ↦ ℕ) a c := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa only [Fin.snoc_last] using hle
        · intro j
          simp only [Fin.snoc_castSucc, le_rfl]
      exact F.isUpperSet hvec (Nat.find_spec h)
    · intro hc
      exact Nat.find_min' h hc
  · simp only [top_le_iff, WithTop.coe_ne_top, false_iff]
    exact fun hc ↦ h ⟨c, hc⟩

/-- If `upwardClosedHeight F a = (c : WithTop ℕ)`, then `Fin.snoc a c ∈ F`. -/
theorem snoc_mem_of_upwardClosedHeight_eq_coe {m : ℕ} {F : UpwardClosed (Fin (m + 1) → ℕ)}
    {a : Fin m → ℕ} {c : ℕ} (h : upwardClosedHeight F a = (c : WithTop ℕ)) :
    Fin.snoc (α := fun _ ↦ ℕ) a c ∈ F :=
  upwardClosedHeight_le_coe_iff.mp h.le

/-- `upwardClosedHeight F` is antitone: `a ≤ b` implies
`upwardClosedHeight F b ≤ upwardClosedHeight F a`. -/
theorem upwardClosedHeight_anti {m : ℕ} (F : UpwardClosed (Fin (m + 1) → ℕ)) :
    Antitone (upwardClosedHeight F) := by
  intro a b hab
  cases h : upwardClosedHeight F a with
  | top => exact le_top
  | coe c =>
    have hmem : Fin.snoc (α := fun _ ↦ ℕ) a c ∈ F := snoc_mem_of_upwardClosedHeight_eq_coe h
    have hle : Fin.snoc (α := fun _ ↦ ℕ) a c ≤ Fin.snoc (α := fun _ ↦ ℕ) b c := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last, le_rfl]
      · intro j
        simpa only [Fin.snoc_castSucc] using hab j
    exact upwardClosedHeight_le_coe_iff.mpr (F.isUpperSet hle hmem)

/-- Inclusion of upward closed subsets of `Fin (m + 1) → ℕ` is equivalent to the reversed pointwise
order on their height functions `Φ_F`. -/
theorem upwardClosed_le_iff_height_ge {m : ℕ} (F G : UpwardClosed (Fin (m + 1) → ℕ)) :
    F ≤ G ↔ ∀ a : Fin m → ℕ, upwardClosedHeight G a ≤ upwardClosedHeight F a := by
  constructor
  · intro hFG a
    cases h : upwardClosedHeight F a with
    | top => exact le_top
    | coe c =>
      exact upwardClosedHeight_le_coe_iff.mpr (hFG (snoc_mem_of_upwardClosedHeight_eq_coe h))
  · intro h x hxF
    have hsnoc : Fin.snoc (α := fun _ ↦ ℕ) (Fin.init x) (x (Fin.last m)) = x := Fin.snoc_init_self x
    have hxF' : Fin.snoc (α := fun _ ↦ ℕ) (Fin.init x) (x (Fin.last m)) ∈ F := by rwa [hsnoc]
    have hle : upwardClosedHeight G (Fin.init x) ≤ (x (Fin.last m) : WithTop ℕ) :=
      (h (Fin.init x)).trans (upwardClosedHeight_le_coe_iff.mpr hxF')
    have hxG' : Fin.snoc (α := fun _ ↦ ℕ) (Fin.init x) (x (Fin.last m)) ∈ G :=
      upwardClosedHeight_le_coe_iff.mp hle
    rwa [hsnoc] at hxG'

private theorem withTop_nat_no_descendingChain :
    ¬ ∃ a : ℕ → WithTop ℕ, IsDescendingChain a := by
  rintro ⟨a, ha⟩
  have hnot_top : ∀ i : ℕ, a (i + 1) ≠ ⊤ := by
    intro i htop
    have hlt : a (i + 1) < a i := ha i
    rw [htop] at hlt
    exact not_top_lt hlt
  let b : ℕ → ℕ := fun i ↦ (a (i + 1)).untop (hnot_top i)
  have hdesc : IsDescendingChain b := by
    intro i
    have hlt : a (i + 2) < a (i + 1) := ha (i + 1)
    have h1 : (b (i + 1) : WithTop ℕ) = a (i + 2) := WithTop.coe_untop _ _
    have h2 : (b i : WithTop ℕ) = a (i + 1) := WithTop.coe_untop _ _
    rw [← h1, ← h2] at hlt
    exact WithTop.coe_lt_coe.mp hlt
  exact exists_no_desc_no_antichain_nat.1 ⟨b, hdesc⟩

/-- **Maclagan's Theorem (Direct 3-Ramsey Proof)** (Theorem 1.1(2)): for every `m : ℕ`,
`(UpwardClosed (Fin m → ℕ), ⊆)` has no ascending chain and no antichain. -/
theorem dickson_upwardClosed_no_asc_no_antichain (m : ℕ) :
    (¬ ∃ C : ℕ → UpwardClosed (Fin m → ℕ), IsAscendingChain C) ∧
      (¬ ∃ F : ℕ → UpwardClosed (Fin m → ℕ), IsAntichainSeq F) := by
  refine ⟨no_desc_and_no_antichain_iff_no_asc_upwardClosed.mp (dickson_no_desc_no_antichain m), ?_⟩
  cases m with
  | zero =>
    rintro ⟨F, hF⟩
    have hle : ∀ U V : UpwardClosed (Fin 0 → ℕ), U ≤ V ∨ V ≤ U := by
      intro U V
      by_cases hU : Fin.elim0 ∈ U
      · right
        intro x _
        rwa [Subsingleton.elim x Fin.elim0]
      · left
        intro x hxU
        exact absurd (Subsingleton.elim x Fin.elim0 ▸ hxU) hU
    rcases hle (F 0) (F 1) with h01 | h10
    · exact Nat.zero_ne_one (hF 0 1 h01)
    · exact Nat.one_ne_zero (hF 1 0 h10)
  | succ m =>
    cases m with
    | zero =>
      rintro ⟨F, hF⟩
      have htot : ∀ U V : UpwardClosed (Fin 1 → ℕ), U ≤ V ∨ V ≤ U := by
        intro U V
        by_contra h
        push Not at h
        obtain ⟨u, huU, huV⟩ := Set.not_subset.mp h.1
        obtain ⟨v, hvV, hvU⟩ := Set.not_subset.mp h.2
        rcases le_total (u 0) (v 0) with huv | hvu
        · have hle : u ≤ v := fun i ↦ by rwa [Fin.eq_zero i]
          exact hvU (U.isUpperSet hle huU)
        · have hle : v ≤ u := fun i ↦ by rwa [Fin.eq_zero i]
          exact huV (V.isUpperSet hle hvV)
      rcases htot (F 0) (F 1) with h01 | h10
      · exact Nat.zero_ne_one (hF 0 1 h01)
      · exact Nat.one_ne_zero (hF 1 0 h10)
    | succ k =>
      rintro ⟨F, hF⟩
      have hex (i j : ℕ) (hij : i < j) :
          ∃ a : Fin (k + 1) → ℕ,
            upwardClosedHeight (F j) a < upwardClosedHeight (F i) a := by
        have hnot : ¬ F j ≤ F i := fun hle ↦ hij.ne' (hF j i hle)
        rw [upwardClosed_le_iff_height_ge] at hnot
        push Not at hnot
        exact hnot
      classical
      let aPair (i j : ℕ) : Fin (k + 1) → ℕ :=
        if h : i < j then Classical.choose (hex i j h) else fun _ ↦ 0
      have haPair_spec {i j : ℕ} (hij : i < j) :
          upwardClosedHeight (F j) (aPair i j) < upwardClosedHeight (F i) (aPair i j) := by
        simp only [aPair, hij, ↓reduceDIte]
        exact Classical.choose_spec (hex i j hij)
      let color : (Fin 3 → ℕ) → (Fin (k + 1) → Bool) := fun v l ↦
        decide (aPair (v 0) (v 1) l ≤ aPair (v 1) (v 2) l)
      obtain ⟨C, t, ht, hmono⟩ := exists_strictMono_tuple_color color
      have htriple {i j r : ℕ} (hij : i < j) (hjr : j < r) (l : Fin (k + 1)) :
          decide (aPair (t i) (t j) l ≤ aPair (t j) (t r) l) = C l := by
        let v : Fin 3 → ℕ := fun p ↦ if p.1 = 0 then i else if p.1 = 1 then j else r
        have hv : StrictMono v := by
          intro p q hpq
          have hpq' : p.1 < q.1 := hpq
          have hp3 : p.1 < 3 := p.2
          have hq3 : q.1 < 3 := q.2
          dsimp only [v]
          split_ifs <;> omega
        have heq := congrFun (hmono v hv) l
        have h20 : (2 : ℕ) ≠ 0 := by omega
        have h21 : (2 : ℕ) ≠ 1 := by omega
        simpa only [color, Function.comp_apply, v, Fin.val_zero, Fin.val_one, Fin.val_two,
          ↓reduceIte, one_ne_zero, h20, h21] using heq
      have hCtrue : ∀ l : Fin (k + 1), C l = true := by
        intro l
        by_contra hfalse
        have hCf : C l = false := Bool.eq_false_iff.mpr hfalse
        have hdesc : IsDescendingChain (fun r ↦ aPair (t r) (t (r + 1)) l) := by
          intro r
          have h := htriple (Nat.lt_succ_self r) (Nat.lt_succ_self (r + 1)) l
          rw [hCf, decide_eq_false_iff_not, not_le] at h
          exact h
        exact exists_no_desc_no_antichain_nat.1 ⟨_, hdesc⟩
      have hdesc_phi :
          IsDescendingChain (fun r ↦ upwardClosedHeight (F (t r)) (aPair (t r) (t (r + 1)))) := by
        intro r
        have h1 : upwardClosedHeight (F (t (r + 1))) (aPair (t r) (t (r + 1))) <
            upwardClosedHeight (F (t r)) (aPair (t r) (t (r + 1))) :=
          haPair_spec (ht (Nat.lt_succ_self r))
        have hvec : aPair (t r) (t (r + 1)) ≤ aPair (t (r + 1)) (t (r + 2)) := by
          intro l
          have h := htriple (Nat.lt_succ_self r) (Nat.lt_succ_self (r + 1)) l
          rw [hCtrue l, decide_eq_true_eq] at h
          exact h
        have h2 : upwardClosedHeight (F (t (r + 1))) (aPair (t (r + 1)) (t (r + 2))) ≤
            upwardClosedHeight (F (t (r + 1))) (aPair (t r) (t (r + 1))) :=
          upwardClosedHeight_anti (F (t (r + 1))) hvec
        exact lt_of_le_of_lt h2 h1
      exact withTop_nat_no_descendingChain ⟨_, hdesc_phi⟩

/-- Combined **Dickson's Lemma and Maclagan's Theorem** (Theorem 1.1): for every `m : ℕ`,
`(Fin m → ℕ, ≤)` has no descending chain and no antichain, and
`(UpwardClosed (Fin m → ℕ), ⊆)` has no ascending chain and no antichain. -/
theorem dickson_thm (m : ℕ) :
    ((¬ ∃ a : ℕ → (Fin m → ℕ), IsDescendingChain a) ∧
      (¬ ∃ a : ℕ → (Fin m → ℕ), IsAntichainSeq a)) ∧
    ((¬ ∃ C : ℕ → UpwardClosed (Fin m → ℕ), IsAscendingChain C) ∧
      (¬ ∃ F : ℕ → UpwardClosed (Fin m → ℕ), IsAntichainSeq F)) :=
  ⟨dickson_no_desc_no_antichain m, dickson_upwardClosed_no_asc_no_antichain m⟩

/-- Concrete non-degenerate intended-domain sanity check for `m = 2`: `upwardClosedHeight` computes
`1` at `0` and `0` at `1` on the upward closed set generated by `(0, 1)` and `(1, 0)`. -/
example :
    let v01 : Fin 2 → ℕ := fun i ↦ if i = 0 then 0 else 1
    let v10 : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 0
    let F : UpwardClosed (Fin 2 → ℕ) := upwardClosure {v01, v10}
    upwardClosedHeight F (fun _ ↦ 0) = ((1 : ℕ) : WithTop ℕ) ∧
      upwardClosedHeight F (fun _ ↦ 1) = ((0 : ℕ) : WithTop ℕ) := by
  intro v01 v10 F
  constructor
  · apply le_antisymm
    · rw [upwardClosedHeight_le_coe_iff]
      refine ⟨v01, Set.mem_insert _ _, fun i ↦ ?_⟩
      fin_cases i <;> decide
    · by_contra hlt
      rw [not_le] at hlt
      have h0 : upwardClosedHeight F (fun _ ↦ 0) ≤ ((0 : ℕ) : WithTop ℕ) := by
        cases h : upwardClosedHeight F (fun _ ↦ 0) with
        | top => rw [h] at hlt; exact absurd hlt (not_lt_of_ge le_top)
        | coe c =>
          rw [h, WithTop.coe_lt_coe] at hlt
          exact WithTop.coe_le_coe.mpr (by omega)
      have hmem : Fin.snoc (α := fun _ ↦ ℕ) (fun _ : Fin 1 ↦ 0) (0 : ℕ) ∈ F :=
        upwardClosedHeight_le_coe_iff.mp h0
      rcases hmem with ⟨b, rfl | rfl, hle⟩
      · have h1 : v01 1 ≤ Fin.snoc (α := fun _ ↦ ℕ) (fun _ : Fin 1 ↦ 0) (0 : ℕ) 1 := hle 1
        have hsnoc1 : Fin.snoc (α := fun _ ↦ ℕ) (fun _ : Fin 1 ↦ 0) (0 : ℕ) 1 = 0 := by decide
        rw [hsnoc1] at h1
        simp [v01] at h1
      · have h0' : v10 0 ≤ Fin.snoc (α := fun _ ↦ ℕ) (fun _ : Fin 1 ↦ 0) (0 : ℕ) 0 := hle 0
        have hsnoc0 : Fin.snoc (α := fun _ ↦ ℕ) (fun _ : Fin 1 ↦ 0) (0 : ℕ) 0 = 0 := by decide
        rw [hsnoc0] at h0'
        simp [v10] at h0'
  · apply le_antisymm
    · rw [upwardClosedHeight_le_coe_iff]
      refine ⟨v10, Set.mem_insert_of_mem _ (Set.mem_singleton _), fun i ↦ ?_⟩
      fin_cases i <;> decide
    · cases h : upwardClosedHeight F (fun _ ↦ 1) with
      | top => exact le_top
      | coe c => exact WithTop.coe_le_coe.mpr (Nat.zero_le c)

end HeightEncoding

end Papers.arxiv_1812_03024
