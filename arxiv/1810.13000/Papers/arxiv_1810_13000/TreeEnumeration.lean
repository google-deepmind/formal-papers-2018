module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mélodie Lapointe, "Number of Orbits of Discrete Interval Exchanges", arXiv:1810.13000
(DMTCS 21(3), #17, 2019; DOI: 10.23638/DMTCS-21-3-17), https://arxiv.org/abs/1810.13000.
Original paper copyright © 2019 by the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_1810_13000.Tree

/-!
# Unique Parent and Tree Enumeration Theorem (Section 4)

Formalization of the uniqueness lemmas, unique-parent
corollary, Tree Enumeration Theorem (lines 562–704), and Section 4 errata
counterexamples of Mélodie Lapointe, *Number of Orbits of Discrete Interval Exchanges*
(`arXiv:1810.13000`; DMTCS **21**(3), 2019, #17), under standard Lean axioms.

## Source correspondence

- `number_orbits_diet.tex` (, lines 562–704):
  - Lemma  (lines 562–609): `lt_abs_transParam_of_abs_transParam_lt`.
  - Lemma  (lines 611–654): `exists_adjacent_abs_transParam_eq`,
    `blocksFun_ne_of_adjacent_abs_transParam_eq`,
    `exists_adjacent_abs_transParam_eq_and_blocksFun_ne`.
  - Corollary  (lines 656–675): `existsUnique_parent_of_isCircular`,
    `no_parent_ones_two`.
  - Tree Enumeration Theorem (lines 678–704): `existsUnique_treePath_of_isCircular`,
    `circularTreeEquiv`, `evalTreePath_circularTreeEquiv_symm`, `evalTreePath_length`,
    `evalTreePath_length_eq_two_iff`.

## Formalization Notes (`arXiv:1810.13000`, Section 4)

1. **Line 545 (`\delta_t` definition)**: omits factor `2` (`n - \sum_{j \le t} \lambda_j` vs
   `n - 2 \sum_{j \le t} \lambda_j`), witnessed by `deltaParam_comp1124_erratum`.
2. **Lemma  (line 613)**: `\lambda_d \neq \lambda_t` fails for `(1, 1)`
   (`ones_two_blocksFun_eq_erratum`).
3. **Corollary  (line 657) & Tree Enumeration Theorem (line 679)**: omit
   `2 ≤ c.length` (`c ≠ (1)`), refuted for `(1)` by `single_one_not_in_tree`.
4. **Proof of Corollary  (line 661)**: writes that the pivot parameter `s_t` is
   positive, whereas only `s_t ≠ 0` holds; witnessed for `(1, 2)` by `compOneTwo_transParam_neg`.
-/

public section

namespace Papers.arxiv_1810_13000

open _root_.Equiv _root_.Equiv.Perm

/-! ### 1. Uniqueness Lemmas (, , lines 562–654) -/

section UniquenessLemmas

private lemma orbitCount_zero_of_length_zero {n : ℕ} (c : Composition n) (hc : c.length = 0) :
    TauCeti.orbitCount (dietPerm c) = 0 := by
  have hn : n = 0 := by rw [← c.blocks_sum]; simp [List.length_eq_zero_iff.mp hc]
  rw [TauCeti.orbitCount_def]
  exact @Nat.card_of_isEmpty _ ⟨fun q ↦ Quotient.inductionOn q fun x ↦ Fin.elim0 (hn ▸ x)⟩

/-- **Lemma (, lines 562–609):** If `|(transParam c) t| < c.blocksFun t`,
then `(c.blocksFun i : ℤ) < |(transParam c) i|` for all `i ≠ t` (generalized to arbitrary
compositions `c`). -/
theorem lt_abs_transParam_of_abs_transParam_lt {n : ℕ} (c : Composition n) (t : Fin c.length)
    (hlt : |(transParam c) t| < (c.blocksFun t : ℤ)) :
    ∀ i : Fin c.length, i ≠ t → (c.blocksFun i : ℤ) < |(transParam c) i| := by
  intro i hi
  rw [abs_transParam_lt_iff_sizeUpTo] at hlt
  rw [← not_le, abs_transParam_le_iff_sizeUpTo]
  rintro ⟨hle1, hle2⟩
  rcases lt_or_gt_of_ne hi with hit | hti
  · have := c.monotone_sizeUpTo (by exact Nat.succ_le_of_lt hit : i.1 + 1 ≤ t.1); omega
  · have := c.monotone_sizeUpTo (by exact Nat.succ_le_of_lt hti : t.1 + 1 ≤ i.1); omega

/-- **Lemma (, part 1, lines 611–654):** If
`|(transParam c) t| = c.blocksFun t`, then an adjacent index `d ∈ {t - 1, t + 1}` satisfies
`|(transParam c) d| = c.blocksFun d` and `(c.blocksFun i : ℤ) < |(transParam c) i|` for
`i ∉ {t, d}` (generalized to arbitrary compositions `c`). -/
theorem exists_adjacent_abs_transParam_eq {n : ℕ} (c : Composition n)
    (t : Fin c.length) (heq : |(transParam c) t| = (c.blocksFun t : ℤ)) :
    ∃ d : Fin c.length, (d.1 + 1 = t.1 ∨ t.1 + 1 = d.1) ∧
      |(transParam c) d| = (c.blocksFun d : ℤ) ∧
      ∀ i : Fin c.length, i ≠ t → i ≠ d → (c.blocksFun i : ℤ) < |(transParam c) i| := by
  have hpos_b := c.one_le_blocksFun t
  have hne0 : (transParam c) t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at heq; omega
  have hsz_t := sizeUpTo_add_blocksFun c t
  have hn_pos := lt_of_lt_of_le hpos_b (c.blocksFun_le t)
  rcases lt_or_gt_of_ne hne0 with hneg | hpos
  · rw [abs_of_neg hneg] at heq
    have hmid : 2 * c.sizeUpTo t.1 = n := (transParam_eq_neg_blocksFun_iff c t).mp (by omega)
    have ht_pos : 0 < t.1 := by
      by_contra h0; rw [show t.1 = 0 by omega, c.sizeUpTo_zero] at hmid; omega
    let d : Fin c.length := ⟨t.1 - 1, by omega⟩
    have hadj : d.1 + 1 = t.1 := by dsimp [d]; omega
    have heq_d : |(transParam c) d| = (c.blocksFun d : ℤ) := by
      rw [(transParam_eq_blocksFun_iff c d).mpr (by rw [hadj]; exact hmid),
        abs_of_nonneg (Int.natCast_nonneg _)]
    refine ⟨d, Or.inl hadj, heq_d, fun i hit hid ↦ ?_⟩
    rw [← not_le, abs_transParam_le_iff_sizeUpTo]; rintro ⟨hle1, hle2⟩
    have h1 : i.1 ≠ t.1 := fun h ↦ hit (Fin.ext h)
    have h2 : i.1 ≠ d.1 := fun h ↦ hid (Fin.ext h)
    rcases show i.1 + 1 ≤ d.1 ∨ t.1 + 1 ≤ i.1 by dsimp [d] at h2 ⊢; omega with hlt | hlt
    · have := c.monotone_sizeUpTo hlt; have hsz_d := sizeUpTo_add_blocksFun c d
      rw [hadj] at hsz_d; have := c.one_le_blocksFun d; omega
    · have := c.monotone_sizeUpTo hlt; omega
  · rw [abs_of_nonneg hpos.le] at heq
    have hmid : 2 * c.sizeUpTo (t.1 + 1) = n := (transParam_eq_blocksFun_iff c t).mp heq
    have ht_lt : t.1 + 1 < c.length := by
      by_contra hge; rw [show t.1 + 1 = c.length by omega, c.sizeUpTo_length] at hmid; omega
    let d : Fin c.length := ⟨t.1 + 1, ht_lt⟩
    have heq_d : |(transParam c) d| = (c.blocksFun d : ℤ) := by
      rw [(transParam_eq_neg_blocksFun_iff c d).mpr hmid, abs_neg,
        abs_of_nonneg (Int.natCast_nonneg _)]
    refine ⟨d, Or.inr rfl, heq_d, fun i hit hid ↦ ?_⟩
    rw [← not_le, abs_transParam_le_iff_sizeUpTo]; rintro ⟨hle1, hle2⟩
    have h1 : i.1 ≠ t.1 := fun h ↦ hit (Fin.ext h)
    have h2 : i.1 ≠ d.1 := fun h ↦ hid (Fin.ext h)
    rcases show i.1 + 1 ≤ t.1 ∨ d.1 + 1 ≤ i.1 by dsimp [d] at h2 ⊢; omega with hlt | hlt
    · have := c.monotone_sizeUpTo hlt; omega
    · have := c.monotone_sizeUpTo hlt; have hsz_d := sizeUpTo_add_blocksFun c d
      have hd_eq : c.sizeUpTo d.1 = c.sizeUpTo (t.1 + 1) := rfl
      rw [hd_eq] at hsz_d; have := c.one_le_blocksFun d; omega

private lemma blocksFun_ne_of_succ_abs_eq {n : ℕ} (c : Composition n) (hc : IsCircular c)
    (hnot : c.blocks ≠ [1, 1]) {a b : Fin c.length} (hab : a.1 + 1 = b.1)
    (ha : |(transParam c) a| = (c.blocksFun a : ℤ))
    (hb : |(transParam c) b| = (c.blocksFun b : ℤ)) : c.blocksFun b ≠ c.blocksFun a := by
  intro heq_bf
  have hadj := adjacent_of_abs_transParam_le c (Fin.lt_def.mpr (by omega : a.1 < b.1))
    (le_of_eq ha) (le_of_eq hb)
  let c' := eraseBlock c a
  have hcirc' : IsCircular c' := by
    rw [isCircular_iff, ← orbitCount_dietPerm_eraseBlock_of_abs_transParam_eq c a ha]
    exact (isCircular_iff c).mp hc
  have hlen_c' : c'.length = c.length - 1 := eraseBlock_length c a
  have ha_len : a.1 < c'.length := by have := b.isLt; omega
  let a' : Fin c'.length := ⟨a.1, ha_len⟩
  have htp' : (transParam c') a' = 0 := by
    rw [transParam_eraseBlock_ge c a a' le_rfl,
      show (⟨a'.1 + 1, by dsimp [a']; omega⟩ : Fin c.length) = b from Fin.ext hab,
      hadj.2.2, heq_bf]; omega
  have hcnt := orbitCount_dietPerm_of_transParam_eq_zero c' a' htp'
  rw [(isCircular_iff c').mp hcirc'] at hcnt
  have hpos_bf' := c'.one_le_blocksFun a'
  have hlen2 : c.length = 2 := by
    by_contra hne2
    have := orbitCount_pos_of_length_pos (eraseBlock c' a')
      (by rw [eraseBlock_length, hlen_c']; omega)
    omega
  have hbf'_val : c'.blocksFun a' = c.blocksFun b := by
    rw [eraseBlock_blocksFun_ge c a a' le_rfl]; exact congrArg c.blocksFun (Fin.ext hab)
  rw [orbitCount_zero_of_length_zero (eraseBlock c' a') (by rw [eraseBlock_length, hlen_c']; omega),
    add_zero, hbf'_val] at hcnt
  have ha_lt : a.1 < 2 := by rw [← hlen2]; exact a.isLt
  have hb_lt : b.1 < 2 := by rw [← hlen2]; exact b.isLt
  have ha0_val : a.1 = 0 := by omega
  have hb1_val : b.1 = 1 := by omega
  have ha0 : a = ⟨0, by omega⟩ := Fin.ext ha0_val
  have hb1 : b = ⟨1, by omega⟩ := Fin.ext hb1_val
  have hc_blocks := length_two_blocks_eq c hlen2
  rw [← ha0, ← hb1, ← heq_bf, ← hcnt] at hc_blocks
  exact hnot hc_blocks

/-- **Lemma (, part 2, lines 611–636):** Under `IsCircular c` and
`c.blocks ≠ [1, 1]`, two adjacent indices `d, t` with `|(transParam c) t| = c.blocksFun t` and
`|(transParam c) d| = c.blocksFun d` have distinct block lengths `c.blocksFun d ≠ c.blocksFun t`. -/
theorem blocksFun_ne_of_adjacent_abs_transParam_eq {n : ℕ} (c : Composition n)
    (hc : IsCircular c) (hnot : c.blocks ≠ [1, 1]) {t d : Fin c.length}
    (hadj : d.1 + 1 = t.1 ∨ t.1 + 1 = d.1)
    (ht : |(transParam c) t| = (c.blocksFun t : ℤ))
    (hd : |(transParam c) d| = (c.blocksFun d : ℤ)) : c.blocksFun d ≠ c.blocksFun t := by
  rcases hadj with hdt | htd
  · exact (blocksFun_ne_of_succ_abs_eq c hc hnot hdt hd ht).symm
  · exact blocksFun_ne_of_succ_abs_eq c hc hnot htd ht hd

/-- **Lemma (, combined, lines 611–654):** If `c` is circular, `c ≠ (1, 1)`,
and `|(transParam c) t| = c.blocksFun t`, then there exists an adjacent index `d ∈ {t - 1, t + 1}`
satisfying `|(transParam c) d| = c.blocksFun d`, `c.blocksFun d ≠ c.blocksFun t`, and
`(c.blocksFun i : ℤ) < |(transParam c) i|` for all `i ∉ {t, d}`. -/
theorem exists_adjacent_abs_transParam_eq_and_blocksFun_ne {n : ℕ} (c : Composition n)
    (hc : IsCircular c) (hnot : c.blocks ≠ [1, 1]) (t : Fin c.length)
    (heq : |(transParam c) t| = (c.blocksFun t : ℤ)) :
    ∃ d : Fin c.length, (d.1 + 1 = t.1 ∨ t.1 + 1 = d.1) ∧
      |(transParam c) d| = (c.blocksFun d : ℤ) ∧
      c.blocksFun d ≠ c.blocksFun t ∧
      ∀ i : Fin c.length, i ≠ t → i ≠ d → (c.blocksFun i : ℤ) < |(transParam c) i| := by
  obtain ⟨d, hadj, hd, hrest⟩ := exists_adjacent_abs_transParam_eq c t heq
  exact ⟨d, hadj, hd, blocksFun_ne_of_adjacent_abs_transParam_eq c hc hnot hadj heq hd, hrest⟩

end UniquenessLemmas

/-! ### 2. Unique Parent and Tree Enumeration Theorem (lines 656–704) -/

section ParentAndEnumeration

private lemma transParam_subBlock_self {n : ℕ} (c : Composition n) (t : Fin c.length) (k : ℕ)
    (hk : k < c.blocksFun t) :
    (transParam (subBlock c t k hk)) ⟨t.1, by rw [subBlock_length]; exact t.isLt⟩ =
      (transParam c) t := by
  let c₀ := subBlock c t k hk
  let t₀ : Fin c₀.length := ⟨t.1, by rw [subBlock_length]; exact t.isLt⟩
  have hblocks_add : ((addBlock c₀) t₀ k).blocks = c.blocks := by
    simp only [addBlock_blocks, c₀, subBlock_blocks]; apply List.ext_getElem (by simp)
    intro j _ _; rw [List.getElem_set, List.getElem_set]
    split_ifs with hj
    · subst hj
      have hbf : c₀.blocksFun t₀ = c.blocksFun t - k := by
        change (c.blocks.set t.1 (c.blocksFun t - k))[t.1]'(by simp) = _
        rw [List.getElem_set]; simp
      rw [hbf]; exact Nat.sub_add_cancel hk.le
    · rfl
  let c₁ := (addBlock c₀) t₀ k
  have ht₁ : t.1 < c₁.length := by
    rw [← c₁.blocks_length, hblocks_add, c.blocks_length]; exact t.isLt
  have h1 : (transParam c₁) ⟨t.1, ht₁⟩ = (transParam c₀) t₀ := by
    rw [transParam_addBlock c₀ t₀ k ⟨t.1, ht₁⟩]; simp [t₀]
  have hn₁ : n - k + k = n := Nat.sub_add_cancel (hk.le.trans (c.blocksFun_le t))
  have h2 : (transParam c₁) ⟨t.1, ht₁⟩ = (transParam c) t := by
    rw [transParam_eq_sub_sizeUpTo c₁, transParam_eq_sub_sizeUpTo c]
    have hsz1 : c₁.sizeUpTo t.1 = c.sizeUpTo t.1 := by
      simp only [Composition.sizeUpTo]; rw [hblocks_add]
    have hsz2 : c₁.sizeUpTo (t.1 + 1) = c.sizeUpTo (t.1 + 1) := by
      simp only [Composition.sizeUpTo]; rw [hblocks_add]
    dsimp only at hsz1 hsz2 ⊢; rw [hsz1, hsz2, hn₁]
  exact h1.symm.trans h2

private lemma validTreeChild_type1_characterization {p c : Σ n, Composition n} {t : ℕ}
    (h : ValidTreeChild p (TreeStep.type1 t) c) :
    ∃ ht : t < c.2.length,
      |(transParam c.2) ⟨t, ht⟩| < (c.2.blocksFun ⟨t, ht⟩ : ℤ) ∧
      p.2.blocks = c.2.blocks.set t
        (c.2.blocksFun ⟨t, ht⟩ - ((transParam c.2) ⟨t, ht⟩).natAbs) := by
  rcases validTreeChild_iff.mp h with ⟨hs, rfl⟩
  rcases isValidStep_type1_iff.mp hs with ⟨htp, _⟩
  rw [applyTreeStep_type1]
  have ht_c : t < (addBlock p.2 ⟨t, htp⟩ (transParam p.2 ⟨t, htp⟩).natAbs).length := by
    rw [addBlock_length]; exact htp
  have htp_eq : (transParam (addBlock p.2 ⟨t, htp⟩ (transParam p.2 ⟨t, htp⟩).natAbs))
      ⟨t, ht_c⟩ = (transParam p.2) ⟨t, htp⟩ := by rw [transParam_addBlock]; simp
  have hbf_eq : (addBlock p.2 ⟨t, htp⟩ (transParam p.2 ⟨t, htp⟩).natAbs).blocksFun
      ⟨t, ht_c⟩ = p.2.blocksFun ⟨t, htp⟩ + (transParam p.2 ⟨t, htp⟩).natAbs := by
    rw [addBlock_blocksFun_eq]; simp
  refine ⟨ht_c, ?_, ?_⟩
  · dsimp only; rw [htp_eq, hbf_eq, Int.abs_eq_natAbs]; have := p.2.one_le_blocksFun ⟨t, htp⟩; omega
  · dsimp only; rw [addBlock_blocks, htp_eq, hbf_eq, Nat.add_sub_cancel]
    apply List.ext_getElem (by simp); intro j _ _; rw [List.getElem_set, List.getElem_set]
    split_ifs with hj <;> [subst hj; skip] <;> rfl

private lemma validTreeChild_type2_characterization {p c : Σ n, Composition n} {t : ℕ}
    (h : ValidTreeChild p (TreeStep.type2 t) c) :
    ∃ ht : t < c.2.length,
      |(transParam c.2) ⟨t, ht⟩| = (c.2.blocksFun ⟨t, ht⟩ : ℤ) ∧
      ((0 < (transParam c.2) ⟨t, ht⟩ ∧
          ∃ ht1 : t + 1 < c.2.length, c.2.blocksFun ⟨t + 1, ht1⟩ < c.2.blocksFun ⟨t, ht⟩) ∨
        ((transParam c.2) ⟨t, ht⟩ < 0 ∧
          ∃ ht0 : 0 < t, c.2.blocksFun ⟨t - 1, by omega⟩ < c.2.blocksFun ⟨t, ht⟩)) ∧
      p.2.blocks = c.2.blocks.eraseIdx t := by
  rcases validTreeChild_iff.mp h with ⟨hs, rfl⟩
  rcases isValidStep_type2_iff.mp hs with ⟨htp, hcond⟩
  rw [applyTreeStep_type2]
  have hpos_d := natAbs_deltaParam_pos_of_type2Cond hcond
  have hlen_c := insertBlock_length p.2 ⟨t, htp⟩ _ hpos_d
  have ht_c : t < (insertBlock p.2 ⟨t, htp⟩ (deltaParam p.2 ⟨t, htp⟩).natAbs hpos_d).length := by
    rw [hlen_c]; exact htp
  have htp_eq := transParam_insertBlock_self_eq_deltaParam p.2 ⟨t, htp⟩ _ hpos_d
  have hbf_eq := insertBlock_blocksFun_self p.2 ⟨t, htp⟩ _ hpos_d
  refine ⟨ht_c, ?_, ?_, ?_⟩
  · dsimp only; rw [htp_eq, hbf_eq, Int.abs_eq_natAbs]
  · dsimp only; rw [htp_eq, hbf_eq]; rw [type2Cond_def] at hcond
    rcases hcond with ⟨ht', hlt'⟩ | ⟨ht', hlt'⟩
    · left
      have hpos : 0 < deltaParam p.2 ⟨t, htp⟩ := by have := p.2.one_le_blocksFun ⟨t, ht'⟩; omega
      have hsucc : t + 1 <
          (insertBlock p.2 ⟨t, htp⟩ (deltaParam p.2 ⟨t, htp⟩).natAbs hpos_d).length := by
        rw [hlen_c]; exact Nat.succ_lt_succ ht'
      refine ⟨hpos, hsucc, ?_⟩
      rw [insertBlock_blocksFun_gt p.2 ⟨t, htp⟩ _ hpos_d ⟨t + 1, hsucc⟩ (Nat.lt_succ_self t),
        show (⟨(t + 1) - 1, by omega⟩ : Fin p.2.length) = ⟨t, ht'⟩ from Fin.ext (by simp)]
      dsimp only at hlt'; omega
    · right; dsimp only at ht' hlt'
      have hneg : deltaParam p.2 ⟨t, htp⟩ < 0 := by
        have := p.2.one_le_blocksFun ⟨t - 1, by omega⟩; omega
      refine ⟨hneg, ht', ?_⟩
      have hpred : t - 1 <
          (insertBlock p.2 ⟨t, htp⟩ (deltaParam p.2 ⟨t, htp⟩).natAbs hpos_d).length := by
        rw [hlen_c]; omega
      have hgt := insertBlock_blocksFun_lt p.2 ⟨t, htp⟩ _ hpos_d ⟨t - 1, hpred⟩
        (by dsimp only; omega)
      have hfin : (⟨(⟨t - 1, hpred⟩ : Fin _).1,
          Nat.lt_of_lt_of_le (by dsimp only; omega) (Nat.le_of_lt_succ htp)⟩ : Fin p.2.length) =
          ⟨(⟨t, htp⟩ : Fin (p.2.length + 1)).1 - 1, by dsimp only; omega⟩ := Fin.ext rfl
      rw [hgt, hfin]; dsimp only; omega
  · dsimp only; have her := insertBlock_eraseBlock_self p.2 ⟨t, htp⟩ _ hpos_d
    rw [eraseBlock_blocks] at her; exact her.symm

private lemma validTreeChild_unique {p₁ p₂ c : Σ n, Composition n} {s₁ s₂ : TreeStep}
    (h₁ : ValidTreeChild p₁ s₁ c) (h₂ : ValidTreeChild p₂ s₂ c) : p₁ = p₂ ∧ s₁ = s₂ := by
  cases s₁ with
  | type1 t₁ =>
    obtain ⟨ht₁, hlt₁, hp₁⟩ := validTreeChild_type1_characterization h₁
    cases s₂ with
    | type1 t₂ =>
      obtain ⟨ht₂, hlt₂, hp₂⟩ := validTreeChild_type1_characterization h₂
      have heq_t : t₁ = t₂ := by
        by_contra hne
        have := lt_abs_transParam_of_abs_transParam_lt c.2 ⟨t₁, ht₁⟩ hlt₁ ⟨t₂, ht₂⟩
          (fun h ↦ hne (congrArg Fin.val h).symm); omega
      subst heq_t; exact ⟨composition_ext_blocks (hp₁.trans hp₂.symm), rfl⟩
    | type2 t₂ =>
      obtain ⟨ht₂, heq₂, _, _⟩ := validTreeChild_type2_characterization h₂
      exfalso; by_cases heq_t : t₁ = t₂
      · subst heq_t; omega
      · have := lt_abs_transParam_of_abs_transParam_lt c.2 ⟨t₁, ht₁⟩ hlt₁ ⟨t₂, ht₂⟩
          (fun h ↦ heq_t (congrArg Fin.val h).symm); omega
  | type2 t₁ =>
    obtain ⟨ht₁, heq₁, hdir₁, hp₁⟩ := validTreeChild_type2_characterization h₁
    cases s₂ with
    | type1 t₂ =>
      obtain ⟨ht₂, hlt₂, _⟩ := validTreeChild_type1_characterization h₂
      exfalso; by_cases heq_t : t₁ = t₂
      · subst heq_t; omega
      · have := lt_abs_transParam_of_abs_transParam_lt c.2 ⟨t₂, ht₂⟩ hlt₂ ⟨t₁, ht₁⟩
          (fun h ↦ heq_t (congrArg Fin.val h)); omega
    | type2 t₂ =>
      obtain ⟨ht₂, heq₂, hdir₂, hp₂⟩ := validTreeChild_type2_characterization h₂
      have heq_t : t₁ = t₂ := by
        obtain ⟨d, hadj, hd_eq, hd_rest⟩ :=
          exists_adjacent_abs_transParam_eq c.2 ⟨t₁, ht₁⟩ heq₁
        dsimp only at hadj
        by_contra hne
        have hid : (⟨t₂, ht₂⟩ : Fin c.2.length) = d := by
          by_contra hne_d
          have := hd_rest ⟨t₂, ht₂⟩ (fun h ↦ hne (congrArg Fin.val h).symm) hne_d; omega
        have hid_val : d.1 = t₂ := (congrArg Fin.val hid).symm
        rcases hdir₁ with ⟨_, ht1_succ, _⟩ | ⟨_, _, _⟩
        · have hd_succ : d.1 = t₁ + 1 := by
            rcases hadj with hdt | htd
            · exfalso; have := adjacent_of_abs_transParam_le c.2
                (show d < ⟨t₁, ht₁⟩ from Fin.lt_def.mpr (by dsimp only; omega))
                (le_of_eq hd_eq) (le_of_eq heq₁); omega
            · exact htd.symm
          have ht₂_eq : t₂ = t₁ + 1 := by omega
          rcases hdir₂ with ⟨_, _⟩ | ⟨_, _, hbf2⟩
          · have := adjacent_of_abs_transParam_le c.2 (show (⟨t₁, ht₁⟩ : Fin c.2.length) <
              ⟨t₂, ht₂⟩ from Fin.lt_def.mpr (by dsimp only; omega))
              (le_of_eq heq₁) (le_of_eq heq₂); omega
          · rw [show (⟨t₂ - 1, by omega⟩ : Fin c.2.length) = ⟨t₁, ht₁⟩ from
                Fin.ext (by dsimp only; omega),
              show (⟨t₂, ht₂⟩ : Fin c.2.length) = ⟨t₁ + 1, ht1_succ⟩ from
                Fin.ext ht₂_eq] at hbf2; omega
        · have hd_pred : d.1 + 1 = t₁ := by
            rcases hadj with hdt | htd
            · exact hdt
            · exfalso; have := adjacent_of_abs_transParam_le c.2
                (show (⟨t₁, ht₁⟩ : Fin c.2.length) < d from Fin.lt_def.mpr (by dsimp only; omega))
                (le_of_eq heq₁) (le_of_eq hd_eq); omega
          have ht₂_eq : t₂ + 1 = t₁ := by omega
          rcases hdir₂ with ⟨_, ht2_succ, hbf2⟩ | ⟨_, _⟩
          · rw [show (⟨t₂ + 1, ht2_succ⟩ : Fin c.2.length) = ⟨t₁, ht₁⟩ from Fin.ext ht₂_eq,
              show (⟨t₂, ht₂⟩ : Fin c.2.length) = ⟨t₁ - 1, by omega⟩ from
                Fin.ext (by dsimp only; omega)] at hbf2; omega
          · have := adjacent_of_abs_transParam_le c.2 (show (⟨t₂, ht₂⟩ : Fin c.2.length) <
              ⟨t₁, ht₁⟩ from Fin.lt_def.mpr (by dsimp only; omega))
              (le_of_eq heq₂) (le_of_eq heq₁); omega
      subst heq_t; exact ⟨composition_ext_blocks (hp₁.trans hp₂.symm), rfl⟩

private lemma three_le_length_of_blocksFun_lt_adj {n : ℕ} (c : Composition n)
    (hlen : 2 ≤ c.length) {q other : Fin c.length}
    (hq_abs : |(transParam c) q| = (c.blocksFun q : ℤ))
    (hlt : c.blocksFun other < c.blocksFun q) (hadj : other.1 + 1 = q.1 ∨ q.1 + 1 = other.1) :
    3 ≤ c.length := by
  by_contra hlt3; have hlen2 : c.length = 2 := by omega
  obtain ⟨_, _, htp0, htp1⟩ := length_two_transParam_abs c hlen2
  have hq_lt : q.1 < 2 := by rw [← hlen2]; exact q.isLt
  have ho_lt : other.1 < 2 := by rw [← hlen2]; exact other.isLt
  rcases show (q.1 = 1 ∧ other.1 = 0) ∨ (q.1 = 0 ∧ other.1 = 1) by omega with
    ⟨hq1, ho0⟩ | ⟨hq0, ho1⟩
  · rw [show q = ⟨1, by omega⟩ from Fin.ext hq1,
      show other = ⟨0, by omega⟩ from Fin.ext ho0] at hlt hq_abs
    rw [htp1, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)] at hq_abs; omega
  · rw [show q = ⟨0, by omega⟩ from Fin.ext hq0,
      show other = ⟨1, by omega⟩ from Fin.ext ho1] at hlt hq_abs
    rw [htp0, abs_of_nonneg (Int.natCast_nonneg _)] at hq_abs; omega

/-- **Corollary (, lines 656–675):** Every circular composition `c` of length at
least `2` other than `(1, 1)` has a unique parent `(p, s)` in the tree of circular compositions. -/
theorem existsUnique_parent_of_isCircular {n : ℕ} (c : Composition n) (hlen : 2 ≤ c.length)
    (hc : IsCircular c) (hnot : c.blocks ≠ [1, 1]) :
    ∃! ps : (Σ m, Composition m) × TreeStep,
      2 ≤ ps.1.2.length ∧ IsCircular ps.1.2 ∧ ValidTreeChild ps.1 ps.2 ⟨n, c⟩ := by
  have hne0_all := transParam_ne_zero_of_isCircular hlen hc
  let t := pivotIndex c (by omega); have hle_t := abs_transParam_pivotIndex_le c (by omega)
  by_cases heq_t : |(transParam c) t| = (c.blocksFun t : ℤ)
  · obtain ⟨d, hadj, hd_eq, hne_bf, _⟩ :=
      exists_adjacent_abs_transParam_eq_and_blocksFun_ne c hc hnot t heq_t
    let q : Fin c.length := if c.blocksFun t < c.blocksFun d then d else t
    let other : Fin c.length := if c.blocksFun t < c.blocksFun d then t else d
    have hq_abs : |(transParam c) q| = (c.blocksFun q : ℤ) := by
      dsimp only [q]; split_ifs <;> assumption
    have hother_abs : |(transParam c) other| = (c.blocksFun other : ℤ) := by
      dsimp only [other]; split_ifs <;> assumption
    have hother_lt : c.blocksFun other < c.blocksFun q := by
      dsimp only [q, other]; split_ifs <;> omega
    have hadj_qo : other.1 + 1 = q.1 ∨ q.1 + 1 = other.1 := by
      dsimp only [q, other]; split_ifs
      · rcases hadj with h | h <;> [exact Or.inr h; exact Or.inl h]
      · exact hadj
    have hlen3 := three_le_length_of_blocksFun_lt_adj c hlen hq_abs hother_lt hadj_qo
    let p_comp := eraseBlock c q; let p : Σ m, Composition m := ⟨n - c.blocksFun q, p_comp⟩
    have hp_len : 2 ≤ p.2.length := by dsimp [p, p_comp]; rw [eraseBlock_length]; omega
    have hp_circ : IsCircular p.2 := by
      rw [isCircular_iff]; dsimp [p, p_comp]
      rw [← orbitCount_dietPerm_eraseBlock_of_abs_transParam_eq c q hq_abs]
      exact (isCircular_iff c).mp hc
    have hq_p : q.1 < p_comp.length + 1 := by
      dsimp [p_comp]; rw [eraseBlock_length]; have := q.isLt; omega
    have hdel_p : deltaParam p_comp ⟨q.1, hq_p⟩ = (transParam c) q := by
      rw [deltaParam_def]; dsimp only [p_comp]
      rw [eraseBlock_sizeUpTo_le c q le_rfl, transParam_eq_sub_two_mul_sizeUpTo c q,
        Nat.cast_sub (c.blocksFun_le q)]; omega
    have hcond : Type2Cond p_comp ⟨q.1, hq_p⟩ := by
      rw [type2Cond_def]
      rcases hadj_qo with h_oq | h_qo
      · have hadj_s := adjacent_of_abs_transParam_le c
          (show other < q from Fin.lt_def.mpr (by omega)) (le_of_eq hother_abs) (le_of_eq hq_abs)
        right; refine ⟨by dsimp only; omega, ?_⟩; rw [hdel_p, hadj_s.2.2]
        have hbf_lt : p_comp.blocksFun ⟨q.1 - 1, by
            have := (⟨q.1, hq_p⟩ : Fin (p_comp.length + 1)).isLt; omega⟩ = c.blocksFun other := by
          dsimp [p_comp]; rw [eraseBlock_blocksFun_lt c q _ (by dsimp only; omega)]
          exact congrArg c.blocksFun (Fin.ext (by dsimp only; omega))
        rw [hbf_lt]; omega
      · have hadj_s := adjacent_of_abs_transParam_le c
          (show q < other from Fin.lt_def.mpr (by omega)) (le_of_eq hq_abs) (le_of_eq hother_abs)
        left; have hq_lt' : q.1 < p_comp.length := by
          dsimp [p_comp]; rw [eraseBlock_length]; have := other.isLt; omega
        refine ⟨hq_lt', ?_⟩; rw [hdel_p, hadj_s.2.1]
        have hbf_ge : p_comp.blocksFun ⟨q.1, hq_lt'⟩ = c.blocksFun other := by
          dsimp [p_comp]; rw [eraseBlock_blocksFun_ge c q _ le_rfl]
          exact congrArg c.blocksFun (Fin.ext h_qo)
        rw [hbf_ge]; omega
    have hchild : ValidTreeChild p (TreeStep.type2 q.1) ⟨n, c⟩ := by
      refine validTreeChild_iff.mpr ⟨isValidStep_type2_iff.mpr ⟨hq_p, hcond⟩,
        composition_ext_blocks ?_⟩
      rw [applyTreeStep_type2]; dsimp only; rw [insertBlock_blocks]
      have hdel_abs : (deltaParam p_comp ⟨q.1, hq_p⟩).natAbs = c.blocksFun q := by
        rw [hdel_p]
        have hz : (((transParam c) q).natAbs : ℤ) = (c.blocksFun q : ℤ) := by
          rw [← Int.abs_eq_natAbs, hq_abs]
        exact Int.ofNat.inj hz
      have her := eraseBlock_insertBlock_self c q; rw [insertBlock_blocks] at her
      dsimp only [p]; rw [hdel_abs]; exact her
    refine ⟨(p, TreeStep.type2 q.1), ⟨hp_len, hp_circ, hchild⟩, ?_⟩
    rintro ⟨p', s'⟩ ⟨_, _, hchild'⟩; obtain ⟨hp_eq, hs_eq⟩ := validTreeChild_unique hchild' hchild
    exact Prod.ext hp_eq hs_eq
  · have hlt := natAbs_lt_of_abs_le_of_ne hle_t heq_t
    let m := ((transParam c) t).natAbs; let p_comp := subBlock c t m hlt
    let p : Σ m', Composition m' := ⟨n - m, p_comp⟩
    have hp_len : 2 ≤ p.2.length := by dsimp [p, p_comp]; rw [subBlock_length]; exact hlen
    have hp_circ : IsCircular p.2 := by
      rw [isCircular_iff]; dsimp [p, p_comp]
      rw [← orbitCount_dietPerm_subBlock c t hlt]; exact (isCircular_iff c).mp hc
    have ht_p : t.1 < p_comp.length := by dsimp [p_comp]; rw [subBlock_length]; exact t.isLt
    have htp_p := transParam_subBlock_self c t m hlt
    have hs_valid : IsValidStep p (TreeStep.type1 t.1) :=
      isValidStep_type1_iff.mpr ⟨ht_p, by dsimp [p]; rw [htp_p]; exact hne0_all t⟩
    have hchild : ValidTreeChild p (TreeStep.type1 t.1) ⟨n, c⟩ := by
      refine validTreeChild_iff.mpr ⟨hs_valid, ?_⟩
      rw [applyTreeStep_type1]; apply composition_ext_blocks
      dsimp only [p, p_comp]; rw [addBlock_blocks, subBlock_blocks, htp_p]
      apply List.ext_getElem (by simp); intro j _ _; rw [List.getElem_set, List.getElem_set]
      split_ifs with hj
      · subst hj
        have hbf : p_comp.blocksFun ⟨t.1, ht_p⟩ = c.blocksFun t - m := by
          change (c.blocks.set t.1 (c.blocksFun t - m))[t.1]'(by simp) = _
          rw [List.getElem_set]; simp
        rw [hbf]; exact Nat.sub_add_cancel hlt.le
      · rfl
    refine ⟨(p, TreeStep.type1 t.1), ⟨hp_len, hp_circ, hchild⟩, ?_⟩
    rintro ⟨p', s'⟩ ⟨_, _, hchild'⟩; obtain ⟨hp_eq, hs_eq⟩ := validTreeChild_unique hchild' hchild
    exact Prod.ext hp_eq hs_eq

/-- The root `(1, 1)` has no parent in the tree of circular compositions. -/
theorem no_parent_ones_two : ¬ ∃ p s, ValidTreeChild p s ⟨2, Composition.ones 2⟩ := by
  rintro ⟨p, s, hchild⟩
  obtain ⟨hs, heq⟩ := validTreeChild_iff.mp hchild
  have hp_len := two_le_length_of_isValidStep hs
  cases s with
  | type1 t =>
    rcases isValidStep_type1_iff.mp hs with ⟨ht, hne⟩; rw [applyTreeStep_type1] at heq
    have hm_pos := Int.natAbs_pos.mpr hne
    have hp_sum : p.2.length ≤ p.1 := by
      have h1 : (p.2.blocks.map (fun _ ↦ 1)).sum ≤ (p.2.blocks.map id).sum :=
        List.sum_le_sum fun x hx ↦ p.2.blocks_pos hx
      rw [List.map_id, p.2.blocks_sum] at h1
      have h2 : (p.2.blocks.map (fun _ ↦ 1)).sum = p.2.length := by rw [← p.2.blocks_length]; simp
      omega
    have hf : p.1 + (transParam p.2 ⟨t, ht⟩).natAbs = 2 := congrArg Sigma.fst heq; omega
  | type2 t =>
    have hlen : (applyTreeStep p (TreeStep.type2 t) hs).2.length = p.2.length + 1 := by
      rw [applyTreeStep_type2]; dsimp only; rw [insertBlock_length]
    have hlen2 : (applyTreeStep p (TreeStep.type2 t) hs).2.length = 2 := by rw [heq]; simp
    omega

private lemma evalTreePath_injective {w₁ w₂ : List TreeStep}
    (hw₁ : IsValidPath w₁) (hw₂ : IsValidPath w₂)
    (heq : evalTreePath w₁ hw₁ = evalTreePath w₂ hw₂) : w₁ = w₂ := by
  induction w₁ using List.reverseRecOn generalizing w₂ with
  | nil =>
    cases w₂ using List.reverseRecOn with
    | nil => rfl
    | append_singleton w₂' s₂ =>
      exfalso; obtain ⟨hw₂', hs₂⟩ := isValidPath_append.mp hw₂
      rw [evalTreePath_nil, evalTreePath_append w₂' s₂ hw₂' hs₂ hw₂] at heq
      exact no_parent_ones_two ⟨evalTreePath w₂' hw₂', s₂, validTreeChild_iff.mpr ⟨hs₂, heq.symm⟩⟩
  | append_singleton w₁' s₁ ih =>
    cases w₂ using List.reverseRecOn with
    | nil =>
      exfalso; obtain ⟨hw₁', hs₁⟩ := isValidPath_append.mp hw₁
      rw [evalTreePath_nil, evalTreePath_append w₁' s₁ hw₁' hs₁ hw₁] at heq
      exact no_parent_ones_two ⟨evalTreePath w₁' hw₁', s₁, validTreeChild_iff.mpr ⟨hs₁, heq⟩⟩
    | append_singleton w₂' s₂ =>
      obtain ⟨hw₁', hs₁⟩ := isValidPath_append.mp hw₁
      obtain ⟨hw₂', hs₂⟩ := isValidPath_append.mp hw₂
      rw [evalTreePath_append w₁' s₁ hw₁' hs₁ hw₁, evalTreePath_append w₂' s₂ hw₂' hs₂ hw₂] at heq
      obtain ⟨hp_eq, hs_eq⟩ := validTreeChild_unique
        (validTreeChild_iff.mpr ⟨hs₁, rfl⟩) (validTreeChild_iff.mpr ⟨hs₂, heq.symm⟩)
      subst hs_eq; rw [ih hw₁' hw₂' hp_eq]

private lemma exists_treePath_of_isCircular :
    ∀ c : Σ n, Composition n, 2 ≤ c.2.length → IsCircular c.2 →
      ∃ w : List TreeStep, ∃ hw : IsValidPath w, evalTreePath w hw = c := by
  intro c
  induction c using wellFounded_shortlexLT.induction with
  | h c ih =>
    rcases c with ⟨n, c⟩; intro hlen hc; dsimp only at hlen hc
    by_cases hroot : c.blocks = [1, 1]
    · refine ⟨[], isValidPath_nil, ?_⟩
      rw [evalTreePath_nil]; apply composition_ext_blocks; rw [hroot]; rfl
    · obtain ⟨⟨p, s⟩, ⟨hp_len, hp_circ, hchild⟩, _⟩ :=
        existsUnique_parent_of_isCircular c hlen hc hroot
      obtain ⟨hs, hstep⟩ := validTreeChild_iff.mp hchild
      obtain ⟨w, hw, heval⟩ := ih p (shortlexLT_of_validTreeChild hchild) hp_len hp_circ
      have hs' : IsValidStep (evalTreePath w hw) s := by rwa [heval]
      have hws : IsValidPath (w ++ [s]) := isValidPath_append.mpr ⟨hw, hs'⟩
      refine ⟨w ++ [s], hws, ?_⟩
      rw [evalTreePath_append w s hw hs' hws]; cases heval; exact hstep

/-- **Tree Enumeration Theorem (lines 678–704):** Every circular composition of length `≥ 2`
appears at a unique path in the tree of circular compositions. -/
theorem existsUnique_treePath_of_isCircular {n : ℕ} (c : Composition n) (hlen : 2 ≤ c.length)
    (hc : IsCircular c) :
    ∃! w : {w : List TreeStep // IsValidPath w}, evalTreePath w.1 w.2 = ⟨n, c⟩ := by
  obtain ⟨w, hw, heval⟩ := exists_treePath_of_isCircular ⟨n, c⟩ hlen hc
  refine ⟨⟨w, hw⟩, heval, fun ⟨w', hw'⟩ heval' ↦ Subtype.ext ?_⟩
  exact evalTreePath_injective hw' hw (heval'.trans heval.symm)

/-- Explicit bijection between valid tree paths and circular compositions of length `≥ 2`. -/
noncomputable def circularTreeEquiv :
    {w : List TreeStep // IsValidPath w} ≃
      {c : Σ n, Composition n // 2 ≤ c.2.length ∧ IsCircular c.2} :=
  Equiv.ofBijective
    (fun w ↦ ⟨evalTreePath w.1 w.2, evalTreePath_length_ge_two w.1 w.2,
      evalTreePath_isCircular w.1 w.2⟩)
    ⟨by rintro ⟨_, hw₁⟩ ⟨_, hw₂⟩ h
        exact Subtype.ext (evalTreePath_injective hw₁ hw₂ (congrArg Subtype.val h)),
     fun ⟨c, hlen, hc⟩ ↦ let ⟨w, hw, he⟩ := exists_treePath_of_isCircular c hlen hc
       ⟨⟨w, hw⟩, Subtype.ext he⟩⟩

/-- Forward evaluation of `circularTreeEquiv`. -/
@[simp] lemma circularTreeEquiv_apply (w : {w : List TreeStep // IsValidPath w}) :
    (circularTreeEquiv w).1 = evalTreePath w.1 w.2 := (rfl)

/-- Evaluating `circularTreeEquiv.symm c` recovers `c.1`. -/
lemma evalTreePath_circularTreeEquiv_symm
    (c : {c : Σ n, Composition n // 2 ≤ c.2.length ∧ IsCircular c.2}) :
    evalTreePath (circularTreeEquiv.symm c).1 (circularTreeEquiv.symm c).2 = c.1 :=
  congrArg Subtype.val (circularTreeEquiv.apply_symm_apply c)

/-- Exact length formula: `evalTreePath w hw` has length `2` plus the number of Type 2 steps. -/
theorem evalTreePath_length (w : List TreeStep) (hw : IsValidPath w) :
    (evalTreePath w hw).2.length =
      2 + (w.filter fun s ↦ match s with | .type1 _ => false | .type2 _ => true).length := by
  induction w using List.reverseRecOn with
  | nil => rw [evalTreePath_nil]; simp
  | append_singleton w s ih =>
    obtain ⟨hw', hs⟩ := isValidPath_append.mp hw
    rw [evalTreePath_append w s hw' hs hw, List.filter_append]
    cases s with
    | type1 t => rw [applyTreeStep_type1]; simp [addBlock_length, ih hw']
    | type2 t => rw [applyTreeStep_type2]; simp [insertBlock_length, ih hw']; omega

/-- A tree node has length `2` if and only if every step along its path is of Type 1. -/
theorem evalTreePath_length_eq_two_iff (w : List TreeStep) (hw : IsValidPath w) :
    (evalTreePath w hw).2.length = 2 ↔ ∀ s ∈ w, ∃ t, s = TreeStep.type1 t := by
  rw [evalTreePath_length, add_eq_left, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ let ⟨t, ht⟩ := h s hs; by simp [ht]⟩
  have hf := h s hs
  cases s with
  | type1 t => exact ⟨t, rfl⟩
  | type2 t => simp at hf

end ParentAndEnumeration

/-! ### 3. Section 4 Errata Counterexamples (`arXiv:1810.13000`) -/

section Section4Errata

/-- Counterexample to line 545 (`\delta_t = n - \sum_{j \le t} \lambda_j` without the factor of
`2`): for `(1, 1, 2, 4)` at `t = 4`, the omitted-factor formula evaluates to `0`, whereas
`deltaParam comp1124 ⟨4, _⟩ = -8`. -/
theorem deltaParam_comp1124_erratum :
    ((8 : ℤ) - (comp1124.sizeUpTo 4 : ℤ)) ≠
      deltaParam comp1124 ⟨4, by rw [comp1124_length]; decide⟩ := by
  have h1 : (8 : ℤ) - (comp1124.sizeUpTo 4 : ℤ) = 0 := by
    rw [Composition.sizeUpTo, comp1124_blocks]; decide
  have h2 : deltaParam comp1124 ⟨4, by rw [comp1124_length]; decide⟩ = -8 := by
    rw [deltaParam_def]; dsimp only; rw [Composition.sizeUpTo, comp1124_blocks]; decide
  rw [h1, h2]; decide

/-- Counterexample to the unconditional assertion `\lambda_d \neq \lambda_t` in Lemma
 (line 613): `(1, 1)` is circular with `|s_0| = \lambda_0 = 1` and
`|s_1| = \lambda_1 = 1`, yet `\lambda_1 = \lambda_0`. -/
theorem ones_two_blocksFun_eq_erratum :
    IsCircular (Composition.ones 2) ∧
      |(transParam (Composition.ones 2)) ⟨0, by decide⟩| =
        ((Composition.ones 2).blocksFun ⟨0, by decide⟩ : ℤ) ∧
      |(transParam (Composition.ones 2)) ⟨1, by decide⟩| =
        ((Composition.ones 2).blocksFun ⟨1, by decide⟩ : ℤ) ∧
      (Composition.ones 2).blocksFun ⟨1, by decide⟩ =
        (Composition.ones 2).blocksFun ⟨0, by decide⟩ := by
  obtain ⟨_, _, htp0, htp1⟩ := length_two_transParam_abs (Composition.ones 2) (by simp)
  have hbf0 : (Composition.ones 2).blocksFun ⟨0, by decide⟩ = 1 := by simp
  have hbf1 : (Composition.ones 2).blocksFun ⟨1, by decide⟩ = 1 := by simp
  refine ⟨isCircular_ones_two, ?_, ?_, by rw [hbf0, hbf1]⟩
  · rw [htp0, hbf0, hbf1]; decide
  · rw [htp1, hbf0]; decide

/-- Counterexample to the omission of `2 \le r` (`\lambda \neq (1)`) in Corollary
(line 657) and the Tree Enumeration Theorem (line 679): `(1)` is circular and distinct from
`(1, 1)`, yet has no parent in the tree and does not appear as `evalTreePath w hw`. -/
theorem single_one_not_in_tree :
    IsCircular (Composition.single 1 zero_lt_one) ∧
      (Composition.single 1 zero_lt_one).blocks ≠ [1, 1] ∧
      (¬ ∃ p s, ValidTreeChild p s ⟨1, Composition.single 1 zero_lt_one⟩) ∧
      ¬ ∃ w hw, evalTreePath w hw = ⟨1, Composition.single 1 zero_lt_one⟩ := by
  refine ⟨isCircular_single_one, by simp, ?_, ?_⟩
  · rintro ⟨p, s, hchild⟩
    have hlen := (two_le_length_of_validTreeChild hchild).2
    simp at hlen
  · rintro ⟨w, hw, heq⟩
    have hlen := evalTreePath_length_ge_two w hw
    rw [heq] at hlen; simp at hlen

/-- Counterexample to line 661 in the proof of Corollary  (`"and s_t is
positive"`): `(1, 2)` is circular and distinct from `(1, 1)`, yet every index `t` with
`|s_t| \le \lambda_t` has negative translation parameter (`t = 1`, `s_1 = -1 < 0`). -/
theorem compOneTwo_transParam_neg :
    let c := compTwo 1 2 (by decide) (by decide)
    IsCircular c ∧ c.blocks ≠ [1, 1] ∧
      (∀ t : Fin c.length, |(transParam c) t| ≤ (c.blocksFun t : ℤ) → (transParam c) t < 0) := by
  intro c
  have hlen : c.length = 2 := by simp [c, compTwo_length]
  have hbf0 : c.blocksFun ⟨0, by rw [hlen]; decide⟩ = 1 := compTwo_blocksFun_zero 1 2 _ _
  have hbf1 : c.blocksFun ⟨1, by rw [hlen]; decide⟩ = 2 := compTwo_blocksFun_one 1 2 _ _
  have h0 : transParam c ⟨0, by rw [hlen]; decide⟩ = 2 := transParam_compTwo_zero 1 2 _ _
  have h1 : transParam c ⟨1, by rw [hlen]; decide⟩ = -1 := transParam_compTwo_one 1 2 _ _
  have hcirc : IsCircular c := (isCircular_compTwo_iff 1 2 (by decide) (by decide)).mpr (by decide)
  refine ⟨hcirc, by simp [c, compTwo_blocks], ?_⟩
  intro t hle
  have ht_lt : t.1 < 2 := Nat.lt_of_lt_of_eq t.isLt hlen
  rcases show t.1 = 0 ∨ t.1 = 1 by omega with ht | ht
  · have ht0 : t = ⟨0, by rw [hlen]; decide⟩ := Fin.ext ht
    rw [ht0] at hle ⊢; rw [h0, hbf0] at hle; simp at hle
  · have ht1 : t = ⟨1, by rw [hlen]; decide⟩ := Fin.ext ht
    rw [ht1, h1]; decide

end Section4Errata

end Papers.arxiv_1810_13000
