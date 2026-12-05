module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Chyzak, Karen Yeats, "Bijections
   Between Łukasiewicz Walks and Generalized Tandem Walks", arXiv:1810.04117,
   https://arxiv.org/abs/1810.04117. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_04117.RaisingTokens

/-!
# General-$p$ Raising Algorithm vs Left-to-Right Parenthesis Matching
(`arXiv:1810.04117`, Section 6.4)

Establishes the structural invariants of `parenMatchLRAux` on `upishTokens` and `leftishTokens`
for quarter-plane $p$-tandem words `IsPTandemWord u`, and proves the forward LR invariant
`raiseGenPRun_lr_inv` relating every intermediate trace `raiseGenPRun p u = some tr` to
`parenMatchLRAux (upishTokens u) []` and `parenMatchLRAux (leftishTokens u) []`.

## Main declarations

- `upishTokens_lr_spec`: stack non-increasing order, index bounds, and `countP + count = p - k`
  conservation for `parenMatchLRAux (upishTokens u) []`.
- `leftishTokens_matches_opens_nodup`, `leftishTokens_lr_spec`: strict stack order, uniqueness
  of left endpoints in `matchesL ++ stkL`, and match counts for `parenMatchLRAux`.
- `raiseGenPRun_lr_inv`: complete inductive invariant for `raiseGenPRun p u` on
  any `IsPTandemWord u`.
-/

@[expose] public section

namespace Papers.arxiv_1810_04117

/-! ### List Helpers for LR Parenthesis Stacks -/

private lemma pairwise_ge_replicate {α : Type*} [Preorder α] (n : ℕ) (a : α) :
    (List.replicate n a).Pairwise (· ≥ ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.pairwise_cons]
    exact ⟨fun x hx => by rw [List.eq_of_mem_replicate hx], ih⟩

private lemma nodup_of_pairwise_lt {xs : List ℕ} (h : xs.Pairwise (· < ·)) : xs.Nodup :=
  h.imp (fun {_a _b} hab => Nat.ne_of_lt hab)

private lemma nodup_of_pairwise_gt {xs : List ℕ} (h : xs.Pairwise (· > ·)) : xs.Nodup :=
  h.imp (fun {_a _b} hab => Nat.ne_of_gt hab)

private lemma pairwise_lt_reverse_of_gt {xs : List ℕ} (h : xs.Pairwise (· > ·)) :
    xs.reverse.Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons] at h
    rw [List.reverse_cons, List.pairwise_append]
    refine ⟨ih h.2, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    rcases List.mem_singleton.mp hy with rfl
    exact h.1 x (List.mem_reverse.mp hx)

theorem snd_eq_of_nodup_map_fst {l : List (ℕ × ℕ)} (hn : (l.map Prod.fst).Nodup)
    {a b₁ b₂ : ℕ} (h1 : (a, b₁) ∈ l) (h2 : (a, b₂) ∈ l) : b₁ = b₂ := by
  induction l with
  | nil => cases h1
  | cons p l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with h20 | h2'
      · exact congrArg Prod.snd h20.symm
      · exact absurd (List.mem_map.mpr ⟨(a, b₂), h2', rfl⟩) hn.1
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact absurd (List.mem_map.mpr ⟨(a, b₁), h1', rfl⟩) hn.1
      · exact ih hn.2 h1' h2'

private lemma upishTokens_stack_pos_of_isPTandemWord {p : ℕ} {u : List (PTandemStep p)}
    (hu : IsPTandemWord (u ++ [.southEast])) :
    0 < (parenMatchLRAux (upishTokens u) []).2.length := by
  have hu_pref : IsPTandemWord u := isPTandemWord_prefix hu ⟨[.southEast], rfl⟩
  have hbal_full := hu (u ++ [.southEast]) (List.prefix_refl _)
  have hbal_tok := upishTokensFrom_balance (p := p) (j := 0) (u ++ [.southEast])
  rw [upishTokensFrom_append, upishTokensFrom_cons, upishTokensFrom_nil, List.append_nil,
    ← upishTokens_def, upishLetterTokens_southEast] at hbal_tok
  obtain ⟨_, hcnts⟩ :=
    parenMatchLRAux_counts_of_balanced (isParenBalancedPrefix_upishTokens hu_pref)
  simp only [List.countP_append, List.countP_cons, List.countP_nil,
    ParenToken.isOpen_closeTok, ParenToken.isClose_closeTok, Bool.false_eq_true,
    ↓reduceIte, add_zero] at hbal_tok
  have h2 := hbal_full.2
  omega

private lemma leftishTokens_take_le_of_isPTandemWord {p : ℕ} {u : List (PTandemStep p)}
    {k : Fin (p + 1)} (hu : IsPTandemWord (u ++ [.up k])) :
    k.1 ≤ (parenMatchLRAux (leftishTokens u) []).2.length := by
  have hu_pref : IsPTandemWord u := isPTandemWord_prefix hu ⟨[.up k], rfl⟩
  have hbal_full := hu (u ++ [.up k]) (List.prefix_refl _)
  have hbal_tok := leftishTokensFrom_balance (p := p) (j := 0) (u ++ [.up k])
  rw [leftishTokensFrom_append, leftishTokensFrom_cons, leftishTokensFrom_nil,
    List.append_nil, ← leftishTokens_def, leftishLetterTokens_up] at hbal_tok
  obtain ⟨_, hcnts⟩ :=
    parenMatchLRAux_counts_of_balanced (isParenBalancedPrefix_leftishTokens hu_pref)
  obtain ⟨hro, hrc⟩ := countP_replicate_closeTok k.1 (0 + u.length)
  simp only [List.countP_append, hro, hrc, add_zero] at hbal_tok
  have h1 := hbal_full.1
  omega

/-! ### Part 1: Structural LR Parenthesis Invariants on `IsPTandemWord` -/

theorem upishTokens_lr_spec {p : ℕ} {u : List (PTandemStep p)} (hu : IsPTandemWord u) :
    let ru := parenMatchLRAux (upishTokens u) []
    ru.2.Pairwise (· ≥ ·) ∧
    (∀ x ∈ ru.2, x < u.length ∧ ∃ k : Fin (p + 1), k.1 < p ∧ u[x]? = some (.up k)) ∧
    (∀ pr ∈ ru.1, pr.1 < pr.2 ∧ pr.2 < u.length ∧ u[pr.2]? = some .southEast ∧
      ∃ k : Fin (p + 1), k.1 < p ∧ u[pr.1]? = some (.up k)) ∧
    (∀ j < u.length, ∀ k : Fin (p + 1), u[j]? = some (.up k) →
      ru.1.countP (fun pr => decide (pr.1 = j)) + ru.2.count j = p - k.1) := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    have hu_pref : IsPTandemWord u := isPTandemWord_prefix hu ⟨[a], rfl⟩
    obtain ⟨ih_pw, ih_stk, ih_pairs, ih_cnt⟩ := ih hu_pref
    set ru := parenMatchLRAux (upishTokens u) []
    have hr_eq : parenMatchLRAux (upishTokens (u ++ [a])) [] =
        let r_step := parenMatchLRAux (upishLetterTokens p u.length a) ru.2
        (ru.1 ++ r_step.1, r_step.2) := by
      rw [upishTokens_append_singleton, parenMatchLRAux_append]
    rw [hr_eq]; dsimp only
    cases a with
    | up k =>
      simp only [upishLetterTokens_up, parenMatchLRAux_replicate_openTok, List.append_nil]
      refine ⟨?_, fun x hx => ?_, fun pr hpr => ?_, fun j hj k' hjk => ?_⟩
      · rw [List.pairwise_append]
        refine ⟨pairwise_ge_replicate _ _, ih_pw, fun x hx y hy => ?_⟩
        rw [List.eq_of_mem_replicate hx]
        exact (ih_stk y hy).1.le
      · rw [List.mem_append] at hx
        rcases hx with hx | hx
        · obtain ⟨_, hx_eq⟩ := List.mem_replicate.mp hx
          subst hx_eq
          refine ⟨by simp, k, by omega, by simp⟩
        · obtain ⟨h1, k', hk', h2⟩ := ih_stk x hx
          exact ⟨by simp; omega, k', hk', by rw [List.getElem?_append_left h1]; exact h2⟩
      · obtain ⟨h1, h2, h3, k', hk', h4⟩ := ih_pairs pr hpr
        exact ⟨h1, by simp; omega, by rw [List.getElem?_append_left h2]; exact h3, k', hk',
          by rw [List.getElem?_append_left (by omega)]; exact h4⟩
      · simp only [List.length_append, List.length_singleton] at hj
        by_cases hju : j < u.length
        · rw [List.getElem?_append_left hju] at hjk
          have hrep : (List.replicate (p - k.1) u.length).count j = 0 :=
            List.count_eq_zero.mpr fun hmem => by
              have := (List.mem_replicate.mp hmem).2; omega
          rw [List.count_append, hrep, zero_add]
          exact ih_cnt j hju k' hjk
        · obtain rfl : j = u.length := by omega
          rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
            Option.some.injEq] at hjk
          obtain rfl := PTandemStep.up.inj hjk
          have hc1 : ru.1.countP (fun pr => decide (pr.1 = u.length)) = 0 :=
            List.countP_eq_zero.mpr fun pr hpr => by
              obtain ⟨h1, h2, _⟩ := ih_pairs pr hpr
              simp only [decide_eq_true_eq]; omega
          have hc2 : ru.2.count u.length = 0 := List.count_eq_zero.mpr fun hmem => by
            have := (ih_stk u.length hmem).1; omega
          rw [hc1, List.count_append, hc2, zero_add, add_zero, List.count_replicate]
          simp
    | southEast =>
      have hpos : 0 < ru.2.length := upishTokens_stack_pos_of_isPTandemWord hu
      cases hstk : ru.2 with
      | nil => simp [hstk] at hpos
      | cons top stk' =>
        rw [hstk] at ih_pw ih_stk ih_cnt
        simp only [upishLetterTokens_southEast, parenMatchLRAux_cons_closeTok_cons,
          parenMatchLRAux_nil]
        obtain ⟨htop_lt, ktop, hktop_lt, htop_eq⟩ := ih_stk top List.mem_cons_self
        refine ⟨(List.pairwise_cons.mp ih_pw).2, fun x hx => ?_, fun pr hpr => ?_,
          fun j hj k' hjk => ?_⟩
        · obtain ⟨h1, k', hk', h2⟩ := ih_stk x (List.mem_cons_of_mem _ hx)
          exact ⟨by simp; omega, k', hk', by rw [List.getElem?_append_left h1]; exact h2⟩
        · rw [List.mem_append, List.mem_singleton] at hpr
          rcases hpr with hpr | rfl
          · obtain ⟨h1, h2, h3, k', hk', h4⟩ := ih_pairs pr hpr
            exact ⟨h1, by simp; omega, by rw [List.getElem?_append_left h2]; exact h3, k', hk',
              by rw [List.getElem?_append_left (by omega)]; exact h4⟩
          · exact ⟨htop_lt, by simp, by simp, ktop, hktop_lt,
              by rw [List.getElem?_append_left htop_lt]; exact htop_eq⟩
        · simp only [List.length_append, List.length_singleton] at hj
          by_cases hju : j < u.length
          · rw [List.getElem?_append_left hju] at hjk
            have hih := ih_cnt j hju k' hjk
            rw [List.countP_append, List.countP_cons, List.countP_nil, zero_add]
            by_cases hjtop : top = j
            · subst hjtop
              rw [List.count_cons_self] at hih
              simp only [decide_true, ↓reduceIte]
              omega
            · rw [List.count_cons_of_ne hjtop] at hih
              simp only [decide_eq_true_eq, hjtop, ↓reduceIte, add_zero]
              exact hih
          · obtain rfl : j = u.length := by omega
            rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hjk
            cases hjk

theorem leftishTokens_matches_opens_nodup {p : ℕ} (u : List (PTandemStep p)) :
    let rl := parenMatchLRAux (leftishTokens u) []
    (rl.1.map Prod.fst ++ rl.2).Nodup := by
  have hperm := parenMatchLRAux_opens_perm (leftishTokens u) ([] : List ℕ)
  rw [List.append_nil] at hperm
  have hnodup : (parenOpens (leftishTokens u)).Nodup :=
    nodup_of_pairwise_lt (parenOpens_leftishTokensFrom_spec (p := p) (j := 0) u).2
  exact hperm.nodup_iff.mpr hnodup

private lemma leftishTokens_lr_spec_core {p : ℕ} {u : List (PTandemStep p)} (hu : IsPTandemWord u) :
    let rl := parenMatchLRAux (leftishTokens u) []
    rl.2.Pairwise (· > ·) ∧
    (∀ x ∈ rl.2, x < u.length ∧ u[x]? = some .southEast) ∧
    (∀ pr ∈ rl.1, pr.1 < pr.2 ∧ pr.2 < u.length ∧ u[pr.1]? = some .southEast ∧
      ∃ k : Fin (p + 1), 0 < k.1 ∧ u[pr.2]? = some (.up k)) ∧
    (∀ orig < u.length, ∀ k : Fin (p + 1), u[orig]? = some (.up k) → 0 < k.1 →
      rl.1.countP (fun pr => decide (pr.2 = orig)) = k.1) := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    have hu_pref : IsPTandemWord u := isPTandemWord_prefix hu ⟨[a], rfl⟩
    obtain ⟨ih_pw, ih_stk, ih_pairs, ih_cnt⟩ := ih hu_pref
    set rl := parenMatchLRAux (leftishTokens u) []
    have hr_eq : parenMatchLRAux (leftishTokens (u ++ [a])) [] =
        let r_step := parenMatchLRAux (leftishLetterTokens p u.length a) rl.2
        (rl.1 ++ r_step.1, r_step.2) := by
      rw [leftishTokens_append_singleton, parenMatchLRAux_append]
    rw [hr_eq]; dsimp only
    cases a with
    | southEast =>
      simp only [leftishLetterTokens_southEast, parenMatchLRAux_cons_openTok,
        parenMatchLRAux_nil, List.append_nil]
      refine ⟨List.pairwise_cons.mpr ⟨fun x hx => (ih_stk x hx).1, ih_pw⟩,
        fun x hx => ?_, fun pr hpr => ?_, fun orig horig k hok hk => ?_⟩
      · rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨by simp, by simp⟩
        · obtain ⟨h1, h2⟩ := ih_stk x hx
          exact ⟨by simp; omega, by rw [List.getElem?_append_left h1]; exact h2⟩
      · obtain ⟨h1, h2, h3, k, hk, h4⟩ := ih_pairs pr hpr
        exact ⟨h1, by simp; omega, by rw [List.getElem?_append_left (by omega)]; exact h3,
          k, hk, by rw [List.getElem?_append_left h2]; exact h4⟩
      · simp only [List.length_append, List.length_singleton] at horig
        have horig_lt : orig < u.length := by
          by_contra hge
          obtain rfl : orig = u.length := by omega
          simp at hok
        rw [List.getElem?_append_left horig_lt] at hok
        exact ih_cnt orig horig_lt k hok hk
    | up k =>
      have hle : k.1 ≤ rl.2.length := leftishTokens_take_le_of_isPTandemWord hu
      simp only [leftishLetterTokens_up, parenMatchLRAux_replicate_closeTok k.1 u.length rl.2 hle]
      refine ⟨ih_pw.drop, fun x hx => ?_, fun pr hpr => ?_, fun orig horig k' hok hk' => ?_⟩
      · obtain ⟨h1, h2⟩ := ih_stk x (List.mem_of_mem_drop hx)
        exact ⟨by simp; omega, by rw [List.getElem?_append_left h1]; exact h2⟩
      · rw [List.mem_append] at hpr
        rcases hpr with hpr | hpr
        · obtain ⟨h1, h2, h3, k', hk', h4⟩ := ih_pairs pr hpr
          exact ⟨h1, by simp; omega, by rw [List.getElem?_append_left (by omega)]; exact h3,
            k', hk', by rw [List.getElem?_append_left h2]; exact h4⟩
        · rw [List.mem_map] at hpr
          rcases hpr with ⟨x, hx, rfl⟩
          have hk_pos : 0 < k.1 := by
            by_contra h0
            have hk0 : k.1 = 0 := by omega
            simp [hk0] at hx
          obtain ⟨hx_lt, hx_se⟩ := ih_stk x (List.mem_of_mem_take hx)
          exact ⟨hx_lt, by simp, by rw [List.getElem?_append_left hx_lt]; exact hx_se,
            k, hk_pos, by simp⟩
      · simp only [List.length_append, List.length_singleton] at horig
        by_cases hou : orig < u.length
        · rw [List.getElem?_append_left hou] at hok
          have hrep : ((rl.2.take k.1).map (fun a => (a, u.length))).countP
              (fun pr => decide (pr.2 = orig)) = 0 :=
            List.countP_eq_zero.mpr fun pr hpr => by
              rw [List.mem_map] at hpr
              rcases hpr with ⟨x, _, rfl⟩
              simp only [decide_eq_true_eq]; omega
          rw [List.countP_append, hrep, add_zero]
          exact ih_cnt orig hou k' hok hk'
        · obtain rfl : orig = u.length := by omega
          rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
            Option.some.injEq] at hok
          obtain rfl := PTandemStep.up.inj hok
          have hc1 : rl.1.countP (fun pr => decide (pr.2 = u.length)) = 0 :=
            List.countP_eq_zero.mpr fun pr hpr => by
              obtain ⟨_, h2, _⟩ := ih_pairs pr hpr
              simp only [decide_eq_true_eq]; omega
          have hc2 : ((rl.2.take k.1).map (fun a => (a, u.length))).countP
              (fun pr => decide (pr.2 = u.length)) = k.1 := by
            have hall : ∀ pr ∈ (rl.2.take k.1).map (fun a => (a, u.length)),
                decide (pr.2 = u.length) = true := fun pr hpr => by
              rw [List.mem_map] at hpr; rcases hpr with ⟨x, _, rfl⟩; simp
            rw [List.countP_eq_length.mpr hall, List.length_map, List.length_take_of_le hle]
          rw [List.countP_append, hc1, hc2, zero_add]

theorem leftishTokens_lr_spec {p : ℕ} {u : List (PTandemStep p)} (hu : IsPTandemWord u) :
    let rl := parenMatchLRAux (leftishTokens u) []
    rl.2.Pairwise (· > ·) ∧
    (∀ x ∈ rl.2, x < u.length ∧ u[x]? = some .southEast) ∧
    (∀ pr ∈ rl.1, pr.1 < pr.2 ∧ pr.2 < u.length ∧ u[pr.1]? = some .southEast ∧
      ∃ k : Fin (p + 1), 0 < k.1 ∧ u[pr.2]? = some (.up k)) ∧
    (rl.1.map Prod.fst ++ rl.2).Nodup ∧
    (∀ orig < u.length, ∀ k : Fin (p + 1), u[orig]? = some (.up k) → 0 < k.1 →
      rl.1.countP (fun pr => decide (pr.2 = orig)) = k.1) := by
  obtain ⟨h1, h2, h3, h4⟩ := leftishTokens_lr_spec_core hu
  exact ⟨h1, h2, h3, leftishTokens_matches_opens_nodup u, h4⟩

private lemma pairwise_gt_take_reverse_spec {stk : List ℕ} (hpw : stk.Pairwise (· > ·))
    {m : ℕ} (hm0 : 0 < m) (hmle : m ≤ stk.length) :
    ∃ idx1 rest, (stk.take m).reverse = idx1 :: rest ∧
      (idx1 :: rest).length = m ∧ (idx1 :: rest).Pairwise (· < ·) ∧
      (idx1 :: rest).Perm (stk.take m) ∧
      (∀ x ∈ idx1 :: rest, x ∈ stk) ∧
      (∀ x ∈ stk, x ∉ idx1 :: rest → ∀ y ∈ idx1 :: rest, x < y) := by
  have hlen : (stk.take m).reverse.length = m := by
    rw [List.length_reverse, List.length_take_of_le hmle]
  cases hrev : (stk.take m).reverse with
  | nil => rw [hrev, List.length_nil] at hlen; omega
  | cons idx1 rest =>
    rw [hrev] at hlen
    have hperm : (idx1 :: rest).Perm (stk.take m) := hrev ▸ List.reverse_perm (stk.take m)
    have hlt : (idx1 :: rest).Pairwise (· < ·) := hrev ▸ pairwise_lt_reverse_of_gt hpw.take
    refine ⟨idx1, rest, rfl, hlen, hlt, hperm,
      fun x hx => List.mem_of_mem_take (hperm.subset hx), fun x hx hnot y hy => ?_⟩
    have hnot_take : x ∉ stk.take m := fun hm => hnot (hperm.mem_iff.mpr hm)
    have hmem_drop : x ∈ stk.drop m := by
      have hx' : x ∈ stk.take m ++ stk.drop m := by rwa [List.take_append_drop]
      rcases List.mem_append.mp hx' with h1 | h2
      · exact absurd h1 hnot_take
      · exact h2
    have hpw_app : (stk.take m ++ stk.drop m).Pairwise (· > ·) := by
      rwa [List.take_append_drop]
    exact (List.pairwise_append.mp hpw_app).2.2 y (hperm.subset hy) x hmem_drop

private lemma getElem?_some_lt {α : Type*} {xs : List α} {j : ℕ} {a : α}
    (h : xs[j]? = some a) : j < xs.length := by
  by_contra hge; push Not at hge
  rw [List.getElem?_eq_none hge] at h; cases h

private lemma pairwise_ge_le_head {x : ℕ} {xs : List ℕ}
    (hpw : (x :: xs).Pairwise (· ≥ ·)) : ∀ y ∈ x :: xs, y ≤ x := by
  rw [List.pairwise_cons] at hpw
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact le_rfl
  · exact hpw.1 y hy

/-! ### Part 2: Main Left-to-Right Invariant for `raiseGenPRun` -/

theorem raiseGenPRun_lr_inv {p : ℕ} {u : List (PTandemStep p)} (hu : IsPTandemWord u) :
    let ru := parenMatchLRAux (upishTokens u) []
    let rl := parenMatchLRAux (leftishTokens u) []
    ∃ tr : RaisingTrace,
      raiseGenPRun p u = some tr ∧
      tr.word.length = u.length ∧
      (∀ (j : ℕ), u[j]? = some (.up 0) →
        tr.word[j]? =
          some ⟨(ru.1.countP (fun pr => decide (pr.1 = j)) : ℤ), ru.2.count j, 0⟩) ∧
      (∀ (j : ℕ) (k : Fin (p + 1)), k.1 ≠ 0 → u[j]? = some (.up k) →
        ∃ idx1 < j, u[idx1]? = some .southEast ∧ (idx1, j) ∈ rl.1 ∧
          (∀ se', (se', j) ∈ rl.1 → idx1 ≤ se') ∧
          (idx1, j) ∈ tr.raisedBy ∧
          tr.word[j]? = some ⟨-1, ru.2.count j, ((j - idx1 : ℕ) : ℤ)⟩) ∧
      (∀ (j : ℕ), u[j]? = some .southEast →
        (j ∈ rl.2 → tr.word[j]? = some ⟨-1, 1, -1⟩) ∧
        (∀ orig, (j, orig) ∈ rl.1 → (∀ se', (se', orig) ∈ rl.1 → j ≤ se') →
          tr.word[j]? =
            some ⟨(ru.1.countP (fun pr => decide (pr.1 = orig)) : ℤ), 0, -1⟩) ∧
        (∀ orig se', (j, orig) ∈ rl.1 → (se', orig) ∈ rl.1 → se' < j →
          tr.word[j]? = some ⟨-1, 0, -1⟩)) ∧
      tr.raisedBy.Nodup ∧
      tr.frozenBy.Nodup ∧
      (∀ pr, pr ∈ tr.raisedBy ↔
        pr ∈ ru.1 ∨ (pr ∈ rl.1 ∧ ∀ se', (se', pr.2) ∈ rl.1 → pr.1 ≤ se')) ∧
      (∀ pr, pr ∈ tr.frozenBy ↔
        pr ∈ rl.1 ∧ ∃ se', se' < pr.1 ∧ (se', pr.2) ∈ rl.1) ∧
      (∀ pr ∈ tr.raisedBy, pr.1 < pr.2 ∧ pr.2 < u.length) ∧
      (∀ pr ∈ tr.frozenBy, pr.1 < pr.2 ∧ pr.2 < u.length) := by
  induction u using List.reverseRecOn with
  | nil =>
    refine ⟨RaisingTrace.empty, rfl, rfl, fun j hj => by simp at hj,
      fun j k _ hj => by simp at hj, fun j hj => by simp at hj,
      List.nodup_nil, List.nodup_nil, ?_, ?_, ?_, ?_⟩
    · intro pr; simp
    · intro pr; simp
    · intro pr hpr; simp at hpr
    · intro pr hpr; simp at hpr
  | append_singleton u a ih =>
    have hu_pref : IsPTandemWord u := isPTandemWord_prefix hu ⟨[a], rfl⟩
    obtain ⟨tr, htr_run, htr_len, ih_up0, ih_upPos, ih_se, ih_rnodup, ih_fnodup,
      ih_rmem, ih_fmem, ih_rrng, ih_frng⟩ := ih hu_pref
    set ru := parenMatchLRAux (upishTokens u) []
    set rl := parenMatchLRAux (leftishTokens u) []
    have hru_spec := upishTokens_lr_spec hu_pref
    have hrl_spec := leftishTokens_lr_spec hu_pref
    dsimp only at hru_spec hrl_spec
    have hru_app : parenMatchLRAux (upishTokens (u ++ [a])) [] =
        let r_step := parenMatchLRAux (upishLetterTokens p u.length a) ru.2
        (ru.1 ++ r_step.1, r_step.2) := by
      rw [upishTokens_append_singleton, parenMatchLRAux_append]
    have hrl_app : parenMatchLRAux (leftishTokens (u ++ [a])) [] =
        let r_step := parenMatchLRAux (leftishLetterTokens p u.length a) rl.2
        (rl.1 ++ r_step.1, r_step.2) := by
      rw [leftishTokens_append_singleton, parenMatchLRAux_append]
    cases a with
    | up k =>
      have hru' : parenMatchLRAux (upishTokens (u ++ [.up k])) [] =
          (ru.1, List.replicate (p - k.1) u.length ++ ru.2) := by
        rw [hru_app]
        simp [upishLetterTokens_up, parenMatchLRAux_replicate_openTok]
      by_cases hk0 : k.1 = 0
      · obtain rfl : k = 0 := Fin.ext hk0
        have hrl' : parenMatchLRAux (leftishTokens (u ++ [.up 0])) [] = rl := by
          rw [hrl_app]
          simp [leftishLetterTokens_up]
        refine ⟨⟨tr.word ++ [⟨0, p, 0⟩], tr.raisedBy, tr.frozenBy⟩, ?_, ?_, ?_, ?_, ?_,
          ih_rnodup, ih_fnodup, ?_, ?_, ?_, ?_⟩
        · rw [raiseGenPRun_step, htr_run, Option.bind_some, raiseGenPStep_up_zero]
        · simp [htr_len]
        · intro j hj
          rw [hru']; dsimp only
          by_cases hju : j < u.length
          · rw [List.getElem?_append_left hju] at hj
            rw [List.getElem?_append_left (by omega)]
            have hrep : (List.replicate (p - (0 : Fin (p + 1)).1) u.length).count j = 0 :=
              List.count_eq_zero.mpr fun hm => by
                have := (List.mem_replicate.mp hm).2; omega
            rw [List.count_append, hrep, zero_add]
            exact ih_up0 j hj
          · have hj_lt := getElem?_some_lt hj
            simp only [List.length_append, List.length_singleton] at hj_lt
            obtain rfl : j = u.length := by omega
            rw [List.getElem?_append_right htr_len.le, htr_len, Nat.sub_self,
              List.getElem?_cons_zero]
            have hc1 : ru.1.countP (fun pr => decide (pr.1 = u.length)) = 0 :=
              List.countP_eq_zero.mpr fun pr hpr => by
                have := (hru_spec.2.2.1 pr hpr).1
                have := (hru_spec.2.2.1 pr hpr).2.1
                simp only [decide_eq_true_eq]; omega
            have hc2 : (List.replicate (p - (0 : Fin (p + 1)).1) u.length ++ ru.2).count
                u.length = p := by
              have hrc : ru.2.count u.length = 0 := List.count_eq_zero.mpr fun hmem => by
                have := (hru_spec.2.1 u.length hmem).1; omega
              rw [List.count_append, hrc, add_zero, List.count_replicate]
              simp
            rw [hc1, hc2]; rfl
        · intro j k' hk' hj
          rw [hru', hrl']; dsimp only
          have hj_lt := getElem?_some_lt hj
          simp only [List.length_append, List.length_singleton] at hj_lt
          have hju : j < u.length := by
            by_contra hge
            obtain rfl : j = u.length := by omega
            rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
              Option.some.injEq] at hj
            obtain rfl := PTandemStep.up.inj hj
            exact hk' rfl
          rw [List.getElem?_append_left hju] at hj
          obtain ⟨idx1, hidx1_lt, hidx1_se, hrl1, hmin, hrby, hword⟩ := ih_upPos j k' hk' hj
          have hrep : (List.replicate (p - (0 : Fin (p + 1)).1) u.length).count j = 0 :=
            List.count_eq_zero.mpr fun hm => by
              have := (List.mem_replicate.mp hm).2; omega
          refine ⟨idx1, hidx1_lt, by rw [List.getElem?_append_left (by omega)]; exact hidx1_se,
            hrl1, hmin, hrby, ?_⟩
          rw [List.getElem?_append_left (by omega), List.count_append, hrep, zero_add]
          exact hword
        · intro j hj
          rw [hru', hrl']; dsimp only
          have hj_lt := getElem?_some_lt hj
          simp only [List.length_append, List.length_singleton] at hj_lt
          have hju : j < u.length := by
            by_contra hge
            have hj_eq : j = u.length := by omega
            rw [hj_eq, List.getElem?_append_right le_rfl, Nat.sub_self,
              List.getElem?_cons_zero] at hj
            cases hj
          rw [List.getElem?_append_left hju] at hj
          obtain ⟨hs1, hs2, hs3⟩ := ih_se j hj
          rw [List.getElem?_append_left (by omega)]
          exact ⟨hs1, hs2, hs3⟩
        · intro pr; rw [hru', hrl']; exact ih_rmem pr
        · intro pr; rw [hrl']; exact ih_fmem pr
        · intro pr hpr; obtain ⟨h1, h2⟩ := ih_rrng pr hpr; exact ⟨h1, by simp; omega⟩
        · intro pr hpr; obtain ⟨h1, h2⟩ := ih_frng pr hpr; exact ⟨h1, by simp; omega⟩
      · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
        have hle : k.1 ≤ rl.2.length := leftishTokens_take_le_of_isPTandemWord hu
        have hrl' : parenMatchLRAux (leftishTokens (u ++ [.up k])) [] =
            (rl.1 ++ (rl.2.take k.1).map (fun x => (x, u.length)), rl.2.drop k.1) := by
          rw [hrl_app]
          simp only [leftishLetterTokens_up,
            parenMatchLRAux_replicate_closeTok k.1 u.length rl.2 hle]
        obtain ⟨idx1, rest, hrev, htake_len, htake_pw, htake_perm, htake_sub, htake_gt⟩ :=
          pairwise_gt_take_reverse_spec hrl_spec.1 hk_pos hle
        have hneg_iff : ∀ (j : ℕ) (hj : j < tr.word.length),
            isRaisableNegMod (tr.word[j]'hj) = true ↔ j ∈ rl.2 := by
          intro j hj
          have hju : j < u.length := by omega
          have hget : tr.word[j]? = some (tr.word[j]'hj) := List.getElem?_eq_getElem hj
          cases hua : u[j] with
          | up k' =>
            have hua' : u[j]? = some (.up k') := by rw [List.getElem?_eq_getElem hju, hua]
            have hnot : j ∉ rl.2 := fun hm => by
              have := (hrl_spec.2.1 j hm).2; rw [hua'] at this; cases this
            by_cases hk'0 : k'.1 = 0
            · obtain rfl : k' = 0 := Fin.ext hk'0
              have hw := ih_up0 j hua'
              rw [hget, Option.some.injEq] at hw
              simp [isRaisableNegMod_iff, hw, hnot]
            · obtain ⟨_, _, _, _, _, _, hw⟩ := ih_upPos j k' hk'0 hua'
              rw [hget, Option.some.injEq] at hw
              simp only [isRaisableNegMod_iff, hw, hnot, iff_false, not_and]
              intro _; omega
          | southEast =>
            have hua' : u[j]? = some .southEast := by rw [List.getElem?_eq_getElem hju, hua]
            by_cases hm : j ∈ rl.2
            · have hw := (ih_se j hua').1 hm
              rw [hget, Option.some.injEq] at hw
              simp [isRaisableNegMod_iff, hw, hm]
            · have hopen : j ∈ parenOpens (leftishTokens u) :=
                (mem_parenOpens_leftishTokens_iff u j).mpr ⟨hju, hua'⟩
              have hperm := parenMatchLRAux_opens_perm (leftishTokens u) ([] : List ℕ)
              rw [List.append_nil] at hperm
              have hmem_map : j ∈ rl.1.map Prod.fst ++ rl.2 := hperm.mem_iff.mpr hopen
              rcases List.mem_append.mp hmem_map with hmap | hm'
              · rw [List.mem_map] at hmap
                rcases hmap with ⟨⟨j', orig⟩, hjorig, hj_eq⟩
                dsimp only at hj_eq
                have hjorig' : (j, orig) ∈ rl.1 := hj_eq ▸ hjorig
                by_cases hmin : ∀ se', (se', orig) ∈ rl.1 → j ≤ se'
                · have hw := (ih_se j hua').2.1 orig hjorig' hmin
                  rw [hget, Option.some.injEq] at hw
                  simp [isRaisableNegMod_iff, hw, hm]
                · push Not at hmin; rcases hmin with ⟨se', hse', hlt⟩
                  have hw := (ih_se j hua').2.2 orig se' hjorig' hse' hlt
                  rw [hget, Option.some.injEq] at hw
                  simp [isRaisableNegMod_iff, hw, hm]
              · exact absurd hm' hm
        have hfind : findRightmostK? isRaisableNegMod k.1 tr.word = some (idx1 :: rest) := by
          refine (findRightmostK?_eq_some_iff isRaisableNegMod k.1 tr.word (idx1 :: rest)).mpr
            ⟨htake_len, fun x hx => ?_, htake_pw, fun j hj hjP hjnot y hy => ?_⟩
          · have hx_rl : x ∈ rl.2 := htake_sub x hx
            have hx_lt : x < tr.word.length := by rw [htr_len]; exact (hrl_spec.2.1 x hx_rl).1
            exact ⟨hx_lt, (hneg_iff x hx_lt).mpr hx_rl⟩
          · exact htake_gt j ((hneg_iff j hj).mp hjP) hjnot y hy
        have hidx1_rl : idx1 ∈ rl.2 := htake_sub idx1 List.mem_cons_self
        have hidx1_spec := hrl_spec.2.1 idx1 hidx1_rl
        have hidx1_lt : idx1 < tr.word.length := by omega
        have hidx1_word : tr.word[idx1]? = some ⟨-1, 1, -1⟩ :=
          (ih_se idx1 hidx1_spec.2).1 hidx1_rl
        have hrest_sub : ∀ r ∈ rest, r ∈ rl.2 := fun r hr =>
          htake_sub r (List.mem_cons_of_mem _ hr)
        have hidx1_notin_rest : idx1 ∉ rest := by
          rw [List.pairwise_cons] at htake_pw
          intro hm; exact Nat.lt_irrefl idx1 (htake_pw.1 idx1 hm)
        let wStep := freezeIndices (tr.word.set idx1 ⟨0, 0, -1⟩) rest
        let tr' : RaisingTrace := ⟨wStep ++ [⟨-1, p - k.1, ((u.length - idx1 : ℕ) : ℤ)⟩],
          tr.raisedBy ++ [(idx1, u.length)], tr.frozenBy ++ rest.map (fun r => (r, u.length))⟩
        have hwStep_len : wStep.length = u.length := by simp [wStep, htr_len]
        have htr'_run : raiseGenPRun p (u ++ [.up k]) = some tr' := by
          rw [raiseGenPRun_step, htr_run, Option.bind_some, raiseGenPStep_up_pos tr hk0,
            raiseGenPStepUpPos_def, hfind]
          dsimp only
          rw [hidx1_word]
          simp [tr', wStep, htr_len]
        have htr'_word_idx1 : tr'.word[idx1]? = some ⟨0, 0, -1⟩ := by
          rw [List.getElem?_append_left (by omega)]
          have hwlt : idx1 < (tr.word.set idx1 ⟨0, 0, -1⟩).length := by simp [htr_len]; omega
          rw [List.getElem?_eq_getElem (by rw [freezeIndices_length]; exact hwlt)]
          rw [freezeIndices_getElem _ _ hwlt]
          simp only [hidx1_notin_rest, ↓reduceIte, List.getElem_set_self]
        have htr'_word_rest : ∀ r ∈ rest, tr'.word[r]? = some ⟨-1, 0, -1⟩ := by
          intro r hr
          have hr_rl : r ∈ rl.2 := hrest_sub r hr
          have hr_lt : r < tr.word.length := by rw [htr_len]; exact (hrl_spec.2.1 r hr_rl).1
          have hr_ne : r ≠ idx1 := by rintro rfl; exact hidx1_notin_rest hr
          have hr_word : tr.word[r]? = some ⟨-1, 1, -1⟩ :=
            (ih_se r (hrl_spec.2.1 r hr_rl).2).1 hr_rl
          rw [List.getElem?_append_left (by omega)]
          have hwlt : r < (tr.word.set idx1 ⟨0, 0, -1⟩).length := by simp [htr_len]; omega
          rw [List.getElem?_eq_getElem (by rw [freezeIndices_length]; exact hwlt)]
          rw [freezeIndices_getElem _ _ hwlt]
          simp only [hr, ↓reduceIte]
          have hget_set : (tr.word.set idx1 ⟨0, 0, -1⟩)[r]? = tr.word[r]? :=
            List.getElem?_set_ne (Ne.symm hr_ne)
          rw [List.getElem?_eq_getElem hwlt, hr_word, Option.some.injEq] at hget_set
          rw [hget_set]
        have htr'_word_other : ∀ (j : ℕ), j < u.length → j ∉ idx1 :: rest →
            tr'.word[j]? = tr.word[j]? := by
          intro j hj hnot
          have hj_ne : j ≠ idx1 := fun heq => hnot (heq ▸ List.mem_cons_self)
          have hj_nr : j ∉ rest := fun hm => hnot (List.mem_cons_of_mem _ hm)
          rw [List.getElem?_append_left (by omega)]
          rw [freezeIndices_getElem?, List.getElem?_set_ne (Ne.symm hj_ne)]
          rw [List.getElem?_eq_getElem (by omega : j < tr.word.length)]
          simp [hj_nr]
        have hrl_take_mem_iff : ∀ x, (x, u.length) ∈ rl.1 ++ (rl.2.take k.1).map (·, u.length) ↔
            x ∈ idx1 :: rest := by
          intro x
          rw [List.mem_append, List.mem_map]
          constructor
          · rintro (h1 | ⟨y, hy, heq⟩)
            · have := (hrl_spec.2.2.1 (x, u.length) h1).2.1; omega
            · cases heq; exact htake_perm.mem_iff.mpr hy
          · intro hx; exact Or.inr ⟨x, htake_perm.mem_iff.mp hx, rfl⟩
        have hidx1_min_new : ∀ se',
            (se', u.length) ∈ rl.1 ++ (rl.2.take k.1).map (·, u.length) → idx1 ≤ se' := by
          intro se' hse'
          have hmem : se' ∈ idx1 :: rest := (hrl_take_mem_iff se').mp hse'
          rcases List.mem_cons.mp hmem with rfl | hr
          · exact le_rfl
          · exact ((List.pairwise_cons.mp htake_pw).1 se' hr).le
        have hrest_lt_new : ∀ r ∈ rest, ∃ se' < r,
            (se', u.length) ∈ rl.1 ++ (rl.2.take k.1).map (·, u.length) := by
          intro r hr
          exact ⟨idx1, (List.pairwise_cons.mp htake_pw).1 r hr,
            (hrl_take_mem_iff idx1).mpr List.mem_cons_self⟩
        refine ⟨tr', htr'_run, by simp [tr', hwStep_len], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj
          rw [hru']; dsimp only
          have hju : j < u.length := by
            have hlt := getElem?_some_lt hj
            simp only [List.length_append, List.length_singleton] at hlt
            by_contra hge
            obtain rfl : j = u.length := by omega
            rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
              Option.some.injEq] at hj
            obtain rfl := PTandemStep.up.inj hj
            exact hk0 rfl
          rw [List.getElem?_append_left hju] at hj
          have hj_not : j ∉ idx1 :: rest := fun hm => by
            have := (hrl_spec.2.1 j (htake_sub j hm)).2; rw [hj] at this; cases this
          have hrep : (List.replicate (p - k.1) u.length).count j = 0 :=
            List.count_eq_zero.mpr fun hm => by
              have := (List.mem_replicate.mp hm).2; omega
          rw [htr'_word_other j hju hj_not, List.count_append, hrep, zero_add]
          exact ih_up0 j hj
        · intro j k' hk' hj
          rw [hru', hrl']; dsimp only
          have hj_lt := getElem?_some_lt hj
          simp only [List.length_append, List.length_singleton] at hj_lt
          by_cases hju : j < u.length
          · rw [List.getElem?_append_left hju] at hj
            have hj_not : j ∉ idx1 :: rest := fun hm => by
              have := (hrl_spec.2.1 j (htake_sub j hm)).2; rw [hj] at this; cases this
            obtain ⟨idx1', hidx1'_lt, hidx1'_se, hrl1', hmin', hrby', hword'⟩ :=
              ih_upPos j k' hk' hj
            have hrep : (List.replicate (p - k.1) u.length).count j = 0 :=
              List.count_eq_zero.mpr fun hm => by
                have := (List.mem_replicate.mp hm).2; omega
            refine ⟨idx1', hidx1'_lt, by rw [List.getElem?_append_left (by omega)]; exact hidx1'_se,
              List.mem_append_left _ hrl1', fun se' hse' => ?_,
              by simp [tr', hrby'],
              by rw [htr'_word_other j hju hj_not, List.count_append, hrep, zero_add]; exact hword'⟩
            rcases List.mem_append.mp hse' with h1 | h2
            · exact hmin' se' h1
            · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, heq⟩; cases heq; omega
          · obtain rfl : j = u.length := by omega
            rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
              Option.some.injEq] at hj
            obtain rfl := PTandemStep.up.inj hj
            have hcnt : (List.replicate (p - k.1) u.length ++ ru.2).count u.length = p - k.1 := by
              have hrc : ru.2.count u.length = 0 := List.count_eq_zero.mpr fun hmem => by
                have := (hru_spec.2.1 u.length hmem).1; omega
              rw [List.count_append, hrc, add_zero, List.count_replicate]; simp
            refine ⟨idx1, hidx1_spec.1,
              by rw [List.getElem?_append_left hidx1_spec.1]; exact hidx1_spec.2,
              (hrl_take_mem_iff idx1).mpr List.mem_cons_self, hidx1_min_new,
              by simp [tr'], ?_⟩
            rw [List.getElem?_append_right hwStep_len.le, hwStep_len, Nat.sub_self,
              List.getElem?_cons_zero, hcnt]
        · intro j hj
          rw [hru', hrl']; dsimp only
          have hju : j < u.length := by
            have hlt := getElem?_some_lt hj
            simp only [List.length_append, List.length_singleton] at hlt
            by_contra hge
            have hj_eq : j = u.length := by omega
            rw [hj_eq, List.getElem?_append_right le_rfl, Nat.sub_self,
              List.getElem?_cons_zero] at hj
            cases hj
          rw [List.getElem?_append_left hju] at hj
          refine ⟨fun hm => ?_, fun orig hpair hmin => ?_, fun orig se' hpair hse' hlt => ?_⟩
          · have hm_rl : j ∈ rl.2 := List.mem_of_mem_drop hm
            have hj_not : j ∉ idx1 :: rest := fun hm' => by
              have hnodup := nodup_of_pairwise_gt hrl_spec.1
              have hm_take : j ∈ rl.2.take k.1 := htake_perm.mem_iff.mp hm'
              have hsplit : (rl.2.take k.1 ++ rl.2.drop k.1).Nodup := by
                rwa [List.take_append_drop]
              exact (List.nodup_append.mp hsplit).2.2 j hm_take j hm rfl
            rw [htr'_word_other j hju hj_not]
            exact (ih_se j (hrl_spec.2.1 j hm_rl).2).1 hm_rl
          · rcases List.mem_append.mp hpair with h1 | h2
            · have hj_not_rl : j ∉ rl.2 := fun hm =>
                (List.nodup_append.mp hrl_spec.2.2.2.1).2.2 j
                  (List.mem_map.mpr ⟨(j, orig), h1, rfl⟩) j hm rfl
              have hj_not : j ∉ idx1 :: rest := fun hm => hj_not_rl (htake_sub j hm)
              rw [htr'_word_other j hju hj_not]
              exact (ih_se j hj).2.1 orig h1 fun se' hse' =>
                hmin se' (List.mem_append_left _ hse')
            · rw [List.mem_map] at h2; rcases h2 with ⟨x, hx, heq⟩; cases heq
              have hx_mem : j ∈ idx1 :: rest := htake_perm.mem_iff.mpr hx
              rcases List.mem_cons.mp hx_mem with rfl | hr
              · have hc0 : ru.1.countP (fun pr => decide (pr.1 = u.length)) = 0 :=
                  List.countP_eq_zero.mpr fun pr hpr => by
                    have := (hru_spec.2.2.1 pr hpr).1
                    have := (hru_spec.2.2.1 pr hpr).2.1
                    simp only [decide_eq_true_eq]; omega
                rw [htr'_word_idx1, hc0]; rfl
              · obtain ⟨se', hlt', hmem'⟩ := hrest_lt_new j hr
                exact absurd (hmin se' hmem') (by omega)
          · rcases List.mem_append.mp hpair with h1 | h2
            · have hj_not_rl : j ∉ rl.2 := fun hm =>
                (List.nodup_append.mp hrl_spec.2.2.2.1).2.2 j
                  (List.mem_map.mpr ⟨(j, orig), h1, rfl⟩) j hm rfl
              have hj_not : j ∉ idx1 :: rest := fun hm => hj_not_rl (htake_sub j hm)
              have horig_lt := (hrl_spec.2.2.1 (j, orig) h1).2.1
              have hse'_old : (se', orig) ∈ rl.1 := by
                rcases List.mem_append.mp hse' with ha' | hb'
                · exact ha'
                · rw [List.mem_map] at hb'; rcases hb' with ⟨_, _, heq⟩; cases heq; omega
              rw [htr'_word_other j hju hj_not]
              exact (ih_se j hj).2.2 orig se' h1 hse'_old hlt
            · rw [List.mem_map] at h2; rcases h2 with ⟨x, hx, heq⟩; cases heq
              have hx_mem : j ∈ idx1 :: rest := htake_perm.mem_iff.mpr hx
              rcases List.mem_cons.mp hx_mem with rfl | hr
              · exact absurd (hidx1_min_new se' hse') (by omega)
              · exact htr'_word_rest j hr
        · simp only [tr', List.nodup_append, List.nodup_singleton, List.mem_singleton, ne_eq,
            forall_eq]
          refine ⟨ih_rnodup, trivial, fun b hb heq => ?_⟩
          have := (ih_rrng b hb).2; rw [heq] at this; omega
        · simp only [tr', List.nodup_append]
          refine ⟨ih_fnodup, ?_, fun c hc b hb heq => ?_⟩
          · refine List.Nodup.map (fun r₁ r₂ heq => by cases heq; rfl) ?_
            exact nodup_of_pairwise_lt (List.pairwise_cons.mp htake_pw).2
          · rw [List.mem_map] at hb; rcases hb with ⟨r, _, rfl⟩
            have := (ih_frng c hc).2; rw [heq] at this; omega
        · intro pr
          rw [hru', hrl']; dsimp only
          simp only [tr']
          constructor
          · rw [List.mem_append, List.mem_singleton]
            rintro (h | rfl)
            · rcases (ih_rmem pr).mp h with hru_m | ⟨hrl_m, hmin⟩
              · exact Or.inl hru_m
              · refine Or.inr ⟨List.mem_append_left _ hrl_m, fun se' hse' => ?_⟩
                rcases List.mem_append.mp hse' with h1 | h2
                · exact hmin se' h1
                · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, heq⟩
                  have hp2 : u.length = pr.2 := congrArg Prod.snd heq
                  have := (hrl_spec.2.2.1 pr hrl_m).2.1; omega
            · exact Or.inr ⟨(hrl_take_mem_iff idx1).mpr List.mem_cons_self, hidx1_min_new⟩
          · rintro (hru_m | ⟨hrl_m, hmin⟩)
            · exact List.mem_append_left _ ((ih_rmem pr).mpr (Or.inl hru_m))
            · rcases List.mem_append.mp hrl_m with h1 | h2
              · exact List.mem_append_left _ ((ih_rmem pr).mpr (Or.inr ⟨h1, fun se' hse' =>
                  hmin se' (List.mem_append_left _ hse')⟩))
              · rw [List.mem_map] at h2; rcases h2 with ⟨x, hx, rfl⟩
                have hx_mem : x ∈ idx1 :: rest := htake_perm.mem_iff.mpr hx
                rcases List.mem_cons.mp hx_mem with rfl | hr
                · simp
                · obtain ⟨se', hlt', hmem'⟩ := hrest_lt_new x hr
                  exact absurd (hmin se' hmem') (by omega)
        · intro pr
          rw [hrl']; dsimp only
          simp only [tr']
          constructor
          · rw [List.mem_append, List.mem_map]
            rintro (h | ⟨r, hr, rfl⟩)
            · obtain ⟨h1, se', hlt, hse'⟩ := (ih_fmem pr).mp h
              exact ⟨List.mem_append_left _ h1, se', hlt, List.mem_append_left _ hse'⟩
            · exact ⟨(hrl_take_mem_iff r).mpr (List.mem_cons_of_mem _ hr),
                idx1, (List.pairwise_cons.mp htake_pw).1 r hr,
                (hrl_take_mem_iff idx1).mpr List.mem_cons_self⟩
          · rintro ⟨h1, se', hlt, hse'⟩
            rw [List.mem_append, List.mem_map]
            rcases List.mem_append.mp h1 with ha' | h2
            · have horig_lt := (hrl_spec.2.2.1 pr ha').2.1
              have hse'_old : (se', pr.2) ∈ rl.1 := by
                rcases List.mem_append.mp hse' with hs1 | hs2
                · exact hs1
                · rw [List.mem_map] at hs2; rcases hs2 with ⟨_, _, heq⟩
                  have hp2 : u.length = pr.2 := congrArg Prod.snd heq; omega
              exact Or.inl ((ih_fmem pr).mpr ⟨ha', se', hlt, hse'_old⟩)
            · rw [List.mem_map] at h2; rcases h2 with ⟨x, hx, rfl⟩
              have hx_mem : x ∈ idx1 :: rest := htake_perm.mem_iff.mpr hx
              rcases List.mem_cons.mp hx_mem with rfl | hr
              · exact absurd (hidx1_min_new se' hse') (by omega)
              · exact Or.inr ⟨x, hr, rfl⟩
        · intro pr hpr
          simp only [tr', List.mem_append, List.mem_singleton] at hpr
          rcases hpr with h | rfl
          · obtain ⟨h1, h2⟩ := ih_rrng pr h; exact ⟨h1, by simp; omega⟩
          · exact ⟨hidx1_spec.1, by simp⟩
        · intro pr hpr
          simp only [tr', List.mem_append, List.mem_map] at hpr
          rcases hpr with h | ⟨r, hr, rfl⟩
          · obtain ⟨h1, h2⟩ := ih_frng pr h; exact ⟨h1, by simp; omega⟩
          · exact ⟨(hrl_spec.2.1 r (hrest_sub r hr)).1, by simp⟩
    | southEast =>
      have hrl' : parenMatchLRAux (leftishTokens (u ++ [.southEast])) [] =
          (rl.1, u.length :: rl.2) := by
        rw [hrl_app]
        simp [leftishLetterTokens_southEast]
      have hpos := upishTokens_stack_pos_of_isPTandemWord hu
      cases hru_stk : ru.2 with
      | nil => change 0 < ru.2.length at hpos; rw [hru_stk] at hpos; simp at hpos
      | cons idx ru_stk' =>
        have hru' : parenMatchLRAux (upishTokens (u ++ [.southEast])) [] =
            (ru.1 ++ [(idx, u.length)], ru_stk') := by
          rw [hru_app, hru_stk]
          simp [upishLetterTokens_southEast]
        have hru_pw := hru_spec.1
        rw [hru_stk] at hru_pw
        have hidx_spec := hru_spec.2.1 idx (by rw [hru_stk]; exact List.mem_cons_self)
        rcases hidx_spec with ⟨hidx_lt_u, k_idx, hk_idx_lt, hk_idx_eq⟩
        have hidx_lt : idx < tr.word.length := by omega
        have hnonneg_iff : ∀ (j : ℕ) (hj : j < tr.word.length),
            isRaisableNonnegMod (tr.word[j]'hj) = true ↔ j ∈ ru.2 := by
          intro j hj
          have hju : j < u.length := by omega
          have hget : tr.word[j]? = some (tr.word[j]'hj) := List.getElem?_eq_getElem hj
          cases hua : u[j] with
          | southEast =>
            have hua' : u[j]? = some .southEast := by rw [List.getElem?_eq_getElem hju, hua]
            have hnot : j ∉ ru.2 := fun hm => by
              obtain ⟨_, k', _, hwk⟩ := hru_spec.2.1 j hm
              rw [hua'] at hwk; cases hwk
            have hse_spec := ih_se j hua'
            have hopen : j ∈ parenOpens (leftishTokens u) :=
              (mem_parenOpens_leftishTokens_iff u j).mpr ⟨hju, hua'⟩
            have hperm := parenMatchLRAux_opens_perm (leftishTokens u) ([] : List ℕ)
            rw [List.append_nil] at hperm
            have hmem_map : j ∈ rl.1.map Prod.fst ++ rl.2 := hperm.mem_iff.mpr hopen
            rcases List.mem_append.mp hmem_map with hmap | hm
            · rw [List.mem_map] at hmap
              rcases hmap with ⟨⟨j', orig⟩, hjorig, hj_eq⟩
              dsimp only at hj_eq
              have hjorig' : (j, orig) ∈ rl.1 := hj_eq ▸ hjorig
              by_cases hmin : ∀ se', (se', orig) ∈ rl.1 → j ≤ se'
              · have hw := hse_spec.2.1 orig hjorig' hmin
                rw [hget, Option.some.injEq] at hw
                simp [isRaisableNonnegMod_iff, hw, hnot]
              · push Not at hmin; rcases hmin with ⟨se', hse', hlt⟩
                have hw := hse_spec.2.2 orig se' hjorig' hse' hlt
                rw [hget, Option.some.injEq] at hw
                simp [isRaisableNonnegMod_iff, hw, hnot]
            · have hw := hse_spec.1 hm
              rw [hget, Option.some.injEq] at hw
              simp [isRaisableNonnegMod_iff, hw, hnot]
          | up k' =>
            have hua' : u[j]? = some (.up k') := by rw [List.getElem?_eq_getElem hju, hua]
            by_cases hk'0 : k'.1 = 0
            · obtain rfl : k' = 0 := Fin.ext hk'0
              have hw := ih_up0 j hua'
              rw [hget, Option.some.injEq] at hw
              simp [isRaisableNonnegMod_iff, hw, List.count_pos_iff]
            · obtain ⟨_, _, _, _, _, _, hw⟩ := ih_upPos j k' hk'0 hua'
              rw [hget, Option.some.injEq] at hw
              simp [isRaisableNonnegMod_iff, hw, List.count_pos_iff]
        have hfind : findRightmostPred? isRaisableNonnegMod tr.word = some idx := by
          refine (findRightmostPred?_eq_some_iff isRaisableNonnegMod tr.word idx).mpr
            ⟨hidx_lt, (hnonneg_iff idx hidx_lt).mpr (by rw [hru_stk]; exact List.mem_cons_self),
              fun j hj hgt => ?_⟩
          by_contra hneg
          have hj_pos : isRaisableNonnegMod (tr.word[j]'hj) = true :=
            Bool.eq_true_of_not_eq_false hneg
          have hj_ru : j ∈ ru.2 := (hnonneg_iff j hj).mp hj_pos
          rw [hru_stk] at hj_ru
          have hle := pairwise_ge_le_head hru_pw j hj_ru
          omega
        by_cases hk_idx0 : k_idx.1 = 0
        · obtain rfl : k_idx = 0 := Fin.ext hk_idx0
          have hidx_word := ih_up0 idx hk_idx_eq
          let wStep := tr.word.set idx
            ⟨(ru.1.countP (fun pr => decide (pr.1 = idx)) : ℤ) + 1,
              ru.2.count idx - 1, 0⟩
          let tr' : RaisingTrace := ⟨wStep ++ [⟨-1, 1, -1⟩], tr.raisedBy ++ [(idx, u.length)],
            tr.frozenBy⟩
          have hwStep_len : wStep.length = u.length := by simp [wStep, htr_len]
          have htr'_run : raiseGenPRun p (u ++ [.southEast]) = some tr' := by
            rw [raiseGenPRun_step, htr_run, Option.bind_some, raiseGenPStep_southEast,
              raiseGenPStepSouthEast_def, hfind]
            dsimp only
            rw [hidx_word]
            simp [tr', wStep, htr_len]
          have hidx_cnt : ru.2.count idx - 1 = ru_stk'.count idx := by
            rw [hru_stk, List.count_cons_self]; omega
          have hidx_cntP : (ru.1 ++ [(idx, u.length)]).countP (fun pr => decide (pr.1 = idx)) =
              ru.1.countP (fun pr => decide (pr.1 = idx)) + 1 := by
            simp [List.countP_append]
          refine ⟨tr', htr'_run, by simp [tr', hwStep_len], ?_, ?_, ?_, ?_, ih_fnodup,
            ?_, ?_, ?_, ?_⟩
          · intro j hj
            rw [hru']; dsimp only
            have hju : j < u.length := by
              have hlt := getElem?_some_lt hj
              simp only [List.length_append, List.length_singleton] at hlt
              by_contra hge
              have hj_eq : j = u.length := by omega
              rw [hj_eq, List.getElem?_append_right le_rfl, Nat.sub_self,
                List.getElem?_cons_zero] at hj
              cases hj
            rw [List.getElem?_append_left hju] at hj
            rw [List.getElem?_append_left (by omega)]
            by_cases hj_idx : j = idx
            · subst hj_idx
              rw [List.getElem?_set_self (by omega), hidx_cntP, hidx_cnt]; rfl
            · rw [List.getElem?_set_ne (Ne.symm hj_idx)]
              have hcntP : (ru.1 ++ [(idx, u.length)]).countP (fun pr => decide (pr.1 = j)) =
                  ru.1.countP (fun pr => decide (pr.1 = j)) := by
                simp [List.countP_append, Ne.symm hj_idx]
              have hcnt : ru_stk'.count j = ru.2.count j := by
                rw [hru_stk, List.count_cons_of_ne (Ne.symm hj_idx)]
              rw [hcntP, hcnt]
              exact ih_up0 j hj
          · intro j k' hk' hj
            rw [hru', hrl']; dsimp only
            have hju : j < u.length := by
              have hlt := getElem?_some_lt hj
              simp only [List.length_append, List.length_singleton] at hlt
              by_contra hge
              have hj_eq : j = u.length := by omega
              rw [hj_eq, List.getElem?_append_right le_rfl, Nat.sub_self,
                List.getElem?_cons_zero] at hj
              cases hj
            rw [List.getElem?_append_left hju] at hj
            have hj_ne : j ≠ idx := by rintro rfl; rw [hk_idx_eq] at hj; cases hj; exact hk' rfl
            obtain ⟨idx1, hidx1_lt, hidx1_se, hrl1, hmin, hrby, hword⟩ := ih_upPos j k' hk' hj
            have hcnt : ru_stk'.count j = ru.2.count j := by
              rw [hru_stk, List.count_cons_of_ne hj_ne.symm]
            refine ⟨idx1, hidx1_lt, by rw [List.getElem?_append_left (by omega)]; exact hidx1_se,
              hrl1, hmin, by simp [tr', hrby], ?_⟩
            rw [List.getElem?_append_left (by omega), List.getElem?_set_ne (Ne.symm hj_ne), hcnt]
            exact hword
          · intro j hj
            rw [hru', hrl']; dsimp only
            have hj_lt := getElem?_some_lt hj
            simp only [List.length_append, List.length_singleton] at hj_lt
            by_cases hju : j < u.length
            · rw [List.getElem?_append_left hju] at hj
              have hj_ne : j ≠ idx := by rintro rfl; rw [hk_idx_eq] at hj; cases hj
              obtain ⟨hs1, hs2, hs3⟩ := ih_se j hj
              rw [List.getElem?_append_left (by omega), List.getElem?_set_ne (Ne.symm hj_ne)]
              refine ⟨fun hm => ?_, fun orig hpair hmin => ?_, fun orig se' hpair hse' hlt => ?_⟩
              · rcases List.mem_cons.mp hm with rfl | hm'
                · omega
                · exact hs1 hm'
              · have horig_ne : orig ≠ idx := by
                  intro heq
                  have hpair' : (j, idx) ∈ rl.1 := heq ▸ hpair
                  obtain ⟨_, _, _, k', hk', hwk⟩ := hrl_spec.2.2.1 (j, idx) hpair'
                  rw [hk_idx_eq] at hwk; cases hwk; exact Nat.lt_irrefl 0 hk'
                have hcntP : (ru.1 ++ [(idx, u.length)]).countP
                    (fun pr => decide (pr.1 = orig)) =
                    ru.1.countP (fun pr => decide (pr.1 = orig)) := by
                  simp [List.countP_append, horig_ne.symm]
                rw [hcntP]
                exact hs2 orig hpair hmin
              · exact hs3 orig se' hpair hse' hlt
            · obtain rfl : j = u.length := by omega
              rw [List.getElem?_append_right hwStep_len.le, hwStep_len, Nat.sub_self,
                List.getElem?_cons_zero]
              refine ⟨fun _ => rfl, fun orig hpair _ => ?_, fun orig se' hpair _ _ => ?_⟩
              · have := (hrl_spec.2.2.1 (u.length, orig) hpair).1
                have := (hrl_spec.2.2.1 (u.length, orig) hpair).2.1
                omega
              · have := (hrl_spec.2.2.1 (u.length, orig) hpair).1
                have := (hrl_spec.2.2.1 (u.length, orig) hpair).2.1
                omega
          · simp only [tr', List.nodup_append, List.nodup_singleton, List.mem_singleton, ne_eq,
              forall_eq]
            refine ⟨ih_rnodup, trivial, fun b hb heq => ?_⟩
            have := (ih_rrng b hb).2; rw [heq] at this; omega
          · intro pr; rw [hru', hrl']; dsimp only
            simp only [tr', List.mem_append, List.mem_singleton, ih_rmem]
            tauto
          · intro pr; rw [hrl']; exact ih_fmem pr
          · intro pr hpr
            simp only [tr', List.mem_append, List.mem_singleton] at hpr
            rcases hpr with h | rfl
            · obtain ⟨h1, h2⟩ := ih_rrng pr h; exact ⟨h1, by simp; omega⟩
            · exact ⟨hidx_lt_u, by simp⟩
          · intro pr hpr; obtain ⟨h1, h2⟩ := ih_frng pr hpr; exact ⟨h1, by simp; omega⟩
        · obtain ⟨idx1, hidx1_lt, hidx1_se, hrl1, hmin_idx, hrby_idx, hidx_word⟩ :=
            ih_upPos idx k_idx hk_idx0 hk_idx_eq
          have hmod_pos : 0 < ((idx - idx1 : ℕ) : ℤ) := by omega
          have hmod_le : ((idx - idx1 : ℕ) : ℤ).toNat ≤ idx := by omega
          have hsub_eq : idx - ((idx - idx1 : ℕ) : ℤ).toNat = idx1 := by omega
          have hidx1_lt_w : idx1 < tr.word.length := by omega
          have hidx1_word := (ih_se idx1 hidx1_se).2.1 idx hrl1 hmin_idx
          let w1 := tr.word.set idx ⟨-1, ru.2.count idx - 1, ((idx - idx1 : ℕ) : ℤ)⟩
          let wStep := w1.set idx1 ⟨(ru.1.countP (fun pr => decide (pr.1 = idx)) : ℤ) + 1, 0, -1⟩
          let tr' : RaisingTrace := ⟨wStep ++ [⟨-1, 1, -1⟩], tr.raisedBy ++ [(idx, u.length)],
            tr.frozenBy⟩
          have hwStep_len : wStep.length = u.length := by simp [wStep, w1, htr_len]
          have htr'_run : raiseGenPRun p (u ++ [.southEast]) = some tr' := by
            rw [raiseGenPRun_step, htr_run, Option.bind_some, raiseGenPStep_southEast,
              raiseGenPStepSouthEast_def, hfind]
            dsimp only
            rw [hidx_word]
            dsimp only
            have hne0 : (((idx - idx1 : ℕ) : ℤ) = 0) = False := eq_false (by omega)
            simp only [hne0, ↓reduceIte, hmod_pos, hmod_le, and_self, hsub_eq, hidx1_word]
            simp [tr', wStep, w1, htr_len]
          have hidx_cnt : ru.2.count idx - 1 = ru_stk'.count idx := by
            rw [hru_stk, List.count_cons_self]; omega
          have hidx_cntP : (ru.1 ++ [(idx, u.length)]).countP (fun pr => decide (pr.1 = idx)) =
              ru.1.countP (fun pr => decide (pr.1 = idx)) + 1 := by
            simp [List.countP_append]
          have hidx1_ne_idx : idx1 ≠ idx := by omega
          refine ⟨tr', htr'_run, by simp [tr', hwStep_len], ?_, ?_, ?_, ?_, ih_fnodup,
            ?_, ?_, ?_, ?_⟩
          · intro j hj
            rw [hru']; dsimp only
            have hju : j < u.length := by
              have hlt := getElem?_some_lt hj
              simp only [List.length_append, List.length_singleton] at hlt
              by_contra hge
              have hj_eq : j = u.length := by omega
              rw [hj_eq, List.getElem?_append_right le_rfl, Nat.sub_self,
                List.getElem?_cons_zero] at hj
              cases hj
            rw [List.getElem?_append_left hju] at hj
            have hj_idx : j ≠ idx := by
              rintro rfl; rw [hk_idx_eq] at hj; cases hj; exact hk_idx0 rfl
            have hj_idx1 : j ≠ idx1 := by rintro rfl; rw [hidx1_se] at hj; cases hj
            have hcntP : (ru.1 ++ [(idx, u.length)]).countP (fun pr => decide (pr.1 = j)) =
                ru.1.countP (fun pr => decide (pr.1 = j)) := by
              simp [List.countP_append, hj_idx.symm]
            have hcnt : ru_stk'.count j = ru.2.count j := by
              rw [hru_stk, List.count_cons_of_ne hj_idx.symm]
            rw [List.getElem?_append_left (by omega), List.getElem?_set_ne (Ne.symm hj_idx1),
              List.getElem?_set_ne (Ne.symm hj_idx), hcntP, hcnt]
            exact ih_up0 j hj
          · intro j k' hk' hj
            rw [hru', hrl']; dsimp only
            have hju : j < u.length := by
              have hlt := getElem?_some_lt hj
              simp only [List.length_append, List.length_singleton] at hlt
              by_contra hge
              have hj_eq : j = u.length := by omega
              rw [hj_eq, List.getElem?_append_right le_rfl, Nat.sub_self,
                List.getElem?_cons_zero] at hj
              cases hj
            rw [List.getElem?_append_left hju] at hj
            rw [List.getElem?_append_left (by omega)]
            by_cases hj_idx : j = idx
            · subst hj_idx
              rw [List.getElem?_set_ne hidx1_ne_idx, List.getElem?_set_self (by omega), hidx_cnt]
              refine ⟨idx1, hidx1_lt,
                by rw [List.getElem?_append_left (by omega)]; exact hidx1_se, hrl1, hmin_idx,
                by simp [tr', hrby_idx], rfl⟩
            · have hj_idx1 : j ≠ idx1 := by rintro rfl; rw [hidx1_se] at hj; cases hj
              obtain ⟨idx1', hidx1'_lt, hidx1'_se, hrl1', hmin', hrby', hword'⟩ :=
                ih_upPos j k' hk' hj
              have hcnt : ru_stk'.count j = ru.2.count j := by
                rw [hru_stk, List.count_cons_of_ne (Ne.symm hj_idx)]
              rw [List.getElem?_set_ne (Ne.symm hj_idx1), List.getElem?_set_ne (Ne.symm hj_idx),
                hcnt]
              exact ⟨idx1', hidx1'_lt,
                by rw [List.getElem?_append_left (by omega)]; exact hidx1'_se,
                hrl1', hmin', by simp [tr', hrby'], hword'⟩
          · intro j hj
            rw [hru', hrl']; dsimp only
            have hj_lt := getElem?_some_lt hj
            simp only [List.length_append, List.length_singleton] at hj_lt
            by_cases hju : j < u.length
            · rw [List.getElem?_append_left hju] at hj
              have hj_idx : j ≠ idx := by rintro rfl; rw [hk_idx_eq] at hj; cases hj
              rw [List.getElem?_append_left (by omega)]
              by_cases hj_idx1 : j = idx1
              · subst hj_idx1
                have hnot_rl : j ∉ rl.2 := fun hm =>
                  (List.nodup_append.mp hrl_spec.2.2.2.1).2.2 j
                    (List.mem_map.mpr ⟨(j, idx), hrl1, rfl⟩) j hm rfl
                rw [List.getElem?_set_self (by simp [w1, htr_len]; omega)]
                refine ⟨fun hm => ?_, fun orig hpair _ => ?_, fun orig se' hpair hse' hlt => ?_⟩
                · rcases List.mem_cons.mp hm with rfl | hm'
                  · omega
                  · exact absurd hm' hnot_rl
                · obtain rfl : orig = idx :=
                    snd_eq_of_nodup_map_fst
                      (List.nodup_append.mp hrl_spec.2.2.2.1).1 hpair hrl1
                  rw [hidx_cntP]; rfl
                · obtain rfl : orig = idx :=
                    snd_eq_of_nodup_map_fst
                      (List.nodup_append.mp hrl_spec.2.2.2.1).1 hpair hrl1
                  exact absurd (hmin_idx se' hse') (by omega)
              · rw [List.getElem?_set_ne (Ne.symm hj_idx1), List.getElem?_set_ne (Ne.symm hj_idx)]
                obtain ⟨hs1, hs2, hs3⟩ := ih_se j hj
                refine ⟨fun hm => ?_, fun orig hpair hmin => ?_, fun orig se' hpair hse' hlt => ?_⟩
                · rcases List.mem_cons.mp hm with rfl | hm'
                  · omega
                  · exact hs1 hm'
                · have horig_ne : orig ≠ idx := by
                    rintro rfl
                    have hle1 := hmin idx1 hrl1
                    have hle2 := hmin_idx j hpair
                    exact hj_idx1 (by omega)
                  have hcntP : (ru.1 ++ [(idx, u.length)]).countP
                      (fun pr => decide (pr.1 = orig)) =
                      ru.1.countP (fun pr => decide (pr.1 = orig)) := by
                    simp [List.countP_append, horig_ne.symm]
                  rw [hcntP]
                  exact hs2 orig hpair hmin
                · exact hs3 orig se' hpair hse' hlt
            · obtain rfl : j = u.length := by omega
              rw [List.getElem?_append_right hwStep_len.le, hwStep_len, Nat.sub_self,
                List.getElem?_cons_zero]
              refine ⟨fun _ => rfl, fun orig hpair _ => ?_, fun orig se' hpair _ _ => ?_⟩
              · have := (hrl_spec.2.2.1 (u.length, orig) hpair).1
                have := (hrl_spec.2.2.1 (u.length, orig) hpair).2.1
                omega
              · have := (hrl_spec.2.2.1 (u.length, orig) hpair).1
                have := (hrl_spec.2.2.1 (u.length, orig) hpair).2.1
                omega
          · simp only [tr', List.nodup_append, List.nodup_singleton, List.mem_singleton, ne_eq,
              forall_eq]
            refine ⟨ih_rnodup, trivial, fun b hb heq => ?_⟩
            have := (ih_rrng b hb).2; rw [heq] at this; omega
          · intro pr; rw [hru', hrl']; dsimp only
            simp only [tr', List.mem_append, List.mem_singleton, ih_rmem]
            tauto
          · intro pr; rw [hrl']; exact ih_fmem pr
          · intro pr hpr
            simp only [tr', List.mem_append, List.mem_singleton] at hpr
            rcases hpr with h | rfl
            · obtain ⟨h1, h2⟩ := ih_rrng pr h; exact ⟨h1, by simp; omega⟩
            · exact ⟨hidx_lt_u, by simp⟩
          · intro pr hpr; obtain ⟨h1, h2⟩ := ih_frng pr hpr; exact ⟨h1, by simp; omega⟩

end Papers.arxiv_1810_04117

