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

public import Papers.arxiv_1810_04117.RaisingRL
public import Papers.arxiv_1810_04117.RaisingLR

/-!
# Equivalence of General-$p$ Raising and RL Transducer Algorithms
(`arXiv:1810.04117`, Section 6.4)

Completes the formalization of Section 6.4 (lines 2774–3331) of Frédéric Chyzak and Karen Yeats,
*Bijections Between Łukasiewicz Walks and Generalized Tandem Walks* (`arXiv:1810.04117`),
connecting the left-to-right raising algorithm `raiseGenP` (`RaisingLR`) with the augmented
right-to-left transducer `augRlRun` / `psiP` (`RaisingRL`).

## Main declarations

- `lem_upish`: Lemma 11 (lines 3117–3129), matching positive-$y$ steps popping from stack $V$ in
  `augRlRun` with raising events `(j, b) ∈ tr.raisedBy` in `raiseGenPRun`.
- `lem_leftish`: Lemma 12 (lines 3200–3213), matching negative-$x$ steps pushing onto stack $H$
  with unique `(T5)` raisings, $m - 1$ `(T6)` freezings, and `(T7)` unraised/unfrozen `-1` steps.
- `raising_eq_psiP`: Theorem 13 (lines 3270–3323), proving `raiseGenP p wBar = some (psiP hp wBar)`
  for every quarter-plane $p$-tandem walk `wBar`.
- `raiseGenP_append`, `psiP_append_of_isPTandemWord`, `prop_observations_concat_converse`,
  `prop_observations_concat_iff`: concatenation converse of Proposition 7 item 3 (line 3330).
- `raiseGenP_prefix_isLukasiewiczWord`, `raiseGenP_prefix_step_mono`,
  `raiseGenP_prefix_height_mono`, `fig_raising_prefixes_mono`: prefix Łukasiewicz validity and
  height monotonicity across intermediate walks $L_i$ (Figure 22, lines 2927, 2990–2994).

## Source correspondence

- `sixsteps.tex`, Section 6.4:
  - Figure 22 (lines 2927, 2990–2994): `raiseGenP_prefix_isLukasiewiczWord`,
    `raiseGenP_prefix_height_mono`, `fig_raising_prefixes_mono`.
  - Lemma 11 (lines 3117–3129): `lem_upish`.
  - Lemma 12 (lines 3200–3213): `lem_leftish`.
  - Theorem 13 (lines 3270–3323): `raising_eq_psiP`.
  - Line 3330 converse of Proposition 7 item 3: `psiP_append_of_isPTandemWord`,
    `prop_observations_concat_converse`, `prop_observations_concat_iff`.
-/

@[expose] public section

namespace Papers.arxiv_1810_04117

/-! ### Part 1: Stack `H` Closing and Popped-Event List Helpers -/

theorem hStackCloses_eq_nil_iff {p : ℕ} (H : List (StackLetter p × ℕ)) :
    hStackCloses H = [] ↔ H = [] := by
  cases H with
  | nil => simp
  | cons hd rest =>
    rcases hd with ⟨b, origin⟩
    rw [hStackCloses_cons]
    simp [List.replicate_succ]

private lemma mem_fst_of_mem_flatMap {l : List (ℕ × List ℕ)} {x : ℕ × ℕ}
    (hx : x ∈ l.flatMap (fun pr => pr.2.reverse.map (fun b => (pr.1, b)))) :
    x.1 ∈ l.map Prod.fst := by
  rw [List.mem_flatMap] at hx
  rcases hx with ⟨pr, hpr, hmem⟩
  rw [List.mem_map] at hmem
  rcases hmem with ⟨_, _, rfl⟩
  exact List.mem_map.mpr ⟨pr, hpr, rfl⟩

theorem mem_flatMap_reverse_map_iff {l : List (ℕ × List ℕ)} (hn : (l.map Prod.fst).Nodup)
    {j : ℕ} {popped : List ℕ} (hmem : (j, popped) ∈ l) (b : ℕ) :
    (j, b) ∈ l.flatMap (fun pr => pr.2.reverse.map (fun b => (pr.1, b))) ↔ b ∈ popped := by
  induction l with
  | nil => cases hmem
  | cons pr l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.flatMap_cons, List.mem_append]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [List.mem_map, Prod.mk.injEq, true_and, List.mem_reverse]
      constructor
      · rintro (⟨b', hb', rfl⟩ | hl)
        · exact hb'
        · exact absurd (mem_fst_of_mem_flatMap hl) hn.1
      · intro hb
        exact Or.inl ⟨b, hb, rfl⟩
    · have hne : pr.1 ≠ j := by
        intro heq
        apply hn.1
        rw [heq]
        exact List.mem_map.mpr ⟨(j, popped), hmem', rfl⟩
      constructor
      · rintro (hp | hl)
        · rw [List.mem_map] at hp
          rcases hp with ⟨b', _, heq⟩
          exact absurd (congrArg Prod.fst heq) hne
        · exact (ih hn.2 hmem').mp hl
      · intro hb
        exact Or.inr ((ih hn.2 hmem').mpr hb)

theorem countP_flatMap_reverse_map {l : List (ℕ × List ℕ)} (hn : (l.map Prod.fst).Nodup)
    {j : ℕ} {popped : List ℕ} (hmem : (j, popped) ∈ l) :
    (l.flatMap (fun pr => pr.2.reverse.map (fun b => (pr.1, b)))).countP
        (fun pr => decide (pr.1 = j)) = popped.length := by
  induction l with
  | nil => cases hmem
  | cons pr l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.flatMap_cons, List.countP_append]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have h1 : (popped.reverse.map (fun b => (j, b))).countP
          (fun x => decide (x.1 = j)) = popped.length := by
        rw [List.countP_eq_length.mpr ?_, List.length_map, List.length_reverse]
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨b, _, rfl⟩
        simp
      have h2 : (l.flatMap (fun p => p.2.reverse.map (fun b => (p.1, b)))).countP
          (fun x => decide (x.1 = j)) = 0 :=
        List.countP_eq_zero.mpr fun x hx => by
          simp only [decide_eq_true_eq]
          intro heq
          exact hn.1 (heq ▸ mem_fst_of_mem_flatMap hx)
      rw [h1, h2, add_zero]
    · have hne : pr.1 ≠ j := by
        intro heq
        apply hn.1
        rw [heq]
        exact List.mem_map.mpr ⟨(j, popped), hmem', rfl⟩
      have h1 : (pr.2.reverse.map (fun b => (pr.1, b))).countP
          (fun x => decide (x.1 = j)) = 0 :=
        List.countP_eq_zero.mpr fun x hx => by
          rw [List.mem_map] at hx
          rcases hx with ⟨b, _, rfl⟩
          simp [hne]
      rw [h1, zero_add, ih hn.2 hmem']

private lemma nodup_of_pairwise_lt_nat {xs : List ℕ} (h : xs.Pairwise (· < ·)) : xs.Nodup :=
  h.imp (fun {_a _b} hab => Nat.ne_of_lt hab)

private lemma mem_vPoppedAt_augRlStep_mono {p : ℕ} (hp : 1 ≤ p) (i : ℕ) (st : AugRlState p)
    (a : PTandemStep p) {pr : ℕ × List ℕ} (hmem : pr ∈ st.vPoppedAt) :
    pr ∈ (augRlStep hp i st a).vPoppedAt := by
  cases a with
  | up k =>
    obtain ⟨_, _, _, _, _, hpop, _⟩ := augRlStep_up_fields hp i st k
    rw [hpop]
    exact List.mem_cons_of_mem _ hmem
  | southEast =>
    obtain ⟨_, hpop, _⟩ := augRlStep_southEast_fields hp i st
    rw [hpop]
    exact hmem

private lemma mem_vPoppedAt_augRlRunFrom_mono {p : ℕ} (hp : 1 ≤ p)
    (wBar : List (PTandemStep p)) :
    ∀ d i, d ≤ i → i ≤ wBar.length → ∀ {pr : ℕ × List ℕ},
      pr ∈ (augRlRunFrom hp i (wBar.drop i) (AugRlState.empty p)).vPoppedAt →
      pr ∈ (augRlRunFrom hp (i - d) (wBar.drop (i - d)) (AugRlState.empty p)).vPoppedAt := by
  intro d
  induction d with
  | zero => intro i _ _ pr h; simpa using h
  | succ d ih =>
    intro i hdi hi pr hpr
    have hm : i - (d + 1) < wBar.length := by omega
    have hsucc : i - (d + 1) + 1 = i - d := by omega
    have hdrop : wBar.drop (i - (d + 1)) = wBar[i - (d + 1)] :: wBar.drop (i - d) := by
      rw [← hsucc]
      exact List.drop_eq_getElem_cons hm
    rw [hdrop, augRlRunFrom_cons, hsucc]
    exact mem_vPoppedAt_augRlStep_mono hp (i - (d + 1)) _ _ (ih i (by omega) hi hpr)

private lemma countP_eq_one_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup)
    {P : α → Bool} {a : α} (ha : a ∈ l) (hPa : P a = true)
    (huniq : ∀ b ∈ l, P b = true → b = a) : l.countP P = 1 := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hz : l.countP P = 0 := List.countP_eq_zero.mpr fun b hb => by
        by_contra hPb
        exact hnd.1 ((huniq b (List.mem_cons_of_mem _ hb) hPb) ▸ hb)
      simp [hPa, hz]
    · have hx : P x = false := by
        by_contra hPx
        have hx' := Bool.eq_true_of_not_eq_false hPx
        have hxa := huniq x List.mem_cons_self hx'
        subst hxa
        exact hnd.1 ha'
      have ih' := ih hnd.2 ha' fun b hb hPb => huniq b (List.mem_cons_of_mem _ hb) hPb
      simp [hx, ih']

/-! ### Part 2: Lemmas 11 and 12 -/

private lemma upish_popped_all_k {p : ℕ} (hp : 1 ≤ p) {wBar : List (PTandemStep p)}
    (hw : IsPTandemWord wBar) {j : ℕ} (hj : j < wBar.length) {k : Fin (p + 1)}
    (hjk : wBar[j]? = some (.up k)) :
    let st := augRlRun hp wBar
    let vBefore := (augRlRunFrom hp (j + 1) (wBar.drop (j + 1)) (AugRlState.empty p)).vStack
    let vAfter := (augRlRunFrom hp j (wBar.drop j) (AugRlState.empty p)).vStack
    let ru := parenMatchLRAux (upishTokens wBar) []
    ∃ tr popped,
      raiseGenPRun p wBar = some tr ∧
      (j, popped) ∈ st.vPoppedAt ∧
      popped = vBefore.take (p - k.1) ∧
      (popped = [] ↔ vAfter = vBefore) ∧
      (∀ b ∈ popped, j < b ∧ b < wBar.length ∧ wBar[b]? = some .southEast) ∧
      (∀ b, (j, b) ∈ tr.raisedBy ↔ b ∈ popped) ∧
      ru.1.countP (fun pr => decide (pr.1 = j)) = popped.length := by
  have hup := augRlRun_upish_inv hp wBar
  have hup_before := augRlRunFrom_upish_inv hp wBar (wBar.length - (j + 1)) (by omega)
  have hsub_before : wBar.length - (wBar.length - (j + 1)) = j + 1 := by omega
  rw [hsub_before] at hup_before
  dsimp only at hup hup_before
  rcases hup with ⟨_, hrl_flat, hpop_pw, _, _, _, _⟩
  have hnd_fst : ((augRlRun hp wBar).vPoppedAt.map Prod.fst).Nodup :=
    nodup_of_pairwise_lt_nat hpop_pw
  obtain ⟨tr, htr_run, _, _, _, _, _, _, hrmem, _, _, _⟩ := raiseGenPRun_lr_inv hw
  have hperm_u : (parenMatchLRAux (upishTokens wBar) []).1.Perm
      (parenMatchRLAux (upishTokens wBar)).1 := by
    have hp_lr := (parenMatchLR_perm_parenMatchRL (isParenBalancedPrefix_upishTokens hw)).1
    rwa [parenMatchLR_def, parenMatchRL_def] at hp_lr
  have hrl_spec := leftishTokens_lr_spec hw
  dsimp only at hrl_spec
  set vBefore := (augRlRunFrom hp (j + 1) (wBar.drop (j + 1)) (AugRlState.empty p)).vStack
  set vAfter := (augRlRunFrom hp j (wBar.drop j) (AugRlState.empty p)).vStack
  have hdropj : wBar.drop j = (.up k) :: wBar.drop (j + 1) := by
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hjk
    simpa [hjk] using List.drop_eq_getElem_cons hj
  have hrun_j : augRlRunFrom hp j (wBar.drop j) (AugRlState.empty p) =
      augRlStep hp j (augRlRunFrom hp (j + 1) (wBar.drop (j + 1)) (AugRlState.empty p))
        (.up k) := by
    rw [hdropj, augRlRunFrom_cons]
  obtain ⟨_, _, _, _, hv_eq, hp_eq, _⟩ := augRlStep_up_fields hp j
    (augRlRunFrom hp (j + 1) (wBar.drop (j + 1)) (AugRlState.empty p)) k
  have hv_after : vAfter = vBefore.drop (p - k.1) := by
    change (augRlRunFrom hp j (wBar.drop j) (AugRlState.empty p)).vStack = _
    rw [hrun_j, hv_eq]
  let popped := vBefore.take (p - k.1)
  have hpop_in_j : (j, popped) ∈
      (augRlRunFrom hp j (wBar.drop j) (AugRlState.empty p)).vPoppedAt := by
    rw [hrun_j, hp_eq]
    exact List.mem_cons_self
  have hpop_in_st : (j, popped) ∈ (augRlRun hp wBar).vPoppedAt := by
    have hmono := mem_vPoppedAt_augRlRunFrom_mono hp wBar j j le_rfl hj.le hpop_in_j
    simpa [Nat.sub_self, List.drop_zero, ← augRlRun_def] using hmono
  refine ⟨tr, popped, htr_run, hpop_in_st, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hv_after]
    constructor
    · intro hnil
      have hlen : (vBefore.take (p - k.1)).length = 0 := by
        simpa [popped] using congrArg List.length hnil
      simp only [List.length_take] at hlen
      rcases Nat.min_eq_zero_iff.mp hlen with h0 | h0
      · simp [h0]
      · have hbnil : vBefore = [] := List.eq_nil_of_length_eq_zero h0
        simp [hbnil]
    · intro hEq
      have hlen := congrArg List.length hEq
      have htot : (vBefore.take (p - k.1)).length + (vBefore.drop (p - k.1)).length =
          vBefore.length := by
        rw [← List.length_append, List.take_append_drop]
      rw [hlen] at htot
      exact List.eq_nil_of_length_eq_zero (show popped.length = 0 by dsimp only [popped]; omega)
  · intro b hb
    have hb_v : b ∈ vBefore := List.mem_of_mem_take hb
    obtain ⟨hb1, hb2, hb3⟩ := hup_before.2.2.2.2.1 b hb_v
    exact ⟨hb1, hb2, hb3⟩
  · intro b
    rw [hrmem (j, b)]
    have hnot_rl : (j, b) ∉ (parenMatchLRAux (leftishTokens wBar) []).1 := by
      intro hm
      have hse := (hrl_spec.2.2.1 (j, b) hm).2.2.1
      rw [hjk] at hse
      cases hse
    constructor
    · rintro (hru | ⟨hrl, _⟩)
      · have hrl_rl : (j, b) ∈ (parenMatchRLAux (upishTokens wBar)).1 := hperm_u.mem_iff.mp hru
        rw [← hrl_flat] at hrl_rl
        exact (mem_flatMap_reverse_map_iff hnd_fst hpop_in_st b).mp hrl_rl
      · exact absurd hrl hnot_rl
    · intro hb
      left
      have hrl_rl : (j, b) ∈ (parenMatchRLAux (upishTokens wBar)).1 := by
        rw [← hrl_flat]
        exact (mem_flatMap_reverse_map_iff hnd_fst hpop_in_st b).mpr hb
      exact hperm_u.mem_iff.mpr hrl_rl
  · rw [hperm_u.countP_eq, ← hrl_flat]
    exact countP_flatMap_reverse_map hnd_fst hpop_in_st

/-- **Lemma 11 (lines 3117–3129)**: for any quarter-plane $p$-tandem walk `wBar`
and position `j < wBar.length` with positive $y$-coordinate (`0 < wBar[j].toVec.2`), let
`vBefore` and `vAfter` be the augmented stack $V$ immediately before and after step `j` in the
right-to-left run, and `popped` the indices popped at step `j`. Then:
1. `popped = [] ↔ vAfter = vBefore` (leaving $V$ unchanged iff step `j` is never raised);
2. every `b ∈ popped` satisfies `j < b < wBar.length` and `wBar[b]? = some .southEast`; and
3. for every `b`, `(j, b) ∈ tr.raisedBy ↔ b ∈ popped`, so the steps raising position `j` in
   `raiseGenP` are precisely the steps that pushed the elements popped from $V$ by `wBar[j]`. -/
theorem lem_upish {p : ℕ} (hp : 1 ≤ p) {wBar : List (PTandemStep p)} (hw : IsPTandemWord wBar)
    {j : ℕ} (hj : j < wBar.length) (hy : 0 < wBar[j].toVec.2) :
    let st := augRlRun hp wBar
    let vBefore := (augRlRunFrom hp (j + 1) (wBar.drop (j + 1)) (AugRlState.empty p)).vStack
    let vAfter := (augRlRunFrom hp j (wBar.drop j) (AugRlState.empty p)).vStack
    ∃ tr popped,
      raiseGenPRun p wBar = some tr ∧
      (j, popped) ∈ st.vPoppedAt ∧
      (popped = [] ↔ vAfter = vBefore) ∧
      (∀ b ∈ popped, j < b ∧ b < wBar.length ∧ wBar[b]? = some .southEast) ∧
      (∀ b, (j, b) ∈ tr.raisedBy ↔ b ∈ popped) := by
  have hk_ex : ∃ k : Fin (p + 1), wBar[j]? = some (.up k) := by
    cases ha : wBar[j] with
    | up k => exact ⟨k, by rw [List.getElem?_eq_getElem hj, ha]⟩
    | southEast => rw [ha] at hy; simp at hy
  rcases hk_ex with ⟨k, hjk⟩
  obtain ⟨tr, popped, htr, hmem, _, hiff, hbnd, hrby, _⟩ := upish_popped_all_k hp hw hj hjk
  exact ⟨tr, popped, htr, hmem, hiff, hbnd, hrby⟩

private lemma leftish_events_spec {p : ℕ} (hp : 1 ≤ p) {wBar : List (PTandemStep p)}
    (hw : IsPTandemWord wBar) :
    let st := augRlRun hp wBar
    let rl := parenMatchLRAux (leftishTokens wBar) []
    st.hStack = [] ∧
    (∀ se, se ∈ st.t7Indices ↔ se ∈ rl.2) ∧
    (∀ pr, pr ∈ st.t5Events ↔ pr ∈ rl.1 ∧ ∀ se', (se', pr.2) ∈ rl.1 → pr.1 ≤ se') ∧
    (∀ pr, pr ∈ st.t6Events ↔ pr ∈ rl.1 ∧ ∃ se', se' < pr.1 ∧ (se', pr.2) ∈ rl.1) ∧
    st.t5Events.Nodup ∧ st.t6Events.Nodup := by
  have hl := augRlRun_leftish_inv hp wBar
  dsimp only at hl
  rcases hl with ⟨hr_hs, hr_t7, hr_perm, _, _, ht5_ex, ht5, _, _, _⟩
  have hcloses : (parenMatchRLAux (leftishTokens wBar)).2.2 = [] := by
    have hcl := parenMatchRLAux_closes_nil_of_balanced (isParenBalancedPrefix_leftishTokens hw)
    rwa [parenLeftoverClosesRL_def] at hcl
  have hstack_nil : (augRlRun hp wBar).hStack = [] := by
    rw [hr_hs] at hcloses
    exact (hStackCloses_eq_nil_iff _).mp hcloses
  have hperm_m : (parenMatchLRAux (leftishTokens wBar) []).1.Perm
      (parenMatchRLAux (leftishTokens wBar)).1 := by
    have hm := (parenMatchLR_perm_parenMatchRL (isParenBalancedPrefix_leftishTokens hw)).1
    rwa [parenMatchLR_def, parenMatchRL_def] at hm
  have hperm_u : (parenMatchLRAux (leftishTokens wBar) []).2.Perm
      (parenMatchRLAux (leftishTokens wBar)).2.1 := by
    have hu := (parenMatchLR_perm_parenMatchRL (isParenBalancedPrefix_leftishTokens hw)).2
    rwa [parenUnmatchedLR_def, parenUnmatchedRL_def] at hu
  have hperm_ev : (parenMatchLRAux (leftishTokens wBar) []).1.Perm
      ((augRlRun hp wBar).t5Events ++ (augRlRun hp wBar).t6Events) :=
    hperm_m.trans hr_perm
  have hrl_spec := leftishTokens_lr_spec hw
  dsimp only at hrl_spec
  have hnodup_ev : ((augRlRun hp wBar).t5Events ++ (augRlRun hp wBar).t6Events).Nodup :=
    hperm_ev.nodup_iff.mp ((List.nodup_append.mp hrl_spec.2.2.2.1).1.of_map Prod.fst)
  have ht5_uniq_ex : ∀ orig, (∃ k : Fin (p + 1), 0 < k.1 ∧ wBar[orig]? = some (.up k)) →
      orig < wBar.length → ∃ se, (se, orig) ∈ (augRlRun hp wBar).t5Events := by
    intro orig ⟨k, hk, hok⟩ horig
    refine ht5_ex orig horig ⟨k, hk.ne', hok⟩ ?_
    rw [hstack_nil]
    simp
  have ht5_iff : ∀ pr, pr ∈ (augRlRun hp wBar).t5Events ↔
      pr ∈ (parenMatchLRAux (leftishTokens wBar) []).1 ∧
        ∀ se', (se', pr.2) ∈ (parenMatchLRAux (leftishTokens wBar) []).1 → pr.1 ≤ se' := by
    intro pr
    constructor
    · intro hpr
      have hrl : pr ∈ (parenMatchLRAux (leftishTokens wBar) []).1 :=
        hperm_ev.mem_iff.mpr (List.mem_append_left _ hpr)
      refine ⟨hrl, fun se' hse' => ?_⟩
      rcases List.mem_append.mp (hperm_ev.mem_iff.mp hse') with h5 | h6
      · exact ((ht5 pr hpr).2.2.2.2.2.1 (se', pr.2) h5 rfl).symm.le
      · exact ((ht5 pr hpr).2.2.2.2.2.2 (se', pr.2) h6 rfl).le
    · rintro ⟨hrl, hmin⟩
      rcases List.mem_append.mp (hperm_ev.mem_iff.mp hrl) with h5 | h6
      · exact h5
      · exfalso
        obtain ⟨_, horig_lt, _, k, hk, hok⟩ := hrl_spec.2.2.1 pr hrl
        obtain ⟨se₀, hse₀⟩ := ht5_uniq_ex pr.2 ⟨k, hk, hok⟩ horig_lt
        have hlt := (ht5 (se₀, pr.2) hse₀).2.2.2.2.2.2 pr h6 rfl
        have hrl₀ : (se₀, pr.2) ∈ (parenMatchLRAux (leftishTokens wBar) []).1 :=
          hperm_ev.mem_iff.mpr (List.mem_append_left _ hse₀)
        have hle := hmin se₀ hrl₀
        omega
  have ht6_iff : ∀ pr, pr ∈ (augRlRun hp wBar).t6Events ↔
      pr ∈ (parenMatchLRAux (leftishTokens wBar) []).1 ∧
        ∃ se', se' < pr.1 ∧ (se', pr.2) ∈ (parenMatchLRAux (leftishTokens wBar) []).1 := by
    intro pr
    constructor
    · intro hpr
      have hrl : pr ∈ (parenMatchLRAux (leftishTokens wBar) []).1 :=
        hperm_ev.mem_iff.mpr (List.mem_append_right _ hpr)
      obtain ⟨_, horig_lt, _, k, hk, hok⟩ := hrl_spec.2.2.1 pr hrl
      obtain ⟨se₀, hse₀⟩ := ht5_uniq_ex pr.2 ⟨k, hk, hok⟩ horig_lt
      have hlt := (ht5 (se₀, pr.2) hse₀).2.2.2.2.2.2 pr hpr rfl
      exact ⟨hrl, se₀, hlt, hperm_ev.mem_iff.mpr (List.mem_append_left _ hse₀)⟩
    · rintro ⟨hrl, se', hlt, hse'⟩
      rcases List.mem_append.mp (hperm_ev.mem_iff.mp hrl) with h5 | h6
      · exfalso
        rcases List.mem_append.mp (hperm_ev.mem_iff.mp hse') with h5' | h6'
        · have heq := (ht5 pr h5).2.2.2.2.2.1 (se', pr.2) h5' rfl
          omega
        · have hlt' := (ht5 pr h5).2.2.2.2.2.2 (se', pr.2) h6' rfl
          omega
      · exact h6
  exact ⟨hstack_nil, fun se => by rw [← hr_t7]; exact hperm_u.mem_iff.symm, ht5_iff, ht6_iff,
    (List.nodup_append.mp hnodup_ev).1, (List.nodup_append.mp hnodup_ev).2.1⟩

/-- **Lemma 12 (lines 3200–3213)**: for any quarter-plane $p$-tandem walk `wBar`:
1. at every index `j < wBar.length` where `wBar[j]` has negative $x$-coordinate
   (`wBar[j] = .up k` with `0 < k.1`), step `j` pushes a letter `b` with `b.m = k.1 - 1` onto $H$
   in the RL run; there is a unique `(T5)` event `(se, j)` (which is precisely the step raising
   position `j` in `raiseGenP`), and `k.1 - 1` `(T6)` events `(se, j)` (which are precisely the
   positions permanently frozen by case `step m` for `wBar[j]`);
2. for every `se < wBar.length`, `se ∈ st.t7Indices` iff the raising output step at `se` has
   modality `-1` and is never raised or frozen (`tr.word[se]? = some ⟨-1, 1, -1⟩`). -/
theorem lem_leftish {p : ℕ} (hp : 1 ≤ p) {wBar : List (PTandemStep p)} (hw : IsPTandemWord wBar) :
    let st := augRlRun hp wBar
    ∃ tr, raiseGenPRun p wBar = some tr ∧
      (∀ j (hj : j < wBar.length), (wBar[j]).toVec.1 < 0 →
        ∃ k : Fin (p + 1), wBar[j] = .up k ∧ 0 < k.1 ∧
          (∃ b : StackLetter p, b.m = k.1 - 1 ∧
            (b, j) ∈ (augRlRunFrom hp j (wBar.drop j) (AugRlState.empty p)).hStack) ∧
          (∃! se, (se, j) ∈ st.t5Events) ∧
          st.t6Events.countP (fun pr => decide (pr.2 = j)) = k.1 - 1 ∧
          (∀ se, (se, j) ∈ st.t6Events ↔ (se, j) ∈ tr.frozenBy) ∧
          (∀ se, (se, j) ∈ st.t5Events ↔ (se, j) ∈ tr.raisedBy)) ∧
      (∀ se < wBar.length, se ∈ st.t7Indices ↔
        (∃ r, tr.word[se]? = some r ∧ r.modality = -1) ∧
        (∀ orig, (se, orig) ∉ tr.raisedBy) ∧
        (∀ orig, (se, orig) ∉ tr.frozenBy)) := by
  obtain ⟨tr, htr_run, _, hup0, hupPos, hse_lr, _, _, hrmem, hfmem, _, _⟩ :=
    raiseGenPRun_lr_inv hw
  obtain ⟨hstack_nil, ht7_iff, ht5_iff, ht6_iff, ht5_nd, _⟩ := leftish_events_spec hp hw
  have hl := augRlRun_leftish_inv hp wBar
  have hup := augRlRun_upish_inv hp wBar
  dsimp only at hl hup
  rcases hl with ⟨_, _, hl_perm, _, _, ht5_ex, ht5, _, _, _⟩
  have hrl_spec := leftishTokens_lr_spec hw
  have hru_spec := upishTokens_lr_spec hw
  dsimp only at hrl_spec hru_spec
  have hperm_ev : (parenMatchLRAux (leftishTokens wBar) []).1.Perm
      ((augRlRun hp wBar).t5Events ++ (augRlRun hp wBar).t6Events) := by
    have hm := (parenMatchLR_perm_parenMatchRL (isParenBalancedPrefix_leftishTokens hw)).1
    rw [parenMatchLR_def, parenMatchRL_def] at hm
    exact hm.trans hl_perm
  refine ⟨tr, htr_run, ?_, ?_⟩
  · intro j hj hx
    have hk_ex : ∃ k : Fin (p + 1), wBar[j] = .up k ∧ 0 < k.1 := by
      cases ha : wBar[j] with
      | southEast => rw [ha] at hx; simp at hx
      | up k => rw [ha, PTandemStep.toVec_up] at hx; dsimp only at hx; exact ⟨k, rfl, by omega⟩
    rcases hk_ex with ⟨k, hjk, hk_pos⟩
    have hjk' : wBar[j]? = some (.up k) := by rw [List.getElem?_eq_getElem hj, hjk]
    have hdropj : wBar.drop j = (.up k) :: wBar.drop (j + 1) := by
      simpa [hjk] using List.drop_eq_getElem_cons hj
    have hrun_j : augRlRunFrom hp j (wBar.drop j) (AugRlState.empty p) =
        augRlStep hp j (augRlRunFrom hp (j + 1) (wBar.drop (j + 1)) (AugRlState.empty p))
          (.up k) := by
      rw [hdropj, augRlRunFrom_cons]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hhpos⟩ := augRlStep_up_fields hp j
      (augRlRunFrom hp (j + 1) (wBar.drop (j + 1)) (AugRlState.empty p)) k
    obtain ⟨b, _, hbm, hhs⟩ := hhpos hk_pos.ne'
    have hb_in : (b, j) ∈ (augRlRunFrom hp j (wBar.drop j) (AugRlState.empty p)).hStack := by
      rw [hrun_j, hhs]; exact List.mem_cons_self
    obtain ⟨se₀, hse₀⟩ := ht5_ex j hj ⟨k, hk_pos.ne', hjk'⟩ (by rw [hstack_nil]; simp)
    have huniq : ∀ se', (se', j) ∈ (augRlRun hp wBar).t5Events → se' = se₀ := fun se' hse' =>
      (ht5 (se₀, j) hse₀).2.2.2.2.2.1 (se', j) hse' rfl
    have ht5_cnt : (augRlRun hp wBar).t5Events.countP (fun pr => decide (pr.2 = j)) = 1 :=
      countP_eq_one_of_nodup ht5_nd hse₀ (by simp) fun pr hpr hPr =>
        Prod.ext (huniq pr.1 (by simp only [decide_eq_true_eq] at hPr; exact hPr ▸ hpr))
          (by simpa using hPr)
    have htot_cnt : ((augRlRun hp wBar).t5Events ++ (augRlRun hp wBar).t6Events).countP
        (fun pr => decide (pr.2 = j)) = k.1 := by
      rw [← hperm_ev.countP_eq]
      exact hrl_spec.2.2.2.2 j hj k hjk' hk_pos
    rw [List.countP_append, ht5_cnt] at htot_cnt
    have ht6_cnt : (augRlRun hp wBar).t6Events.countP (fun pr => decide (pr.2 = j)) = k.1 - 1 := by
      omega
    have hnot_ru : ∀ se, (se, j) ∉ (parenMatchLRAux (upishTokens wBar) []).1 := by
      intro se hm
      have hse := (hru_spec.2.2.1 (se, j) hm).2.2.1
      rw [hjk'] at hse
      cases hse
    refine ⟨k, hjk, hk_pos, ⟨b, hbm, hb_in⟩, ⟨se₀, hse₀, huniq⟩, ht6_cnt, fun se => ?_,
      fun se => ?_⟩
    · rw [ht6_iff (se, j), hfmem (se, j)]
    · rw [ht5_iff (se, j), hrmem (se, j)]
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun hr => absurd hr (hnot_ru se)) id⟩
  · intro se hse_lt
    rw [ht7_iff se]
    constructor
    · intro hmem
      have hw_se : wBar[se]? = some .southEast := (hrl_spec.2.1 se hmem).2
      have htr_se := (hse_lr se hw_se).1 hmem
      refine ⟨⟨⟨-1, 1, -1⟩, htr_se, rfl⟩, fun orig hrb => ?_, fun orig hfb => ?_⟩
      · rcases (hrmem (se, orig)).mp hrb with hru | ⟨hrl, _⟩
        · have hup_k := (hru_spec.2.2.1 (se, orig) hru).2.2.2
          rcases hup_k with ⟨k, _, hwk⟩
          rw [hw_se] at hwk; cases hwk
        · exact (List.nodup_append.mp hrl_spec.2.2.2.1).2.2 se
            (List.mem_map.mpr ⟨(se, orig), hrl, rfl⟩) se hmem rfl
      · obtain ⟨hrl, _⟩ := (hfmem (se, orig)).mp hfb
        exact (List.nodup_append.mp hrl_spec.2.2.2.1).2.2 se
          (List.mem_map.mpr ⟨(se, orig), hrl, rfl⟩) se hmem rfl
    · rintro ⟨⟨r, hr_get, hr_mod⟩, hno_r, hno_f⟩
      have hw_se : wBar[se]? = some .southEast := by
        cases ha : wBar[se] with
        | southEast => rw [List.getElem?_eq_getElem hse_lt, ha]
        | up k =>
          have ha' : wBar[se]? = some (.up k) := by rw [List.getElem?_eq_getElem hse_lt, ha]
          by_cases hk0 : k.1 = 0
          · obtain rfl : k = 0 := Fin.ext hk0
            have htr0 := hup0 se ha'
            rw [htr0, Option.some.injEq] at hr_get
            subst hr_get
            simp at hr_mod
          · obtain ⟨idx1, hidx1_lt, _, _, _, _, htrp⟩ := hupPos se k hk0 ha'
            rw [htrp, Option.some.injEq] at hr_get
            subst hr_get
            dsimp at hr_mod
            omega
      have hopen : se ∈ parenOpens (leftishTokens wBar) :=
        (mem_parenOpens_leftishTokens_iff wBar se).mpr ⟨hse_lt, hw_se⟩
      have hperm_o := parenMatchLRAux_opens_perm (leftishTokens wBar) ([] : List ℕ)
      rw [List.append_nil] at hperm_o
      rcases List.mem_append.mp (hperm_o.mem_iff.mpr hopen) with hmap | hm
      · exfalso
        rw [List.mem_map] at hmap
        rcases hmap with ⟨⟨se', orig⟩, hpair, hfst⟩
        dsimp only at hfst
        have hpair' : (se, orig) ∈ (parenMatchLRAux (leftishTokens wBar) []).1 := hfst ▸ hpair
        rcases List.mem_append.mp (hperm_ev.mem_iff.mp hpair') with h5 | h6
        · exact hno_r orig ((hrmem (se, orig)).mpr (Or.inr ((ht5_iff (se, orig)).mp h5)))
        · exact hno_f orig ((hfmem (se, orig)).mpr ((ht6_iff (se, orig)).mp h6))
      · exact hm

/-! ### Part 3: Main Equivalence Theorem (Theorem 13) -/

private lemma snd_eq_of_nodup_fst {β : Type*} {l : List (ℕ × β)}
    (hn : (l.map Prod.fst).Nodup) {a : ℕ} {b₁ b₂ : β}
    (h1 : (a, b₁) ∈ l) (h2 : (a, b₂) ∈ l) : b₁ = b₂ := by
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

/-- **Theorem 13 (lines 3270–3323)**: on every quarter-plane $p$-tandem walk `wBar`
with `1 ≤ p`, the left-to-right general-$p$ raising algorithm `raiseGenP` produces the exact same
$p$-Łukasiewicz walk as the right-to-left transducer `psiP`. -/
theorem raising_eq_psiP {p : ℕ} (hp : 1 ≤ p) {wBar : List (PTandemStep p)}
    (hw : IsPTandemWord wBar) :
    raiseGenP p wBar = some (psiP hp wBar) := by
  obtain ⟨tr, htr_run, htr_len, hup0, hupPos, hse_lr, _, _, _, _, _, _⟩ :=
    raiseGenPRun_lr_inv hw
  obtain ⟨_, ht7_iff, ht5_iff, ht6_iff, _, _⟩ := leftish_events_spec hp hw
  have hup := augRlRun_upish_inv hp wBar
  have hl := augRlRun_leftish_inv hp wBar
  have hrl_spec := leftishTokens_lr_spec hw
  have hru_spec := upishTokens_lr_spec hw
  have heq_rl := augRlRun_eq_rlRunTo hp wBar
  dsimp only at hup hl hrl_spec hru_spec heq_rl
  rcases hup with ⟨_, _, hup_pw, _, _, _, hup_spec⟩
  rcases hl with ⟨_, _, _, _, _, _, ht5_spec, ht6_spec, ht7_spec, hse_cov⟩
  have hst_out : (augRlRun hp wBar).out = psiP hp wBar := by
    rw [heq_rl.1, psiP_def]
  have hout_len : (augRlRun hp wBar).out.length = wBar.length := by
    rw [hst_out, psiP_length]
  rw [raiseGenP_def, htr_run, Option.bind_some, mapM_toLukasiewicz?_eq_some_iff]
  refine ⟨by rw [htr_len, psiP_length], fun j hj1 hj2 => ?_⟩
  have hjw : j < wBar.length := by omega
  have hget_tr : tr.word[j]? = some (tr.word[j]'hj1) := List.getElem?_eq_getElem hj1
  have hget_out : ((augRlRun hp wBar).out[j]?).map (·.1) =
      some ((psiP hp wBar)[j]'hj2).1 := by
    rw [hst_out, List.getElem?_eq_getElem hj2, Option.map_some]
  suffices hsuff : ((augRlRun hp wBar).out[j]?).map (·.1) = some (tr.word[j]'hj1).mu by
    rw [hget_out, Option.some.injEq] at hsuff
    exact hsuff.symm
  cases ha : wBar[j] with
  | up k =>
    have ha' : wBar[j]? = some (.up k) := by rw [List.getElem?_eq_getElem hjw, ha]
    obtain ⟨tr', popped, htr', hpop_st, _, _, _, _, hcnt⟩ := upish_popped_all_k hp hw hjw ha'
    obtain rfl : tr' = tr := Option.some.inj (htr'.symm.trans htr_run)
    obtain ⟨popped', hmem', _, hup_out0, hup_outPos⟩ := hup_spec j hjw k ha'
    have hpop_eq : popped' = popped :=
      snd_eq_of_nodup_fst (nodup_of_pairwise_lt_nat hup_pw) hmem' hpop_st
    by_cases hk0 : k.1 = 0
    · obtain rfl : k = 0 := Fin.ext hk0
      have hw0 := hup0 j ha'
      rw [hget_tr, Option.some.injEq] at hw0
      rw [hw0]; dsimp only
      rw [hcnt, hup_out0 rfl, hpop_eq]
    · obtain ⟨_, _, _, _, _, _, hwp⟩ := hupPos j k hk0 ha'
      rw [hget_tr, Option.some.injEq] at hwp
      rw [hwp]; dsimp only
      exact hup_outPos hk0
  | southEast =>
    have ha' : wBar[j]? = some .southEast := by rw [List.getElem?_eq_getElem hjw, ha]
    rcases hse_cov j hjw ha' with ht7 | ⟨orig, ht5⟩ | ⟨orig, ht6⟩
    · have hrl_mem := (ht7_iff j).mp ht7
      have hw_se := (hse_lr j ha').1 hrl_mem
      rw [hget_tr, Option.some.injEq] at hw_se
      rw [hw_se]; dsimp only
      exact (ht7_spec j ht7).2.2
    · obtain ⟨hrl_mem, hmin⟩ := (ht5_iff (j, orig)).mp ht5
      have hw_se := (hse_lr j ha').2.1 orig hrl_mem hmin
      rw [hget_tr, Option.some.injEq] at hw_se
      have horig_lt := (hrl_spec.2.2.1 (j, orig) hrl_mem).2.1
      obtain ⟨korig, _, hkorig_eq⟩ := (hrl_spec.2.2.1 (j, orig) hrl_mem).2.2.2
      obtain ⟨tr', popped, htr', hpop_st, _, _, _, _, hcnt⟩ :=
        upish_popped_all_k hp hw horig_lt hkorig_eq
      obtain rfl : tr' = tr := Option.some.inj (htr'.symm.trans htr_run)
      obtain ⟨_, _, _, _, ⟨popped', hpop', hout'⟩, _, _⟩ := ht5_spec (j, orig) ht5
      have hpop_eq : popped' = popped :=
        snd_eq_of_nodup_fst (nodup_of_pairwise_lt_nat hup_pw) hpop' hpop_st
      rw [hw_se]; dsimp only
      rw [hcnt, hout', hpop_eq]
    · obtain ⟨hrl_mem, se', hlt, hse'_mem⟩ := (ht6_iff (j, orig)).mp ht6
      have hw_se := (hse_lr j ha').2.2 orig se' hrl_mem hse'_mem hlt
      rw [hget_tr, Option.some.injEq] at hw_se
      rw [hw_se]; dsimp only
      exact (ht6_spec (j, orig) ht6).2.2.2

/-! ### Part 4: Concatenation Converse (`sixsteps.tex`, line 3330) -/

private lemma findRightmostPred?_append_of_some {α : Type*} (P : α → Bool)
    (xs ys : List α) {idx : ℕ} (h : findRightmostPred? P ys = some idx) :
    findRightmostPred? P (xs ++ ys) = some (xs.length + idx) := by
  induction xs with
  | nil => simpa using h
  | cons x xs ih =>
    rw [List.cons_append, findRightmostPred?_cons, ih]
    simp [Nat.add_assoc, Nat.add_comm]

private lemma findRightmostK?_append_of_some {α : Type*} (P : α → Bool)
    (k : ℕ) (xs ys : List α) {idxs : List ℕ} (h : findRightmostK? P k ys = some idxs) :
    findRightmostK? P k (xs ++ ys) = some (idxs.map (xs.length + ·)) := by
  induction k generalizing ys idxs with
  | zero =>
    simp only [findRightmostK?_zero, Option.some.injEq] at h
    subst h
    simp
  | succ k ih =>
    simp only [findRightmostK?_succ] at h ⊢
    cases hr : findRightmostPred? P ys with
    | none => rw [hr] at h; cases h
    | some idx =>
      rw [hr] at h
      dsimp only at h
      cases hk : findRightmostK? P k (ys.take idx) with
      | none => rw [hk] at h; cases h
      | some prev =>
        rw [hk] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        rw [findRightmostPred?_append_of_some P xs ys hr]
        dsimp only
        have htake : (xs ++ ys).take (xs.length + idx) = xs ++ ys.take idx := by
          rw [List.take_append, Nat.add_sub_cancel_left,
            List.take_of_length_le (Nat.le_add_right _ _)]
        rw [htake, ih (ys.take idx) hk]
        simp

private lemma list_set_append_right {α : Type*} (xs ys : List α) (i : ℕ) (a : α) :
    (xs ++ ys).set (xs.length + i) a = xs ++ ys.set i a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, List.length_cons, Nat.add_right_comm, List.set_cons_succ, ih]
    rfl

private lemma freezeIndices_append_map_add (w₁ w₂ : List RaisableStep) (rs : List ℕ) :
    freezeIndices (w₁ ++ w₂) (rs.map (w₁.length + ·)) = w₁ ++ freezeIndices w₂ rs := by
  induction rs generalizing w₂ with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, freezeIndices_cons, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    cases hget : w₂[r]? with
    | none => dsimp only; exact ih w₂
    | some s => dsimp only; rw [list_set_append_right, ih]

private def concatTrace (tr₁ tr₂ : RaisingTrace) : RaisingTrace :=
  ⟨tr₁.word ++ tr₂.word,
   tr₁.raisedBy ++ tr₂.raisedBy.map (fun pr => (tr₁.word.length + pr.1, tr₁.word.length + pr.2)),
   tr₁.frozenBy ++ tr₂.frozenBy.map (fun pr => (tr₁.word.length + pr.1, tr₁.word.length + pr.2))⟩

private lemma concatTrace_empty_right (tr₁ : RaisingTrace) :
    concatTrace tr₁ RaisingTrace.empty = tr₁ := by
  simp [concatTrace, RaisingTrace.empty_word, RaisingTrace.empty_raisedBy,
    RaisingTrace.empty_frozenBy]

private lemma raiseGenPStep_concat {p : ℕ} (tr₁ tr₂ tr₂' : RaisingTrace) (a : PTandemStep p)
    (h : raiseGenPStep p tr₂ a = some tr₂') :
    raiseGenPStep p (concatTrace tr₁ tr₂) a = some (concatTrace tr₁ tr₂') := by
  cases a with
  | up k =>
    by_cases hk0 : k.1 = 0
    · obtain rfl : k = 0 := Fin.ext hk0
      rw [raiseGenPStep_up_zero] at h ⊢
      cases h
      simp [concatTrace, List.append_assoc]
    · rw [raiseGenPStep_up_pos tr₂ hk0, raiseGenPStepUpPos_def] at h
      rw [raiseGenPStep_up_pos (concatTrace tr₁ tr₂) hk0, raiseGenPStepUpPos_def]
      cases hfind : findRightmostK? isRaisableNegMod k.1 tr₂.word with
      | none => rw [hfind] at h; cases h
      | some idxs =>
        cases idxs with
        | nil => rw [hfind] at h; cases h
        | cons idx1 rest =>
          rw [hfind] at h; dsimp only at h
          cases hget : tr₂.word[idx1]? with
          | none => rw [hget] at h; cases h
          | some s1 =>
            rw [hget] at h; cases h
            have hfind' := findRightmostK?_append_of_some isRaisableNegMod k.1 tr₁.word
              tr₂.word hfind
            simp only [concatTrace] at hfind' ⊢
            rw [List.map_cons] at hfind'
            rw [hfind']; dsimp only
            rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hget]
            dsimp only
            rw [list_set_append_right, freezeIndices_append_map_add]
            have hsub : (tr₁.word ++ tr₂.word).length - (tr₁.word.length + idx1) =
                tr₂.word.length - idx1 := by
              rw [List.length_append, Nat.add_sub_add_left]
            rw [hsub]
            simp [List.append_assoc, List.map_map, Function.comp_def]
  | southEast =>
    rw [raiseGenPStep_southEast, raiseGenPStepSouthEast_def] at h ⊢
    cases hfind : findRightmostPred? isRaisableNonnegMod tr₂.word with
    | none => rw [hfind] at h; cases h
    | some idx =>
      rw [hfind] at h; dsimp only at h
      cases hget : tr₂.word[idx]? with
      | none => rw [hget] at h; cases h
      | some step =>
        rw [hget] at h; dsimp only at h
        have hfind' := findRightmostPred?_append_of_some isRaisableNonnegMod tr₁.word tr₂.word
          hfind
        simp only [concatTrace] at hfind' ⊢
        rw [hfind']; dsimp only
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hget]
        dsimp only
        by_cases hmod : step.modality = 0
        · simp only [hmod, ↓reduceIte] at h ⊢
          cases h
          rw [list_set_append_right]
          simp [List.append_assoc]
        · simp only [hmod, ↓reduceIte] at h ⊢
          by_cases hpos : 0 < step.modality ∧ step.modality.toNat ≤ idx
          · simp only [hpos] at h
            have hpos' : 0 < step.modality ∧ step.modality.toNat ≤ tr₁.word.length + idx :=
              ⟨hpos.1, le_trans hpos.2 (Nat.le_add_left _ _)⟩
            have hsub : tr₁.word.length + idx - step.modality.toNat =
                tr₁.word.length + (idx - step.modality.toNat) := by omega
            simp only [hpos']
            rw [hsub, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
            cases hproxy : tr₂.word[idx - step.modality.toNat]? with
            | none => rw [hproxy] at h; cases h
            | some proxyStep =>
              rw [hproxy] at h; cases h; dsimp only
              rw [list_set_append_right, list_set_append_right]
              simp [List.append_assoc]
          · simp only [hpos, ↓reduceIte] at h; cases h

private lemma raiseGenPRunFrom_concat {p : ℕ} (tr₁ : RaisingTrace) (wBar₂ : List (PTandemStep p)) :
    ∀ tr₂₀ tr₂ : RaisingTrace,
      raiseGenPRunFrom p tr₂₀ wBar₂ = some tr₂ →
      raiseGenPRunFrom p (concatTrace tr₁ tr₂₀) wBar₂ = some (concatTrace tr₁ tr₂) := by
  induction wBar₂ with
  | nil =>
    intro tr₂₀ tr₂ h
    simp only [raiseGenPRunFrom_nil, Option.some.injEq] at h
    subst h; rfl
  | cons a wBar₂ ih =>
    intro tr₂₀ tr₂ h
    rw [raiseGenPRunFrom_cons] at h ⊢
    cases hstep : raiseGenPStep p tr₂₀ a with
    | none => rw [hstep] at h; simp at h
    | some st' =>
      rw [hstep] at h; simp only [Option.bind_some] at h
      rw [raiseGenPStep_concat tr₁ tr₂₀ st' a hstep, Option.bind_some]
      exact ih st' tr₂ h

theorem raiseGenPRun_append_trace {p : ℕ} {wBar₁ wBar₂ : List (PTandemStep p)}
    {tr₁ tr₂ : RaisingTrace} (h₁ : raiseGenPRun p wBar₁ = some tr₁)
    (h₂ : raiseGenPRun p wBar₂ = some tr₂) :
    raiseGenPRun p (wBar₁ ++ wBar₂) =
      some ⟨tr₁.word ++ tr₂.word,
        tr₁.raisedBy ++
          tr₂.raisedBy.map (fun pr => (tr₁.word.length + pr.1, tr₁.word.length + pr.2)),
        tr₁.frozenBy ++
          tr₂.frozenBy.map (fun pr => (tr₁.word.length + pr.1, tr₁.word.length + pr.2))⟩ := by
  rw [raiseGenPRun_append, h₁, Option.bind_some]
  have hcon := raiseGenPRunFrom_concat tr₁ wBar₂ RaisingTrace.empty tr₂
    (by simpa [raiseGenPRun_def] using h₂)
  rwa [concatTrace_empty_right] at hcon

/-- Whenever `raiseGenP p wBar₁ = some w₁` and `raiseGenP p wBar₂ = some w₂`, raising on the
concatenation yields `w₁ ++ w₂` (`sixsteps.tex`, line 3330). -/
theorem raiseGenP_append {p : ℕ} {wBar₁ wBar₂ : List (PTandemStep p)}
    {w₁ w₂ : List (LukasiewiczStep p)} (h₁ : raiseGenP p wBar₁ = some w₁)
    (h₂ : raiseGenP p wBar₂ = some w₂) :
    raiseGenP p (wBar₁ ++ wBar₂) = some (w₁ ++ w₂) := by
  rw [raiseGenP_def] at h₁ h₂ ⊢
  cases hr₁ : raiseGenPRun p wBar₁ with
  | none => rw [hr₁] at h₁; simp at h₁
  | some tr₁ =>
    rw [hr₁, Option.bind_some] at h₁
    cases hr₂ : raiseGenPRun p wBar₂ with
    | none => rw [hr₂] at h₂; simp at h₂
    | some tr₂ =>
      rw [hr₂, Option.bind_some] at h₂
      rw [raiseGenPRun_append_trace hr₁ hr₂, Option.bind_some, List.mapM_append, h₁, h₂]
      simp

/-- Concatenation compatibility of $\Psi_p$ on quarter-plane walks (`sixsteps.tex`, line 3330). -/
theorem psiP_append_of_isPTandemWord {p : ℕ} (hp : 1 ≤ p) {wBar₁ wBar₂ : List (PTandemStep p)}
    (hw₁ : IsPTandemWord wBar₁) (hw₂ : IsPTandemWord wBar₂) :
    psiP hp (wBar₁ ++ wBar₂) = psiP hp wBar₁ ++ psiP hp wBar₂ ∧
      IsLukasiewiczWord (psiP hp wBar₁) ∧ IsLukasiewiczWord (psiP hp wBar₂) := by
  have hr₁ := raising_eq_psiP hp hw₁
  have hr₂ := raising_eq_psiP hp hw₂
  have hr₁₂ := raising_eq_psiP hp (isPTandemWord_append hw₁ hw₂)
  have hcat := raiseGenP_append hr₁ hr₂
  rw [hr₁₂, Option.some.injEq] at hcat
  exact ⟨hcat, (psiP_of_isPTandemWord hp hw₁).2.1, (psiP_of_isPTandemWord hp hw₂).2.1⟩

/-- Converse of `prop_observations_concat` (`sixsteps.tex`, line 3330): if `w₁ ++ w₂` is a
$p$-Łukasiewicz walk whose $\Phi_p$-image splits as `wBar₁ ++ wBar₂` (`wBar₁.length = w₁.length`)
and `wBar₂` is itself a quarter-plane walk, then `w₁` and `w₂` are both $p$-Łukasiewicz walks
(in particular `w₁` returns to the $x$-axis at the concatenation point) with
`phiP w₁ = some wBar₁` and `phiP w₂ = some wBar₂`. -/
theorem prop_observations_concat_converse {p : ℕ} (hp : 1 ≤ p)
    {w₁ w₂ : List (LukasiewiczStep p)} {wBar₁ wBar₂ : List (PTandemStep p)}
    (hw : IsLukasiewiczWord (w₁ ++ w₂)) (hphi : phiP (w₁ ++ w₂) = some (wBar₁ ++ wBar₂))
    (hlen : wBar₁.length = w₁.length) (hwBar₂ : IsPTandemWord wBar₂) :
    IsLukasiewiczWord w₁ ∧ IsLukasiewiczWord w₂ ∧
      phiP w₁ = some wBar₁ ∧ phiP w₂ = some wBar₂ := by
  obtain ⟨wBar, hrun, hwBar, _, _, _⟩ := phiP_of_isLukasiewiczWord hw
  have hphi' := phiP_eq_some_of_lrRunFrom hrun
  rw [hphi, Option.some.injEq] at hphi'
  subst hphi'
  have hpsi := psiP_phiP_eq_of_end_eq hp (w₁ ++ w₂) hrun
  have hwBar₁ : IsPTandemWord wBar₁ := isPTandemWord_prefix hwBar ⟨wBar₂, rfl⟩
  obtain ⟨hpsi_app, hluk₁, hluk₂⟩ := psiP_append_of_isPTandemWord hp hwBar₁ hwBar₂
  rw [hpsi_app] at hpsi
  have hlen' : (psiP hp wBar₁).length = w₁.length := by rw [psiP_length, hlen]
  have hsplit := List.append_eq_append_iff.mp hpsi
  have hw12 : w₁ = psiP hp wBar₁ ∧ w₂ = psiP hp wBar₂ := by
    rcases hsplit with ⟨d, hd1, hd2⟩ | ⟨d, hd1, hd2⟩
    · have hd0 : d.length = 0 := by
        have := congrArg List.length hd1
        simp only [List.length_append] at this
        omega
      obtain rfl := List.eq_nil_of_length_eq_zero hd0
      exact ⟨by simpa using hd1, by simpa using hd2.symm⟩
    · have hd0 : d.length = 0 := by
        have := congrArg List.length hd1
        simp only [List.length_append] at this
        omega
      obtain rfl := List.eq_nil_of_length_eq_zero hd0
      exact ⟨by simpa using hd1.symm, by simpa using hd2⟩
  rcases hw12 with ⟨rfl, rfl⟩
  exact ⟨hluk₁, hluk₂, (psiP_of_isPTandemWord hp hwBar₁).2.2.2.1,
    (psiP_of_isPTandemWord hp hwBar₂).2.2.2.1⟩

/-- Full iff characterization (`sixsteps.tex`, line 3330): along
`phiP (w₁ ++ w₂) = some (wBar₁ ++ wBar₂)` with matching prefix length `wBar₁.length = w₁.length`,
`w₁` and `w₂` are both $p$-Łukasiewicz walks iff `wBar₁` and `wBar₂` are both quarter-plane
$p$-tandem walks. -/
theorem prop_observations_concat_iff {p : ℕ} (hp : 1 ≤ p)
    {w₁ w₂ : List (LukasiewiczStep p)} {wBar₁ wBar₂ : List (PTandemStep p)}
    (hw : IsLukasiewiczWord (w₁ ++ w₂)) (hphi : phiP (w₁ ++ w₂) = some (wBar₁ ++ wBar₂))
    (hlen : wBar₁.length = w₁.length) :
    (IsLukasiewiczWord w₁ ∧ IsLukasiewiczWord w₂) ↔
      (IsPTandemWord wBar₁ ∧ IsPTandemWord wBar₂) := by
  constructor
  · rintro ⟨hw₁, hw₂⟩
    obtain ⟨wBar₁', hrun₁, hwBar₁, hlen₁, _⟩ := phiP_of_isLukasiewiczWord hw₁
    obtain ⟨wBar₂', hrun₂, hwBar₂, _⟩ := phiP_of_isLukasiewiczWord hw₂
    have hphi₁₂ : phiP (w₁ ++ w₂) = some (wBar₁' ++ wBar₂') := by
      rw [phiP_def, lrRunFrom_append, hrun₁, Option.bind_some, hrun₂]
      simp
    rw [hphi, Option.some.injEq] at hphi₁₂
    have hsplit := List.append_eq_append_iff.mp hphi₁₂
    have heq12 : wBar₁ = wBar₁' ∧ wBar₂ = wBar₂' := by
      rcases hsplit with ⟨d, hd1, hd2⟩ | ⟨d, hd1, hd2⟩
      · have hd0 : d.length = 0 := by
          have := congrArg List.length hd1
          simp only [List.length_append] at this
          omega
        obtain rfl := List.eq_nil_of_length_eq_zero hd0
        exact ⟨by simpa using hd1.symm, by simpa using hd2⟩
      · have hd0 : d.length = 0 := by
          have := congrArg List.length hd1
          simp only [List.length_append] at this
          omega
        obtain rfl := List.eq_nil_of_length_eq_zero hd0
        exact ⟨by simpa using hd1, by simpa using hd2.symm⟩
    rcases heq12 with ⟨rfl, rfl⟩
    exact ⟨hwBar₁, hwBar₂⟩
  · rintro ⟨_, hwBar₂⟩
    have hc := prop_observations_concat_converse hp hw hphi hlen hwBar₂
    exact ⟨hc.1, hc.2.1⟩

/-! ### Part 5: Intermediate Prefix Łukasiewicz Walks & Height Monotonicity
(Figure 22) -/

private lemma freezeIndices_mu (w : List RaisableStep) (rs : List ℕ) {j : ℕ} (hj : j < w.length) :
    ((freezeIndices w rs)[j]'(by rw [freezeIndices_length]; exact hj)).mu = (w[j]'hj).mu := by
  rw [freezeIndices_getElem w rs hj]
  split_ifs <;> rfl

/-- In a single step of `raiseGenPStep`, the displacement `mu` of every pre-existing position
`j < st.word.length` can only stay unchanged or increase by `1`. -/
theorem raiseGenPStep_mu_le {p : ℕ} {st st' : RaisingTrace} {a : PTandemStep p}
    (h : raiseGenPStep p st a = some st') {j : ℕ} (hj : j < st.word.length) :
    (st.word[j]'hj).mu ≤
      (st'.word[j]'(by rw [raiseGenPStep_word_length h]; omega)).mu := by
  cases a with
  | up k =>
    by_cases hk0 : k.1 = 0
    · obtain rfl : k = 0 := Fin.ext hk0
      rw [raiseGenPStep_up_zero] at h
      cases h
      rw [List.getElem_append_left hj]
    · rw [raiseGenPStep_up_pos st hk0, raiseGenPStepUpPos_def] at h
      cases hfind : findRightmostK? isRaisableNegMod k.1 st.word with
      | none => rw [hfind] at h; cases h
      | some idxs =>
        cases idxs with
        | nil => rw [hfind] at h; cases h
        | cons idx1 rest =>
          rw [hfind] at h; dsimp only at h
          have hidx1_lt : idx1 < st.word.length :=
            (findRightmostK?_mem_lt hfind idx1 List.mem_cons_self).1
          rw [List.getElem?_eq_getElem hidx1_lt] at h; cases h
          have hj_set : j < (st.word.set idx1 ⟨(st.word[idx1]'hidx1_lt).mu + 1, 0, -1⟩).length := by
            simp [hj]
          rw [List.getElem_append_left (by rw [freezeIndices_length]; exact hj_set)]
          rw [freezeIndices_mu _ rest hj_set]
          by_cases hj1 : j = idx1
          · subst hj1
            rw [List.getElem_set_self]; dsimp only; omega
          · rw [List.getElem_set_ne (Ne.symm hj1)]
  | southEast =>
    rw [raiseGenPStep_southEast, raiseGenPStepSouthEast_def] at h
    cases hfind : findRightmostPred? isRaisableNonnegMod st.word with
    | none => rw [hfind] at h; cases h
    | some idx =>
      have hidx_lt : idx < st.word.length := findRightmostPred?_lt hfind
      rw [hfind] at h; dsimp only at h
      rw [List.getElem?_eq_getElem hidx_lt] at h; dsimp only at h
      by_cases hm : (st.word[idx]'hidx_lt).modality = 0
      · simp only [hm, ↓reduceIte] at h; cases h
        rw [List.getElem_append_left (by simp [hj])]
        by_cases hjx : j = idx
        · subst hjx; rw [List.getElem_set_self]; dsimp only; omega
        · rw [List.getElem_set_ne (Ne.symm hjx)]
      · simp only [hm, ↓reduceIte] at h
        by_cases hp' : 0 < (st.word[idx]'hidx_lt).modality ∧
            (st.word[idx]'hidx_lt).modality.toNat ≤ idx
        · simp only [hp'] at h
          cases hget : st.word[idx - (st.word[idx]'hidx_lt).modality.toNat]? with
          | none => rw [hget] at h; cases h
          | some proxyStep =>
            rw [hget] at h; cases h
            rw [List.getElem_append_left (by simp [hj])]
            by_cases hjp : j = idx - (st.word[idx]'hidx_lt).modality.toNat
            · subst hjp
              rw [List.getElem_set_self]; dsimp only
              have hget' : st.word[idx - (st.word[idx]'hidx_lt).modality.toNat]? =
                  some (st.word[idx - (st.word[idx]'hidx_lt).modality.toNat]'(by omega)) :=
                List.getElem?_eq_getElem (by omega)
              rw [hget', Option.some.injEq] at hget
              rw [hget]; omega
            · rw [List.getElem_set_ne (Ne.symm hjp)]
              by_cases hjx : j = idx
              · subst hjx; rw [List.getElem_set_self]
              · rw [List.getElem_set_ne (Ne.symm hjx)]
        · simp only [hp', ↓reduceIte] at h; cases h

private lemma raiseGenPRun_prefix_mu_le_add {p : ℕ} {wBar : List (PTandemStep p)} (j : ℕ)
    {tr_j : RaisingTrace} (hj : raiseGenPRun p (wBar.take j) = some tr_j) :
    ∀ d (hd : j + d ≤ wBar.length) {tr_i : RaisingTrace}
      (hi_run : raiseGenPRun p (wBar.take (j + d)) = some tr_i),
      ∀ t (htj : t < tr_j.word.length),
        (tr_j.word[t]'htj).mu ≤
          (tr_i.word[t]'(by
            have lj := raiseGenPRun_word_length hj
            have li := raiseGenPRun_word_length hi_run
            simp only [List.length_take] at lj li
            omega)).mu := by
  intro d
  induction d with
  | zero =>
    intro hd tr_i hi_run t htj
    simp only [Nat.add_zero] at hi_run
    rw [hj, Option.some.injEq] at hi_run
    subst hi_run
    exact le_rfl
  | succ d ih =>
    intro hd tr_i hi_run t htj
    have hm : j + d < wBar.length := by omega
    have htake : wBar.take (j + (d + 1)) = wBar.take (j + d) ++ [wBar[j + d]] := by
      rw [← Nat.add_assoc, List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some]
    rw [htake, raiseGenPRun_step] at hi_run
    cases hprev : raiseGenPRun p (wBar.take (j + d)) with
    | none => rw [hprev] at hi_run; simp at hi_run
    | some tr_prev =>
      rw [hprev, Option.bind_some] at hi_run
      have ht_prev : t < tr_prev.word.length := by
        have lj := raiseGenPRun_word_length hj
        have lp := raiseGenPRun_word_length hprev
        simp only [List.length_take] at lj lp
        omega
      exact (ih hm.le hprev t htj).trans (raiseGenPStep_mu_le hi_run ht_prev)

private lemma raiseGenPRun_prefix_mu_le {p : ℕ} {wBar : List (PTandemStep p)}
    {j i : ℕ} (hji : j ≤ i) (hi : i ≤ wBar.length) {tr_j tr_i : RaisingTrace}
    (hj : raiseGenPRun p (wBar.take j) = some tr_j)
    (hi_run : raiseGenPRun p (wBar.take i) = some tr_i) :
    ∀ t (htj : t < tr_j.word.length),
      (tr_j.word[t]'htj).mu ≤
        (tr_i.word[t]'(by
          have lj := raiseGenPRun_word_length hj
          have li := raiseGenPRun_word_length hi_run
          simp only [List.length_take] at lj li
          omega)).mu := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
  exact raiseGenPRun_prefix_mu_le_add j hj d hi hi_run

/-- Pointwise step monotonicity (Figure 22, lines 2927, 2992): whenever `raiseGenP`
succeeds at prefix lengths `j ≤ i ≤ wBar.length`, every previous step `t < j` in `L_j` is
bounded above by the corresponding step in `L_i`. -/
theorem raiseGenP_prefix_step_mono {p : ℕ} {wBar : List (PTandemStep p)} {j i : ℕ}
    (hji : j ≤ i) (hi : i ≤ wBar.length) {L_j L_i : List (LukasiewiczStep p)}
    (hj : raiseGenP p (wBar.take j) = some L_j)
    (hi_out : raiseGenP p (wBar.take i) = some L_i) :
    ∀ t (htj : t < L_j.length) (hti : t < L_i.length),
      (L_j[t]'htj).1 ≤ (L_i[t]'hti).1 := by
  rw [raiseGenP_def] at hj hi_out
  cases hrj : raiseGenPRun p (wBar.take j) with
  | none => rw [hrj] at hj; simp at hj
  | some tr_j =>
    rw [hrj, Option.bind_some, mapM_toLukasiewicz?_eq_some_iff] at hj
    cases hri : raiseGenPRun p (wBar.take i) with
    | none => rw [hri] at hi_out; simp at hi_out
    | some tr_i =>
      rw [hri, Option.bind_some, mapM_toLukasiewicz?_eq_some_iff] at hi_out
      intro t htj hti
      have htj' : t < tr_j.word.length := by omega
      have hle := raiseGenPRun_prefix_mu_le hji hi hrj hri t htj'
      rw [hj.2 t htj' htj, hi_out.2 t (by omega) hti] at hle
      exact hle

/-- Prefix-height monotonicity (Figure 22, lines 2992–2993): for `j ≤ i ≤ wBar.length`,
the intermediate walk `L_i` stays above `L_j` at every abscissa `m ≤ L_j.length`. -/
theorem raiseGenP_prefix_height_mono {p : ℕ} {wBar : List (PTandemStep p)} {j i : ℕ}
    (hji : j ≤ i) (hi : i ≤ wBar.length) {L_j L_i : List (LukasiewiczStep p)}
    (hj : raiseGenP p (wBar.take j) = some L_j)
    (hi_out : raiseGenP p (wBar.take i) = some L_i) :
    ∀ m ≤ L_j.length,
      wordHeight LukasiewiczStep.toInt (L_j.take m) ≤
        wordHeight LukasiewiczStep.toInt (L_i.take m) := by
  have hstep := raiseGenP_prefix_step_mono hji hi hj hi_out
  have lj := raiseGenP_length hj
  have li := raiseGenP_length hi_out
  simp only [List.length_take] at lj li
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : m < L_j.length := hm
    have hm2 : m < L_i.length := by omega
    rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hm1,
      List.getElem?_eq_getElem hm2, Option.toList_some, Option.toList_some,
      wordHeight_append, wordHeight_append]
    simp only [wordHeight_cons, wordHeight_nil, add_zero, LukasiewiczStep.toInt_coe]
    have h1 := ih (by omega)
    have h2 := hstep m hm1 hm2
    omega

/-- Every intermediate word `L_i` produced after `i ≤ wBar.length` steps of `raiseGenP` on a
quarter-plane walk `wBar` (`1 ≤ p`) is itself a valid $p$-Łukasiewicz walk, equal to
`psiP hp (wBar.take i)`. -/
theorem raiseGenP_prefix_isLukasiewiczWord {p : ℕ} (hp : 1 ≤ p) {wBar : List (PTandemStep p)}
    (hw : IsPTandemWord wBar) {i : ℕ} (hi : i ≤ wBar.length) :
    ∃ L_i, raiseGenP p (wBar.take i) = some L_i ∧
      IsLukasiewiczWord L_i ∧ L_i.length = i ∧ L_i = psiP hp (wBar.take i) := by
  have hw_i : IsPTandemWord (wBar.take i) := isPTandemWord_prefix hw (List.take_prefix i wBar)
  refine ⟨psiP hp (wBar.take i), raising_eq_psiP hp hw_i, (psiP_of_isPTandemWord hp hw_i).2.1,
    ?_, rfl⟩
  rw [psiP_length, List.length_take_of_le hi]

/-- Complete formalization of Figure 22 (`sixsteps.tex`, lines 2927,
2990–2994): for any quarter-plane walk `wBar` (`1 ≤ p`) and any `j ≤ i ≤ wBar.length`, both
`L_j = psiP hp (wBar.take j)` and `L_i = psiP hp (wBar.take i)` are $p$-Łukasiewicz walks
constructed by `raiseGenP`, and `L_i` stays above `L_j` at every vertex `m ≤ j`. -/
theorem fig_raising_prefixes_mono {p : ℕ} (hp : 1 ≤ p) {wBar : List (PTandemStep p)}
    (hw : IsPTandemWord wBar) {j i : ℕ} (hji : j ≤ i) (hi : i ≤ wBar.length) :
    let L_j := psiP hp (wBar.take j)
    let L_i := psiP hp (wBar.take i)
    raiseGenP p (wBar.take j) = some L_j ∧
      raiseGenP p (wBar.take i) = some L_i ∧
      IsLukasiewiczWord L_j ∧ IsLukasiewiczWord L_i ∧
      (∀ m ≤ j,
        wordHeight LukasiewiczStep.toInt (L_j.take m) ≤
          wordHeight LukasiewiczStep.toInt (L_i.take m)) := by
  obtain ⟨L_j, hj_run, hj_luk, hj_len, hj_eq⟩ :=
    raiseGenP_prefix_isLukasiewiczWord hp hw (hji.trans hi)
  obtain ⟨L_i, hi_run, hi_luk, _, hi_eq⟩ := raiseGenP_prefix_isLukasiewiczWord hp hw hi
  subst hj_eq hi_eq
  refine ⟨hj_run, hi_run, hj_luk, hi_luk, fun m hm => ?_⟩
  exact raiseGenP_prefix_height_mono hji hi hj_run hi_run m (by omega)

/-- Instantiation of `fig_raising_prefixes_mono` on the $p = 5$ benchmark walk `ex5Tandem`. -/
theorem ex5_raising_prefixes_mono {j i : ℕ} (hji : j ≤ i) (hi : i ≤ ex5Tandem.length) :
    let hp : 1 ≤ 5 := by omega
    IsLukasiewiczWord (psiP hp (ex5Tandem.take j)) ∧
      IsLukasiewiczWord (psiP hp (ex5Tandem.take i)) ∧
      (∀ m ≤ j,
        wordHeight LukasiewiczStep.toInt ((psiP hp (ex5Tandem.take j)).take m) ≤
          wordHeight LukasiewiczStep.toInt ((psiP hp (ex5Tandem.take i)).take m)) := by
  have h := fig_raising_prefixes_mono (by omega : 1 ≤ 5) ex5_isPTandemWord hji hi
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end Papers.arxiv_1810_04117
