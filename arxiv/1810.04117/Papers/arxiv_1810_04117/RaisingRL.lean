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
# Augmented RL Transducer vs Right-to-Left Parenthesis Matching (`arXiv:1810.04117`, Section 6.4)

Establishes the exact invariants linking the augmented right-to-left transducer `augRlRunFrom` to
`parenMatchRLAux` on both `upishTokens` (stack `V` and `vPoppedAt`) and `leftishTokens`
(stack `H` via `hStackCloses`, `(T5)`, `(T6)`, and `(T7)` events), specializing to `augRlRun`
for the proofs of Lemmas 11 and 12.

## Main declarations

- `hStackCloses`: expansion of tagged stack-$H$ letters into pending closing tokens.
- `augRlRunFrom_upish_inv`, `augRlRun_upish_inv`: upish RL invariant (`vStack`, `vPoppedAt`,
  output values at `.up` positions).
- `augRlRunFrom_leftish_inv`, `augRlRun_leftish_inv`: leftish RL invariant (`hStack`, `t5Events`,
  `t6Events`, `t7Indices`, output values at `.southEast` positions).
-/

@[expose] public section

namespace Papers.arxiv_1810_04117

/-- Expand stack `H` with origin tags into pending close tokens (`b.m + 1` copies of `origin`). -/
def hStackCloses {p : ℕ} : List (StackLetter p × ℕ) → List ℕ
  | [] => []
  | (b, origin) :: rest => List.replicate (b.m + 1) origin ++ hStackCloses rest

theorem hStackCloses_def {p : ℕ} (H : List (StackLetter p × ℕ)) :
    hStackCloses H = match H with
      | [] => []
      | (b, origin) :: rest => List.replicate (b.m + 1) origin ++ hStackCloses rest := by
  cases H <;> rfl

@[simp] theorem hStackCloses_nil {p : ℕ} : hStackCloses ([] : List (StackLetter p × ℕ)) = [] := rfl
@[simp] theorem hStackCloses_cons {p : ℕ} (b : StackLetter p) (origin : ℕ)
    (rest : List (StackLetter p × ℕ)) :
    hStackCloses ((b, origin) :: rest) = List.replicate (b.m + 1) origin ++ hStackCloses rest := rfl

private lemma mem_vPoppedAt_mono {p : ℕ} (hp : 1 ≤ p) (i : ℕ) (st : AugRlState p)
    (a : PTandemStep p) {pr : ℕ × List ℕ} (hmem : pr ∈ st.vPoppedAt) :
    pr ∈ (augRlStep hp i st a).vPoppedAt := by
  cases a with
  | up j =>
    by_cases hj0 : j.1 = 0
    · obtain rfl : j = 0 := Fin.ext hj0
      by_cases hv : st.vStack.length ≤ p - 1 <;> simp [hv, hmem]
    · by_cases hv : st.vStack.length ≤ p - j.1
      · rw [augRlStep_up_pos_le hp i st hj0 hv]; simp [hmem]
      · rw [augRlStep_up_pos_gt hp i st hj0 hv]; simp [hmem]
  | southEast =>
    cases hst : st.hStack with
    | nil => simp [hst, hmem]
    | cons hd hRest =>
      rcases hd with ⟨b, origin⟩
      by_cases hm : b.m = 0
      · rw [augRlStep_southEast_cons_zero hp i st hst hm]; exact hmem
      · rw [augRlStep_southEast_cons_pos hp i st hst hm]; exact hmem

theorem augRlStep_up_fields {p : ℕ} (hp : 1 ≤ p) (i : ℕ) (st : AugRlState p)
    (k : Fin (p + 1)) :
    ∃ hd : LukasiewiczStep p,
      (augRlStep hp i st (.up k)).out = hd :: st.out ∧
      (k.1 = 0 → hd.1 = ((st.vStack.take (p - k.1)).length : ℤ)) ∧
      (k.1 ≠ 0 → hd.1 = -1) ∧
      (augRlStep hp i st (.up k)).vStack = st.vStack.drop (p - k.1) ∧
      (augRlStep hp i st (.up k)).vPoppedAt = (i, st.vStack.take (p - k.1)) :: st.vPoppedAt ∧
      (augRlStep hp i st (.up k)).t7Indices = st.t7Indices ∧
      (augRlStep hp i st (.up k)).t6Events = st.t6Events ∧
      (augRlStep hp i st (.up k)).t5Events = st.t5Events ∧
      (k.1 = 0 → (augRlStep hp i st (.up k)).hStack = st.hStack) ∧
      (k.1 ≠ 0 → ∃ b : StackLetter p,
        b.l = (st.vStack.take (p - k.1)).length ∧ b.m = k.1 - 1 ∧
        (augRlStep hp i st (.up k)).hStack = (b, i) :: st.hStack) := by
  by_cases hk0 : k.1 = 0
  · obtain rfl : k = 0 := Fin.ext hk0
    by_cases hv : st.vStack.length ≤ p - 1
    · rw [augRlStep_up_zero_le hp i st hv]
      have hle : st.vStack.length ≤ p := by omega
      refine ⟨⟨(st.vStack.length : ℤ), by omega, by omega⟩, rfl,
        fun _ => by simp [List.take_of_length_le hle], fun hc => absurd rfl hc,
        by simp [List.drop_of_length_le hle], by simp [List.take_of_length_le hle],
        rfl, rfl, rfl, fun _ => rfl, fun hc => absurd rfl hc⟩
    · rw [augRlStep_up_zero_gt hp i st hv]
      have hge : p ≤ st.vStack.length := by omega
      refine ⟨⟨(p : ℤ), by omega, le_rfl⟩, rfl,
        fun _ => by simp [List.length_take_of_le hge], fun hc => absurd rfl hc,
        rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun hc => absurd rfl hc⟩
  · by_cases hv : st.vStack.length ≤ p - k.1
    · rw [augRlStep_up_pos_le hp i st hk0 hv]
      refine ⟨LukasiewiczStep.down p, rfl, fun hc => absurd hc hk0, fun _ => rfl,
        by simp [List.drop_of_length_le hv], by simp [List.take_of_length_le hv],
        rfl, rfl, rfl, fun hc => absurd hc hk0, fun _ =>
          ⟨⟨st.vStack.length, k.1 - 1, by have := k.isLt; omega⟩,
            by simp [List.take_of_length_le hv], rfl, rfl⟩⟩
    · rw [augRlStep_up_pos_gt hp i st hk0 hv]
      have hge : p - k.1 ≤ st.vStack.length := by omega
      refine ⟨LukasiewiczStep.down p, rfl, fun hc => absurd hc hk0, fun _ => rfl,
        rfl, rfl, rfl, rfl, rfl, fun hc => absurd hc hk0, fun _ =>
          ⟨⟨p - k.1, k.1 - 1, by have := k.isLt; omega⟩,
            by simp [List.length_take_of_le hge], rfl, rfl⟩⟩

theorem augRlStep_southEast_fields {p : ℕ} (hp : 1 ≤ p) (i : ℕ) (st : AugRlState p) :
    (augRlStep hp i st .southEast).vStack = i :: st.vStack ∧
    (augRlStep hp i st .southEast).vPoppedAt = st.vPoppedAt ∧
    (st.hStack = [] →
      (augRlStep hp i st .southEast).out = LukasiewiczStep.down p :: st.out ∧
      (augRlStep hp i st .southEast).hStack = [] ∧
      (augRlStep hp i st .southEast).t7Indices = i :: st.t7Indices ∧
      (augRlStep hp i st .southEast).t6Events = st.t6Events ∧
      (augRlStep hp i st .southEast).t5Events = st.t5Events) ∧
    (∀ b orig hRest, st.hStack = (b, orig) :: hRest →
      (b.m = 0 → ∃ hd : LukasiewiczStep p, hd.1 = (b.l : ℤ) ∧
        (augRlStep hp i st .southEast).out = hd :: st.out ∧
        (augRlStep hp i st .southEast).hStack = hRest ∧
        (augRlStep hp i st .southEast).t7Indices = st.t7Indices ∧
        (augRlStep hp i st .southEast).t6Events = st.t6Events ∧
        (augRlStep hp i st .southEast).t5Events = (i, orig) :: st.t5Events) ∧
      (b.m ≠ 0 →
        (augRlStep hp i st .southEast).out = LukasiewiczStep.down p :: st.out ∧
        (augRlStep hp i st .southEast).hStack =
          (⟨b.l, b.m - 1, by have := b.sum_lt; omega⟩, orig) :: hRest ∧
        (augRlStep hp i st .southEast).t7Indices = st.t7Indices ∧
        (augRlStep hp i st .southEast).t6Events = (i, orig) :: st.t6Events ∧
        (augRlStep hp i st .southEast).t5Events = st.t5Events)) := by
  refine ⟨?_, ?_, fun hnil => ?_, fun b orig hRest hcons => ?_⟩
  · cases hhs : st.hStack with
    | nil => simp [hhs]
    | cons hd hRest =>
      rcases hd with ⟨b, orig⟩
      by_cases hm : b.m = 0
      · rw [augRlStep_southEast_cons_zero hp i st hhs hm]
      · rw [augRlStep_southEast_cons_pos hp i st hhs hm]
  · cases hhs : st.hStack with
    | nil => simp [hhs]
    | cons hd hRest =>
      rcases hd with ⟨b, orig⟩
      by_cases hm : b.m = 0
      · rw [augRlStep_southEast_cons_zero hp i st hhs hm]
      · rw [augRlStep_southEast_cons_pos hp i st hhs hm]
  · simp [hnil]
  · refine ⟨fun hm => ?_, fun hm => ?_⟩
    · rw [augRlStep_southEast_cons_zero hp i st hcons hm]
      exact ⟨⟨(b.l : ℤ), by omega, by have := b.sum_lt; omega⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [augRlStep_southEast_cons_pos hp i st hcons hm]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem augRlRunFrom_upish_inv {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) :
    ∀ d ≤ wBar.length,
      let i := wBar.length - d
      let st := augRlRunFrom hp i (wBar.drop i) (AugRlState.empty p)
      let r := parenMatchRLAux (upishTokensFrom p i (wBar.drop i))
      r.2.2 = st.vStack ∧
      st.vPoppedAt.flatMap (fun pr => pr.2.reverse.map (fun b => (pr.1, b))) = r.1 ∧
      (st.vPoppedAt.map Prod.fst).Pairwise (· < ·) ∧
      (∀ pr ∈ st.vPoppedAt, i ≤ pr.1 ∧ pr.1 < wBar.length ∧ pr.2.Pairwise (· < ·)) ∧
      (∀ b ∈ st.vStack, i ≤ b ∧ b < wBar.length ∧ wBar[b]? = some .southEast) ∧
      st.vStack.Pairwise (· < ·) ∧
      (∀ j, i ≤ j → j < wBar.length → ∀ k : Fin (p + 1), wBar[j]? = some (.up k) →
        ∃ popped, (j, popped) ∈ st.vPoppedAt ∧ popped.length ≤ p - k.1 ∧
          (k.1 = 0 → (st.out[j - i]?).map (·.1) = some (popped.length : ℤ)) ∧
          (k.1 ≠ 0 → (st.out[j - i]?).map (·.1) = some (-1))) := by
  intro d hd
  induction d with
  | zero =>
    dsimp only
    simp only [Nat.sub_zero, List.drop_length, augRlRunFrom_nil, AugRlState.empty_vStack,
      AugRlState.empty_vPoppedAt, upishTokensFrom_nil, parenMatchRLAux_nil, List.flatMap_nil,
      List.map_nil, List.not_mem_nil, false_implies, implies_true, true_and]
    exact ⟨List.Pairwise.nil, List.Pairwise.nil, fun j hj1 hj2 => by omega⟩
  | succ d ih =>
    have hd' : d ≤ wBar.length := Nat.le_of_succ_le hd
    set i := wBar.length - (d + 1)
    have hi : i < wBar.length := by omega
    have hisucc : i + 1 = wBar.length - d := by omega
    have hdrop : wBar.drop i = wBar[i] :: wBar.drop (i + 1) := List.drop_eq_getElem_cons hi
    obtain ⟨ih_v, ih_flat, ih_pw, ih_pop_rng, ih_vs, ih_vpw, ih_up⟩ := ih hd'
    rw [← hisucc] at ih_v ih_flat ih_pw ih_pop_rng ih_vs ih_vpw ih_up
    dsimp only at ih_v ih_flat ih_pw ih_pop_rng ih_vs ih_vpw ih_up ⊢
    set st1 := augRlRunFrom hp (i + 1) (wBar.drop (i + 1)) (AugRlState.empty p)
    set r1 := parenMatchRLAux (upishTokensFrom p (i + 1) (wBar.drop (i + 1)))
    have hst_eq : augRlRunFrom hp i (wBar.drop i) (AugRlState.empty p) =
        augRlStep hp i st1 wBar[i] := by rw [hdrop, augRlRunFrom_cons]
    have hr_eq : parenMatchRLAux (upishTokensFrom p i (wBar.drop i)) =
        let r_step := parenMatchRLTo (upishLetterTokens p i wBar[i]) r1.2.2
        (r_step.1 ++ r1.1, r_step.2.1 ++ r1.2.1, r_step.2.2) := by
      rw [hdrop, upishTokensFrom_cons, parenMatchRLAux_append]
    rw [hst_eq, hr_eq]
    cases ha : wBar[i] with
    | southEast =>
      obtain ⟨hv_eq, hp_eq, hnil, hcons⟩ := augRlStep_southEast_fields hp i st1
      have hout_exists : ∃ hd_out, (augRlStep hp i st1 .southEast).out = hd_out :: st1.out := by
        cases hhs : st1.hStack with
        | nil => exact ⟨_, (hnil hhs).1⟩
        | cons hd_h hRest =>
          rcases hd_h with ⟨b, orig⟩
          by_cases hm : b.m = 0
          · obtain ⟨hd_out, _, hout, _⟩ := (hcons b orig hRest hhs).1 hm
            exact ⟨hd_out, hout⟩
          · exact ⟨_, (hcons b orig hRest hhs).2 hm |>.1⟩
      obtain ⟨hd_out, hout_eq⟩ := hout_exists
      have hr_step : parenMatchRLTo (upishLetterTokens p i .southEast) r1.2.2 =
          ([], [], i :: r1.2.2) := by simp [parenMatchRLTo_cons_closeTok]
      simp only [hr_step, List.nil_append]
      refine ⟨by rw [hv_eq, ih_v], by rw [hp_eq, ih_flat], by rw [hp_eq]; exact ih_pw,
        fun pr hpr => ?_, fun b hb => ?_, ?_, fun j hj1 hj2 k hjk => ?_⟩
      · rw [hp_eq] at hpr; obtain ⟨h1, h2, h3⟩ := ih_pop_rng pr hpr; exact ⟨by omega, h2, h3⟩
      · rw [hv_eq, List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact ⟨le_rfl, hi, by rw [List.getElem?_eq_getElem hi, ha]⟩
        · obtain ⟨h1, h2, h3⟩ := ih_vs b hb; exact ⟨by omega, h2, h3⟩
      · rw [hv_eq, List.pairwise_cons]
        exact ⟨fun b hb => by have := (ih_vs b hb).1; omega, ih_vpw⟩
      · by_cases hji : j = i
        · subst hji; rw [List.getElem?_eq_getElem hi, ha] at hjk; cases hjk
        · have hij : i + 1 ≤ j := by omega
          obtain ⟨popped, hpop, hplen, h0, hne⟩ := ih_up j hij hj2 k hjk
          have hsub : j - i = (j - (i + 1)) + 1 := by omega
          refine ⟨popped, mem_vPoppedAt_mono hp i st1 .southEast hpop, hplen, ?_, ?_⟩
          · rw [hout_eq, hsub, List.getElem?_cons_succ]; exact h0
          · rw [hout_eq, hsub, List.getElem?_cons_succ]; exact hne
    | up k =>
      simp only [upishLetterTokens_up, parenMatchRLTo_replicate_openTok]
      obtain ⟨hd_out, hout_eq, hk0_hd, hkne_hd, hv_eq, hp_eq, _⟩ :=
        augRlStep_up_fields hp i st1 k
      refine ⟨by rw [hv_eq, ih_v], ?_, ?_, fun pr hpr => ?_, fun b hb => ?_, ?_,
        fun j hj1 hj2 k' hjk => ?_⟩
      · rw [hp_eq, List.flatMap_cons, ih_flat, ih_v]
      · rw [hp_eq, List.map_cons, List.pairwise_cons]
        refine ⟨fun x hx => ?_, ih_pw⟩
        rw [List.mem_map] at hx
        rcases hx with ⟨pr, hpr, rfl⟩
        exact (ih_pop_rng pr hpr).1
      · rw [hp_eq, List.mem_cons] at hpr
        rcases hpr with rfl | hpr
        · exact ⟨le_rfl, hi, ih_vpw.take⟩
        · obtain ⟨h1, h2, h3⟩ := ih_pop_rng pr hpr; exact ⟨by omega, h2, h3⟩
      · rw [hv_eq] at hb
        obtain ⟨h1, h2, h3⟩ := ih_vs b (List.mem_of_mem_drop hb)
        exact ⟨by omega, h2, h3⟩
      · rw [hv_eq]; exact ih_vpw.drop
      · by_cases hji : j = i
        · subst hji
          rw [List.getElem?_eq_getElem hi, ha] at hjk
          obtain rfl := PTandemStep.up.inj (Option.some.inj hjk)
          refine ⟨st1.vStack.take (p - k.1), ?_, List.length_take_le _ _,
            fun hk0 => ?_, fun hkne => ?_⟩
          · rw [hp_eq]; exact List.mem_cons_self
          · rw [hout_eq, Nat.sub_self, List.getElem?_cons_zero]; exact congrArg some (hk0_hd hk0)
          · rw [hout_eq, Nat.sub_self, List.getElem?_cons_zero]; exact congrArg some (hkne_hd hkne)
        · have hij : i + 1 ≤ j := by omega
          obtain ⟨popped, hpop, hplen, h0, hne⟩ := ih_up j hij hj2 k' hjk
          have hsub : j - i = (j - (i + 1)) + 1 := by omega
          refine ⟨popped, mem_vPoppedAt_mono hp i st1 (.up k) hpop, hplen, ?_, ?_⟩
          · rw [hout_eq, hsub, List.getElem?_cons_succ]; exact h0
          · rw [hout_eq, hsub, List.getElem?_cons_succ]; exact hne

theorem augRlRun_upish_inv {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) :
    let st := augRlRun hp wBar
    let r := parenMatchRLAux (upishTokens wBar)
    r.2.2 = st.vStack ∧
    st.vPoppedAt.flatMap (fun pr => pr.2.reverse.map (fun b => (pr.1, b))) = r.1 ∧
    (st.vPoppedAt.map Prod.fst).Pairwise (· < ·) ∧
    (∀ pr ∈ st.vPoppedAt, pr.1 < wBar.length ∧ pr.2.Pairwise (· < ·)) ∧
    (∀ b ∈ st.vStack, b < wBar.length ∧ wBar[b]? = some .southEast) ∧
    st.vStack.Pairwise (· < ·) ∧
    (∀ j < wBar.length, ∀ k : Fin (p + 1), wBar[j]? = some (.up k) →
      ∃ popped, (j, popped) ∈ st.vPoppedAt ∧ popped.length ≤ p - k.1 ∧
        (k.1 = 0 → (st.out[j]?).map (·.1) = some (popped.length : ℤ)) ∧
        (k.1 ≠ 0 → (st.out[j]?).map (·.1) = some (-1))) := by
  have h := augRlRunFrom_upish_inv hp wBar wBar.length le_rfl
  simp only [Nat.sub_self, List.drop_zero, ← augRlRun_def, ← upishTokens_def] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨h1, h2, h3, fun pr hpr => ⟨(h4 pr hpr).2.1, (h4 pr hpr).2.2⟩,
    fun b hb => (h5 b hb).2, h6, fun j hj k hjk => ?_⟩
  simpa using h7 j (Nat.zero_le j) hj k hjk

theorem augRlRunFrom_leftish_inv {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) :
    ∀ d ≤ wBar.length,
      let i := wBar.length - d
      let st := augRlRunFrom hp i (wBar.drop i) (AugRlState.empty p)
      let r := parenMatchRLAux (leftishTokensFrom p i (wBar.drop i))
      r.2.2 = hStackCloses st.hStack ∧
      r.2.1 = st.t7Indices ∧
      r.1.Perm (st.t5Events ++ st.t6Events) ∧
      (∀ x ∈ st.hStack, i ≤ x.2 ∧ x.2 < wBar.length ∧
        (∃ k : Fin (p + 1), k.1 ≠ 0 ∧ wBar[x.2]? = some (.up k)) ∧
        ∃ popped, (x.2, popped) ∈ st.vPoppedAt ∧ x.1.l = popped.length) ∧
      (st.hStack.map Prod.snd).Pairwise (· < ·) ∧
      (∀ orig, i ≤ orig → orig < wBar.length →
        (∃ k : Fin (p + 1), k.1 ≠ 0 ∧ wBar[orig]? = some (.up k)) →
        orig ∉ st.hStack.map Prod.snd → ∃ se, (se, orig) ∈ st.t5Events) ∧
      (∀ pr ∈ st.t5Events, i ≤ pr.1 ∧ pr.1 < pr.2 ∧ pr.2 < wBar.length ∧
        wBar[pr.1]? = some .southEast ∧ pr.2 ∉ st.hStack.map Prod.snd ∧
        (∃ popped, (pr.2, popped) ∈ st.vPoppedAt ∧
          (st.out[pr.1 - i]?).map (·.1) = some (popped.length : ℤ)) ∧
        (∀ pr' ∈ st.t5Events, pr'.2 = pr.2 → pr'.1 = pr.1) ∧
        (∀ pr' ∈ st.t6Events, pr'.2 = pr.2 → pr.1 < pr'.1)) ∧
      (∀ pr ∈ st.t6Events, i ≤ pr.1 ∧ pr.1 < pr.2 ∧ pr.2 < wBar.length ∧
        wBar[pr.1]? = some .southEast ∧ (st.out[pr.1 - i]?).map (·.1) = some (-1)) ∧
      (∀ se ∈ st.t7Indices, i ≤ se ∧ se < wBar.length ∧ wBar[se]? = some .southEast ∧
        (st.out[se - i]?).map (·.1) = some (-1)) ∧
      (∀ j, i ≤ j → j < wBar.length → wBar[j]? = some .southEast →
        j ∈ st.t7Indices ∨ (∃ orig, (j, orig) ∈ st.t5Events) ∨
        (∃ orig, (j, orig) ∈ st.t6Events)) := by
  intro d hd
  induction d with
  | zero =>
    dsimp only
    simp only [Nat.sub_zero, List.drop_length, augRlRunFrom_nil, AugRlState.empty_hStack,
      AugRlState.empty_t7Indices, AugRlState.empty_t5Events, AugRlState.empty_t6Events,
      hStackCloses_nil, leftishTokensFrom_nil, parenMatchRLAux_nil, List.append_nil,
      List.Perm.refl, List.not_mem_nil, false_implies, implies_true, List.map_nil, true_and]
    exact ⟨List.Pairwise.nil, fun orig ho1 ho2 => by omega, fun j hj1 hj2 => by omega⟩
  | succ d ih =>
    have hd' : d ≤ wBar.length := Nat.le_of_succ_le hd
    set i := wBar.length - (d + 1)
    have hi : i < wBar.length := by omega
    have hisucc : i + 1 = wBar.length - d := by omega
    have hdrop : wBar.drop i = wBar[i] :: wBar.drop (i + 1) := List.drop_eq_getElem_cons hi
    obtain ⟨ih_hs, ih_t7, ih_perm, ih_hmem, ih_hpw, ih_popped, ih_t5, ih_t6, ih_t7m, ih_cov⟩ :=
      ih hd'
    rw [← hisucc] at ih_hs ih_t7 ih_perm ih_hmem ih_hpw ih_popped ih_t5 ih_t6 ih_t7m ih_cov
    dsimp only at ih_hs ih_t7 ih_perm ih_hmem ih_hpw ih_popped ih_t5 ih_t6 ih_t7m ih_cov ⊢
    set st1 := augRlRunFrom hp (i + 1) (wBar.drop (i + 1)) (AugRlState.empty p)
    set r1 := parenMatchRLAux (leftishTokensFrom p (i + 1) (wBar.drop (i + 1)))
    have hst_eq : augRlRunFrom hp i (wBar.drop i) (AugRlState.empty p) =
        augRlStep hp i st1 wBar[i] := by rw [hdrop, augRlRunFrom_cons]
    have hr_eq : parenMatchRLAux (leftishTokensFrom p i (wBar.drop i)) =
        let r_step := parenMatchRLTo (leftishLetterTokens p i wBar[i]) r1.2.2
        (r_step.1 ++ r1.1, r_step.2.1 ++ r1.2.1, r_step.2.2) := by
      rw [hdrop, leftishTokensFrom_cons, parenMatchRLAux_append]
    rw [hst_eq, hr_eq]
    cases ha : wBar[i] with
    | up k =>
      obtain ⟨hd_out, hout_eq, _, _, _, hvpop_eq, ht7_eq, ht6_eq, ht5_eq, hh0, hhpos⟩ :=
        augRlStep_up_fields hp i st1 k
      simp only [leftishLetterTokens_up, parenMatchRLTo_replicate_closeTok, List.nil_append]
      rw [ht7_eq, ht6_eq, ht5_eq]
      by_cases hk0 : k.1 = 0
      · have hh_eq : (augRlStep hp i st1 (.up k)).hStack = st1.hStack := hh0 hk0
        rw [hh_eq, hk0, List.replicate_zero, List.nil_append]
        refine ⟨ih_hs, ih_t7, ih_perm, fun x hx => ?_, ih_hpw, fun orig ho1 ho2 hkor hnot => ?_,
          fun pr hpr => ?_, fun pr hpr => ?_, fun se hse => ?_, fun j hj1 hj2 hjse => ?_⟩
        · obtain ⟨h1, h2, h3, popped, hpop, hl⟩ := ih_hmem x hx
          exact ⟨by omega, h2, h3, popped, mem_vPoppedAt_mono hp i st1 (.up k) hpop, hl⟩
        · have hne : orig ≠ i := by
            rintro rfl; rcases hkor with ⟨k', hk', hwk⟩
            rw [List.getElem?_eq_getElem hi, ha] at hwk
            obtain rfl := PTandemStep.up.inj (Option.some.inj hwk); exact hk' hk0
          exact ih_popped orig (by omega) ho2 hkor hnot
        · obtain ⟨h1, h2, h3, h4, h5, ⟨popped, hpop, hout⟩, h6, h7⟩ := ih_t5 pr hpr
          have hsub : pr.1 - i = (pr.1 - (i + 1)) + 1 := by omega
          refine ⟨by omega, h2, h3, h4, h5, ⟨popped, mem_vPoppedAt_mono hp i st1 (.up k) hpop,
            by rw [hout_eq, hsub, List.getElem?_cons_succ]; exact hout⟩, h6, h7⟩
        · obtain ⟨h1, h2, h3, h4, hout⟩ := ih_t6 pr hpr
          have hsub : pr.1 - i = (pr.1 - (i + 1)) + 1 := by omega
          exact ⟨by omega, h2, h3, h4, by rw [hout_eq, hsub, List.getElem?_cons_succ]; exact hout⟩
        · obtain ⟨h1, h2, h3, hout⟩ := ih_t7m se hse
          have hsub : se - i = (se - (i + 1)) + 1 := by omega
          exact ⟨by omega, h2, h3, by rw [hout_eq, hsub, List.getElem?_cons_succ]; exact hout⟩
        · have hji : j ≠ i := by
            rintro rfl; rw [List.getElem?_eq_getElem hi, ha] at hjse; cases hjse
          exact ih_cov j (by omega) hj2 hjse
      · obtain ⟨b, hbl, hbm, hh_eq⟩ := hhpos hk0
        rw [hh_eq, hStackCloses_cons, hbm, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
        refine ⟨by rw [ih_hs], ih_t7, ih_perm, fun x hx => ?_, ?_,
          fun orig ho1 ho2 hkor hnot => ?_, fun pr hpr => ?_, fun pr hpr => ?_, fun se hse => ?_,
          fun j hj1 hj2 hjse => ?_⟩
        · rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨le_rfl, hi, ⟨k, hk0, by rw [List.getElem?_eq_getElem hi, ha]⟩,
              ⟨st1.vStack.take (p - k.1), by rw [hvpop_eq]; exact List.mem_cons_self, hbl⟩⟩
          · obtain ⟨h1, h2, h3, popped, hpop, hl⟩ := ih_hmem x hx
            exact ⟨by omega, h2, h3, popped, mem_vPoppedAt_mono hp i st1 (.up k) hpop, hl⟩
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun y hy => ?_, ih_hpw⟩
          rw [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩; exact (ih_hmem x hx).1
        · have hne : orig ≠ i := by
            rintro rfl; apply hnot; simp
          exact ih_popped orig (by omega) ho2 hkor fun hm => hnot (by simp [hm])
        · obtain ⟨h1, h2, h3, h4, h5, ⟨popped, hpop, hout⟩, h6, h7⟩ := ih_t5 pr hpr
          have hsub : pr.1 - i = (pr.1 - (i + 1)) + 1 := by omega
          have hnot : pr.2 ∉ List.map Prod.snd ((b, i) :: st1.hStack) := by
            simp only [List.map_cons, List.mem_cons, not_or]
            exact ⟨by omega, h5⟩
          refine ⟨by omega, h2, h3, h4, hnot, ⟨popped, mem_vPoppedAt_mono hp i st1 (.up k) hpop,
            by rw [hout_eq, hsub, List.getElem?_cons_succ]; exact hout⟩, h6, h7⟩
        · obtain ⟨h1, h2, h3, h4, hout⟩ := ih_t6 pr hpr
          have hsub : pr.1 - i = (pr.1 - (i + 1)) + 1 := by omega
          exact ⟨by omega, h2, h3, h4, by rw [hout_eq, hsub, List.getElem?_cons_succ]; exact hout⟩
        · obtain ⟨h1, h2, h3, hout⟩ := ih_t7m se hse
          have hsub : se - i = (se - (i + 1)) + 1 := by omega
          exact ⟨by omega, h2, h3, by rw [hout_eq, hsub, List.getElem?_cons_succ]; exact hout⟩
        · have hji : j ≠ i := by
            rintro rfl; rw [List.getElem?_eq_getElem hi, ha] at hjse; cases hjse
          exact ih_cov j (by omega) hj2 hjse
    | southEast =>
      obtain ⟨_, _, hnil, hcons⟩ := augRlStep_southEast_fields hp i st1
      simp only [leftishLetterTokens_southEast]
      cases hhs : st1.hStack with
      | nil =>
        obtain ⟨hout_eq, hh_eq, ht7_eq, ht6_eq, ht5_eq⟩ := hnil hhs
        have hr_step : parenMatchRLTo [.openTok i] r1.2.2 = ([], [i], []) := by
          have : r1.2.2 = [] := by rw [ih_hs, hhs, hStackCloses_nil]
          simp [parenMatchRLTo_cons_openTok, this]
        simp only [hr_step, List.nil_append, List.singleton_append]
        rw [hh_eq, ht7_eq, ht6_eq, ht5_eq]
        refine ⟨rfl, congrArg (i :: ·) ih_t7, ih_perm,
          (fun _ hx => False.elim (List.not_mem_nil hx)), List.Pairwise.nil,
          fun orig ho1 ho2 hkor _ => ?_, fun pr hpr => ?_, fun pr hpr => ?_,
          fun se hse => ?_, fun j hj1 hj2 hjse => ?_⟩
        · have hne : orig ≠ i := by
            rintro rfl; rcases hkor with ⟨k, _, hwk⟩
            rw [List.getElem?_eq_getElem hi, ha] at hwk; cases hwk
          exact ih_popped orig (by omega) ho2 hkor (by simp [hhs])
        · obtain ⟨h1, h2, h3, h4, h5, ⟨popped, hpop, hout⟩, h6, h7⟩ := ih_t5 pr hpr
          have hsub : pr.1 - i = (pr.1 - (i + 1)) + 1 := by omega
          refine ⟨by omega, h2, h3, h4, by simp,
            ⟨popped, mem_vPoppedAt_mono hp i st1 .southEast hpop,
              by rw [hout_eq, hsub, List.getElem?_cons_succ]; exact hout⟩, h6, h7⟩
        · obtain ⟨h1, h2, h3, h4, hout⟩ := ih_t6 pr hpr
          have hsub : pr.1 - i = (pr.1 - (i + 1)) + 1 := by omega
          exact ⟨by omega, h2, h3, h4, by rw [hout_eq, hsub, List.getElem?_cons_succ]; exact hout⟩
        · rw [List.mem_cons] at hse
          rcases hse with rfl | hse
          · exact ⟨le_rfl, hi, by rw [List.getElem?_eq_getElem hi, ha],
              by rw [hout_eq, Nat.sub_self, List.getElem?_cons_zero]; rfl⟩
          · obtain ⟨h1, h2, h3, hout⟩ := ih_t7m se hse
            have hsub : se - i = (se - (i + 1)) + 1 := by omega
            exact ⟨by omega, h2, h3, by rw [hout_eq, hsub, List.getElem?_cons_succ]; exact hout⟩
        · by_cases hji : j = i
          · subst hji; exact Or.inl List.mem_cons_self
          · rcases ih_cov j (by omega) hj2 hjse with h7 | hrest
            · exact Or.inl (List.mem_cons_of_mem _ h7)
            · exact Or.inr hrest
      | cons hd_h hRest =>
        rcases hd_h with ⟨b, orig⟩
        have hhd_mem := ih_hmem (b, orig) (by rw [hhs]; exact List.mem_cons_self)
        dsimp only at hhd_mem
        rcases hhd_mem with ⟨horig_ge, horig_lt, ⟨korig, hkorig_ne, hkorig_eq⟩, popped0, hpop0, hbl⟩
        have hr1_closes : r1.2.2 = orig :: (List.replicate b.m orig ++ hStackCloses hRest) := by
          rw [ih_hs, hhs, hStackCloses_cons, List.replicate_succ]; rfl
        have hr_step : parenMatchRLTo [.openTok i] r1.2.2 =
            ([(i, orig)], [], List.replicate b.m orig ++ hStackCloses hRest) := by
          simp [parenMatchRLTo_cons_openTok, hr1_closes]
        simp only [hr_step, List.nil_append, List.singleton_append]
        by_cases hm : b.m = 0
        · obtain ⟨hd_out, hdl, hout_eq, hh_eq, ht7_eq, ht6_eq, ht5_eq⟩ :=
            (hcons b orig hRest hhs).1 hm
          rw [hh_eq, ht7_eq, ht6_eq, ht5_eq, hm, List.replicate_zero, List.nil_append]
          have horig_notin : orig ∉ hRest.map Prod.snd := by
            have := ih_hpw; rw [hhs, List.map_cons, List.pairwise_cons] at this
            intro hm_r; exact absurd (this.1 orig hm_r) (Nat.lt_irrefl orig)
          refine ⟨rfl, ih_t7, (ih_perm.cons (i, orig)), fun x hx => ?_, ?_,
            fun orig' ho1 ho2 hkor hnot => ?_, fun pr hpr => ?_, fun pr hpr => ?_, fun se hse => ?_,
            fun j hj1 hj2 hjse => ?_⟩
          · obtain ⟨h1, h2, h3, popped, hpop, hl⟩ :=
              ih_hmem x (by rw [hhs]; exact List.mem_cons_of_mem _ hx)
            exact ⟨by omega, h2, h3, popped, mem_vPoppedAt_mono hp i st1 .southEast hpop, hl⟩
          · rw [hhs, List.map_cons, List.pairwise_cons] at ih_hpw; exact ih_hpw.2
          · have hne : orig' ≠ i := by
              rintro rfl; rcases hkor with ⟨k', _, hwk⟩
              rw [List.getElem?_eq_getElem hi, ha] at hwk; cases hwk
            by_cases hsame : orig' = orig
            · subst hsame; exact ⟨i, List.mem_cons_self⟩
            · have hnot' : orig' ∉ st1.hStack.map Prod.snd := by
                rw [hhs, List.map_cons, List.mem_cons]
                rintro (rfl | h)
                · exact hsame rfl
                · exact hnot h
              obtain ⟨se, hse⟩ := ih_popped orig' (by omega) ho2 hkor hnot'
              exact ⟨se, List.mem_cons_of_mem _ hse⟩
          · rw [List.mem_cons] at hpr
            rcases hpr with rfl | hpr
            · refine ⟨le_rfl, horig_ge, horig_lt, by rw [List.getElem?_eq_getElem hi, ha],
                horig_notin, ⟨popped0, mem_vPoppedAt_mono hp i st1 .southEast hpop0, ?_⟩,
                fun pr' hpr' heq => ?_, fun pr' hpr' heq => ?_⟩
              · rw [hout_eq, Nat.sub_self, List.getElem?_cons_zero, Option.map_some, hdl, hbl]
              · rw [List.mem_cons] at hpr'
                rcases hpr' with rfl | hpr'
                · rfl
                · exfalso
                  have hno := (ih_t5 pr' hpr').2.2.2.2.1
                  apply hno; rw [heq, hhs]; exact List.mem_cons_self
              · exact (ih_t6 pr' hpr').1
            · obtain ⟨h1, h2, h3, h4, h5, ⟨popped, hpop, hout⟩, h6, h7⟩ := ih_t5 pr hpr
              have hsub : pr.1 - i = (pr.1 - (i + 1)) + 1 := by omega
              have hne_orig : pr.2 ≠ orig := by
                rintro rfl; apply h5; rw [hhs]; exact List.mem_cons_self
              refine ⟨by omega, h2, h3, h4,
                fun hm_r => h5 (by rw [hhs]; exact List.mem_cons_of_mem _ hm_r),
                ⟨popped, mem_vPoppedAt_mono hp i st1 .southEast hpop,
                  by rw [hout_eq, hsub, List.getElem?_cons_succ]; exact hout⟩,
                fun pr' hpr' heq => ?_, h7⟩
              rw [List.mem_cons] at hpr'
              rcases hpr' with rfl | hpr'
              · exact absurd heq.symm hne_orig
              · exact h6 pr' hpr' heq
          · obtain ⟨h1, h2, h3, h4, hout⟩ := ih_t6 pr hpr
            have hsub : pr.1 - i = (pr.1 - (i + 1)) + 1 := by omega
            exact ⟨by omega, h2, h3, h4, by rw [hout_eq, hsub, List.getElem?_cons_succ]; exact hout⟩
          · obtain ⟨h1, h2, h3, hout⟩ := ih_t7m se hse
            have hsub : se - i = (se - (i + 1)) + 1 := by omega
            exact ⟨by omega, h2, h3, by rw [hout_eq, hsub, List.getElem?_cons_succ]; exact hout⟩
          · by_cases hji : j = i
            · subst hji; exact Or.inr (Or.inl ⟨orig, List.mem_cons_self⟩)
            · rcases ih_cov j (by omega) hj2 hjse with h7 | ⟨o, h5⟩ | ⟨o, h6⟩
              · exact Or.inl h7
              · exact Or.inr (Or.inl ⟨o, List.mem_cons_of_mem _ h5⟩)
              · exact Or.inr (Or.inr ⟨o, h6⟩)
        · obtain ⟨hout_eq, hh_eq, ht7_eq, ht6_eq, ht5_eq⟩ := (hcons b orig hRest hhs).2 hm
          rw [hh_eq, ht7_eq, ht6_eq, ht5_eq, hStackCloses_cons]
          have hbm : b.m - 1 + 1 = b.m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
          rw [hbm]
          refine ⟨rfl, ih_t7, (ih_perm.cons (i, orig)).trans List.perm_middle.symm,
            fun x hx => ?_, ?_, fun orig' ho1 ho2 hkor hnot => ?_, fun pr hpr => ?_,
            fun pr hpr => ?_, fun se hse => ?_, fun j hj1 hj2 hjse => ?_⟩
          · rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact ⟨by omega, horig_lt, ⟨korig, hkorig_ne, hkorig_eq⟩,
                popped0, mem_vPoppedAt_mono hp i st1 .southEast hpop0, hbl⟩
            · obtain ⟨h1, h2, h3, popped, hpop, hl⟩ :=
                ih_hmem x (by rw [hhs]; exact List.mem_cons_of_mem _ hx)
              exact ⟨by omega, h2, h3, popped, mem_vPoppedAt_mono hp i st1 .southEast hpop, hl⟩
          · rw [List.map_cons]; rw [hhs, List.map_cons] at ih_hpw; exact ih_hpw
          · have hne : orig' ≠ i := by
              rintro rfl; rcases hkor with ⟨k', _, hwk⟩
              rw [List.getElem?_eq_getElem hi, ha] at hwk; cases hwk
            have hnot' : orig' ∉ st1.hStack.map Prod.snd := by
              rw [hhs]; simpa using hnot
            exact ih_popped orig' (by omega) ho2 hkor hnot'
          · obtain ⟨h1, h2, h3, h4, h5, ⟨popped, hpop, hout⟩, h6, h7⟩ := ih_t5 pr hpr
            have hsub : pr.1 - i = (pr.1 - (i + 1)) + 1 := by omega
            have hne_orig : pr.2 ≠ orig := by
              rintro rfl; apply h5; rw [hhs]; exact List.mem_cons_self
            refine ⟨by omega, h2, h3, h4, by rw [hhs] at h5; simpa using h5,
              ⟨popped, mem_vPoppedAt_mono hp i st1 .southEast hpop,
                by rw [hout_eq, hsub, List.getElem?_cons_succ]; exact hout⟩, h6,
              fun pr' hpr' heq => ?_⟩
            rw [List.mem_cons] at hpr'
            rcases hpr' with rfl | hpr'
            · exact absurd heq.symm hne_orig
            · exact h7 pr' hpr' heq
          · rw [List.mem_cons] at hpr
            rcases hpr with rfl | hpr
            · exact ⟨le_rfl, horig_ge, horig_lt, by rw [List.getElem?_eq_getElem hi, ha],
                by rw [hout_eq, Nat.sub_self, List.getElem?_cons_zero]; rfl⟩
            · obtain ⟨h1, h2, h3, h4, hout⟩ := ih_t6 pr hpr
              have hsub : pr.1 - i = (pr.1 - (i + 1)) + 1 := by omega
              exact ⟨by omega, h2, h3, h4,
                by rw [hout_eq, hsub, List.getElem?_cons_succ]; exact hout⟩
          · obtain ⟨h1, h2, h3, hout⟩ := ih_t7m se hse
            have hsub : se - i = (se - (i + 1)) + 1 := by omega
            exact ⟨by omega, h2, h3, by rw [hout_eq, hsub, List.getElem?_cons_succ]; exact hout⟩
          · by_cases hji : j = i
            · subst hji; exact Or.inr (Or.inr ⟨orig, List.mem_cons_self⟩)
            · rcases ih_cov j (by omega) hj2 hjse with h7 | ⟨o, h5⟩ | ⟨o, h6⟩
              · exact Or.inl h7
              · exact Or.inr (Or.inl ⟨o, h5⟩)
              · exact Or.inr (Or.inr ⟨o, List.mem_cons_of_mem _ h6⟩)

theorem augRlRun_leftish_inv {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) :
    let st := augRlRun hp wBar
    let r := parenMatchRLAux (leftishTokens wBar)
    r.2.2 = hStackCloses st.hStack ∧
    r.2.1 = st.t7Indices ∧
    r.1.Perm (st.t5Events ++ st.t6Events) ∧
    (∀ x ∈ st.hStack, x.2 < wBar.length ∧
      (∃ k : Fin (p + 1), k.1 ≠ 0 ∧ wBar[x.2]? = some (.up k)) ∧
      ∃ popped, (x.2, popped) ∈ st.vPoppedAt ∧ x.1.l = popped.length) ∧
    (st.hStack.map Prod.snd).Pairwise (· < ·) ∧
    (∀ orig < wBar.length,
      (∃ k : Fin (p + 1), k.1 ≠ 0 ∧ wBar[orig]? = some (.up k)) →
      orig ∉ st.hStack.map Prod.snd → ∃ se, (se, orig) ∈ st.t5Events) ∧
    (∀ pr ∈ st.t5Events, pr.1 < pr.2 ∧ pr.2 < wBar.length ∧
      wBar[pr.1]? = some .southEast ∧ pr.2 ∉ st.hStack.map Prod.snd ∧
      (∃ popped, (pr.2, popped) ∈ st.vPoppedAt ∧
        (st.out[pr.1]?).map (·.1) = some (popped.length : ℤ)) ∧
      (∀ pr' ∈ st.t5Events, pr'.2 = pr.2 → pr'.1 = pr.1) ∧
      (∀ pr' ∈ st.t6Events, pr'.2 = pr.2 → pr.1 < pr'.1)) ∧
    (∀ pr ∈ st.t6Events, pr.1 < pr.2 ∧ pr.2 < wBar.length ∧
      wBar[pr.1]? = some .southEast ∧ (st.out[pr.1]?).map (·.1) = some (-1)) ∧
    (∀ se ∈ st.t7Indices, se < wBar.length ∧ wBar[se]? = some .southEast ∧
      (st.out[se]?).map (·.1) = some (-1)) ∧
    (∀ j < wBar.length, wBar[j]? = some .southEast →
      j ∈ st.t7Indices ∨ (∃ orig, (j, orig) ∈ st.t5Events) ∨
      (∃ orig, (j, orig) ∈ st.t6Events)) := by
  have h := augRlRunFrom_leftish_inv hp wBar wBar.length le_rfl
  simp only [Nat.sub_self, List.drop_zero, ← augRlRun_def, ← leftishTokens_def] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨h1, h2, h3, fun x hx => (h4 x hx).2, h5,
    fun orig ho hkor hnot => h6 orig (Nat.zero_le orig) ho hkor hnot,
    fun pr hpr => ?_, fun pr hpr => ?_, fun se hse => ?_,
    fun j hj hse => h10 j (Nat.zero_le j) hj hse⟩
  · simpa using (h7 pr hpr).2
  · simpa using (h8 pr hpr).2
  · simpa using (h9 se hse).2

end Papers.arxiv_1810_04117
