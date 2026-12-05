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

public import Papers.arxiv_1810_04117.RaisingGeneral

/-!
# Upish/Leftish Parenthesis Encodings and Input Trichotomies (`arXiv:1810.04117`, Section 6.4)

Formalizes the first two components needed for the equivalence between the general-$p$ raising
algorithm and the RL transducer (`sixsteps.tex`, lines 3017–3268):

## Main declarations

- `upishLetterTokens`, `upishTokens`, `leftishLetterTokens`, `leftishTokens`: parenthesis encodings
  for positive-$y$, $(1,-1)$, and negative-$x$ tandem steps (Lemmas 11 and 12).
- `IsParenBalancedPrefix`, `parenMatchLRAux_take_balanced`, `parenMatchRLTo_balanced`: LIFO
  prefix-balance and closed-form matching invariants under `IsPTandemWord`.
- `fig_x_trichotomy_rl`, `fig_x_trichotomy_raising`, `fig_x_trichotomy_up_zero_t2`,
  `fig_y_trichotomy`, `fig_y_trichotomy_raising`: input step trichotomies (Figures 23 and 24).

## Source correspondence

- `sixsteps.tex`, Section 6.4 (lines 3017–3268): Figure 23 (lines 3036–3058), Figure 24
  (lines 3060–3081), and token setup for Lemmas 11 and 12.

## Formalization notes

In Figure 23 (`sixsteps.tex`, lines 3044–3045), the "transitions" row under "other long step with
$y > 0$" prints only `(T3)` or `(T4)` when $m < p - 1$, omitting `(T1)` or `(T2)` for north steps
$(0, p)$ (`fig_x_trichotomy_up_zero_t2`), even though the adjacent "case" row lists both item `(a)`
and item `(c)` with $m < p$ of Figure 20.
-/

@[expose] public section

namespace Papers.arxiv_1810_04117

/-! ### Part 1: Upish and Leftish Parenthesis Encodings and LIFO Helpers -/

/-- Upish parenthesis tokens for a single step at position `j`: `p - k` opens for `up k`, one
close for `southEast` (Lemma 11, line 3153). -/
def upishLetterTokens (p j : ℕ) : PTandemStep p → List (ParenToken ℕ ℕ)
  | .up k => List.replicate (p - k.1) (.openTok j)
  | .southEast => [.closeTok j]

@[simp] theorem upishLetterTokens_up (p j : ℕ) (k : Fin (p + 1)) :
    upishLetterTokens p j (.up k) = List.replicate (p - k.1) (.openTok j) := rfl
@[simp] theorem upishLetterTokens_southEast (p j : ℕ) :
    upishLetterTokens p j .southEast = [.closeTok j] := rfl

/-- Upish parenthesis string for a suffix word starting at input index `j`. -/
def upishTokensFrom (p j : ℕ) : List (PTandemStep p) → List (ParenToken ℕ ℕ)
  | [] => []
  | a :: wBar => upishLetterTokens p j a ++ upishTokensFrom p (j + 1) wBar

/-- Upish parenthesis string associated to `wBar : List (PTandemStep p)`. -/
def upishTokens {p : ℕ} (wBar : List (PTandemStep p)) : List (ParenToken ℕ ℕ) :=
  upishTokensFrom p 0 wBar

@[simp] theorem upishTokensFrom_nil (p j : ℕ) : upishTokensFrom p j [] = [] := rfl
@[simp] theorem upishTokensFrom_cons (p j : ℕ) (a : PTandemStep p) (u : List (PTandemStep p)) :
    upishTokensFrom p j (a :: u) = upishLetterTokens p j a ++ upishTokensFrom p (j + 1) u := rfl
theorem upishTokens_def {p : ℕ} (wBar : List (PTandemStep p)) :
    upishTokens wBar = upishTokensFrom p 0 wBar := rfl
@[simp] theorem upishTokens_nil (p : ℕ) : upishTokens ([] : List (PTandemStep p)) = [] := rfl

theorem upishTokensFrom_append (p j : ℕ) (u v : List (PTandemStep p)) :
    upishTokensFrom p j (u ++ v) =
      upishTokensFrom p j u ++ upishTokensFrom p (j + u.length) v := by
  induction u generalizing j with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, upishTokensFrom_cons, ih, List.append_assoc, List.length_cons]
    rw [show j + 1 + u.length = j + (u.length + 1) by omega]

theorem upishTokens_append {p : ℕ} (u v : List (PTandemStep p)) :
    upishTokens (u ++ v) = upishTokens u ++ upishTokensFrom p u.length v := by
  simpa [upishTokens_def] using upishTokensFrom_append p 0 u v

theorem upishTokens_append_singleton {p : ℕ} (u : List (PTandemStep p)) (a : PTandemStep p) :
    upishTokens (u ++ [a]) = upishTokens u ++ upishLetterTokens p u.length a := by
  simp [upishTokens_append]

/-- Leftish parenthesis tokens for a single step at position `j`: one open for `southEast`, `k`
closes for `up k` (Lemma 12, line 3223). -/
def leftishLetterTokens (p j : ℕ) : PTandemStep p → List (ParenToken ℕ ℕ)
  | .up k => List.replicate k.1 (.closeTok j)
  | .southEast => [.openTok j]

@[simp] theorem leftishLetterTokens_up (p j : ℕ) (k : Fin (p + 1)) :
    leftishLetterTokens p j (.up k) = List.replicate k.1 (.closeTok j) := rfl
@[simp] theorem leftishLetterTokens_southEast (p j : ℕ) :
    leftishLetterTokens p j .southEast = [.openTok j] := rfl

/-- Leftish parenthesis string for a suffix word starting at input index `j`. -/
def leftishTokensFrom (p j : ℕ) : List (PTandemStep p) → List (ParenToken ℕ ℕ)
  | [] => []
  | a :: wBar => leftishLetterTokens p j a ++ leftishTokensFrom p (j + 1) wBar

/-- Leftish parenthesis string associated to `wBar : List (PTandemStep p)`. -/
def leftishTokens {p : ℕ} (wBar : List (PTandemStep p)) : List (ParenToken ℕ ℕ) :=
  leftishTokensFrom p 0 wBar

@[simp] theorem leftishTokensFrom_nil (p j : ℕ) : leftishTokensFrom p j [] = [] := rfl
@[simp] theorem leftishTokensFrom_cons (p j : ℕ) (a : PTandemStep p)
    (u : List (PTandemStep p)) :
    leftishTokensFrom p j (a :: u) =
      leftishLetterTokens p j a ++ leftishTokensFrom p (j + 1) u := rfl
theorem leftishTokens_def {p : ℕ} (wBar : List (PTandemStep p)) :
    leftishTokens wBar = leftishTokensFrom p 0 wBar := rfl
@[simp] theorem leftishTokens_nil (p : ℕ) : leftishTokens ([] : List (PTandemStep p)) = [] := rfl

theorem leftishTokensFrom_append (p j : ℕ) (u v : List (PTandemStep p)) :
    leftishTokensFrom p j (u ++ v) =
      leftishTokensFrom p j u ++ leftishTokensFrom p (j + u.length) v := by
  induction u generalizing j with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, leftishTokensFrom_cons, ih, List.append_assoc, List.length_cons]
    rw [show j + 1 + u.length = j + (u.length + 1) by omega]

theorem leftishTokens_append {p : ℕ} (u v : List (PTandemStep p)) :
    leftishTokens (u ++ v) = leftishTokens u ++ leftishTokensFrom p u.length v := by
  simpa [leftishTokens_def] using leftishTokensFrom_append p 0 u v

theorem leftishTokens_append_singleton {p : ℕ} (u : List (PTandemStep p)) (a : PTandemStep p) :
    leftishTokens (u ++ [a]) = leftishTokens u ++ leftishLetterTokens p u.length a := by
  simp [leftishTokens_append]

theorem isPTandemWord_prefix {p : ℕ} {u wBar : List (PTandemStep p)}
    (hw : IsPTandemWord wBar) (hu : u <+: wBar) : IsPTandemWord u :=
  fun v hv => hw v (hv.trans hu)

private lemma prefix_append_split {α : Type*} {xs ys q : List α} (hq : q <+: xs ++ ys) :
    q <+: xs ∨ ∃ t, t <+: ys ∧ q = xs ++ t := by
  rcases hq with ⟨rest, h⟩
  rcases List.append_eq_append_iff.mp h with ⟨d, rfl, h2⟩ | ⟨d, rfl, h2⟩
  · exact Or.inl ⟨d, rfl⟩
  · exact Or.inr ⟨d, ⟨rest, h2.symm⟩, rfl⟩

theorem isPTandemWord_append {p : ℕ} {u v : List (PTandemStep p)}
    (hu : IsPTandemWord u) (hv : IsPTandemWord v) : IsPTandemWord (u ++ v) := by
  intro q hq
  rcases prefix_append_split hq with hq1 | ⟨t, ht, rfl⟩
  · exact hu q hq1
  · have hu0 := hu u (List.prefix_refl _)
    have ht0 := hv t ht
    simp only [wordDisp_append]
    exact ⟨by omega, by omega⟩

theorem countP_replicate_openTok (m j : ℕ) :
    (List.replicate m (ParenToken.openTok j : ParenToken ℕ ℕ)).countP ParenToken.isOpen = m ∧
    (List.replicate m (ParenToken.openTok j : ParenToken ℕ ℕ)).countP ParenToken.isClose = 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.countP_cons, List.countP_cons]; simp [ih]

theorem countP_replicate_closeTok (m j : ℕ) :
    (List.replicate m (ParenToken.closeTok j : ParenToken ℕ ℕ)).countP ParenToken.isOpen = 0 ∧
    (List.replicate m (ParenToken.closeTok j : ParenToken ℕ ℕ)).countP ParenToken.isClose = m := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.countP_cons, List.countP_cons]; simp [ih]

theorem upishTokensFrom_balance {p j : ℕ} (u : List (PTandemStep p)) :
    ((upishTokensFrom p j u).countP ParenToken.isOpen : ℤ) -
      ((upishTokensFrom p j u).countP ParenToken.isClose : ℤ) =
      (wordDisp PTandemStep.toVec u).2 := by
  induction u generalizing j with
  | nil => simp
  | cons a u ih =>
    cases a with
    | up k =>
      have hk : k.1 ≤ p := Nat.le_of_lt_succ k.isLt
      have hcast : ((p - k.1 : ℕ) : ℤ) = (p : ℤ) - (k.1 : ℤ) := Int.ofNat_sub hk
      obtain ⟨h1, h2⟩ := countP_replicate_openTok (p - k.1) j
      simp only [upishTokensFrom_cons, upishLetterTokens_up, List.countP_append, h1, h2,
        wordDisp_cons, PTandemStep.toVec_up]
      have hih := ih (j := j + 1)
      omega
    | southEast =>
      simp only [upishTokensFrom_cons, upishLetterTokens_southEast, List.countP_append,
        List.countP_cons, List.countP_nil, ParenToken.isOpen_closeTok, ParenToken.isClose_closeTok,
        Bool.false_eq_true, ↓reduceIte, zero_add, wordDisp_cons, PTandemStep.toVec_southEast]
      have hih := ih (j := j + 1)
      omega

theorem leftishTokensFrom_balance {p j : ℕ} (u : List (PTandemStep p)) :
    ((leftishTokensFrom p j u).countP ParenToken.isOpen : ℤ) -
      ((leftishTokensFrom p j u).countP ParenToken.isClose : ℤ) =
      (wordDisp PTandemStep.toVec u).1 := by
  induction u generalizing j with
  | nil => simp
  | cons a u ih =>
    cases a with
    | up k =>
      obtain ⟨h1, h2⟩ := countP_replicate_closeTok k.1 j
      simp only [leftishTokensFrom_cons, leftishLetterTokens_up, List.countP_append, h1, h2,
        wordDisp_cons, PTandemStep.toVec_up]
      have hih := ih (j := j + 1)
      omega
    | southEast =>
      simp only [leftishTokensFrom_cons, leftishLetterTokens_southEast, List.countP_append,
        List.countP_cons, List.countP_nil, ParenToken.isOpen_openTok, ParenToken.isClose_openTok,
        Bool.false_eq_true, ↓reduceIte, zero_add, wordDisp_cons, PTandemStep.toVec_southEast]
      have hih := ih (j := j + 1)
      omega

/-- For any quarter-plane word `wBar`, `upishTokens wBar` is prefix-balanced. -/
theorem isParenBalancedPrefix_upishTokens {p : ℕ} {wBar : List (PTandemStep p)}
    (hw : IsPTandemWord wBar) : IsParenBalancedPrefix (upishTokens wBar) := by
  induction wBar using List.reverseRecOn with
  | nil => simp
  | append_singleton wBar a ih =>
    have hpref : IsPTandemWord wBar := isPTandemWord_prefix hw ⟨[a], rfl⟩
    have ih' := ih hpref
    intro q hq
    rw [upishTokens_append, upishTokensFrom_cons, upishTokensFrom_nil, List.append_nil] at hq
    rcases prefix_append_split hq with hq1 | ⟨t, ht, rfl⟩
    · exact ih' q hq1
    · have hbase := ih' (upishTokens wBar) (List.prefix_refl _)
      cases a with
      | up k =>
        have hc : t.countP ParenToken.isClose = 0 := List.countP_eq_zero.mpr fun x hx => by
          have hmem : x ∈ List.replicate (p - k.1) (ParenToken.openTok wBar.length) :=
            ht.subset hx
          rw [List.eq_of_mem_replicate hmem]; simp
        simp only [List.countP_append, hc, add_zero]
        omega
      | southEast =>
        have htot : (wordDisp PTandemStep.toVec (wBar ++ [.southEast])).2 ≥ 0 :=
          (hw _ (List.prefix_refl _)).2
        have hbal := upishTokensFrom_balance (p := p) (j := 0) (wBar ++ [.southEast])
        rw [upishTokensFrom_append, upishTokensFrom_cons, upishTokensFrom_nil, List.append_nil,
          ← upishTokens_def] at hbal
        simp only [upishLetterTokens_southEast] at ht hbal ⊢
        rcases ht with ⟨r, hr⟩
        cases t with
        | nil => simpa using hbase
        | cons x t' =>
          simp only [List.cons_append] at hr
          rcases List.cons.inj hr with ⟨rfl, hr'⟩
          obtain rfl : t' = [] := by cases t' with | nil => rfl | cons _ _ => cases hr'
          simp only [List.countP_append, List.countP_cons, List.countP_nil,
            ParenToken.isOpen_closeTok, ParenToken.isClose_closeTok, Bool.false_eq_true,
            ↓reduceIte, add_zero] at hbal ⊢
          omega

/-- For any quarter-plane word `wBar`, `leftishTokens wBar` is prefix-balanced. -/
theorem isParenBalancedPrefix_leftishTokens {p : ℕ} {wBar : List (PTandemStep p)}
    (hw : IsPTandemWord wBar) : IsParenBalancedPrefix (leftishTokens wBar) := by
  induction wBar using List.reverseRecOn with
  | nil => simp
  | append_singleton wBar a ih =>
    have hpref : IsPTandemWord wBar := isPTandemWord_prefix hw ⟨[a], rfl⟩
    have ih' := ih hpref
    intro q hq
    rw [leftishTokens_append, leftishTokensFrom_cons, leftishTokensFrom_nil, List.append_nil] at hq
    rcases prefix_append_split hq with hq1 | ⟨t, ht, rfl⟩
    · exact ih' q hq1
    · have hbase := ih' (leftishTokens wBar) (List.prefix_refl _)
      cases a with
      | southEast =>
        have hc : t.countP ParenToken.isClose = 0 := List.countP_eq_zero.mpr fun x hx => by
          have hmem : x ∈ [ParenToken.openTok wBar.length] := ht.subset hx
          rcases List.mem_singleton.mp hmem with rfl; simp
        simp only [List.countP_append, hc, add_zero]
        omega
      | up k =>
        have htot : (wordDisp PTandemStep.toVec (wBar ++ [.up k])).1 ≥ 0 :=
          (hw _ (List.prefix_refl _)).1
        have hbal := leftishTokensFrom_balance (p := p) (j := 0) (wBar ++ [.up k])
        rw [leftishTokensFrom_append, leftishTokensFrom_cons, leftishTokensFrom_nil,
          List.append_nil, ← leftishTokens_def] at hbal
        simp only [leftishLetterTokens_up] at ht hbal ⊢
        have ho : t.countP ParenToken.isOpen = 0 := List.countP_eq_zero.mpr fun x hx => by
          have hmem := ht.subset hx
          rw [List.eq_of_mem_replicate hmem]; simp
        have htl : t.length ≤ k.1 := by simpa using ht.length_le
        have hc_le : t.countP ParenToken.isClose ≤ k.1 := (List.countP_le_length).trans htl
        obtain ⟨hro, hrc⟩ := countP_replicate_closeTok k.1 (0 + wBar.length)
        simp only [List.countP_append, ho, add_zero]
        simp only [List.countP_append, hro, hrc] at hbal
        omega

theorem parenMatchLRAux_replicate_openTok {α β : Type*} (n : ℕ) (a : α) (stk : List α) :
    parenMatchLRAux (List.replicate n (.openTok a) : List (ParenToken α β)) stk =
      ([], List.replicate n a ++ stk) := by
  induction n generalizing stk with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, parenMatchLRAux_cons_openTok, ih, List.replicate_succ']
    simp [List.append_assoc]

theorem parenMatchLRAux_replicate_closeTok {α β : Type*} (m : ℕ) (b : β) (stk : List α)
    (hm : m ≤ stk.length) :
    parenMatchLRAux (List.replicate m (.closeTok b) : List (ParenToken α β)) stk =
      ((stk.take m).map (fun a => (a, b)), stk.drop m) := by
  induction m generalizing stk with
  | zero => simp
  | succ m ih =>
    cases stk with
    | nil => simp at hm
    | cons a stk =>
      simp only [List.replicate_succ, parenMatchLRAux_cons_closeTok_cons,
        List.take_succ_cons, List.map_cons, List.drop_succ_cons]
      have ih' := ih stk (by simpa using hm)
      rw [ih']

theorem parenMatchLRAux_counts_of_balanced {α β : Type*} {s : List (ParenToken α β)}
    (hbal : IsParenBalancedPrefix s) :
    (parenMatchLRAux s []).1.length = s.countP ParenToken.isClose ∧
    (parenMatchLRAux s []).2.length + s.countP ParenToken.isClose =
      s.countP ParenToken.isOpen := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s x ih =>
    have hbal_s : IsParenBalancedPrefix s := fun q hq => hbal q (hq.trans ⟨[x], rfl⟩)
    obtain ⟨h1, h2⟩ := ih hbal_s
    cases x with
    | openTok a =>
      rw [parenMatchLRAux_append]
      simp only [parenMatchLRAux_cons_openTok, parenMatchLRAux_nil]
      simp only [List.length_append, List.length_cons, List.length_nil, List.countP_append,
        List.countP_cons, List.countP_nil, ParenToken.isClose_openTok, ParenToken.isOpen_openTok,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simpa using h1, by omega⟩
    | closeTok b =>
      have hfull := hbal (s ++ [.closeTok b]) (List.prefix_refl _)
      simp only [List.countP_append, List.countP_cons, List.countP_nil,
        ParenToken.isClose_closeTok, ParenToken.isOpen_closeTok, Bool.false_eq_true,
        ↓reduceIte] at hfull ⊢
      have hpos : 0 < (parenMatchLRAux s []).2.length := by omega
      cases hstk : (parenMatchLRAux s []).2 with
      | nil => simp [hstk] at hpos
      | cons a stk' =>
        rw [hstk] at h2
        rw [parenMatchLRAux_append]; dsimp only
        rw [hstk, parenMatchLRAux_cons_closeTok_cons, parenMatchLRAux_nil]
        simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2 ⊢
        omega

theorem parenMatchLRAux_opens_perm {α β : Type*} (s : List (ParenToken α β)) (stk : List α) :
    ((parenMatchLRAux s stk).1.map Prod.fst ++ (parenMatchLRAux s stk).2).Perm
      (parenOpens s ++ stk) := by
  induction s generalizing stk with
  | nil => simp
  | cons x s ih =>
    cases x with
    | openTok a =>
      simp only [parenMatchLRAux_cons_openTok, parenOpens_cons_openTok]
      exact (ih (a :: stk)).trans List.perm_middle
    | closeTok b =>
      cases stk with
      | nil =>
        simp only [parenMatchLRAux_cons_closeTok_nil, parenOpens_cons_closeTok]
        exact ih []
      | cons a stk =>
        simp only [parenMatchLRAux_cons_closeTok_cons, List.map_cons, List.cons_append,
          parenOpens_cons_closeTok]
        exact ((ih stk).cons a).trans List.perm_middle.symm

theorem parenOpens_replicate_closeTok (m k : ℕ) :
    parenOpens (List.replicate m (.closeTok k : ParenToken ℕ ℕ)) = [] := by
  induction m with | zero => rfl | succ m ih => simp [List.replicate_succ, ih]

theorem parenOpens_append {α β : Type*} (s₁ s₂ : List (ParenToken α β)) :
    parenOpens (s₁ ++ s₂) = parenOpens s₁ ++ parenOpens s₂ := by
  induction s₁ with
  | nil => rfl
  | cons x s₁ ih => cases x <;> simp [ih]

theorem parenOpens_leftishTokensFrom_spec {p j : ℕ} (u : List (PTandemStep p)) :
    (∀ x ∈ parenOpens (leftishTokensFrom p j u), j ≤ x ∧ x < j + u.length ∧
      u[x - j]? = some .southEast) ∧
    (parenOpens (leftishTokensFrom p j u)).Pairwise (· < ·) := by
  induction u generalizing j with
  | nil => simp
  | cons a u ih =>
    have hrec := ih (j := j + 1)
    cases a with
    | up k =>
      simp only [leftishTokensFrom_cons, leftishLetterTokens_up, parenOpens_append,
        parenOpens_replicate_closeTok, List.nil_append]
      refine ⟨fun x hx => ?_, hrec.2⟩
      obtain ⟨hx1, hx2, hx3⟩ := hrec.1 x hx
      refine ⟨by omega, by simp; omega, ?_⟩
      have hsub : x - j = (x - (j + 1)) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ]; exact hx3
    | southEast =>
      simp only [leftishTokensFrom_cons, leftishLetterTokens_southEast, List.singleton_append,
        parenOpens_cons_openTok, List.mem_cons, List.pairwise_cons]
      refine ⟨fun x hx => ?_, fun x hx => ?_, hrec.2⟩
      · rcases hx with rfl | hx
        · exact ⟨le_rfl, by simp, by simp⟩
        · obtain ⟨hx1, hx2, hx3⟩ := hrec.1 x hx
          refine ⟨by omega, by simp; omega, ?_⟩
          have hsub : x - j = (x - (j + 1)) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]; exact hx3
      · exact (hrec.1 x hx).1

theorem mem_parenOpens_leftishTokensFrom_iff {p j : ℕ} (u : List (PTandemStep p)) (x : ℕ) :
    x ∈ parenOpens (leftishTokensFrom p j u) ↔
      j ≤ x ∧ x < j + u.length ∧ u[x - j]? = some .southEast := by
  refine ⟨fun hx => (parenOpens_leftishTokensFrom_spec u).1 x hx, fun h => ?_⟩
  induction u generalizing j with
  | nil => simp at h
  | cons a u ih =>
    rcases h with ⟨hx1, hx2, hx3⟩
    have hsub : x = j ∨ j + 1 ≤ x := by omega
    cases a with
    | up k =>
      rcases hsub with rfl | hge
      · simp at hx3
      · simp only [leftishTokensFrom_cons, leftishLetterTokens_up, parenOpens_append,
          parenOpens_replicate_closeTok, List.nil_append]
        have hstep : x - j = (x - (j + 1)) + 1 := by omega
        rw [hstep, List.getElem?_cons_succ] at hx3
        exact ih (j := j + 1) ⟨hge, by simp at hx2; omega, hx3⟩
    | southEast =>
      simp only [leftishTokensFrom_cons, leftishLetterTokens_southEast, List.singleton_append,
        parenOpens_cons_openTok, List.mem_cons]
      rcases hsub with rfl | hge
      · exact Or.inl rfl
      · right
        have hstep : x - j = (x - (j + 1)) + 1 := by omega
        rw [hstep, List.getElem?_cons_succ] at hx3
        exact ih (j := j + 1) ⟨hge, by simp at hx2; omega, hx3⟩

theorem mem_parenOpens_leftishTokens_iff {p : ℕ} (u : List (PTandemStep p)) (x : ℕ) :
    x ∈ parenOpens (leftishTokens u) ↔ x < u.length ∧ u[x]? = some .southEast := by
  rw [leftishTokens_def, mem_parenOpens_leftishTokensFrom_iff]
  simp

theorem parenMatchRLTo_replicate_openTok {α β : Type*} (n : ℕ) (a : α) (closes : List β) :
    parenMatchRLTo (List.replicate n (.openTok a) : List (ParenToken α β)) closes =
      ((closes.take n).reverse.map (fun b => (a, b)),
       List.replicate (n - closes.length) a, closes.drop n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, parenMatchRLTo_cons_openTok]; dsimp only
    rw [ih]
    cases hdrop : closes.drop n with
    | nil =>
      have hle : closes.length ≤ n := List.drop_eq_nil_iff.mp hdrop
      have ht1 : closes.take (n + 1) = closes := List.take_of_length_le (by omega)
      have ht2 : closes.take n = closes := List.take_of_length_le hle
      have hsub : n + 1 - closes.length = (n - closes.length) + 1 := by omega
      simp [ht1, ht2, List.drop_eq_nil_of_le (by omega : closes.length ≤ n + 1), hsub,
        List.replicate_succ]
    | cons b rest =>
      have hlt : n < closes.length := by
        by_contra hge; push Not at hge
        rw [List.drop_eq_nil_of_le hge] at hdrop; cases hdrop
      have hdrop_cons := List.drop_eq_getElem_cons hlt
      rw [hdrop] at hdrop_cons
      rcases List.cons.inj hdrop_cons with ⟨hb, hrest⟩
      have htake : closes.take (n + 1) = closes.take n ++ [b] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, hb]; rfl
      have hsub : n + 1 - closes.length = 0 := by omega
      have hsub0 : n - closes.length = 0 := by omega
      simp [htake, ← hrest, hsub, hsub0]

theorem parenMatchRLTo_replicate_closeTok {α β : Type*} (m : ℕ) (b : β) (closes : List β) :
    parenMatchRLTo (List.replicate m (.closeTok b) : List (ParenToken α β)) closes =
      ([], [], List.replicate m b ++ closes) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, parenMatchRLTo_cons_closeTok]
    simp [ih, List.replicate_succ]

/-! ### Part 2: Input Step Trichotomies (Figures 23 and 24) -/

/-- RL part of Figure 23 (`sixsteps.tex`, lines 3036–3058): partitioning
`PTandemStep p` into `(1, -1)`, `(-p, 0)`, and steps with `y > 0` characterizes the variation in
`v` (`rlStep.2.2 - v`) and the reverse transition tags. (When `k = 0`, i.e., step `(0, p)`,
`rlStepTag` is `.t1` or `.t2`.) -/
theorem fig_x_trichotomy_rl {p : ℕ} (hp : 1 ≤ p) (H : List (StackLetter p)) (v : ℕ)
    (a : PTandemStep p) :
    let r := rlStep hp H v a
    let tag := rlStepTag H v a
    (a = .southEast → (r.2.2 : ℤ) - (v : ℤ) = 1 ∧ (tag = .t5 ∨ tag = .t6 ∨ tag = .t7)) ∧
    (a = .up ⟨p, Nat.lt_succ_self p⟩ →
      (r.2.2 : ℤ) - (v : ℤ) = 0 ∧ (tag = .t3 ∨ tag = .t4)) ∧
    (∀ k : Fin (p + 1), a = .up k → k.1 < p →
      (-(p - k.1 : ℤ) ≤ (r.2.2 : ℤ) - (v : ℤ) ∧ (r.2.2 : ℤ) - (v : ℤ) ≤ 0) ∧
      ((k.1 = 0 ∧ (tag = .t1 ∨ tag = .t2)) ∨ (0 < k.1 ∧ (tag = .t3 ∨ tag = .t4)))) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; cases H with
    | nil => simp [rlStepTag_def]
    | cons b H' => by_cases hm : b.m = 0 <;> simp [rlStepTag_def, hm]
  · rintro rfl
    have hne : (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)).1 ≠ 0 := by dsimp; omega
    by_cases hv : v ≤ 0
    · have hv0 : v = 0 := by omega
      subst hv0; simp [rlStepTag_def, hne]
    · simp [rlStepTag_def, hne, hv]
  · rintro k rfl hlt
    by_cases hk0 : k.1 = 0
    · obtain rfl : k = 0 := Fin.ext hk0
      by_cases hv : v ≤ p - 1
      · simp [rlStepTag_def, hv]; omega
      · simp [rlStepTag_def, hv]; omega
    · by_cases hv : v ≤ p - k.1
      · rw [rlStep_up_pos_le hp H v hk0 hv]; dsimp only
        exact ⟨⟨by omega, by omega⟩,
          Or.inr ⟨Nat.pos_of_ne_zero hk0, Or.inl (by simp [rlStepTag_def, hk0, hv])⟩⟩
      · rw [rlStep_up_pos_gt hp H v hk0 hv]; dsimp only
        exact ⟨⟨by omega, by omega⟩,
          Or.inr ⟨Nat.pos_of_ne_zero hk0, Or.inr (by simp [rlStepTag_def, hk0, hv])⟩⟩

/-- Discrepancy witness (`sixsteps.tex`, lines 3044–3045): for `p = 1`, step `(0, 1)` (`.up 0`) has
`y = 1 > 0` ("other long step with $y > 0$"), and its RL transition at `v = 0` is `.t2`, rather
than `.t3` or `.t4`. -/
theorem fig_x_trichotomy_up_zero_t2 :
    let a : PTandemStep 1 := .up 0
    a.toVec.2 = 1 ∧ rlStepTag ([] : List (StackLetter 1)) 0 a = .t2 := by
  decide

/-- Raising part of Figure 23: initial modality and raisability of the step
appended at position `i` (`tr'.word[i]`). -/
theorem fig_x_trichotomy_raising {p : ℕ} (hp : 1 ≤ p) {st tr' : RaisingTrace}
    (a : PTandemStep p) (h : raiseGenPStep p st a = some tr') :
    let r := tr'.word[st.word.length]'(by rw [raiseGenPStep_word_length h]; omega)
    (a = .southEast → r.modality = -1 ∧ r.raisability = 1) ∧
    (a = .up ⟨p, Nat.lt_succ_self p⟩ → 0 < r.modality ∧ r.raisability = 0) ∧
    (∀ k : Fin (p + 1), a = .up k → k.1 < p →
      0 ≤ r.modality ∧ r.raisability = p - k.1 ∧
      (k.1 = 0 → r.modality = 0) ∧ (0 < k.1 → 0 < r.modality)) := by
  have hlen := raiseGenPStep_word_length h
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [raiseGenPStep_southEast, raiseGenPStepSouthEast_def] at h
    cases hfind : findRightmostPred? isRaisableNonnegMod st.word with
    | none => rw [hfind] at h; cases h
    | some idx =>
      have hlt : idx < st.word.length := findRightmostPred?_lt hfind
      rw [hfind] at h; dsimp only at h
      rw [List.getElem?_eq_getElem hlt] at h; dsimp only at h
      split_ifs at h with hm hp'
      · cases h; simp [List.length_set]
      · cases hget : st.word[idx - (st.word[idx]'hlt).modality.toNat]? with
        | none => rw [hget] at h; cases h
        | some proxyStep =>
          rw [hget] at h; cases h; simp [List.length_set]
  · rintro rfl
    have hne : (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)).1 ≠ 0 := by dsimp; omega
    rw [raiseGenPStep_up_pos st hne, raiseGenPStepUpPos_def] at h
    cases hfind : findRightmostK? isRaisableNegMod p st.word with
    | none => rw [hfind] at h; cases h
    | some idxs =>
      cases idxs with
      | nil => rw [hfind] at h; cases h
      | cons idx1 rest =>
        have hlt : idx1 < st.word.length :=
          (findRightmostK?_mem_lt hfind idx1 List.mem_cons_self).1
        rw [hfind] at h; dsimp only at h
        rw [List.getElem?_eq_getElem hlt] at h; cases h
        have hfr : (freezeIndices (st.word.set idx1
            ⟨(st.word[idx1]'hlt).mu + 1, 0, -1⟩) rest).length = st.word.length := by simp
        rw [List.getElem_append_right hfr.le]; simp only [hfr, Nat.sub_self,
          List.getElem_cons_zero]
        exact ⟨by omega, by simp⟩
  · rintro k rfl hlt
    by_cases hk0 : k.1 = 0
    · obtain rfl : k = 0 := Fin.ext hk0
      rw [raiseGenPStep_up_zero] at h; cases h
      simp [List.getElem_append_right]
    · rw [raiseGenPStep_up_pos st hk0, raiseGenPStepUpPos_def] at h
      cases hfind : findRightmostK? isRaisableNegMod k.1 st.word with
      | none => rw [hfind] at h; cases h
      | some idxs =>
        cases idxs with
        | nil => rw [hfind] at h; cases h
        | cons idx1 rest =>
          have hidx1_lt : idx1 < st.word.length :=
            (findRightmostK?_mem_lt hfind idx1 List.mem_cons_self).1
          rw [hfind] at h; dsimp only at h
          rw [List.getElem?_eq_getElem hidx1_lt] at h; cases h
          have hfr : (freezeIndices (st.word.set idx1
              ⟨(st.word[idx1]'hidx1_lt).mu + 1, 0, -1⟩) rest).length = st.word.length := by simp
          rw [List.getElem_append_right hfr.le]; simp only [hfr, Nat.sub_self,
            List.getElem_cons_zero]
          exact ⟨by omega, trivial, fun hc => absurd hc hk0, fun _ => by omega⟩

/-- RL and raising properties of Figure 24 (`sixsteps.tex`, lines 3060–3081):
partitioning `PTandemStep p` into `(1, -1)`, `(0, p)`, and steps with `x < 0` characterizes the
RL effect on `H` and reverse transition tags. -/
theorem fig_y_trichotomy {p : ℕ} (hp : 1 ≤ p) (H : List (StackLetter p)) (v : ℕ)
    (a : PTandemStep p) :
    let r := rlStep hp H v a
    let tag := rlStepTag H v a
    (a = .southEast →
      (tag = .t6 ∧ ∃ b H', H = b :: H' ∧ b.m ≠ 0 ∧
        r.2.1 = ⟨b.l, b.m - 1, by have := b.sum_lt; omega⟩ :: H') ∨
      (tag = .t5 ∧ ∃ b H', H = b :: H' ∧ b.m = 0 ∧ r.2.1 = H') ∨
      (tag = .t7 ∧ H = [] ∧ r.2.1 = [])) ∧
    (a = .up 0 → r.2.1 = H ∧ (tag = .t1 ∨ tag = .t2)) ∧
    (∀ k : Fin (p + 1), a = .up k → 0 < k.1 →
      (∃ b : StackLetter p, b.m = k.1 - 1 ∧ r.2.1 = b :: H) ∧ (tag = .t3 ∨ tag = .t4)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; cases H with
    | nil => exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    | cons b H' =>
      by_cases hm : b.m = 0
      · exact Or.inr (Or.inl ⟨by simp [rlStepTag_def, hm], b, H', rfl, hm, by simp [hm]⟩)
      · exact Or.inl ⟨by simp [rlStepTag_def, hm], b, H', rfl, hm, by
          simp only [rlStep_southEast_cons_pos hp b H' v hm]⟩
  · rintro rfl
    by_cases hv : v ≤ p - 1
    · exact ⟨by simp [hv], Or.inr (by simp [rlStepTag_def, hv])⟩
    · exact ⟨by simp [hv], Or.inl (by simp [rlStepTag_def, hv])⟩
  · rintro k rfl hk
    have hne : k.1 ≠ 0 := by omega
    by_cases hv : v ≤ p - k.1
    · refine ⟨⟨⟨v, k.1 - 1, by have := k.isLt; omega⟩, rfl, by simp [hne, hv]⟩,
        Or.inl (by simp [rlStepTag_def, hne, hv])⟩
    · refine ⟨⟨⟨p - k.1, k.1 - 1, by have := k.isLt; omega⟩, rfl, by simp [hne, hv]⟩,
        Or.inr (by simp [rlStepTag_def, hne, hv])⟩

theorem fig_y_trichotomy_raising {p : ℕ} {st tr' : RaisingTrace}
    (a : PTandemStep p) (h : raiseGenPStep p st a = some tr') :
    let r := tr'.word[st.word.length]'(by rw [raiseGenPStep_word_length h]; omega)
    (a = .southEast → r.modality = -1) ∧
    (a = .up 0 → r.modality = 0) ∧
    (∀ k : Fin (p + 1), a = .up k → 0 < k.1 → 0 < r.modality) := by
  have hlen := raiseGenPStep_word_length h
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [raiseGenPStep_southEast, raiseGenPStepSouthEast_def] at h
    cases hfind : findRightmostPred? isRaisableNonnegMod st.word with
    | none => rw [hfind] at h; cases h
    | some idx =>
      have hlt : idx < st.word.length := findRightmostPred?_lt hfind
      rw [hfind] at h; dsimp only at h
      rw [List.getElem?_eq_getElem hlt] at h; dsimp only at h
      split_ifs at h with hm hp'
      · cases h; simp [List.length_set]
      · cases hget : st.word[idx - (st.word[idx]'hlt).modality.toNat]? with
        | none => rw [hget] at h; cases h
        | some proxyStep =>
          rw [hget] at h; cases h; simp [List.length_set]
  · rintro rfl; rw [raiseGenPStep_up_zero] at h; cases h
    simp [List.getElem_append_right]
  · rintro k rfl hk
    have hne : k.1 ≠ 0 := by omega
    rw [raiseGenPStep_up_pos st hne, raiseGenPStepUpPos_def] at h
    cases hfind : findRightmostK? isRaisableNegMod k.1 st.word with
    | none => rw [hfind] at h; cases h
    | some idxs =>
      cases idxs with
      | nil => rw [hfind] at h; cases h
      | cons idx1 rest =>
        have hlt : idx1 < st.word.length :=
          (findRightmostK?_mem_lt hfind idx1 List.mem_cons_self).1
        rw [hfind] at h; dsimp only at h
        rw [List.getElem?_eq_getElem hlt] at h; cases h
        have hfr : (freezeIndices (st.word.set idx1
            ⟨(st.word[idx1]'hlt).mu + 1, 0, -1⟩) rest).length = st.word.length := by simp
        rw [List.getElem_append_right hfr.le]; simp only [hfr, Nat.sub_self,
          List.getElem_cons_zero]
        omega

end Papers.arxiv_1810_04117
