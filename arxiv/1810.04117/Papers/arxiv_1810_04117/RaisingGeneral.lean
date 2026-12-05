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

public import Papers.arxiv_1810_04117.Parameters

/-!
# General-$p$ Raising Algorithm, Parenthesis Matching, and Augmented RL Transducer
(`arXiv:1810.04117`, Section 6.4)

Formalizes three core components for the general-$p$ raising equivalence:

1. **Shared LIFO parenthesis matching engine**: `ParenToken`, prefix balance
   (`IsParenBalancedPrefix`), left-to-right matcher (`parenMatchLRAux`, `parenMatchLR`,
   `parenUnmatchedLR`), right-to-left matcher (`parenMatchRLAux`, `parenMatchRL`,
   `parenUnmatchedRL`, `parenLeftoverClosesRL`), and equivalence theorems
   (`parenMatchRLAux_closes_nil_of_balanced`, `parenMatchLR_perm_parenMatchRL`).
2. **General-$p$ raising algorithm (Figure 20)**: `RaisableStep`, `RaisingTrace`,
   `findRightmostPred?`, `findRightmostK?`, `raiseGenPStep`, `raiseGenPRun`, and `raiseGenP`,
   together with trace/length APIs and Example 3 / Example 9 (`ex5_raiseGenP_eq` and intermediate
   rows of Figure 21).
3. **Augmented RL transducer with stack $V$ and stack-$H$ origins**: `AugRlState`, `augRlStep`,
   `augRlRun`, exact projection equivalence `augRlRun_eq_rlRunTo`, and verification of the
   stack-$V$ trace of Figure 11 (`ex5_augRl_vStack_trace`).

## Source correspondence

- `sixsteps.tex`:
  - Figure 11 (lines 1700–1743): `ex5_augRl_vStack_trace`.
  - Section 6.4 (lines 2774–3268):
    - Figures 20–21 (lines 2801–2928): `RaisableStep`, `RaisingTrace`, `raiseGenPStep`,
      `raiseGenPRun`, `raiseGenP`, `ex5_raiseGenP_eq`.
    - Augmented RL transducer (lines 3083–3113): `AugRlState`, `augRlStep`, `augRlRun`,
      `augRlRun_eq_rlRunTo`.
    - Parenthesis matching engine for Lemmas 11 and 12 (lines 3115–3268): `ParenToken`,
      `IsParenBalancedPrefix`, `parenMatchLR`, `parenMatchRL`, `parenMatchLR_perm_parenMatchRL`.
-/

@[expose] public section

namespace Papers.arxiv_1810_04117

/-! ### Part 1: Shared LIFO Parenthesis Matching Engine -/

/-- Token in a tagged parenthesis string, carrying an opening label `a : α` or closing `b : β`. -/
inductive ParenToken (α β : Type*) | openTok (a : α) | closeTok (b : β) deriving DecidableEq, Repr

namespace ParenToken

/-- Predicate identifying an opening token `.openTok a`. -/
def isOpen {α β : Type*} : ParenToken α β → Bool | .openTok _ => true | .closeTok _ => false
/-- Predicate identifying a closing token `.closeTok b`. -/
def isClose {α β : Type*} : ParenToken α β → Bool | .openTok _ => false | .closeTok _ => true

@[simp, grind =] theorem isOpen_openTok {α β : Type*} (a : α) :
    (openTok a : ParenToken α β).isOpen = true := rfl
@[simp, grind =] theorem isOpen_closeTok {α β : Type*} (b : β) :
    (closeTok b : ParenToken α β).isOpen = false := rfl
@[simp, grind =] theorem isClose_openTok {α β : Type*} (a : α) :
    (openTok a : ParenToken α β).isClose = false := rfl
@[simp, grind =] theorem isClose_closeTok {α β : Type*} (b : β) :
    (closeTok b : ParenToken α β).isClose = true := rfl
theorem isClose_eq_not_isOpen {α β : Type*} (x : ParenToken α β) :
    x.isClose = !x.isOpen := by cases x <;> rfl

end ParenToken

/-- Opening labels of a token list in order of appearance. -/
def parenOpens {α β : Type*} (s : List (ParenToken α β)) : List α :=
  s.filterMap fun | .openTok a => some a | .closeTok _ => none

@[simp] theorem parenOpens_nil {α β : Type*} : parenOpens ([] : List (ParenToken α β)) = [] := rfl
@[simp] theorem parenOpens_cons_openTok {α β : Type*} (a : α) (s : List (ParenToken α β)) :
    parenOpens (.openTok a :: s) = a :: parenOpens s := rfl
@[simp] theorem parenOpens_cons_closeTok {α β : Type*} (b : β) (s : List (ParenToken α β)) :
    parenOpens (.closeTok b :: s) = parenOpens s := rfl

/-- Prefix balance: every prefix of `s` has at least as many opening as closing tokens. -/
def IsParenBalancedPrefix {α β : Type*} (s : List (ParenToken α β)) : Prop :=
  ∀ p, p <+: s → p.countP ParenToken.isClose ≤ p.countP ParenToken.isOpen

theorem isParenBalancedPrefix_iff {α β : Type*} (s : List (ParenToken α β)) :
    IsParenBalancedPrefix s ↔
      ∀ p, p <+: s → p.countP ParenToken.isClose ≤ p.countP ParenToken.isOpen := Iff.rfl

@[simp] theorem isParenBalancedPrefix_nil {α β : Type*} :
    IsParenBalancedPrefix ([] : List (ParenToken α β)) := by
  intro p hp; obtain rfl := List.prefix_nil.mp hp; simp

theorem isParenBalancedPrefix_of_forall_isOpen {α β : Type*} {s : List (ParenToken α β)}
    (hs : ∀ x ∈ s, x.isOpen = true) : IsParenBalancedPrefix s := by
  intro p hp
  have hz : p.countP ParenToken.isClose = 0 :=
    List.countP_eq_zero.mpr fun x hx => by have := hs x (hp.subset hx); cases x <;> simp_all
  omega

/-- Removing an adjacent matched pair `[.openTok a, .closeTok b]` preserves
`IsParenBalancedPrefix`. -/
theorem isParenBalancedPrefix_drop_pair {α β : Type*} (u v : List (ParenToken α β))
    (a : α) (b : β) (h : IsParenBalancedPrefix (u ++ [.openTok a, .closeTok b] ++ v)) :
    IsParenBalancedPrefix (u ++ v) := by
  intro p hp; rw [List.prefix_iff_eq_take.mp hp]
  rcases le_or_gt p.length u.length with hle | _
  · rw [List.take_append_of_le_length hle]
    exact h _ (List.IsPrefix.trans (List.take_prefix _ _)
      ⟨[.openTok a, .closeTok b] ++ v, by simp [List.append_assoc]⟩)
  · rw [List.take_append, List.take_of_length_le (by omega)]
    have hpref : u ++ [.openTok a, .closeTok b] ++ v.take (p.length - u.length) <+:
        u ++ [.openTok a, .closeTok b] ++ v :=
      ⟨v.drop (p.length - u.length), by simp [List.append_assoc]⟩
    have hbal := h _ hpref
    simp only [List.countP_append, List.countP_cons, List.countP_nil,
      ParenToken.isClose_openTok, ParenToken.isClose_closeTok,
      ParenToken.isOpen_openTok, ParenToken.isOpen_closeTok,
      Bool.false_eq_true, ↓reduceIte] at hbal ⊢
    omega

/-- Left-to-right LIFO parenthesis matcher with an explicit stack of open tags. -/
def parenMatchLRAux {α β : Type*} (s : List (ParenToken α β)) (stk : List α) :
    List (α × β) × List α :=
  match s, stk with
  | [], stk => ([], stk)
  | .openTok a :: s, stk => parenMatchLRAux s (a :: stk)
  | .closeTok _ :: s, [] => parenMatchLRAux s []
  | .closeTok b :: s, a :: stk => ((a, b) :: (parenMatchLRAux s stk).1, (parenMatchLRAux s stk).2)

theorem parenMatchLRAux_def {α β : Type*} (s : List (ParenToken α β)) (stk : List α) :
    parenMatchLRAux s stk = match s, stk with
      | [], stk => ([], stk) | .openTok a :: s, stk => parenMatchLRAux s (a :: stk)
      | .closeTok _ :: s, [] => parenMatchLRAux s []
      | .closeTok b :: s, a :: stk =>
        ((a, b) :: (parenMatchLRAux s stk).1, (parenMatchLRAux s stk).2) := by
  cases s with | nil => rfl | cons x _ => cases x <;> cases stk <;> rfl

@[simp, grind =] theorem parenMatchLRAux_nil {α β : Type*} (stk : List α) :
    parenMatchLRAux ([] : List (ParenToken α β)) stk = ([], stk) := rfl
@[simp, grind =] theorem parenMatchLRAux_cons_openTok {α β : Type*} (a : α)
    (s : List (ParenToken α β)) (stk : List α) :
    parenMatchLRAux (.openTok a :: s) stk = parenMatchLRAux s (a :: stk) := rfl
@[simp, grind =] theorem parenMatchLRAux_cons_closeTok_nil {α β : Type*} (b : β)
    (s : List (ParenToken α β)) :
    parenMatchLRAux (.closeTok b :: s) [] = parenMatchLRAux s [] := rfl
@[simp, grind =] theorem parenMatchLRAux_cons_closeTok_cons {α β : Type*} (b : β)
    (s : List (ParenToken α β)) (a : α) (stk : List α) :
    parenMatchLRAux (.closeTok b :: s) (a :: stk) =
      ((a, b) :: (parenMatchLRAux s stk).1, (parenMatchLRAux s stk).2) := rfl

@[simp] theorem parenMatchLRAux_append {α β : Type*} (s₁ s₂ : List (ParenToken α β))
    (stk : List α) :
    parenMatchLRAux (s₁ ++ s₂) stk =
      let r₁ := parenMatchLRAux s₁ stk; let r₂ := parenMatchLRAux s₂ r₁.2
      (r₁.1 ++ r₂.1, r₂.2) := by
  induction s₁ generalizing stk with
  | nil => simp
  | cons x _ ih => cases x with | openTok _ => simp [ih] | closeTok _ => cases stk <;> simp [ih]

/-- Matched pairs produced by scanning `s` left-to-right from an empty open stack. -/
def parenMatchLR {α β : Type*} (s : List (ParenToken α β)) : List (α × β) :=
  (parenMatchLRAux s []).1
/-- Unmatched opening tags remaining after scanning `s` left-to-right. -/
def parenUnmatchedLR {α β : Type*} (s : List (ParenToken α β)) : List α :=
  (parenMatchLRAux s []).2

theorem parenMatchLR_def {α β : Type*} (s : List (ParenToken α β)) :
    parenMatchLR s = (parenMatchLRAux s []).1 := rfl
theorem parenUnmatchedLR_def {α β : Type*} (s : List (ParenToken α β)) :
    parenUnmatchedLR s = (parenMatchLRAux s []).2 := rfl
@[simp] theorem parenMatchLR_nil {α β : Type*} :
    parenMatchLR ([] : List (ParenToken α β)) = [] := rfl
@[simp] theorem parenUnmatchedLR_nil {α β : Type*} :
    parenUnmatchedLR ([] : List (ParenToken α β)) = [] := rfl

theorem parenMatchLRAux_of_forall_isOpen {α β : Type*} {u : List (ParenToken α β)}
    (hu : ∀ x ∈ u, x.isOpen = true) (stk : List α) :
    parenMatchLRAux u stk = ([], (parenOpens u).reverse ++ stk) := by
  induction u generalizing stk with
  | nil => simp
  | cons x u ih =>
    have hx := hu x List.mem_cons_self
    have hu' : ∀ y ∈ u, y.isOpen = true := fun y hy => hu y (List.mem_cons_of_mem x hy)
    cases x with | openTok a => simp [ih hu' (a :: stk)] | closeTok _ => simp at hx

/-- Right-to-left LIFO parenthesis matcher starting with pending closing tags `closes`. -/
def parenMatchRLTo {α β : Type*} (s : List (ParenToken α β)) (closes : List β) :
    List (α × β) × List α × List β :=
  match s with
  | [] => ([], [], closes)
  | .closeTok b :: s =>
    ((parenMatchRLTo s closes).1, (parenMatchRLTo s closes).2.1, b :: (parenMatchRLTo s closes).2.2)
  | .openTok a :: s => match (parenMatchRLTo s closes).2.2 with
    | [] => ((parenMatchRLTo s closes).1, a :: (parenMatchRLTo s closes).2.1, [])
    | b :: stk => ((a, b) :: (parenMatchRLTo s closes).1, (parenMatchRLTo s closes).2.1, stk)

/-- Right-to-left LIFO parenthesis matcher (structural recursion right-to-left). -/
def parenMatchRLAux {α β : Type*} (s : List (ParenToken α β)) :
    List (α × β) × List α × List β :=
  match s with
  | [] => ([], [], [])
  | .closeTok b :: s =>
    ((parenMatchRLAux s).1, (parenMatchRLAux s).2.1, b :: (parenMatchRLAux s).2.2)
  | .openTok a :: s => match (parenMatchRLAux s).2.2 with
    | [] => ((parenMatchRLAux s).1, a :: (parenMatchRLAux s).2.1, [])
    | b :: stk => ((a, b) :: (parenMatchRLAux s).1, (parenMatchRLAux s).2.1, stk)

theorem parenMatchRLAux_def {α β : Type*} (s : List (ParenToken α β)) :
    parenMatchRLAux s = match s with
      | [] => ([], [], [])
      | .closeTok b :: s =>
        ((parenMatchRLAux s).1, (parenMatchRLAux s).2.1, b :: (parenMatchRLAux s).2.2)
      | .openTok a :: s => match (parenMatchRLAux s).2.2 with
        | [] => ((parenMatchRLAux s).1, a :: (parenMatchRLAux s).2.1, [])
        | b :: stk => ((a, b) :: (parenMatchRLAux s).1, (parenMatchRLAux s).2.1, stk) := by
  cases s with | nil => rfl | cons x _ => cases x <;> rfl

@[simp, grind =] theorem parenMatchRLTo_nil {α β : Type*} (closes : List β) :
    parenMatchRLTo ([] : List (ParenToken α β)) closes = ([], [], closes) := rfl
@[simp, grind =] theorem parenMatchRLTo_cons_closeTok {α β : Type*} (b : β)
    (s : List (ParenToken α β)) (closes : List β) :
    parenMatchRLTo (.closeTok b :: s) closes =
      let r := parenMatchRLTo s closes; (r.1, r.2.1, b :: r.2.2) := rfl
@[simp, grind =] theorem parenMatchRLTo_cons_openTok {α β : Type*} (a : α)
    (s : List (ParenToken α β)) (closes : List β) :
    parenMatchRLTo (.openTok a :: s) closes = let r := parenMatchRLTo s closes
      match r.2.2 with | [] => (r.1, a :: r.2.1, []) | b :: stk => ((a, b) :: r.1, r.2.1, stk) :=
  rfl
@[simp, grind =] theorem parenMatchRLAux_nil {α β : Type*} :
    parenMatchRLAux ([] : List (ParenToken α β)) = ([], [], []) := rfl
@[simp, grind =] theorem parenMatchRLAux_cons_closeTok {α β : Type*} (b : β)
    (s : List (ParenToken α β)) :
    parenMatchRLAux (.closeTok b :: s) =
      let r := parenMatchRLAux s; (r.1, r.2.1, b :: r.2.2) := rfl
@[simp, grind =] theorem parenMatchRLAux_cons_openTok {α β : Type*} (a : α)
    (s : List (ParenToken α β)) :
    parenMatchRLAux (.openTok a :: s) = let r := parenMatchRLAux s
      match r.2.2 with | [] => (r.1, a :: r.2.1, []) | b :: stk => ((a, b) :: r.1, r.2.1, stk) :=
  rfl

theorem parenMatchRLAux_eq_parenMatchRLTo {α β : Type*} (s : List (ParenToken α β)) :
    parenMatchRLAux s = parenMatchRLTo s [] := by
  induction s with | nil => rfl | cons x _ ih => cases x <;> simp [ih]

@[simp] theorem parenMatchRLTo_append {α β : Type*} (s₁ s₂ : List (ParenToken α β))
    (closes : List β) :
    parenMatchRLTo (s₁ ++ s₂) closes =
      let r₂ := parenMatchRLTo s₂ closes; let r₁ := parenMatchRLTo s₁ r₂.2.2
      (r₁.1 ++ r₂.1, r₁.2.1 ++ r₂.2.1, r₁.2.2) := by
  induction s₁ with
  | nil => simp
  | cons x s₁ ih =>
    cases x with
    | closeTok _ => simp [ih]
    | openTok _ =>
      simp only [List.cons_append, parenMatchRLTo_cons_openTok, ih]
      cases (parenMatchRLTo s₁ (parenMatchRLTo s₂ closes).2.2).2.2 <;> simp

@[simp] theorem parenMatchRLAux_append {α β : Type*} (s₁ s₂ : List (ParenToken α β)) :
    parenMatchRLAux (s₁ ++ s₂) =
      let r₂ := parenMatchRLAux s₂; let r₁ := parenMatchRLTo s₁ r₂.2.2
      (r₁.1 ++ r₂.1, r₁.2.1 ++ r₂.2.1, r₁.2.2) := by
  simp only [parenMatchRLAux_eq_parenMatchRLTo, parenMatchRLTo_append]

theorem parenMatchRLAux_append_of_closes_nil {α β : Type*} {s₁ s₂ : List (ParenToken α β)}
    (h : (parenMatchRLAux s₂).2.2 = []) :
    parenMatchRLAux (s₁ ++ s₂) =
      let r₂ := parenMatchRLAux s₂; let r₁ := parenMatchRLAux s₁
      (r₁.1 ++ r₂.1, r₁.2.1 ++ r₂.2.1, r₁.2.2) := by
  rw [parenMatchRLAux_append]; dsimp only; rw [h, ← parenMatchRLAux_eq_parenMatchRLTo]

/-- Matched pairs produced by scanning `s` right-to-left. -/
def parenMatchRL {α β : Type*} (s : List (ParenToken α β)) : List (α × β) := (parenMatchRLAux s).1
/-- Unmatched opening tags produced by scanning `s` right-to-left. -/
def parenUnmatchedRL {α β : Type*} (s : List (ParenToken α β)) : List α := (parenMatchRLAux s).2.1
/-- Leftover closing tags remaining after scanning `s` right-to-left. -/
def parenLeftoverClosesRL {α β : Type*} (s : List (ParenToken α β)) : List β :=
  (parenMatchRLAux s).2.2

theorem parenMatchRL_def {α β : Type*} (s : List (ParenToken α β)) :
    parenMatchRL s = (parenMatchRLAux s).1 := rfl
theorem parenUnmatchedRL_def {α β : Type*} (s : List (ParenToken α β)) :
    parenUnmatchedRL s = (parenMatchRLAux s).2.1 := rfl
theorem parenLeftoverClosesRL_def {α β : Type*} (s : List (ParenToken α β)) :
    parenLeftoverClosesRL s = (parenMatchRLAux s).2.2 := rfl
@[simp] theorem parenMatchRL_nil {α β : Type*} :
    parenMatchRL ([] : List (ParenToken α β)) = [] := rfl
@[simp] theorem parenUnmatchedRL_nil {α β : Type*} :
    parenUnmatchedRL ([] : List (ParenToken α β)) = [] := rfl
@[simp] theorem parenLeftoverClosesRL_nil {α β : Type*} :
    parenLeftoverClosesRL ([] : List (ParenToken α β)) = [] := rfl

theorem parenMatchRLAux_of_forall_isOpen {α β : Type*} {u : List (ParenToken α β)}
    (hu : ∀ x ∈ u, x.isOpen = true) : parenMatchRLAux u = ([], parenOpens u, []) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    have hx := hu x List.mem_cons_self
    have hu' : ∀ y ∈ u, y.isOpen = true := fun y hy => hu y (List.mem_cons_of_mem x hy)
    cases x with | openTok _ => simp [ih hu'] | closeTok _ => simp at hx

private lemma split_first_close_of_balanced {α β : Type*} {s : List (ParenToken α β)}
    (hbal : IsParenBalancedPrefix s) (hnot : ¬ ∀ x ∈ s, x.isOpen = true) :
    ∃ u a b v, s = u ++ [.openTok a, .closeTok b] ++ v ∧ ∀ x ∈ u, x.isOpen = true := by
  have hsplit : ∀ t : List (ParenToken α β), (¬ ∀ x ∈ t, x.isOpen = true) →
      ∃ u₀ b v, t = u₀ ++ [.closeTok b] ++ v ∧ ∀ x ∈ u₀, x.isOpen = true := by
    intro t ht; induction t with
    | nil => simp at ht
    | cons x t ih =>
      cases x with
      | closeTok b => exact ⟨[], b, t, rfl, by simp⟩
      | openTok a =>
        have ht' : ¬ ∀ y ∈ t, y.isOpen = true := fun hall =>
          ht fun y hy => by rcases List.mem_cons.mp hy with rfl | hy' <;> [rfl; exact hall y hy']
        obtain ⟨u₀, b, v, hs, hu₀⟩ := ih ht'
        exact ⟨.openTok a :: u₀, b, v, by simp [hs], fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy' <;> [rfl; exact hu₀ y hy']⟩
  obtain ⟨u₀, b, v, rfl, hu₀⟩ := hsplit s hnot
  have hne : u₀ ≠ [] := fun h0 => by subst h0; have := hbal [.closeTok b] (by simp); simp at this
  have hopen := hu₀ _ (List.getLast_mem hne)
  cases htok : u₀.getLast hne with
  | closeTok _ => simp [htok] at hopen
  | openTok a =>
    have hdrop : u₀.dropLast ++ [.openTok a] = u₀ := htok ▸ List.dropLast_append_getLast hne
    refine ⟨u₀.dropLast, a, b, v, ?_, fun x hx => hu₀ x (List.dropLast_subset u₀ hx)⟩
    rw [← hdrop]; simp [List.append_assoc]

private lemma parenMatch_lr_rl_of_balanced {α β : Type*} :
    ∀ n (s : List (ParenToken α β)), s.length ≤ n → IsParenBalancedPrefix s →
      parenLeftoverClosesRL s = [] ∧
      (parenMatchLR s).Perm (parenMatchRL s) ∧ (parenUnmatchedLR s).Perm (parenUnmatchedRL s)
  | 0, s, hlen, _ => by obtain rfl : s = [] := List.eq_nil_of_length_eq_zero (by omega); simp
  | n + 1, s, hlen, hbal => by
    by_cases hall : ∀ x ∈ s, x.isOpen = true
    · have hlr := parenMatchLRAux_of_forall_isOpen hall []
      have hrl := parenMatchRLAux_of_forall_isOpen hall
      refine ⟨by simp [parenLeftoverClosesRL, hrl],
        by simp [parenMatchLR, parenMatchRL, hlr, hrl], ?_⟩
      simp only [parenUnmatchedLR, parenUnmatchedRL, hlr, hrl, List.append_nil]
      exact List.reverse_perm (parenOpens s)
    · obtain ⟨u, a, b, v, rfl, hu⟩ := split_first_close_of_balanced hbal hall
      obtain ⟨ih_c, ih_m, ih_u⟩ := parenMatch_lr_rl_of_balanced n (u ++ v)
        (by simp at hlen ⊢; omega) (isParenBalancedPrefix_drop_pair u v a b hbal)
      have hlr_u := parenMatchLRAux_of_forall_isOpen hu []
      have hlr_s : parenMatchLRAux (u ++ [.openTok a, .closeTok b] ++ v) [] =
          let rv := parenMatchLRAux v (parenOpens u).reverse; ((a, b) :: rv.1, rv.2) := by
        rw [List.append_assoc, parenMatchLRAux_append, hlr_u]; simp
      have hlr_uv : parenMatchLRAux (u ++ v) [] = parenMatchLRAux v (parenOpens u).reverse := by
        rw [parenMatchLRAux_append, hlr_u]; simp
      have hrl_s : parenMatchRLAux (u ++ [.openTok a, .closeTok b] ++ v) =
          let rv := parenMatchRLAux v; let ru := parenMatchRLTo u rv.2.2
          (ru.1 ++ (a, b) :: rv.1, ru.2.1 ++ rv.2.1, ru.2.2) := by
        rw [List.append_assoc, parenMatchRLAux_append]; simp
      have hrl_uv : parenMatchRLAux (u ++ v) =
          let rv := parenMatchRLAux v; let ru := parenMatchRLTo u rv.2.2
          (ru.1 ++ rv.1, ru.2.1 ++ rv.2.1, ru.2.2) := by rw [parenMatchRLAux_append]
      refine ⟨?_, ?_, ?_⟩
      · simp only [parenLeftoverClosesRL] at ih_c ⊢; rw [hrl_s]; rw [hrl_uv] at ih_c; exact ih_c
      · simp only [parenMatchLR, parenMatchRL] at ih_m ⊢
        rw [hlr_s, hrl_s]; dsimp only; rw [hlr_uv, hrl_uv] at ih_m; dsimp only at ih_m
        exact (ih_m.cons (a, b)).trans List.perm_middle.symm
      · simp only [parenUnmatchedLR, parenUnmatchedRL] at ih_u ⊢
        rw [hlr_s, hrl_s]; dsimp only; rw [hlr_uv, hrl_uv] at ih_u; exact ih_u

/-- Under `IsParenBalancedPrefix s`, the right-to-left matcher leaves no unmatched closing tags. -/
theorem parenMatchRLAux_closes_nil_of_balanced {α β : Type*} {s : List (ParenToken α β)}
    (hbal : IsParenBalancedPrefix s) : parenLeftoverClosesRL s = [] :=
  (parenMatch_lr_rl_of_balanced s.length s le_rfl hbal).1

/-- Under `IsParenBalancedPrefix s`, the left-to-right and right-to-left LIFO matchers produce
the same multiset of matched pairs and the same multiset of unmatched opening tags. -/
theorem parenMatchLR_perm_parenMatchRL {α β : Type*} {s : List (ParenToken α β)}
    (hbal : IsParenBalancedPrefix s) :
    (parenMatchLR s).Perm (parenMatchRL s) ∧ (parenUnmatchedLR s).Perm (parenUnmatchedRL s) :=
  let h := parenMatch_lr_rl_of_balanced s.length s le_rfl hbal; ⟨h.2.1, h.2.2⟩

theorem parenMatchRL_length_add_closes {α β : Type*} (s : List (ParenToken α β)) :
    (parenMatchRL s).length + (parenLeftoverClosesRL s).length = s.countP ParenToken.isClose := by
  induction s with
  | nil => simp
  | cons x s ih =>
    cases x with
    | closeTok _ =>
      simp only [parenMatchRL_def, parenLeftoverClosesRL_def, parenMatchRLAux_cons_closeTok,
        List.length_cons, List.countP_cons, ParenToken.isClose_closeTok, ↓reduceIte] at ih ⊢
      omega
    | openTok _ =>
      simp only [parenMatchRL_def, parenLeftoverClosesRL_def, parenMatchRLAux_cons_openTok,
        List.countP_cons, ParenToken.isClose_openTok, Bool.false_eq_true, ↓reduceIte,
        add_zero] at ih ⊢
      cases h : (parenMatchRLAux s).2.2 with
      | nil => simpa [h] using ih
      | cons b stk => rw [h] at ih; simp only [List.length_cons] at ih ⊢; omega

theorem parenMatchLR_length_of_balanced {α β : Type*} {s : List (ParenToken α β)}
    (hbal : IsParenBalancedPrefix s) : (parenMatchLR s).length = s.countP ParenToken.isClose := by
  have h1 := (parenMatchLR_perm_parenMatchRL hbal).1.length_eq
  have h2 := parenMatchRL_length_add_closes s
  rw [parenMatchRLAux_closes_nil_of_balanced hbal, List.length_nil, add_zero] at h2; omega

/-! ### Part 2: General-$p$ Raising Algorithm (Figure 20) -/

/-- Augmented letter $\langle \mu, j, t \rangle$ used during the general-$p$ raising algorithm. -/
@[ext]
structure RaisableStep : Type where
  /-- Current nominal Łukasiewicz displacement $\mu \in \mathbb{Z}$. -/
  mu : ℤ
  /-- Remaining number of times this step may still be raised. -/
  raisability : ℕ
  /-- Raising modality: `-1` (by negative-$x$ steps), `0` (direct), or `t ≥ 1` (proxy offset). -/
  modality : ℤ
  deriving DecidableEq, Repr

/-- Execution state of the general-$p$ raising algorithm, tracking `word`, `raisedBy`, and
`frozenBy`. -/
@[ext]
structure RaisingTrace : Type where
  /-- Current word of augmented `RaisableStep` entries. -/
  word : List RaisableStep
  /-- Log of `(targetPos, raiserPos)` raising events (`step -1` and `ℓ = 1` of `step m`). -/
  raisedBy : List (ℕ × ℕ)
  /-- Log of `(frozenPos, freezerPos)` freezing events (`2 ≤ ℓ ≤ m` of `step m`). -/
  frozenBy : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Empty initial trace of the general-$p$ raising algorithm. -/
def RaisingTrace.empty : RaisingTrace := ⟨[], [], []⟩
theorem RaisingTrace.empty_def : RaisingTrace.empty = ⟨[], [], []⟩ := rfl
@[simp] theorem RaisingTrace.empty_word : RaisingTrace.empty.word = [] := rfl
@[simp] theorem RaisingTrace.empty_raisedBy : RaisingTrace.empty.raisedBy = [] := rfl
@[simp] theorem RaisingTrace.empty_frozenBy : RaisingTrace.empty.frozenBy = [] := rfl
/-- Predicate selecting steps raisable by `(1, -1)` (`raisability > 0 ∧ modality ≥ 0`). -/
def isRaisableNonnegMod (r : RaisableStep) : Bool := decide (0 < r.raisability ∧ 0 ≤ r.modality)
/-- Predicate selecting steps raisable by `(-m, p - m)` (`raisability > 0 ∧ modality = -1`). -/
def isRaisableNegMod (r : RaisableStep) : Bool := decide (0 < r.raisability ∧ r.modality = -1)

@[simp] theorem isRaisableNonnegMod_iff (r : RaisableStep) :
    isRaisableNonnegMod r = true ↔ 0 < r.raisability ∧ 0 ≤ r.modality := by
  simp [isRaisableNonnegMod]
@[simp] theorem isRaisableNegMod_iff (r : RaisableStep) :
    isRaisableNegMod r = true ↔ 0 < r.raisability ∧ r.modality = -1 := by simp [isRaisableNegMod]

/-- Find the rightmost index `idx < xs.length` at which `P xs[idx] = true`. -/
def findRightmostPred? {α : Type*} (P : α → Bool) : List α → Option ℕ
  | [] => none
  | x :: xs =>
    match findRightmostPred? P xs with
    | some idx => some (idx + 1) | none => if P x then some 0 else none

@[simp] theorem findRightmostPred?_nil {α : Type*} (P : α → Bool) :
    findRightmostPred? P [] = none := rfl
@[simp] theorem findRightmostPred?_cons {α : Type*} (P : α → Bool) (x : α) (xs : List α) :
    findRightmostPred? P (x :: xs) = match findRightmostPred? P xs with
      | some idx => some (idx + 1) | none => if P x then some 0 else none := rfl

theorem findRightmostPred?_eq_none_iff {α : Type*} (P : α → Bool) (xs : List α) :
    findRightmostPred? P xs = none ↔ ∀ j (hj : j < xs.length), P xs[j] = false := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [findRightmostPred?_cons]
    cases hr : findRightmostPred? P xs with
    | some _ =>
      simp only [reduceCtorEq, false_iff, not_forall]
      have hne : ¬ ∀ j (hj : j < xs.length), P xs[j] = false := by rw [← ih, hr]; simp
      push Not at hne; rcases hne with ⟨j, hj, hjP⟩
      exact ⟨j + 1, by simpa using Nat.succ_lt_succ hj, by
        simpa using Bool.eq_true_of_not_eq_false hjP⟩
    | none =>
      have hall := ih.mp hr
      by_cases hx : P x = true
      · simp only [hx, ↓reduceIte, reduceCtorEq, false_iff, not_forall]
        exact ⟨0, by simp, by simp [hx]⟩
      · simp only [Bool.not_eq_true] at hx; simp only [hx, Bool.false_eq_true, ↓reduceIte, true_iff]
        intro j hj; cases j with
        | zero => exact hx | succ j => exact hall j (by simpa using Nat.lt_of_succ_lt_succ hj)

theorem findRightmostPred?_eq_some_iff {α : Type*} (P : α → Bool) (xs : List α) (idx : ℕ) :
    findRightmostPred? P xs = some idx ↔
      ∃ h : idx < xs.length, P xs[idx] = true ∧
        ∀ j (hj : j < xs.length), idx < j → P xs[j] = false := by
  induction xs generalizing idx with
  | nil => simp
  | cons x xs ih =>
    simp only [findRightmostPred?_cons]
    cases hr : findRightmostPred? P xs with
    | some k =>
      obtain ⟨hk_lt, hk_P, hk_max⟩ := (ih k).mp hr
      refine ⟨fun heq => ?_, fun ⟨hlt, hP, hmax⟩ => ?_⟩
      · simp only [Option.some.injEq] at heq; subst heq
        refine ⟨by simpa using Nat.succ_lt_succ hk_lt, by simpa using hk_P, fun j hj _ => ?_⟩
        cases j with
        | zero => omega
        | succ j => exact hk_max j (by simpa using Nat.lt_of_succ_lt_succ hj) (by omega)
      · cases idx with
        | zero =>
          have hf := hmax (k + 1) (by simpa using Nat.succ_lt_succ hk_lt) (by omega)
          simp only [List.getElem_cons_succ] at hf; rw [hk_P] at hf; cases hf
        | succ m =>
          have hm := (ih m).mpr ⟨by simpa using Nat.lt_of_succ_lt_succ hlt, by simpa using hP,
            fun j hj _ => hmax (j + 1) (by simpa using Nat.succ_lt_succ hj) (by omega)⟩
          rw [hr] at hm; simp only [Option.some.injEq] at hm; simp [hm]
    | none =>
      have hnone := (findRightmostPred?_eq_none_iff P xs).mp hr
      by_cases hx : P x = true
      · simp only [hx, ↓reduceIte, Option.some.injEq]
        refine ⟨?_, fun ⟨hlt, hP, _⟩ => ?_⟩
        · rintro rfl; refine ⟨by simp, by simpa using hx, fun j hj _ => ?_⟩
          cases j with
          | zero => omega
          | succ j => exact hnone j (by simpa using Nat.lt_of_succ_lt_succ hj)
        · cases idx with
          | zero => rfl
          | succ m =>
            have hf := hnone m (by simpa using Nat.lt_of_succ_lt_succ hlt)
            simp only [List.getElem_cons_succ] at hP; rw [hP] at hf; cases hf
      · simp only [Bool.not_eq_true] at hx
        simp only [hx, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨hlt, hP, _⟩; cases idx with
        | zero => simp [hx] at hP
        | succ m =>
          have hf := hnone m (by simpa using Nat.lt_of_succ_lt_succ hlt)
          simp only [List.getElem_cons_succ] at hP; rw [hP] at hf; cases hf

theorem findRightmostPred?_lt {α : Type*} {P : α → Bool} {xs : List α} {idx : ℕ}
    (h : findRightmostPred? P xs = some idx) : idx < xs.length :=
  ((findRightmostPred?_eq_some_iff P xs idx).mp h).1

theorem findRightmostPred?_split {α : Type*} {P : α → Bool} {xs : List α} {idx : ℕ}
    (h : findRightmostPred? P xs = some idx) :
    ∃ hlt : idx < xs.length, xs = xs.take idx ++ [xs[idx]] ++ xs.drop (idx + 1) ∧
      P xs[idx] = true ∧ ∀ y ∈ xs.drop (idx + 1), P y = false := by
  obtain ⟨hlt, hP, hmax⟩ := (findRightmostPred?_eq_some_iff P xs idx).mp h
  refine ⟨hlt, ?_, hP, fun y hy => ?_⟩
  · rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hlt,
      List.take_append_drop]
  · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hy
    simp only [List.length_drop, List.getElem_drop] at hm ⊢
    exact hmax (idx + 1 + m) (by omega) (by omega)

/-- Find the `k` rightmost indices `idx₁ < ... < idx_k` in `xs` satisfying `P`. -/
def findRightmostK? {α : Type*} (P : α → Bool) : ℕ → List α → Option (List ℕ)
  | 0, _ => some []
  | k + 1, xs => match findRightmostPred? P xs with
    | none => none | some idx => (findRightmostK? P k (xs.take idx)).map (· ++ [idx])

@[simp] theorem findRightmostK?_zero {α : Type*} (P : α → Bool) (xs : List α) :
    findRightmostK? P 0 xs = some [] := rfl
@[simp] theorem findRightmostK?_succ {α : Type*} (P : α → Bool) (k : ℕ) (xs : List α) :
    findRightmostK? P (k + 1) xs = match findRightmostPred? P xs with
      | none => none | some idx => (findRightmostK? P k (xs.take idx)).map (· ++ [idx]) := rfl

theorem findRightmostK?_eq_some_iff {α : Type*} (P : α → Bool) (k : ℕ) (xs : List α)
    (idxs : List ℕ) :
    findRightmostK? P k xs = some idxs ↔
      idxs.length = k ∧ (∀ i ∈ idxs, ∃ hi : i < xs.length, P xs[i] = true) ∧
      idxs.Pairwise (· < ·) ∧
      (∀ j (hj : j < xs.length), P xs[j] = true → j ∉ idxs → ∀ i ∈ idxs, j < i) := by
  induction k generalizing xs idxs with
  | zero =>
    simp only [findRightmostK?_zero, Option.some.injEq, List.length_eq_zero_iff]
    exact ⟨by rintro rfl; simp, by rintro ⟨rfl, _⟩; rfl⟩
  | succ k ih =>
    constructor
    · intro h; simp only [findRightmostK?_succ] at h
      cases hr : findRightmostPred? P xs with
      | none => rw [hr] at h; simp at h
      | some idx =>
        rw [hr] at h; dsimp only at h
        cases hk : findRightmostK? P k (xs.take idx) with
        | none => rw [hk] at h; simp at h
        | some prev =>
          rw [hk] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          obtain ⟨hidx_lt, hidx_P, hidx_max⟩ := (findRightmostPred?_eq_some_iff P xs idx).mp hr
          obtain ⟨hlen, hmem, hpw, hright⟩ := (ih (xs.take idx) prev).mp hk
          have htl : (xs.take idx).length = idx := List.length_take_of_le hidx_lt.le
          refine ⟨by simp [hlen], fun i hi => ?_, ?_, fun j hj hjP hjnot i hi => ?_⟩
          · rcases List.mem_append.mp hi with hi_p | hi_l
            · obtain ⟨hi_t, hi_P⟩ := hmem i hi_p
              exact ⟨by omega, by simpa [List.getElem_take] using hi_P⟩
            · rcases List.mem_singleton.mp hi_l with rfl; exact ⟨hidx_lt, hidx_P⟩
          · rw [List.pairwise_append]
            refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
            rcases List.mem_singleton.mp hb with rfl; obtain ⟨ha_t, _⟩ := hmem a ha; omega
          · have hj_le : j ≤ idx := by
              by_contra hgt; push Not at hgt
              have hf := hidx_max j hj hgt; rw [hjP] at hf; cases hf
            have hj_lt : j < idx := lt_of_le_of_ne hj_le (fun heq => hjnot (by simp [heq]))
            rcases List.mem_append.mp hi with hi_p | hi_l
            · exact hright j (by omega) (by simpa [List.getElem_take] using hjP)
                (fun hm => hjnot (List.mem_append_left _ hm)) i hi_p
            · rcases List.mem_singleton.mp hi_l with rfl; exact hj_lt
    · rintro ⟨hlen, hmem, hpw, hright⟩
      have hne : idxs ≠ [] := fun h0 => by subst h0; simp at hlen
      let prev := idxs.dropLast; let idx := idxs.getLast hne
      have hsplit : prev ++ [idx] = idxs := List.dropLast_append_getLast hne
      have hidx_mem : idx ∈ idxs := List.getLast_mem hne
      obtain ⟨hidx_lt, hidx_P⟩ := hmem idx hidx_mem
      have hr : findRightmostPred? P xs = some idx := by
        refine (findRightmostPred?_eq_some_iff P xs idx).mpr ⟨hidx_lt, hidx_P, fun j hj hgt => ?_⟩
        by_contra hjP; have hjP' : P xs[j] = true := Bool.eq_true_of_not_eq_false hjP
        by_cases hjmem : j ∈ idxs
        · rw [← hsplit, List.pairwise_append] at hpw
          rcases List.mem_append.mp (hsplit ▸ hjmem) with hjp | hjl
          · have := hpw.2.2 j hjp idx (by simp); omega
          · rcases List.mem_singleton.mp hjl with rfl; omega
        · have := hright j hj hjP' hjmem idx hidx_mem; omega
      have htl : (xs.take idx).length = idx := List.length_take_of_le hidx_lt.le
      have hk : findRightmostK? P k (xs.take idx) = some prev := by
        refine (ih (xs.take idx) prev).mpr ⟨?_, fun i hi => ?_, ?_, fun j hj hjP hjnot i hi => ?_⟩
        · have := congrArg List.length hsplit
          simp only [List.length_append, List.length_singleton] at this; omega
        · have hilt := (List.pairwise_append.mp (hsplit ▸ hpw)).2.2 i hi idx (by simp)
          obtain ⟨_, hi_P⟩ := hmem i (hsplit ▸ List.mem_append_left _ hi)
          exact ⟨by omega, by simpa [List.getElem_take] using hi_P⟩
        · exact (List.pairwise_append.mp (hsplit ▸ hpw)).1
        · have hjnot' : j ∉ idxs := by
            rw [← hsplit, List.mem_append, List.mem_singleton]
            rintro (hjp | rfl)
            · exact hjnot hjp
            · omega
          exact hright j (by omega) (by simpa [List.getElem_take] using hjP)
            hjnot' i (hsplit ▸ List.mem_append_left _ hi)
      simp only [findRightmostK?_succ, hr, hk, Option.map_some, Option.some.injEq]; exact hsplit

theorem findRightmostK?_length {α : Type*} {P : α → Bool} {k : ℕ} {xs : List α}
    {idxs : List ℕ} (h : findRightmostK? P k xs = some idxs) : idxs.length = k :=
  ((findRightmostK?_eq_some_iff P k xs idxs).mp h).1
theorem findRightmostK?_mem_lt {α : Type*} {P : α → Bool} {k : ℕ} {xs : List α}
    {idxs : List ℕ} (h : findRightmostK? P k xs = some idxs) :
    ∀ i ∈ idxs, ∃ hi : i < xs.length, P xs[i] = true :=
  ((findRightmostK?_eq_some_iff P k xs idxs).mp h).2.1
theorem findRightmostK?_pairwise_lt {α : Type*} {P : α → Bool} {k : ℕ} {xs : List α}
    {idxs : List ℕ} (h : findRightmostK? P k xs = some idxs) : idxs.Pairwise (· < ·) :=
  ((findRightmostK?_eq_some_iff P k xs idxs).mp h).2.2.1
theorem findRightmostK?_rightmost_spec {α : Type*} {P : α → Bool} {k : ℕ} {xs : List α}
    {idxs : List ℕ} (h : findRightmostK? P k xs = some idxs) :
    ∀ j (hj : j < xs.length), P xs[j] = true → j ∉ idxs → ∀ i ∈ idxs, j < i :=
  ((findRightmostK?_eq_some_iff P k xs idxs).mp h).2.2.2

theorem findRightmostK?_eq_none_iff {α : Type*} (P : α → Bool) (k : ℕ) (xs : List α) :
    findRightmostK? P k xs = none ↔ xs.countP P < k := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    simp only [findRightmostK?_succ]
    cases hr : findRightmostPred? P xs with
    | none =>
      have hnone := (findRightmostPred?_eq_none_iff P xs).mp hr
      have hz : xs.countP P = 0 := List.countP_eq_zero.mpr fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx; simp [hnone j hj]
      simp [hz]
    | some idx =>
      obtain ⟨_, hsplit, hP, hdrop_false⟩ := findRightmostPred?_split hr
      have hdrop : (xs.drop (idx + 1)).countP P = 0 :=
        List.countP_eq_zero.mpr fun y hy => by simp [hdrop_false y hy]
      have hcnt : (xs.take idx).countP P + 1 = xs.countP P := by
        have hx : xs.countP P = (xs.take idx ++ [xs[idx]] ++ xs.drop (idx + 1)).countP P := by
          nth_rw 1 [hsplit]
        rw [hx, List.countP_append, List.countP_append, List.countP_cons, List.countP_nil, hP,
          hdrop]; simp
      simp only [Option.map_eq_none_iff]; rw [ih (xs.take idx)]; omega

/-- Freeze all indices `r ∈ rs` by setting `raisability := 0` and `modality := -1`. -/
def freezeIndices (w : List RaisableStep) : List ℕ → List RaisableStep
  | [] => w
  | r :: rs =>
    freezeIndices (match w[r]? with | some s => w.set r ⟨s.mu, 0, -1⟩ | none => w) rs

@[simp] theorem freezeIndices_nil (w : List RaisableStep) : freezeIndices w [] = w := rfl
@[simp] theorem freezeIndices_cons (w : List RaisableStep) (r : ℕ) (rs : List ℕ) :
    freezeIndices w (r :: rs) = freezeIndices
      (match w[r]? with | some s => w.set r ⟨s.mu, 0, -1⟩ | none => w) rs := rfl
@[simp] theorem freezeIndices_length (w : List RaisableStep) (rs : List ℕ) :
    (freezeIndices w rs).length = w.length := by
  induction rs generalizing w with
  | nil => rfl
  | cons r _ ih =>
    simp only [freezeIndices_cons]; cases w[r]? with | none => exact ih w | some _ => simp [ih]

theorem freezeIndices_getElem? (w : List RaisableStep) (rs : List ℕ) (j : ℕ) :
    (freezeIndices w rs)[j]? = w[j]?.map fun s => if j ∈ rs then ⟨s.mu, 0, -1⟩ else s := by
  induction rs generalizing w with
  | nil => simp
  | cons r rs ih =>
    simp only [freezeIndices_cons]
    cases hget : w[r]? with
    | none =>
      rw [ih w]; cases hj : w[j]? with
      | none => simp
      | some _ =>
        have hne : j ≠ r := by rintro rfl; rw [hget] at hj; cases hj
        simp [hne]
    | some s =>
      rw [ih (w.set r ⟨s.mu, 0, -1⟩)]
      by_cases hjr : j = r
      · subst hjr
        have hlt : j < w.length := by
          by_contra hge; push Not at hge; simp [List.getElem?_eq_none hge] at hget
        have hseq : s = w[j]'hlt := by
          rw [List.getElem?_eq_getElem hlt] at hget; exact (Option.some.inj hget).symm
        rw [List.getElem?_eq_getElem hlt,
          List.getElem?_eq_getElem (by rw [List.length_set]; exact hlt)]
        simp [List.getElem_set_self, hseq]
      · simp [List.getElem?_set_ne, Ne.symm hjr, hjr]

theorem freezeIndices_getElem (w : List RaisableStep) (rs : List ℕ) {j : ℕ} (hj : j < w.length) :
    (freezeIndices w rs)[j]'(by rw [freezeIndices_length]; exact hj) =
      if j ∈ rs then ⟨(w[j]'hj).mu, 0, -1⟩ else w[j]'hj := by
  have h := freezeIndices_getElem? w rs j
  rw [List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem (by rw [freezeIndices_length]; exact hj)] at h
  simpa using h

/-- Auxiliary step for case `step -1` (`southEast`) in `raiseGenPStep`. -/
def raiseGenPStepSouthEast (st : RaisingTrace) : Option RaisingTrace :=
  match findRightmostPred? isRaisableNonnegMod st.word with
  | none => none
  | some idx => match st.word[idx]? with
    | none => none
    | some step =>
      if step.modality = 0 then
        some ⟨st.word.set idx ⟨step.mu + 1, step.raisability - 1, 0⟩ ++ [⟨-1, 1, -1⟩],
          st.raisedBy ++ [(idx, st.word.length)], st.frozenBy⟩
      else if 0 < step.modality ∧ step.modality.toNat ≤ idx then
        match st.word[idx - step.modality.toNat]? with
        | none => none
        | some proxyStep =>
          some ⟨(st.word.set idx ⟨step.mu, step.raisability - 1, step.modality⟩).set
              (idx - step.modality.toNat) ⟨proxyStep.mu + 1, 0, -1⟩ ++ [⟨-1, 1, -1⟩],
            st.raisedBy ++ [(idx, st.word.length)], st.frozenBy⟩
      else none

/-- Auxiliary step for case `step m` (`.up k` with `k.1 > 0`) in `raiseGenPStep`. -/
def raiseGenPStepUpPos (p m : ℕ) (st : RaisingTrace) : Option RaisingTrace :=
  match findRightmostK? isRaisableNegMod m st.word with
  | some (idx1 :: rest) => match st.word[idx1]? with
    | none => none
    | some s1 =>
      some ⟨freezeIndices (st.word.set idx1 ⟨s1.mu + 1, 0, -1⟩) rest ++
          [⟨-1, p - m, ((st.word.length - idx1 : ℕ) : ℤ)⟩],
        st.raisedBy ++ [(idx1, st.word.length)],
        st.frozenBy ++ rest.map (fun r => (r, st.word.length))⟩
  | _ => none

theorem raiseGenPStepSouthEast_def (st : RaisingTrace) :
    raiseGenPStepSouthEast st =
      match findRightmostPred? isRaisableNonnegMod st.word with
      | none => none
      | some idx => match st.word[idx]? with
        | none => none
        | some step =>
          if step.modality = 0 then
            some ⟨st.word.set idx ⟨step.mu + 1, step.raisability - 1, 0⟩ ++ [⟨-1, 1, -1⟩],
              st.raisedBy ++ [(idx, st.word.length)], st.frozenBy⟩
          else if 0 < step.modality ∧ step.modality.toNat ≤ idx then
            match st.word[idx - step.modality.toNat]? with
            | none => none
            | some proxyStep =>
              some ⟨(st.word.set idx ⟨step.mu, step.raisability - 1, step.modality⟩).set
                  (idx - step.modality.toNat) ⟨proxyStep.mu + 1, 0, -1⟩ ++ [⟨-1, 1, -1⟩],
                st.raisedBy ++ [(idx, st.word.length)], st.frozenBy⟩
          else none := rfl

theorem raiseGenPStepUpPos_def (p m : ℕ) (st : RaisingTrace) :
    raiseGenPStepUpPos p m st =
      match findRightmostK? isRaisableNegMod m st.word with
      | some (idx1 :: rest) => match st.word[idx1]? with
        | none => none
        | some s1 =>
          some ⟨freezeIndices (st.word.set idx1 ⟨s1.mu + 1, 0, -1⟩) rest ++
              [⟨-1, p - m, ((st.word.length - idx1 : ℕ) : ℤ)⟩],
            st.raisedBy ++ [(idx1, st.word.length)],
            st.frozenBy ++ rest.map (fun r => (r, st.word.length))⟩
      | _ => none := rfl

/-- One forward step of the general-$p$ raising algorithm (Figure 20). -/
def raiseGenPStep (p : ℕ) (st : RaisingTrace) (a : PTandemStep p) : Option RaisingTrace :=
  match a with
  | .up k => if k.1 = 0 then some ⟨st.word ++ [⟨0, p, 0⟩], st.raisedBy, st.frozenBy⟩
    else raiseGenPStepUpPos p k.1 st
  | .southEast => raiseGenPStepSouthEast st

theorem raiseGenPStep_def (p : ℕ) (st : RaisingTrace) (a : PTandemStep p) :
    raiseGenPStep p st a = match a with
      | .up k => if k.1 = 0 then some ⟨st.word ++ [⟨0, p, 0⟩], st.raisedBy, st.frozenBy⟩
        else raiseGenPStepUpPos p k.1 st
      | .southEast => raiseGenPStepSouthEast st := by cases a <;> rfl

@[simp] theorem raiseGenPStep_up_zero (p : ℕ) (st : RaisingTrace) :
    raiseGenPStep p st (.up 0) =
      some ⟨st.word ++ [⟨0, p, 0⟩], st.raisedBy, st.frozenBy⟩ := rfl
@[simp] theorem raiseGenPStep_up_pos {p : ℕ} (st : RaisingTrace) {k : Fin (p + 1)}
    (hk : k.1 ≠ 0) : raiseGenPStep p st (.up k) = raiseGenPStepUpPos p k.1 st := by
  simp [raiseGenPStep, hk]
@[simp] theorem raiseGenPStep_southEast (p : ℕ) (st : RaisingTrace) :
    raiseGenPStep p st .southEast = raiseGenPStepSouthEast st := rfl

theorem raiseGenPStep_word_length {p : ℕ} {st st' : RaisingTrace} {a : PTandemStep p}
    (h : raiseGenPStep p st a = some st') : st'.word.length = st.word.length + 1 := by
  cases a with
  | up k =>
    by_cases hk : k.1 = 0
    · simp only [raiseGenPStep, hk, ↓reduceIte, Option.some.injEq] at h; subst h; simp
    · simp only [raiseGenPStep, hk, ↓reduceIte, raiseGenPStepUpPos] at h
      split at h <;> try cases h
      split at h <;> cases h; simp
  | southEast =>
    simp only [raiseGenPStep, raiseGenPStepSouthEast] at h
    split at h <;> try cases h
    split at h <;> try cases h
    split at h
    · cases h; simp
    · split at h <;> try cases h
      split at h <;> cases h; simp

/-- Run `raiseGenPStep` left-to-right over `wBar` starting from `st`. -/
def raiseGenPRunFrom (p : ℕ) (st : RaisingTrace) : List (PTandemStep p) → Option RaisingTrace
  | [] => some st
  | a :: wBar => (raiseGenPStep p st a).bind fun st' => raiseGenPRunFrom p st' wBar

/-- Run the general-$p$ raising algorithm (Figure 20) from the empty trace. -/
def raiseGenPRun (p : ℕ) (wBar : List (PTandemStep p)) : Option RaisingTrace :=
  raiseGenPRunFrom p RaisingTrace.empty wBar

/-- Project a `RaisableStep` to `LukasiewiczStep p` if `-1 ≤ r.mu ≤ p`. -/
def RaisableStep.toLukasiewicz? (p : ℕ) (r : RaisableStep) : Option (LukasiewiczStep p) :=
  if h : -1 ≤ r.mu ∧ r.mu ≤ (p : ℤ) then some ⟨r.mu, h.1, h.2⟩ else none

/-- Full general-$p$ raising algorithm returning `Option (List (LukasiewiczStep p))`. -/
def raiseGenP (p : ℕ) (wBar : List (PTandemStep p)) : Option (List (LukasiewiczStep p)) :=
  (raiseGenPRun p wBar).bind fun tr => tr.word.mapM (RaisableStep.toLukasiewicz? p)

theorem raiseGenPRunFrom_def (p : ℕ) (st : RaisingTrace) (wBar : List (PTandemStep p)) :
    raiseGenPRunFrom p st wBar = match wBar with
      | [] => some st
      | a :: wBar => (raiseGenPStep p st a).bind fun st' => raiseGenPRunFrom p st' wBar := by
  cases wBar <;> rfl
theorem raiseGenPRun_def (p : ℕ) (wBar : List (PTandemStep p)) :
    raiseGenPRun p wBar = raiseGenPRunFrom p RaisingTrace.empty wBar := rfl
theorem raiseGenP_def (p : ℕ) (wBar : List (PTandemStep p)) :
    raiseGenP p wBar =
      (raiseGenPRun p wBar).bind fun tr => tr.word.mapM (RaisableStep.toLukasiewicz? p) := rfl

@[simp] theorem raiseGenPRunFrom_nil (p : ℕ) (st : RaisingTrace) :
    raiseGenPRunFrom p st [] = some st := rfl
@[simp] theorem raiseGenPRunFrom_cons (p : ℕ) (st : RaisingTrace) (a : PTandemStep p)
    (wBar : List (PTandemStep p)) :
    raiseGenPRunFrom p st (a :: wBar) =
      (raiseGenPStep p st a).bind fun st' => raiseGenPRunFrom p st' wBar := rfl
@[simp] theorem raiseGenPRun_nil (p : ℕ) :
    raiseGenPRun p [] = some RaisingTrace.empty := rfl

theorem raiseGenPRunFrom_append (p : ℕ) (st : RaisingTrace) (w₁ w₂ : List (PTandemStep p)) :
    raiseGenPRunFrom p st (w₁ ++ w₂) =
      (raiseGenPRunFrom p st w₁).bind fun st₁ => raiseGenPRunFrom p st₁ w₂ := by
  induction w₁ generalizing st with
  | nil => simp
  | cons a _ ih =>
    simp only [List.cons_append, raiseGenPRunFrom_cons]
    cases raiseGenPStep p st a with | none => simp | some st' => simp [ih st']

theorem raiseGenPRun_append (p : ℕ) (w₁ w₂ : List (PTandemStep p)) :
    raiseGenPRun p (w₁ ++ w₂) = (raiseGenPRun p w₁).bind fun st₁ => raiseGenPRunFrom p st₁ w₂ :=
  raiseGenPRunFrom_append p RaisingTrace.empty w₁ w₂

theorem raiseGenPRun_step (p : ℕ) (wBar : List (PTandemStep p)) (a : PTandemStep p) :
    raiseGenPRun p (wBar ++ [a]) = (raiseGenPRun p wBar).bind fun st => raiseGenPStep p st a := by
  rw [raiseGenPRun_append]; cases raiseGenPRun p wBar with | none => rfl | some st => simp

theorem raiseGenPRunFrom_word_length {p : ℕ} {st tr : RaisingTrace} {wBar : List (PTandemStep p)}
    (h : raiseGenPRunFrom p st wBar = some tr) :
    tr.word.length = st.word.length + wBar.length := by
  induction wBar generalizing st with
  | nil => simp only [raiseGenPRunFrom_nil, Option.some.injEq] at h; subst h; simp
  | cons a wBar ih =>
    simp only [raiseGenPRunFrom_cons] at h
    cases hstep : raiseGenPStep p st a with
    | none => rw [hstep] at h; simp at h
    | some st' =>
      rw [hstep] at h; simp only [Option.bind_some] at h
      have := raiseGenPStep_word_length hstep; have := ih h; simp only [List.length_cons]; omega

theorem raiseGenPRun_word_length {p : ℕ} {tr : RaisingTrace} {wBar : List (PTandemStep p)}
    (h : raiseGenPRun p wBar = some tr) : tr.word.length = wBar.length := by
  simpa [RaisingTrace.empty] using raiseGenPRunFrom_word_length h

private lemma length_mapM_eq {α β : Type*} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
    cases hx : f x with
    | none => rw [hx] at h; simp at h
    | some _ =>
      rw [hx] at h; simp only [Option.bind_some] at h
      cases hxs : xs.mapM f with
      | none => rw [hxs] at h; simp at h
      | some ys' =>
        rw [hxs] at h; simp only [Option.bind_some, Option.some.injEq] at h; subst h
        simp [length_mapM_eq hxs]

theorem raiseGenP_length {p : ℕ} {wBar : List (PTandemStep p)} {w : List (LukasiewiczStep p)}
    (h : raiseGenP p wBar = some w) : w.length = wBar.length := by
  rw [raiseGenP_def] at h
  cases hrun : raiseGenPRun p wBar with
  | none => rw [hrun] at h; simp at h
  | some _ =>
    rw [hrun] at h; simp only [Option.bind_some] at h
    rw [length_mapM_eq h, raiseGenPRun_word_length hrun]

theorem RaisableStep.toLukasiewicz?_def (p : ℕ) (r : RaisableStep) :
    r.toLukasiewicz? p =
      if h : -1 ≤ r.mu ∧ r.mu ≤ (p : ℤ) then some ⟨r.mu, h.1, h.2⟩ else none := rfl

theorem RaisableStep.toLukasiewicz?_of_bounds {p : ℕ} {r : RaisableStep}
    (h1 : -1 ≤ r.mu) (h2 : r.mu ≤ (p : ℤ)) :
    r.toLukasiewicz? p = some ⟨r.mu, h1, h2⟩ := by
  simp [RaisableStep.toLukasiewicz?, h1, h2]

theorem RaisableStep.toLukasiewicz?_eq_some_iff {p : ℕ} {r : RaisableStep}
    {μ : LukasiewiczStep p} :
    r.toLukasiewicz? p = some μ ↔ μ.1 = r.mu := by
  rw [RaisableStep.toLukasiewicz?_def]
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun h' => h' ▸ rfl, fun heq => by ext; exact heq.symm⟩
  · exact ⟨fun h' => False.elim (by cases h'), fun heq => absurd ⟨heq ▸ μ.2.1, heq ▸ μ.2.2⟩ h⟩

theorem mapM_toLukasiewicz?_eq_some_iff {p : ℕ} (rs : List RaisableStep)
    (w : List (LukasiewiczStep p)) :
    rs.mapM (RaisableStep.toLukasiewicz? p) = some w ↔
      rs.length = w.length ∧
        ∀ (j : ℕ) (hj1 : j < rs.length) (hj2 : j < w.length),
          (rs[j]'hj1).mu = (w[j]'hj2).1 := by
  induction rs generalizing w with
  | nil => cases w <;> simp
  | cons r rs ih =>
    cases w with
    | nil =>
      constructor
      · intro h
        simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
        cases hr : r.toLukasiewicz? p with
        | none => simp [hr] at h
        | some _ => cases hrs : rs.mapM (RaisableStep.toLukasiewicz? p) <;> simp [hr, hrs] at h
      · intro h; simp at h
    | cons μ w =>
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind,
        List.length_cons, Nat.succ.injEq]
      constructor
      · intro h
        cases hr : r.toLukasiewicz? p with
        | none => rw [hr] at h; simp at h
        | some μ' =>
          rw [hr] at h; simp only [Option.bind_some] at h
          cases hrs : rs.mapM (RaisableStep.toLukasiewicz? p) with
          | none => rw [hrs] at h; simp at h
          | some w' =>
            rw [hrs] at h
            simp only [Option.bind_some, Option.some.injEq, List.cons.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            obtain ⟨hlen, hget⟩ := (ih w').mp hrs
            refine ⟨hlen, fun j hj1 hj2 => ?_⟩
            cases j with
            | zero => exact ((RaisableStep.toLukasiewicz?_eq_some_iff).mp hr).symm
            | succ j => exact hget j (Nat.lt_of_succ_lt_succ hj1) (Nat.lt_of_succ_lt_succ hj2)
      · rintro ⟨hlen, hget⟩
        have h0 : r.mu = μ.1 := hget 0 (by simp) (by simp)
        have hr : r.toLukasiewicz? p = some μ :=
          (RaisableStep.toLukasiewicz?_eq_some_iff).mpr h0.symm
        have hrs : rs.mapM (RaisableStep.toLukasiewicz? p) = some w :=
          (ih w).mpr ⟨hlen, fun j hj1 hj2 =>
            hget (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2)⟩
        simp [hr, hrs]

/-- Worked Example (`p = 5`, Figure 21): `raiseGenP` produces `ex5Lukasiewicz`. -/
theorem ex5_raiseGenP_eq : raiseGenP 5 ex5Tandem = some ex5Lukasiewicz := by decide

/-- Verification of intermediate rows (rows 6, 7, 8, and 12) of Figure 21. -/
theorem ex5_raising_exec_rows :
    (raiseGenPRun 5 (ex5Tandem.take 6)).map RaisingTrace.word = some
      [⟨5, 0, 0⟩, ⟨-1, 1, -1⟩, ⟨-1, 1, -1⟩, ⟨-1, 1, -1⟩, ⟨-1, 1, -1⟩, ⟨-1, 1, -1⟩] ∧
    (raiseGenPRun 5 (ex5Tandem.take 7)).map RaisingTrace.word = some
      [⟨5, 0, 0⟩, ⟨-1, 1, -1⟩, ⟨-1, 1, -1⟩, ⟨-1, 1, -1⟩, ⟨0, 0, -1⟩, ⟨-1, 0, -1⟩, ⟨-1, 3, 2⟩] ∧
    (raiseGenPRun 5 (ex5Tandem.take 8)).map RaisingTrace.word = some
      [⟨5, 0, 0⟩, ⟨-1, 1, -1⟩, ⟨-1, 1, -1⟩, ⟨-1, 1, -1⟩, ⟨1, 0, -1⟩, ⟨-1, 0, -1⟩,
       ⟨-1, 2, 2⟩, ⟨-1, 1, -1⟩] ∧
    (raiseGenPRun 5 (ex5Tandem.take 12)).map RaisingTrace.word = some
      [⟨5, 0, 0⟩, ⟨-1, 1, -1⟩, ⟨-1, 1, -1⟩, ⟨-1, 1, -1⟩, ⟨2, 0, -1⟩, ⟨-1, 0, -1⟩,
       ⟨-1, 1, 2⟩, ⟨1, 0, -1⟩, ⟨-1, 0, -1⟩, ⟨-1, 2, 2⟩, ⟨0, 0, -1⟩, ⟨-1, 4, 1⟩] := by
  decide

/-! ### Part 3: Augmented RL Transducer with Stack `V` and Stack-`H` Origins -/

/-- State of the augmented RL transducer (`sixsteps.tex`, lines 3083–3113), replacing `v` by the
stack `vStack` of input positions and tagging stack-$H$ letters with their origin index. -/
@[ext]
structure AugRlState (p : ℕ) : Type where
  /-- Accumulated Łukasiewicz output word (built right-to-left). -/
  out : List (LukasiewiczStep p)
  /-- Stack $H$ paired with the input position `origin` where each letter was pushed. -/
  hStack : List (StackLetter p × ℕ)
  /-- Stack $V$ of input positions pushed by `(1, -1)` steps. -/
  vStack : List ℕ
  /-- Log of `(stepIdx, poppedIndices)` recorded at every non-`southEast` step. -/
  vPoppedAt : List (ℕ × List ℕ)
  /-- Log of `(seIdx, hOriginIdx)` for `(T6)` transitions. -/
  t6Events : List (ℕ × ℕ)
  /-- Log of `(seIdx, hOriginIdx)` for `(T5)` transitions. -/
  t5Events : List (ℕ × ℕ)
  /-- Input positions where `(T7)` occurs. -/
  t7Indices : List ℕ
  deriving DecidableEq, Repr

/-- Empty initial state of the augmented RL transducer. -/
def AugRlState.empty (p : ℕ) : AugRlState p := ⟨[], [], [], [], [], [], []⟩
theorem AugRlState.empty_def (p : ℕ) :
    AugRlState.empty p = ⟨[], [], [], [], [], [], []⟩ := rfl
@[simp] theorem AugRlState.empty_out (p : ℕ) : (AugRlState.empty p).out = [] := rfl
@[simp] theorem AugRlState.empty_hStack (p : ℕ) : (AugRlState.empty p).hStack = [] := rfl
@[simp] theorem AugRlState.empty_vStack (p : ℕ) : (AugRlState.empty p).vStack = [] := rfl
@[simp] theorem AugRlState.empty_vPoppedAt (p : ℕ) : (AugRlState.empty p).vPoppedAt = [] := rfl
@[simp] theorem AugRlState.empty_t6Events (p : ℕ) : (AugRlState.empty p).t6Events = [] := rfl
@[simp] theorem AugRlState.empty_t5Events (p : ℕ) : (AugRlState.empty p).t5Events = [] := rfl
@[simp] theorem AugRlState.empty_t7Indices (p : ℕ) : (AugRlState.empty p).t7Indices = [] := rfl

/-- One step of the augmented RL transducer processing `(i, a)` right-to-left. -/
def augRlStep {p : ℕ} (hp : 1 ≤ p) (i : ℕ) (st : AugRlState p) (a : PTandemStep p) :
    AugRlState p :=
  match a with
  | .up j =>
    let v := st.vStack.length
    if hj0 : j.1 = 0 then
      if _ : v ≤ p - 1 then
        ⟨⟨(v : ℤ), by omega, by omega⟩ :: st.out, st.hStack, [], (i, st.vStack) :: st.vPoppedAt,
          st.t6Events, st.t5Events, st.t7Indices⟩
      else
        ⟨⟨(p : ℤ), by omega, le_rfl⟩ :: st.out, st.hStack, st.vStack.drop p,
          (i, st.vStack.take p) :: st.vPoppedAt, st.t6Events, st.t5Events, st.t7Indices⟩
    else
      let m := j.1 - 1; let bmu := p - j.1
      have hjm : m + 1 = j.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
      have _ := j.isLt
      if _ : v ≤ bmu then
        ⟨LukasiewiczStep.down p :: st.out, (⟨v, m, by omega⟩, i) :: st.hStack, [],
          (i, st.vStack) :: st.vPoppedAt, st.t6Events, st.t5Events, st.t7Indices⟩
      else
        ⟨LukasiewiczStep.down p :: st.out, (⟨bmu, m, by omega⟩, i) :: st.hStack,
          st.vStack.drop bmu, (i, st.vStack.take bmu) :: st.vPoppedAt,
          st.t6Events, st.t5Events, st.t7Indices⟩
  | .southEast =>
    match st.hStack with
    | [] =>
      ⟨LukasiewiczStep.down p :: st.out, [], i :: st.vStack, st.vPoppedAt,
        st.t6Events, st.t5Events, i :: st.t7Indices⟩
    | (b, origin) :: hRest =>
      if _ : b.m = 0 then
        ⟨⟨(b.l : ℤ), by omega, by have := b.sum_lt; omega⟩ :: st.out, hRest, i :: st.vStack,
          st.vPoppedAt, st.t6Events, (i, origin) :: st.t5Events, st.t7Indices⟩
      else
        ⟨LukasiewiczStep.down p :: st.out,
          (⟨b.l, b.m - 1, by have := b.sum_lt; omega⟩, origin) :: hRest, i :: st.vStack,
          st.vPoppedAt, (i, origin) :: st.t6Events, st.t5Events, st.t7Indices⟩

@[simp] theorem augRlStep_up_zero_le {p : ℕ} (hp : 1 ≤ p) (i : ℕ) (st : AugRlState p)
    (hv : st.vStack.length ≤ p - 1) :
    augRlStep hp i st (.up 0) = ⟨⟨(st.vStack.length : ℤ), by omega, by omega⟩ :: st.out,
      st.hStack, [], (i, st.vStack) :: st.vPoppedAt, st.t6Events, st.t5Events, st.t7Indices⟩ := by
  simp [augRlStep, hv]

@[simp] theorem augRlStep_up_zero_gt {p : ℕ} (hp : 1 ≤ p) (i : ℕ) (st : AugRlState p)
    (hv : ¬ st.vStack.length ≤ p - 1) :
    augRlStep hp i st (.up 0) = ⟨⟨(p : ℤ), by omega, le_rfl⟩ :: st.out,
      st.hStack, st.vStack.drop p, (i, st.vStack.take p) :: st.vPoppedAt,
      st.t6Events, st.t5Events, st.t7Indices⟩ := by simp [augRlStep, hv]

@[simp] theorem augRlStep_up_pos_le {p : ℕ} (hp : 1 ≤ p) (i : ℕ) (st : AugRlState p)
    {j : Fin (p + 1)} (hj : j.1 ≠ 0) (hv : st.vStack.length ≤ p - j.1) :
    augRlStep hp i st (.up j) = ⟨LukasiewiczStep.down p :: st.out,
      (⟨st.vStack.length, j.1 - 1, by have := j.isLt; omega⟩, i) :: st.hStack,
      [], (i, st.vStack) :: st.vPoppedAt, st.t6Events, st.t5Events, st.t7Indices⟩ := by
  simp only [augRlStep, hj, ↓reduceDIte, hv]

@[simp] theorem augRlStep_up_pos_gt {p : ℕ} (hp : 1 ≤ p) (i : ℕ) (st : AugRlState p)
    {j : Fin (p + 1)} (hj : j.1 ≠ 0) (hv : ¬ st.vStack.length ≤ p - j.1) :
    augRlStep hp i st (.up j) = ⟨LukasiewiczStep.down p :: st.out,
      (⟨p - j.1, j.1 - 1, by have := j.isLt; omega⟩, i) :: st.hStack,
      st.vStack.drop (p - j.1), (i, st.vStack.take (p - j.1)) :: st.vPoppedAt,
      st.t6Events, st.t5Events, st.t7Indices⟩ := by simp only [augRlStep, hj, ↓reduceDIte, hv]

@[simp] theorem augRlStep_southEast_nil {p : ℕ} (hp : 1 ≤ p) (i : ℕ) (st : AugRlState p)
    (hst : st.hStack = []) :
    augRlStep hp i st .southEast = ⟨LukasiewiczStep.down p :: st.out, st.hStack,
      i :: st.vStack, st.vPoppedAt, st.t6Events, st.t5Events, i :: st.t7Indices⟩ := by
  simp [augRlStep, hst]

theorem augRlStep_southEast_cons_zero {p : ℕ} (hp : 1 ≤ p) (i : ℕ) (st : AugRlState p)
    {b : StackLetter p} {origin : ℕ} {hRest : List (StackLetter p × ℕ)}
    (hst : st.hStack = (b, origin) :: hRest) (hb : b.m = 0) :
    augRlStep hp i st .southEast =
      ⟨⟨(b.l : ℤ), by omega, by have := b.sum_lt; omega⟩ :: st.out,
        hRest, i :: st.vStack, st.vPoppedAt, st.t6Events, (i, origin) :: st.t5Events,
        st.t7Indices⟩ := by simp [augRlStep, hst, hb]

theorem augRlStep_southEast_cons_pos {p : ℕ} (hp : 1 ≤ p) (i : ℕ) (st : AugRlState p)
    {b : StackLetter p} {origin : ℕ} {hRest : List (StackLetter p × ℕ)}
    (hst : st.hStack = (b, origin) :: hRest) (hb : b.m ≠ 0) :
    augRlStep hp i st .southEast = ⟨LukasiewiczStep.down p :: st.out,
      (⟨b.l, b.m - 1, by have := b.sum_lt; omega⟩, origin) :: hRest,
      i :: st.vStack, st.vPoppedAt, (i, origin) :: st.t6Events, st.t5Events, st.t7Indices⟩ := by
  simp only [augRlStep, hst, hb, ↓reduceDIte]

/-- Run `augRlStep` right-to-left over `wBar`, starting index at `i` and ending state `st`. -/
def augRlRunFrom {p : ℕ} (hp : 1 ≤ p) (i : ℕ) :
    List (PTandemStep p) → AugRlState p → AugRlState p
  | [], st => st
  | a :: wBar, st => augRlStep hp i (augRlRunFrom hp (i + 1) wBar st) a

/-- Full augmented RL transducer run starting from `AugRlState.empty p` at index `0`. -/
def augRlRun {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) : AugRlState p :=
  augRlRunFrom hp 0 wBar (AugRlState.empty p)

@[simp] theorem augRlRunFrom_nil {p : ℕ} (hp : 1 ≤ p) (i : ℕ) (st : AugRlState p) :
    augRlRunFrom hp i [] st = st := rfl
@[simp] theorem augRlRunFrom_cons {p : ℕ} (hp : 1 ≤ p) (i : ℕ) (a : PTandemStep p)
    (wBar : List (PTandemStep p)) (st : AugRlState p) :
    augRlRunFrom hp i (a :: wBar) st = augRlStep hp i (augRlRunFrom hp (i + 1) wBar st) a := rfl
theorem augRlRun_def {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) :
    augRlRun hp wBar = augRlRunFrom hp 0 wBar (AugRlState.empty p) := rfl
@[simp] theorem augRlRun_nil {p : ℕ} (hp : 1 ≤ p) :
    augRlRun hp [] = AugRlState.empty p := rfl

theorem augRlStep_eq_rlStep {p : ℕ} (hp : 1 ≤ p) (i : ℕ) (st : AugRlState p)
    (a : PTandemStep p) :
    let st' := augRlStep hp i st a
    let r := rlStep hp (st.hStack.map Prod.fst) st.vStack.length a
    st'.out = r.1 :: st.out ∧ st'.hStack.map Prod.fst = r.2.1 ∧ st'.vStack.length = r.2.2 := by
  cases a with
  | up j =>
    by_cases hj0 : j.1 = 0
    · obtain rfl : j = 0 := Fin.ext hj0
      by_cases hv : st.vStack.length ≤ p - 1 <;> simp [hv]
    · by_cases hv : st.vStack.length ≤ p - j.1
      · rw [augRlStep_up_pos_le hp i st hj0 hv, rlStep_up_pos_le hp _ _ hj0 hv]; simp
      · rw [augRlStep_up_pos_gt hp i st hj0 hv, rlStep_up_pos_gt hp _ _ hj0 hv]; simp
  | southEast =>
    cases hstk : st.hStack with
    | nil => simp [hstk]
    | cons hd hRest =>
      rcases hd with ⟨b, origin⟩
      by_cases hm : b.m = 0
      · rw [augRlStep_southEast_cons_zero hp i st hstk hm]
        simp only [List.map_cons, rlStep_southEast_cons_zero hp b (hRest.map Prod.fst) _ hm]; simp
      · rw [augRlStep_southEast_cons_pos hp i st hstk hm]
        simp only [List.map_cons, rlStep_southEast_cons_pos hp b (hRest.map Prod.fst) _ hm]; simp

theorem augRlRunFrom_eq_rlRunTo {p : ℕ} (hp : 1 ≤ p) (i : ℕ)
    (u : List (PTandemStep p)) (st : AugRlState p) :
    let res := augRlRunFrom hp i u st
    let rl := rlRunTo hp u (st.hStack.map Prod.fst) st.vStack.length
    res.out = rl.1 ++ st.out ∧ res.hStack.map Prod.fst = rl.2.1 ∧ res.vStack.length = rl.2.2 := by
  induction u generalizing i with
  | nil => simp
  | cons a u ih =>
    dsimp only [augRlRunFrom_cons, rlRunTo_cons]
    obtain ⟨hout, hh, hv⟩ := ih (i + 1)
    have hstep := augRlStep_eq_rlStep hp i (augRlRunFrom hp (i + 1) u st) a
    dsimp only at hstep; rw [hh, hv] at hstep
    refine ⟨?_, hstep.2.1, hstep.2.2⟩
    rw [hstep.1, hout, List.cons_append]

theorem augRlRunFrom_drop_eq_rlRunTo {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) (i : ℕ) :
    let res := augRlRunFrom hp i (wBar.drop i) (AugRlState.empty p)
    let rl := rlRunTo hp (wBar.drop i) [] 0
    res.out = rl.1 ∧ res.hStack.map Prod.fst = rl.2.1 ∧ res.vStack.length = rl.2.2 := by
  simpa [AugRlState.empty] using augRlRunFrom_eq_rlRunTo hp i (wBar.drop i) (AugRlState.empty p)

/-- Agreement between `augRlRun` and `rlRunTo` on output, stack `H`, and stack-`V` length. -/
theorem augRlRun_eq_rlRunTo {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) :
    let st := augRlRun hp wBar
    st.out = (rlRunTo hp wBar [] 0).1 ∧
      st.hStack.map Prod.fst = (rlRunTo hp wBar [] 0).2.1 ∧
      st.vStack.length = (rlRunTo hp wBar [] 0).2.2 := by
  simpa [augRlRun_def] using augRlRunFrom_drop_eq_rlRunTo hp wBar 0

/-- Sequence of stacks `V` at positions `0..wBar.length` along the augmented RL run. -/
def augRlVStackTrace {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) : List (List ℕ) :=
  (List.range (wBar.length + 1)).map fun i =>
    (augRlRunFrom hp i (wBar.drop i) (AugRlState.empty p)).vStack

/-- Verification of the bottom row `V` (1-based positions) of Figure 11 on
`ex5Tandem`. -/
theorem ex5_augRl_vStack_trace :
    (augRlVStackTrace (by omega : 1 ≤ 5) ex5Tandem).map (List.map (· + 1)) =
      [[], [2, 3, 4, 5, 6], [3, 4, 5, 6], [4, 5, 6], [5, 6], [6], [], [8, 9], [9], [],
       [11], [], [], [14, 15, 16, 17], [15, 16, 17], [16, 17], [17], [],
       [19, 20, 21], [20, 21], [21], []] := by
  decide

end Papers.arxiv_1810_04117
