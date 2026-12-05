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

public import Papers.arxiv_1810_04117.SixStep

/-!
# Two-Stack Pushdown Transducers (`arXiv:1810.04117`, Section 5)

Formalizes Section 5 of Frédéric Chyzak and Karen Yeats,
*Bijections Between Łukasiewicz Walks and Generalized Tandem Walks* (`arXiv:1810.04117`):
the two-stack pushdown transducer framework `TwoStackTransducer`, relational and deterministic
operational semantics, the explicit 11-rule $p = 1$ machine `tandemTransducer` realizing $\phi$,
the general-$p$ pushdown transducer (`genPTransducer p`) realizing $\Phi_p$ (including the
`p * (p - 1) / 2` expanded `(T6)` transitions), and the 6-step pushdown transducer
(`symTransducer`) realizing $\Phi_{1,\mathrm{sym}}$.

## Main declarations

- **General two-stack pushdown transducers**:
  - `TwoStackRule`, `TwoStackConfig`, `TwoStackTransducer`
  - `stackTopReplace?`, `TwoStackTransducer.RuleApplies`, `TwoStackTransducer.TransducesFrom`,
    `TwoStackTransducer.Realizes`, `TwoStackTransducer.IsDeterministic`, `detRunFrom`,
    `transducesFrom_iff_detRunFrom`
- **$p = 1$ pushdown transducer (`lines 2436–2508`)**:
  - `UnaryStackLetter`, `encodeUnary`, `tandemRules`, `tandemTransducerPaperAccept`,
    `tandemTransducer`
  - `tandemTransducer_deterministic`, `tandemTransducer_stacks_nonempty`,
    `tandemTransducer_paper_accept_empty`, `tandemTransducer_simulates_phi1RunFrom`,
    `tandemTransducer_realizes_phi1`, `tandemTransducer_stack_order_witness`
- **General-$p$ and 6-step pushdown transducers (`lines 2509–2533`)**:
  - `GenPStack₁`, `encodeStack₁`, `genPRule`, `genPRules`, `genPTransducer`,
    `length_genPRulesT6`, `genPTransducer_deterministic`, `genPTransducer_realizes_phiP`
  - `symRule`, `symRules`, `symTransducer`, `symTransducer_deterministic`,
    `symTransducer_realizes_phiSym`

## Source correspondence

- `sixsteps.tex`, Section 5 (lines 2412–2533).

## Formalization notes

1. Line 2448 sets the accepting configuration set to
   $K = F \times \{\epsilon\} \times \{\epsilon\}$, which is unreachable from $i = (q, o, o)$
   because none of the 11 rules removes the bottom marker $o$ (`tandemTransducer_stacks_nonempty`,
   `tandemTransducer_paper_accept_empty`); using $K = F \times \{o\} \times \{o\}$
   (`tandemTransducer`) yields exact equivalence with $\phi$ on $\mathcal{M}$
   (`tandemTransducer_realizes_phi1`).
2. Lines 2475–2476 state that the first stack represents $h$ and the second stack represents $v$,
   whereas the 11 explicit rules listed in lines 2484–2496 update stack 1 according to $v$ and
   stack 2 according to $h$ (`tandemTransducer_simulates_phi1RunFrom`,
   `tandemTransducer_stack_order_witness`).
-/

@[expose] public section

namespace Papers.arxiv_1810_04117

/-! ### General two-stack pushdown transducers -/

/-- Transition rule `(input?, src, top₁, push₁, top₂, push₂, dst, out)` of a two-stack
pushdown transducer (`sixsteps.tex`, lines 2449–2458). -/
@[ext]
structure TwoStackRule (A Q Z₁ Z₂ B : Type*) : Type _ where
  /-- Input letter (`some a`) or epsilon transition (`none`). -/
  input : Option A
  /-- Source control state. -/
  src : Q
  /-- Matched top symbol on stack 1. -/
  top₁ : Z₁
  /-- Replacement word pushed in place of `top₁` (bottom-to-top). -/
  push₁ : List Z₁
  /-- Matched top symbol on stack 2. -/
  top₂ : Z₂
  /-- Replacement word pushed in place of `top₂` (bottom-to-top). -/
  push₂ : List Z₂
  /-- Target control state. -/
  dst : Q
  /-- Output word emitted along the transition. -/
  out : List B
  deriving DecidableEq, Repr

/-- Internal configuration `(state, stack₁, stack₂) ∈ Q × Z₁* × Z₂*`.
Stacks are ordered bottom-to-top left-to-right so the top symbol is at the right end. -/
@[ext]
structure TwoStackConfig (Q Z₁ Z₂ : Type*) : Type _ where
  /-- Current finite control state. -/
  state : Q
  /-- First stack word (bottom-to-top). -/
  stack₁ : List Z₁
  /-- Second stack word (bottom-to-top). -/
  stack₂ : List Z₂
  deriving DecidableEq, Repr

/-- Explicit two-stack pushdown transducer `𝕋 = (A, Q, Z₁, Z₂, B, i, K, γ)`
(`sixsteps.tex`, lines 2436–2470). -/
structure TwoStackTransducer (A Q Z₁ Z₂ B : Type*) : Type _ where
  /-- Initial configuration `i ∈ Q × Z₁* × Z₂*`. -/
  init : TwoStackConfig Q Z₁ Z₂
  /-- Set of accepting internal configurations `K ⊆ Q × Z₁* × Z₂*`. -/
  accept : TwoStackConfig Q Z₁ Z₂ → Prop
  /-- Finite list of transition rules `γ`. -/
  rules : List (TwoStackRule A Q Z₁ Z₂ B)

/-- Replace the top (rightmost) letter `top` of stack `stk` by `push`, returning `none` if `stk`
is empty or its top letter is not `top`. -/
def stackTopReplace? {Z : Type*} [DecidableEq Z] (stk : List Z) (top : Z) (push : List Z) :
    Option (List Z) :=
  match stk.reverse with
  | [] => none
  | t :: rest => if t = top then some (rest.reverse ++ push) else none

theorem stackTopReplace?_def {Z : Type*} [DecidableEq Z] (stk : List Z) (top : Z)
    (push : List Z) :
    stackTopReplace? stk top push =
      match stk.reverse with
      | [] => none
      | t :: rest => if t = top then some (rest.reverse ++ push) else none := rfl

@[simp, grind =] theorem stackTopReplace?_nil {Z : Type*} [DecidableEq Z] (top : Z)
    (push : List Z) :
    stackTopReplace? ([] : List Z) top push = none := rfl

@[simp, grind =] theorem stackTopReplace?_append_singleton {Z : Type*} [DecidableEq Z]
    (r : List Z) (t top : Z) (push : List Z) :
    stackTopReplace? (r ++ [t]) top push = if t = top then some (r ++ push) else none := by
  simp [stackTopReplace?_def]

@[simp, grind =] theorem stackTopReplace?_singleton {Z : Type*} [DecidableEq Z]
    (t top : Z) (push : List Z) :
    stackTopReplace? [t] top push = if t = top then some push else none := by
  simpa using stackTopReplace?_append_singleton [] t top push

theorem stackTopReplace?_eq_some_iff {Z : Type*} [DecidableEq Z] {stk stk' : List Z}
    {top : Z} {push : List Z} :
    stackTopReplace? stk top push = some stk' ↔ ∃ r, stk = r ++ [top] ∧ stk' = r ++ push := by
  rw [stackTopReplace?_def]
  cases hrev : stk.reverse with
  | nil =>
    have hnil : stk = [] := by simpa using congrArg List.reverse hrev
    subst hnil
    simp
  | cons t rest =>
    have hstk : stk = rest.reverse ++ [t] := by
      simpa using congrArg List.reverse hrev
    subst hstk
    by_cases ht : t = top
    · subst ht
      simp only [↓reduceIte, Option.some.injEq]
      constructor
      · intro heq; exact ⟨rest.reverse, rfl, heq.symm⟩
      · rintro ⟨r, h1, h2⟩
        have hr : rest.reverse = r := by
          have := congrArg List.dropLast h1
          simpa using this
        rw [hr, h2]
    · simp only [ht, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨r, h1, _⟩
      have hrev := congrArg List.reverse h1
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.cons.injEq] at hrev
      exact ht hrev.1

namespace TwoStackTransducer

/-- Single configuration transition induced by rule `r`. -/
def RuleApplies {A Q Z₁ Z₂ B : Type*} [DecidableEq Z₁] [DecidableEq Z₂]
    (r : TwoStackRule A Q Z₁ Z₂ B) (c c' : TwoStackConfig Q Z₁ Z₂) : Prop :=
  c.state = r.src ∧
    stackTopReplace? c.stack₁ r.top₁ r.push₁ = some c'.stack₁ ∧
    stackTopReplace? c.stack₂ r.top₂ r.push₂ = some c'.stack₂ ∧
    c'.state = r.dst

/-- Multi-step relational transduction semantics `TransducesFrom T w c wOut c'` allowing both
input-consuming and epsilon transitions. -/
inductive TransducesFrom {A Q Z₁ Z₂ B : Type*} [DecidableEq Q] [DecidableEq Z₁] [DecidableEq Z₂]
    (T : TwoStackTransducer A Q Z₁ Z₂ B) :
    List A → TwoStackConfig Q Z₁ Z₂ → List B → TwoStackConfig Q Z₁ Z₂ → Prop
  | refl (c : TwoStackConfig Q Z₁ Z₂) : TransducesFrom T [] c [] c
  | stepEps {r : TwoStackRule A Q Z₁ Z₂ B} (hr : r ∈ T.rules) (hin : r.input = none)
      {w : List A} {c c₁ c₂ : TwoStackConfig Q Z₁ Z₂} {wOut : List B}
      (happ : RuleApplies r c c₁) (htr : TransducesFrom T w c₁ wOut c₂) :
      TransducesFrom T w c (r.out ++ wOut) c₂
  | stepConsume {r : TwoStackRule A Q Z₁ Z₂ B} (hr : r ∈ T.rules) {a : A}
      (hin : r.input = some a) {w : List A} {c c₁ c₂ : TwoStackConfig Q Z₁ Z₂} {wOut : List B}
      (happ : RuleApplies r c c₁) (htr : TransducesFrom T w c₁ wOut c₂) :
      TransducesFrom T (a :: w) c (r.out ++ wOut) c₂

/-- Input-output relation realized by `T` starting from `T.init` and ending in `T.accept`. -/
def Realizes {A Q Z₁ Z₂ B : Type*} [DecidableEq Q] [DecidableEq Z₁] [DecidableEq Z₂]
    (T : TwoStackTransducer A Q Z₁ Z₂ B) (w : List A) (wOut : List B) : Prop :=
  ∃ cEnd, TransducesFrom T w T.init wOut cEnd ∧ T.accept cEnd

theorem realizes_iff {A Q Z₁ Z₂ B : Type*} [DecidableEq Q] [DecidableEq Z₁] [DecidableEq Z₂]
    (T : TwoStackTransducer A Q Z₁ Z₂ B) (w : List A) (wOut : List B) :
    T.Realizes w wOut ↔ ∃ cEnd, TransducesFrom T w T.init wOut cEnd ∧ T.accept cEnd := Iff.rfl

/-- Determinism predicate: no epsilon rules and at most one rule per `(some a, q, top₁, top₂)`. -/
def IsDeterministic {A Q Z₁ Z₂ B : Type*} (T : TwoStackTransducer A Q Z₁ Z₂ B) : Prop :=
  (∀ r ∈ T.rules, r.input.isSome) ∧
  (∀ r₁ ∈ T.rules, ∀ r₂ ∈ T.rules,
    r₁.input = r₂.input → r₁.src = r₂.src → r₁.top₁ = r₂.top₁ → r₁.top₂ = r₂.top₂ → r₁ = r₂)

/-- Apply a single rule deterministically to `(a, c)` if it matches. -/
def detRuleStep? {A Q Z₁ Z₂ B : Type*} [DecidableEq A] [DecidableEq Q] [DecidableEq Z₁]
    [DecidableEq Z₂] (r : TwoStackRule A Q Z₁ Z₂ B) (a : A) (c : TwoStackConfig Q Z₁ Z₂) :
    Option (TwoStackConfig Q Z₁ Z₂ × List B) :=
  if r.input = some a ∧ c.state = r.src then
    match stackTopReplace? c.stack₁ r.top₁ r.push₁,
          stackTopReplace? c.stack₂ r.top₂ r.push₂ with
    | some s₁', some s₂' => some (⟨r.dst, s₁', s₂'⟩, r.out)
    | _, _ => none
  else none

/-- Search `rules` for a matching transition at `(a, c)`. -/
def detStepList? {A Q Z₁ Z₂ B : Type*} [DecidableEq A] [DecidableEq Q] [DecidableEq Z₁]
    [DecidableEq Z₂] :
    List (TwoStackRule A Q Z₁ Z₂ B) → A → TwoStackConfig Q Z₁ Z₂ →
      Option (TwoStackConfig Q Z₁ Z₂ × List B)
  | [], _, _ => none
  | r :: rs, a, c => match detRuleStep? r a c with
    | some res => some res
    | none => detStepList? rs a c

/-- Deterministic single-letter step of `T`. -/
def detStep? {A Q Z₁ Z₂ B : Type*} [DecidableEq A] [DecidableEq Q] [DecidableEq Z₁]
    [DecidableEq Z₂] (T : TwoStackTransducer A Q Z₁ Z₂ B) (a : A)
    (c : TwoStackConfig Q Z₁ Z₂) : Option (TwoStackConfig Q Z₁ Z₂ × List B) :=
  detStepList? T.rules a c

/-- Deterministic multi-step run from configuration `c` on input word `w`. -/
def detRunFrom {A Q Z₁ Z₂ B : Type*} [DecidableEq A] [DecidableEq Q] [DecidableEq Z₁]
    [DecidableEq Z₂] (T : TwoStackTransducer A Q Z₁ Z₂ B) :
    List A → TwoStackConfig Q Z₁ Z₂ → Option (List B × TwoStackConfig Q Z₁ Z₂)
  | [], c => some ([], c)
  | a :: w, c =>
    (T.detStep? a c).bind fun x =>
      (detRunFrom T w x.1).map fun res => (x.2 ++ res.1, res.2)

@[simp] theorem detRunFrom_nil {A Q Z₁ Z₂ B : Type*} [DecidableEq A] [DecidableEq Q]
    [DecidableEq Z₁] [DecidableEq Z₂] (T : TwoStackTransducer A Q Z₁ Z₂ B)
    (c : TwoStackConfig Q Z₁ Z₂) :
    T.detRunFrom [] c = some ([], c) := rfl

@[simp] theorem detRunFrom_cons {A Q Z₁ Z₂ B : Type*} [DecidableEq A] [DecidableEq Q]
    [DecidableEq Z₁] [DecidableEq Z₂] (T : TwoStackTransducer A Q Z₁ Z₂ B) (a : A) (w : List A)
    (c : TwoStackConfig Q Z₁ Z₂) :
    T.detRunFrom (a :: w) c =
      (T.detStep? a c).bind fun x =>
        (T.detRunFrom w x.1).map fun res => (x.2 ++ res.1, res.2) := rfl

private lemma detRuleStep?_eq_some_iff {A Q Z₁ Z₂ B : Type*} [DecidableEq A] [DecidableEq Q]
    [DecidableEq Z₁] [DecidableEq Z₂] (r : TwoStackRule A Q Z₁ Z₂ B) (a : A)
    (c c' : TwoStackConfig Q Z₁ Z₂) (out : List B) :
    detRuleStep? r a c = some (c', out) ↔
      r.input = some a ∧ RuleApplies r c c' ∧ out = r.out := by
  unfold detRuleStep?
  split_ifs with hcond
  · cases hs₁ : stackTopReplace? c.stack₁ r.top₁ r.push₁ with
    | none => simp [RuleApplies, hs₁]
    | some s₁' =>
      cases hs₂ : stackTopReplace? c.stack₂ r.top₂ r.push₂ with
      | none => simp [RuleApplies, hs₂]
      | some s₂' =>
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨hcond.1, ⟨hcond.2, hs₁, hs₂, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, h1, h2, hdst⟩, rfl⟩
          rw [hs₁] at h1; rw [hs₂] at h2
          obtain rfl := Option.some.inj h1
          obtain rfl := Option.some.inj h2
          refine ⟨?_, rfl⟩
          ext <;> simp [hdst]
  · simp only [false_iff]
    rintro ⟨hin, ⟨hst, _⟩, _⟩
    exact hcond ⟨hin, hst⟩

private lemma detStepList?_eq_some_implies {A Q Z₁ Z₂ B : Type*} [DecidableEq A] [DecidableEq Q]
    [DecidableEq Z₁] [DecidableEq Z₂] (rs : List (TwoStackRule A Q Z₁ Z₂ B)) (a : A)
    (c c' : TwoStackConfig Q Z₁ Z₂) (out : List B)
    (h : detStepList? rs a c = some (c', out)) :
    ∃ r ∈ rs, r.input = some a ∧ RuleApplies r c c' ∧ out = r.out := by
  induction rs with
  | nil => simp [detStepList?] at h
  | cons r rs ih =>
    simp only [detStepList?] at h
    cases hr : detRuleStep? r a c with
    | some res =>
      rcases res with ⟨c₁, out₁⟩
      rw [hr] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hin, happ, hout⟩ := (detRuleStep?_eq_some_iff r a c c₁ out₁).mp hr
      exact ⟨r, List.mem_cons_self, hin, happ, hout⟩
    | none =>
      rw [hr] at h
      obtain ⟨r', hr', hres⟩ := ih h
      exact ⟨r', List.mem_cons_of_mem r hr', hres⟩

theorem detStepList?_of_mem {A Q Z₁ Z₂ B : Type*} [DecidableEq A] [DecidableEq Q]
    [DecidableEq Z₁] [DecidableEq Z₂] {rs : List (TwoStackRule A Q Z₁ Z₂ B)}
    (hdet : ∀ r₁ ∈ rs, ∀ r₂ ∈ rs,
      r₁.input = r₂.input → r₁.src = r₂.src → r₁.top₁ = r₂.top₁ → r₁.top₂ = r₂.top₂ → r₁ = r₂)
    {r : TwoStackRule A Q Z₁ Z₂ B} (hr : r ∈ rs) {a : A} (hin : r.input = some a)
    {c c' : TwoStackConfig Q Z₁ Z₂} (happ : RuleApplies r c c') :
    detStepList? rs a c = some (c', r.out) := by
  induction rs with
  | nil => cases hr
  | cons r₀ rs ih =>
    have hdet' : ∀ r₁ ∈ rs, ∀ r₂ ∈ rs,
        r₁.input = r₂.input → r₁.src = r₂.src → r₁.top₁ = r₂.top₁ → r₁.top₂ = r₂.top₂ →
          r₁ = r₂ :=
      fun x hx y hy => hdet x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    simp only [detStepList?]
    cases hr₀ : detRuleStep? r₀ a c with
    | some res =>
      obtain ⟨hin₀, happ₀, _⟩ := (detRuleStep?_eq_some_iff r₀ a c res.1 res.2).mp hr₀
      obtain ⟨stk₁, hstk₁, _⟩ := stackTopReplace?_eq_some_iff.mp happ.2.1
      obtain ⟨stk₂, hstk₂, _⟩ := stackTopReplace?_eq_some_iff.mp happ.2.2.1
      obtain ⟨stk₁₀, hstk₁₀, _⟩ := stackTopReplace?_eq_some_iff.mp happ₀.2.1
      obtain ⟨stk₂₀, hstk₂₀, _⟩ := stackTopReplace?_eq_some_iff.mp happ₀.2.2.1
      have htop₁ : r₀.top₁ = r.top₁ := by
        rw [hstk₁] at hstk₁₀
        have := congrArg List.getLast? hstk₁₀
        simp at this
        exact this.symm
      have htop₂ : r₀.top₂ = r.top₂ := by
        rw [hstk₂] at hstk₂₀
        have := congrArg List.getLast? hstk₂₀
        simp at this
        exact this.symm
      have heq : r₀ = r :=
        hdet r₀ List.mem_cons_self r hr (hin₀.trans hin.symm)
          (happ₀.1.symm.trans happ.1) htop₁ htop₂
      subst heq
      have hr' := (detRuleStep?_eq_some_iff r₀ a c c' r₀.out).mpr ⟨hin, happ, rfl⟩
      rw [hr₀] at hr'
      exact hr'
    | none =>
      rcases List.mem_cons.mp hr with rfl | hr_tail
      · have hsome := (detRuleStep?_eq_some_iff r a c c' r.out).mpr ⟨hin, happ, rfl⟩
        rw [hr₀] at hsome
        cases hsome
      · exact ih hdet' hr_tail

theorem detStepList?_eq_none_of_forall {A Q Z₁ Z₂ B : Type*} [DecidableEq A] [DecidableEq Q]
    [DecidableEq Z₁] [DecidableEq Z₂] {rs : List (TwoStackRule A Q Z₁ Z₂ B)} {a : A}
    {c : TwoStackConfig Q Z₁ Z₂}
    (h : ∀ r ∈ rs, ∀ c', ¬ (r.input = some a ∧ RuleApplies r c c')) :
    detStepList? rs a c = none := by
  cases hs : detStepList? rs a c with
  | none => rfl
  | some res =>
    obtain ⟨r, hr, hin, happ, _⟩ := detStepList?_eq_some_implies rs a c res.1 res.2 hs
    exact absurd ⟨hin, happ⟩ (h r hr res.1)

/-- For deterministic two-stack transducers, relational transduction `TransducesFrom` agrees
identically with `detRunFrom`. -/
theorem transducesFrom_iff_detRunFrom {A Q Z₁ Z₂ B : Type*} [DecidableEq A] [DecidableEq Q]
    [DecidableEq Z₁] [DecidableEq Z₂] (T : TwoStackTransducer A Q Z₁ Z₂ B)
    (hdet : T.IsDeterministic) (w : List A) (c : TwoStackConfig Q Z₁ Z₂)
    (wOut : List B) (c' : TwoStackConfig Q Z₁ Z₂) :
    T.TransducesFrom w c wOut c' ↔ T.detRunFrom w c = some (wOut, c') := by
  constructor
  · intro htr
    induction htr with
    | refl _ => simp
    | stepEps hr hin _ _ =>
      have := hdet.1 _ hr
      rw [hin] at this
      simp at this
    | stepConsume hr hin happ _ ih =>
      have hstep := detStepList?_of_mem hdet.2 hr hin happ
      change T.detStep? _ _ = _ at hstep
      simp [detRunFrom_cons, hstep, ih]
  · intro hrun
    induction w generalizing c wOut with
    | nil =>
      simp only [detRunFrom_nil, Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact TransducesFrom.refl _
    | cons a w ih =>
      simp only [detRunFrom_cons] at hrun
      cases hs : T.detStep? a c with
      | none => rw [hs] at hrun; simp at hrun
      | some x =>
        rcases x with ⟨c₁, u⟩
        rw [hs] at hrun
        simp only [Option.bind_some] at hrun
        cases hr : T.detRunFrom w c₁ with
        | none => rw [hr] at hrun; simp at hrun
        | some res =>
          rcases res with ⟨wOut', c₂⟩
          rw [hr] at hrun
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrun
          rcases hrun with ⟨rfl, rfl⟩
          obtain ⟨r, hr_mem, hin, happ, rfl⟩ := detStepList?_eq_some_implies T.rules a c c₁ u hs
          exact TransducesFrom.stepConsume hr_mem hin happ (ih c₁ wOut' hr)

end TwoStackTransducer

/-! ### The 11-rule $p = 1$ pushdown transducer (`lines 2436–2508`) -/

/-- Unary stack alphabet `Z = {o, ι}` (`sixsteps.tex`, line 2443). -/
inductive UnaryStackLetter : Type
  | o : UnaryStackLetter
  | iota : UnaryStackLetter
  deriving DecidableEq, Repr

/-- Unary stack encoding `encodeUnary m = o ι^m` (`sixsteps.tex`, line 2474), ordered
bottom-to-top left-to-right. -/
def encodeUnary (m : ℕ) : List UnaryStackLetter :=
  .o :: List.replicate m .iota

theorem encodeUnary_def (m : ℕ) : encodeUnary m = .o :: List.replicate m .iota := rfl

@[simp] theorem encodeUnary_zero : encodeUnary 0 = [.o] := rfl

theorem encodeUnary_succ (m : ℕ) :
    encodeUnary (m + 1) = encodeUnary m ++ [.iota] := by
  simp [encodeUnary, List.replicate_succ']

@[simp] theorem encodeUnary_ne_nil (m : ℕ) : encodeUnary m ≠ [] := by
  simp [encodeUnary]

theorem encodeUnary_injective : Function.Injective encodeUnary := by
  intro a b h
  have hlen := congrArg List.length h
  simp only [encodeUnary, List.length_cons, List.length_replicate] at hlen
  omega

theorem stackTopReplace?_encodeUnary_zero_o (push : List UnaryStackLetter) :
    stackTopReplace? (encodeUnary 0) .o push = some push := by
  simp [encodeUnary]

theorem stackTopReplace?_encodeUnary_zero_iota (push : List UnaryStackLetter) :
    stackTopReplace? (encodeUnary 0) .iota push = none := by
  simp [encodeUnary]

@[simp] theorem stackTopReplace?_encodeUnary_succ_iota (m : ℕ)
    (push : List UnaryStackLetter) :
    stackTopReplace? (encodeUnary (m + 1)) .iota push = some (encodeUnary m ++ push) := by
  rw [encodeUnary_succ, stackTopReplace?_append_singleton]
  simp

@[simp] theorem stackTopReplace?_encodeUnary_succ_o (m : ℕ) (push : List UnaryStackLetter) :
    stackTopReplace? (encodeUnary (m + 1)) .o push = none := by
  rw [encodeUnary_succ, stackTopReplace?_append_singleton]
  simp

/-- Top letter of `encodeUnary m` is `.o` when `m = 0` and `.iota` when `m > 0`. -/
def unaryTop : ℕ → UnaryStackLetter
  | 0 => .o
  | _ + 1 => .iota

@[simp] theorem unaryTop_zero : unaryTop 0 = .o := rfl
@[simp] theorem unaryTop_succ (m : ℕ) : unaryTop (m + 1) = .iota := rfl

theorem stackTopReplace?_encodeUnary_add (m k : ℕ) :
    stackTopReplace? (encodeUnary m) (unaryTop m)
      (unaryTop m :: List.replicate k .iota) = some (encodeUnary (m + k)) := by
  cases m with
  | zero => simp [encodeUnary]
  | succ m =>
    rw [unaryTop_succ, stackTopReplace?_encodeUnary_succ_iota]
    have hadd : m + 1 + k = m + (1 + k) := by omega
    rw [hadd]
    simp [encodeUnary, List.replicate_add]

theorem stackTopReplace?_encodeUnary_match_iff (m : ℕ) (top : UnaryStackLetter)
    (push : List UnaryStackLetter) :
    (stackTopReplace? (encodeUnary m) top push).isSome ↔ top = unaryTop m := by
  cases m <;> cases top <;> simp

/-- The 11 explicit transition rules of lines 2484–2496 in `sixsteps.tex`. -/
def tandemRules :
    List (TwoStackRule MotzkinStep Unit UnaryStackLetter UnaryStackLetter TandemStep) :=
  [ ⟨some .up, (), .o, [.o, .iota], .o, [.o], (), [.north]⟩,
    ⟨some .up, (), .o, [.o, .iota], .iota, [.iota], (), [.north]⟩,
    ⟨some .up, (), .iota, [.iota, .iota], .o, [.o], (), [.north]⟩,
    ⟨some .up, (), .iota, [.iota, .iota], .iota, [.iota], (), [.north]⟩,
    ⟨some .level, (), .o, [.o], .o, [.o], (), [.north]⟩,
    ⟨some .level, (), .o, [.o], .iota, [.iota], (), [.north]⟩,
    ⟨some .level, (), .iota, [], .o, [.o, .iota], (), [.southEast]⟩,
    ⟨some .level, (), .iota, [], .iota, [.iota, .iota], (), [.southEast]⟩,
    ⟨some .down, (), .iota, [], .o, [.o], (), [.southEast]⟩,
    ⟨some .down, (), .o, [.o], .iota, [], (), [.west]⟩,
    ⟨some .down, (), .iota, [.iota], .iota, [], (), [.west]⟩ ]

/-- Accepting configuration predicate literally stated at line 2448 (`K = F × {ε} × {ε}`). -/
def tandemTransducerPaperAccept
    (c : TwoStackConfig Unit UnaryStackLetter UnaryStackLetter) : Prop :=
  c.stack₁ = [] ∧ c.stack₂ = []

/-- Two-stack pushdown transducer `𝕋` of Section 5 with the 11 explicit rules `tandemRules`
and corrected acceptance set `K = {((), [o], [o])}` (`v = 0, h = 0`). -/
def tandemTransducer :
    TwoStackTransducer MotzkinStep Unit UnaryStackLetter UnaryStackLetter TandemStep where
  init := ⟨(), [.o], [.o]⟩
  accept c := c = ⟨(), [.o], [.o]⟩
  rules := tandemRules

/-- The 11-rule $p = 1$ pushdown transducer `tandemTransducer` is deterministic. -/
theorem tandemTransducer_deterministic : tandemTransducer.IsDeterministic := by
  refine ⟨fun r hr => ?_, fun r₁ hr₁ r₂ hr₂ => ?_⟩
  · simp only [tandemTransducer, tandemRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [tandemTransducer, tandemRules, List.mem_cons, List.not_mem_nil,
      or_false] at hr₁ hr₂
    rcases hr₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro hi hs ht1 ht2 <;> simp_all

/-- Step-by-step simulation of `phi1Step` by `tandemTransducer`: note that the 11 rules of lines
2484–2496 encode `v` in stack 1 and `h` in stack 2 (`(encodeUnary v, encodeUnary h)`). -/
theorem tandemTransducer_detStep_eq (m : MotzkinStep) (h v : ℕ) :
    tandemTransducer.detStep? m ⟨(), encodeUnary v, encodeUnary h⟩ =
      (phi1Step m h v).map fun r => (⟨(), encodeUnary r.2.1, encodeUnary r.1⟩, [r.2.2]) := by
  cases m with
  | up =>
    cases v with
    | zero =>
      cases h <;>
        simp [TwoStackTransducer.detStep?, tandemTransducer, tandemRules,
          TwoStackTransducer.detStepList?, TwoStackTransducer.detRuleStep?, encodeUnary_succ]
    | succ v =>
      cases h <;>
        simp [TwoStackTransducer.detStep?, tandemTransducer, tandemRules,
          TwoStackTransducer.detStepList?, TwoStackTransducer.detRuleStep?, encodeUnary_succ,
          List.append_assoc]
  | level =>
    cases v with
    | zero =>
      cases h <;>
        simp [TwoStackTransducer.detStep?, tandemTransducer, tandemRules,
          TwoStackTransducer.detStepList?, TwoStackTransducer.detRuleStep?, encodeUnary_succ]
    | succ v =>
      cases h <;>
        simp [TwoStackTransducer.detStep?, tandemTransducer, tandemRules,
          TwoStackTransducer.detStepList?, TwoStackTransducer.detRuleStep?, encodeUnary_succ,
          List.append_assoc]
  | down =>
    cases h with
    | zero =>
      cases v <;>
        simp [TwoStackTransducer.detStep?, tandemTransducer, tandemRules,
          TwoStackTransducer.detStepList?, TwoStackTransducer.detRuleStep?]
    | succ h =>
      cases v <;>
        simp [TwoStackTransducer.detStep?, tandemTransducer, tandemRules,
          TwoStackTransducer.detStepList?, TwoStackTransducer.detRuleStep?, encodeUnary_succ]

/-- Multi-step simulation of `phi1RunFrom` by `tandemTransducer.detRunFrom` with `(v, h)` encoded
as `(encodeUnary v, encodeUnary h)`. -/
theorem tandemTransducer_simulates_phi1RunFrom (w : List MotzkinStep) (h v : ℕ) :
    tandemTransducer.detRunFrom w ⟨(), encodeUnary v, encodeUnary h⟩ =
      (phi1RunFrom w h v).map fun r => (r.1, ⟨(), encodeUnary r.2.2, encodeUnary r.2.1⟩) := by
  induction w generalizing h v with
  | nil => simp
  | cons m w ih =>
    simp only [TwoStackTransducer.detRunFrom_cons, phi1RunFrom_cons, tandemTransducer_detStep_eq]
    cases phi1Step m h v with
    | none => simp
    | some x =>
      rcases x with ⟨h₁, v₁, a⟩
      simp only [Option.map_some, Option.bind_some, ih h₁ v₁]
      cases phi1RunFrom w h₁ v₁ with
      | none => simp
      | some r => simp

/-- Nonemptiness invariant (`lines 2471–2474`): starting from `((), [.o], [.o])`, every
reachable configuration has unary-encoded (hence nonempty) stacks. -/
theorem tandemTransducer_stacks_nonempty {w : List MotzkinStep} {wOut : List TandemStep}
    {cEnd : TwoStackConfig Unit UnaryStackLetter UnaryStackLetter}
    (htr : tandemTransducer.TransducesFrom w tandemTransducer.init wOut cEnd) :
    cEnd.stack₁ ≠ [] ∧ cEnd.stack₂ ≠ [] := by
  rw [TwoStackTransducer.transducesFrom_iff_detRunFrom _ tandemTransducer_deterministic] at htr
  change tandemTransducer.detRunFrom w ⟨(), encodeUnary 0, encodeUnary 0⟩ = some (wOut, cEnd) at htr
  rw [tandemTransducer_simulates_phi1RunFrom] at htr
  cases hrun : phi1RunFrom w 0 0 with
  | none => rw [hrun] at htr; simp at htr
  | some r =>
    rw [hrun] at htr
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at htr
    rcases htr with ⟨_, rfl⟩
    exact ⟨encodeUnary_ne_nil r.2.2, encodeUnary_ne_nil r.2.1⟩

/-- Discrepancy witness (`sixsteps.tex`, line 2448): with the literal accepting set
$K = F \times \{\epsilon\} \times \{\epsilon\}$ (`tandemTransducerPaperAccept`), no word `w`
at all (not even the empty word `[]`) is accepted by the 11-rule machine. -/
theorem tandemTransducer_paper_accept_empty (w : List MotzkinStep) (wOut : List TandemStep) :
    ¬ ∃ cEnd, tandemTransducer.TransducesFrom w tandemTransducer.init wOut cEnd ∧
      tandemTransducerPaperAccept cEnd := by
  rintro ⟨cEnd, htr, hacc⟩
  exact (tandemTransducer_stacks_nonempty htr).1 hacc.1

/-- With corrected acceptance set `K = {((), [.o], [.o])}`, `tandemTransducer` realizes `phi1`
on Motzkin words (`IsMotzkinWord w` and `phi1 w = some wBar`). -/
theorem tandemTransducer_realizes_phi1 (w : List MotzkinStep) (wBar : List TandemStep) :
    tandemTransducer.Realizes w wBar ↔ IsMotzkinWord w ∧ phi1 w = some wBar := by
  rw [TwoStackTransducer.realizes_iff]
  constructor
  · rintro ⟨cEnd, htr, hacc⟩
    rw [TwoStackTransducer.transducesFrom_iff_detRunFrom _ tandemTransducer_deterministic] at htr
    change tandemTransducer.detRunFrom w ⟨(), encodeUnary 0, encodeUnary 0⟩ = some (wBar, cEnd)
      at htr
    rw [tandemTransducer_simulates_phi1RunFrom] at htr
    cases hrun : phi1RunFrom w 0 0 with
    | none => rw [hrun] at htr; simp at htr
    | some r =>
      rcases r with ⟨wBar', h', v'⟩
      rw [hrun] at htr
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at htr
      rcases htr with ⟨rfl, rfl⟩
      change TwoStackConfig.mk () (encodeUnary v') (encodeUnary h') = ⟨(), [.o], [.o]⟩ at hacc
      have hv0 : v' = 0 :=
        encodeUnary_injective (by simpa using congrArg TwoStackConfig.stack₁ hacc)
      have hh0 : h' = 0 :=
        encodeUnary_injective (by simpa using congrArg TwoStackConfig.stack₂ hacc)
      subst hv0 hh0
      exact ⟨(phi1RunFrom_eq_some_zero_iff w).mp ⟨wBar', hrun⟩,
        phi1_eq_some_of_phi1RunFrom hrun⟩
  · rintro ⟨hw, hphi⟩
    obtain ⟨wBar', hrun, _⟩ := phi1_of_isMotzkinWord hw
    have hphi' : phi1 w = some wBar' := phi1_eq_some_of_phi1RunFrom hrun
    rw [hphi] at hphi'
    obtain rfl := Option.some.inj hphi'
    refine ⟨⟨(), [.o], [.o]⟩, ?_, rfl⟩
    rw [TwoStackTransducer.transducesFrom_iff_detRunFrom _ tandemTransducer_deterministic]
    change tandemTransducer.detRunFrom w ⟨(), encodeUnary 0, encodeUnary 0⟩ = _
    rw [tandemTransducer_simulates_phi1RunFrom, hrun]
    rfl

/-- `tandemTransducer` realizes the inverse relation of $\psi$ on quarter-plane 1-tandem
words. -/
theorem tandemTransducer_realizes_iff_psi1 (w : List MotzkinStep) (wBar : List TandemStep) :
    tandemTransducer.Realizes w wBar ↔ IsTandemWord wBar ∧ psi1 wBar = w := by
  rw [tandemTransducer_realizes_phi1]
  constructor
  · rintro ⟨hw, hphi⟩
    obtain ⟨wBar', hrun, htd, _⟩ := phi1_of_isMotzkinWord hw
    have hphi' : phi1 w = some wBar' := phi1_eq_some_of_phi1RunFrom hrun
    rw [hphi] at hphi'
    obtain rfl := Option.some.inj hphi'
    exact ⟨htd, psi1_phi1_eq_of_end_eq w hrun⟩
  · rintro ⟨htd, rfl⟩
    obtain ⟨_, _, _, hphi, _⟩ := psi1_of_isTandemWord htd
    exact ⟨(psi1_of_isTandemWord htd).2.1, hphi⟩

/-- Discrepancy witness (`sixsteps.tex`, lines 2475–2476 vs lines 2484–2496): after reading `[.up]`
from `((), [.o], [.o])`, `phi1RunFrom [.up] 0 0 = some ([.north], 0, 1)` (`h = 0, v = 1`),
whereas the 11 literal rules reach `((), [.o, .iota], [.o])` (`stack₁ = encodeUnary 1`,
`stack₂ = encodeUnary 0`), showing stack 1 tracks `v` and stack 2 tracks `h`. -/
theorem tandemTransducer_stack_order_witness :
    phi1RunFrom [.up] 0 0 = some ([.north], 0, 1) ∧
    tandemTransducer.TransducesFrom [.up] tandemTransducer.init [.north]
      ⟨(), encodeUnary 1, encodeUnary 0⟩ ∧
    encodeUnary 1 ≠ encodeUnary 0 := by
  refine ⟨by decide, ?_, fun h => by have := encodeUnary_injective h; omega⟩
  rw [TwoStackTransducer.transducesFrom_iff_detRunFrom _ tandemTransducer_deterministic]
  decide

/-! ### General-$p$ pushdown transducer (`lines 2509–2517, 2529–2532`) -/

/-- First-stack alphabet `Z₁ = {o} ∪ A_p` for the general-$p$ pushdown transducer
(`sixsteps.tex`, line 2516). `none` denotes the bottom marker $o$. -/
abbrev GenPStack₁ (p : ℕ) : Type := Option (StackLetter p)

/-- Bottom-to-top encoding of stack `H : List (StackLetter p)` in `(GenPStack₁ p)*`. -/
def encodeStack₁ {p : ℕ} (H : List (StackLetter p)) : List (GenPStack₁ p) :=
  none :: (H.reverse.map some)

theorem encodeStack₁_def {p : ℕ} (H : List (StackLetter p)) :
    encodeStack₁ H = none :: (H.reverse.map some) := rfl

@[simp] theorem encodeStack₁_nil (p : ℕ) : encodeStack₁ ([] : List (StackLetter p)) = [none] := rfl

theorem encodeStack₁_cons {p : ℕ} (a : StackLetter p) (H : List (StackLetter p)) :
    encodeStack₁ (a :: H) = encodeStack₁ H ++ [some a] := by
  simp [encodeStack₁]

@[simp] theorem encodeStack₁_ne_nil {p : ℕ} (H : List (StackLetter p)) :
    encodeStack₁ H ≠ [] := by simp [encodeStack₁]

theorem encodeStack₁_injective {p : ℕ} : Function.Injective (@encodeStack₁ p) := by
  intro H₁ H₂ h
  have h1 : H₁.reverse.map some = H₂.reverse.map some := by simpa [encodeStack₁] using h
  have h2 : H₁.reverse = H₂.reverse :=
    List.map_injective_iff.mpr (fun _ _ => Option.some.inj) h1
  exact List.reverse_injective h2

theorem stackTopReplace?_encodeStack₁_nil_none {p : ℕ}
    (push : List (GenPStack₁ p)) :
    stackTopReplace? (encodeStack₁ ([] : List (StackLetter p))) none push = some push := by
  simp [encodeStack₁]

theorem stackTopReplace?_encodeStack₁_nil_some {p : ℕ} (a : StackLetter p)
    (push : List (GenPStack₁ p)) :
    stackTopReplace? (encodeStack₁ ([] : List (StackLetter p))) (some a) push = none := by
  simp [encodeStack₁]

@[simp] theorem stackTopReplace?_encodeStack₁_cons_some {p : ℕ} (a b : StackLetter p)
    (H : List (StackLetter p)) (push : List (GenPStack₁ p)) :
    stackTopReplace? (encodeStack₁ (a :: H)) (some b) push =
      if a = b then some (encodeStack₁ H ++ push) else none := by
  rw [encodeStack₁_cons, stackTopReplace?_append_singleton]
  simp

@[simp] theorem stackTopReplace?_encodeStack₁_cons_none {p : ℕ} (a : StackLetter p)
    (H : List (StackLetter p)) (push : List (GenPStack₁ p)) :
    stackTopReplace? (encodeStack₁ (a :: H)) none push = none := by
  rw [encodeStack₁_cons, stackTopReplace?_append_singleton]
  simp

/-- Top letter of `encodeStack₁ H`: `none` when `H = []` and `some a` when `H = a :: _`. -/
def genPTop₁ {p : ℕ} : List (StackLetter p) → GenPStack₁ p
  | [] => none
  | a :: _ => some a

@[simp] theorem genPTop₁_nil (p : ℕ) : genPTop₁ ([] : List (StackLetter p)) = none := rfl
@[simp] theorem genPTop₁_cons {p : ℕ} (a : StackLetter p) (H : List (StackLetter p)) :
    genPTop₁ (a :: H) = some a := rfl

theorem stackTopReplace?_encodeStack₁_match_iff {p : ℕ} (H : List (StackLetter p))
    (top : GenPStack₁ p) (push : List (GenPStack₁ p)) :
    (stackTopReplace? (encodeStack₁ H) top push).isSome ↔ top = genPTop₁ H := by
  cases H with
  | nil => cases top <;> simp
  | cons a H' =>
    cases top with
    | none => simp
    | some b =>
      rw [genPTop₁_cons, stackTopReplace?_encodeStack₁_cons_some]
      by_cases h : a = b <;> simp [h, eq_comm]

/-- Finite list enumerating all elements of `StackLetter p`. -/
def allStackLetters (p : ℕ) : List (StackLetter p) :=
  (List.finRange p).flatMap fun l =>
    (List.finRange (p - l.1)).map fun m =>
      ⟨l.1, m.1, by have := l.isLt; have := m.isLt; omega⟩

theorem mem_allStackLetters {p : ℕ} (a : StackLetter p) : a ∈ allStackLetters p := by
  rw [allStackLetters, List.mem_flatMap]
  let lf : Fin p := ⟨a.l, by have := a.sum_lt; omega⟩
  let mf : Fin (p - lf.1) := ⟨a.m, by dsimp [lf]; have := a.sum_lt; omega⟩
  exact ⟨lf, List.mem_finRange _, List.mem_map.mpr ⟨mf, List.mem_finRange _, rfl⟩⟩

private lemma nodup_flatMap_aux {α β : Type*} {f : α → List β} {xs : List α}
    (hxs : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ z ∈ f x, z ∉ f y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hf x List.mem_cons_self, ih (List.nodup_cons.mp hxs).2
      (fun y hy => hf y (List.mem_cons_of_mem x hy))
      (fun a ha b hb => hdisj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)),
      fun z hz1 w hw2 => ?_⟩
    rw [List.mem_flatMap] at hw2
    rintro rfl
    rcases hw2 with ⟨y, hy, hzy⟩
    have hxy : x ≠ y := by rintro rfl; exact (List.nodup_cons.mp hxs).1 hy
    exact hdisj x List.mem_cons_self y (List.mem_cons_of_mem x hy) hxy z hz1 hzy

theorem nodup_allStackLetters (p : ℕ) : (allStackLetters p).Nodup := by
  rw [allStackLetters]
  refine nodup_flatMap_aux (List.nodup_finRange p) (fun l _ => ?_) ?_
  · refine (List.nodup_finRange (p - l.1)).map ?_
    intro m₁ m₂ h
    ext
    exact congrArg StackLetter.m h
  · intro l₁ _ l₂ _ hne a ha₁ ha₂
    rw [List.mem_map] at ha₁ ha₂
    rcases ha₁ with ⟨m₁, _, rfl⟩
    rcases ha₂ with ⟨m₂, _, heq⟩
    exact hne (Fin.ext (congrArg StackLetter.l heq).symm)

theorem length_allStackLetters (p : ℕ) : (allStackLetters p).length = p * (p + 1) / 2 := by
  rw [allStackLetters, List.length_flatMap]
  have hmap : ((List.finRange p).map fun l : Fin p =>
      ((List.finRange (p - l.1)).map fun m : Fin (p - l.1) =>
        (⟨l.1, m.1, by have := l.isLt; have := m.isLt; omega⟩ : StackLetter p)).length) =
      (List.finRange p).map fun l : Fin p => p - l.1 := by
    congr 1; funext l; simp
  rw [hmap]
  induction p with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    have ih' : ((List.finRange k).map ((fun l : Fin (k + 1) => k + 1 - l.1) ∘ Fin.succ)).sum =
        k * (k + 1) / 2 := by
      simpa [Function.comp_def, Fin.val_succ] using ih
    rw [Fin.val_zero, Nat.sub_zero, ih']
    rcases Nat.even_mul_succ_self k with ⟨q, hq⟩
    have h1 : k * (k + 1) / 2 = q := by
      rw [hq, show q + q = 2 * q by omega, Nat.mul_div_right _ (by omega)]
    have h2 : (k + 1) * (k + 1 + 1) = 2 * (q + k + 1) := by nlinarith [hq]
    rw [h1, h2, Nat.mul_div_right _ (by omega)]
    omega

/-- Finite list enumerating all top letters in `GenPStack₁ p`. -/
def allGenPStack₁ (p : ℕ) : List (GenPStack₁ p) :=
  none :: (allStackLetters p).map some

theorem mem_allGenPStack₁ {p : ℕ} (t : GenPStack₁ p) : t ∈ allGenPStack₁ p := by
  cases t with
  | none => simp [allGenPStack₁]
  | some a =>
    simp only [allGenPStack₁, List.mem_cons, List.mem_map, Option.some.injEq]
    exact Or.inr ⟨a, mem_allStackLetters a, rfl⟩

/-- Finite list enumerating all steps in `Σ_p = {-1, 0, ..., p}`. -/
def allLukasiewiczSteps (p : ℕ) : List (LukasiewiczStep p) :=
  LukasiewiczStep.down p ::
    (List.finRange (p + 1)).map fun k => LukasiewiczStep.ofNatLe k.1 (Nat.le_of_lt_succ k.isLt)

theorem mem_allLukasiewiczSteps {p : ℕ} (μ : LukasiewiczStep p) : μ ∈ allLukasiewiczSteps p := by
  by_cases hneg : μ = LukasiewiczStep.down p
  · subst hneg; simp [allLukasiewiczSteps]
  · simp only [allLukasiewiczSteps, List.mem_cons, List.mem_map]
    right
    have hge : 0 ≤ μ.1 := by
      have := μ.2.1
      have hne : μ.1 ≠ -1 := fun h => hneg (Subtype.ext h)
      omega
    have hlt : μ.1.toNat < p + 1 := by have := μ.2.2; omega
    refine ⟨⟨μ.1.toNat, hlt⟩, List.mem_finRange _, ?_⟩
    ext
    rw [LukasiewiczStep.val_ofNatLe]
    exact Int.toNat_of_nonneg hge

/-- Single transition rule for `(μ, t₁, t₂)` implementing boxes `(T1)`–`(T7)`
(`none` on `(T8)` = `(-1, o, o)`). Here stack 1 represents `H` and stack 2 represents `v`
(`sixsteps.tex`, lines 2516 and 2531). -/
def genPRule (p : ℕ) (μ : LukasiewiczStep p) (t₁ : GenPStack₁ p) (t₂ : UnaryStackLetter) :
    Option (TwoStackRule (LukasiewiczStep p) Unit (GenPStack₁ p) UnaryStackLetter
      (PTandemStep p)) :=
  if _ : μ.1 = (p : ℤ) then
    some ⟨some μ, (), t₁, [t₁], t₂, t₂ :: List.replicate p .iota, (), [.up 0]⟩
  else if _ : 0 ≤ μ.1 then
    have hlt : μ.1.toNat < p := by have := μ.2.2; omega
    match t₂ with
    | .o => some ⟨some μ, (), t₁, [t₁], .o, .o :: List.replicate μ.1.toNat .iota, (), [.up 0]⟩
    | .iota =>
      some ⟨some μ, (), t₁, [t₁, some ⟨μ.1.toNat, 0, by omega⟩], .iota, [], (), [.southEast]⟩
  else
    match t₂, t₁ with
    | .o, none => none
    | .o, some a =>
      some ⟨some μ, (), some a, [], .o, .o :: List.replicate a.l .iota,
        (), [.up ⟨a.m + 1, by have := a.sum_lt; omega⟩]⟩
    | .iota, none =>
      some ⟨some μ, (), none, [none], .iota, [], (), [.southEast]⟩
    | .iota, some a =>
      if _ : a.l + a.m = p - 1 then
        some ⟨some μ, (), some a, [], .iota, .iota :: List.replicate a.l .iota,
          (), [.up ⟨a.m + 1, by have := a.sum_lt; omega⟩]⟩
      else
        some ⟨some μ, (), some a, [some ⟨a.l, a.m + 1, by have := a.sum_lt; omega⟩],
          .iota, [], (), [.southEast]⟩

/-- Finite rule set `γ` for the general-$p$ pushdown transducer. -/
def genPRules (p : ℕ) :
    List (TwoStackRule (LukasiewiczStep p) Unit (GenPStack₁ p) UnaryStackLetter (PTandemStep p)) :=
  (allLukasiewiczSteps p).flatMap fun μ =>
    (allGenPStack₁ p).flatMap fun t₁ =>
      [UnaryStackLetter.o, UnaryStackLetter.iota].filterMap fun t₂ => genPRule p μ t₁ t₂

/-- The `(p - 1) * p / 2` explicit `(T6)` rules (`sixsteps.tex`, lines 2529–2532):
`-1; a_{ℓ,m}/a_{ℓ,m+1}, ι/ε; -1` for `ℓ + m ≤ p - 2`. -/
def genPRulesT6 (p : ℕ) :
    List (TwoStackRule (LukasiewiczStep p) Unit (GenPStack₁ p) UnaryStackLetter (PTandemStep p)) :=
  (allStackLetters (p - 1)).map fun a =>
    ⟨some (LukasiewiczStep.down p), (),
      some ⟨a.l, a.m, by have := a.sum_lt; omega⟩,
      [some ⟨a.l, a.m + 1, by have := a.sum_lt; omega⟩],
      .iota, [], (), [.southEast]⟩

theorem length_genPRulesT6 (p : ℕ) :
    (genPRulesT6 p).length = (p - 1) * p / 2 := by
  rw [genPRulesT6, List.length_map, length_allStackLetters (p - 1)]
  cases p with
  | zero => simp
  | succ k => simp

theorem nodup_genPRulesT6 (p : ℕ) : (genPRulesT6 p).Nodup := by
  rw [genPRulesT6]
  refine (nodup_allStackLetters (p - 1)).map ?_
  intro a b h
  have htop : (⟨a.l, a.m, by have := a.sum_lt; omega⟩ : StackLetter p) =
      ⟨b.l, b.m, by have := b.sum_lt; omega⟩ :=
    Option.some.inj (congrArg TwoStackRule.top₁ h)
  have hl : a.l = b.l := congrArg (@StackLetter.l p) htop
  have hm : a.m = b.m := congrArg (@StackLetter.m p) htop
  ext <;> assumption

theorem genPRulesT6_subset_genPRules {p : ℕ} (hp : 1 ≤ p) :
    ∀ r ∈ genPRulesT6 p, r ∈ genPRules p := by
  intro r hr
  rw [genPRulesT6, List.mem_map] at hr
  rcases hr with ⟨a, _, rfl⟩
  rw [genPRules, List.mem_flatMap]
  refine ⟨LukasiewiczStep.down p, mem_allLukasiewiczSteps _, List.mem_flatMap.mpr ?_⟩
  let a' : StackLetter p := ⟨a.l, a.m, by have := a.sum_lt; omega⟩
  refine ⟨some a', mem_allGenPStack₁ _, List.mem_filterMap.mpr ⟨.iota, by simp, ?_⟩⟩
  have hlt : a.l + a.m < p - 1 := a.sum_lt
  have hnep : (-1 : ℤ) ≠ (p : ℤ) := by omega
  have hnesum : a'.l + a'.m ≠ p - 1 := by dsimp [a']; omega
  simp [genPRule, hnep, hnesum, a']

/-- General-$p$ two-stack pushdown transducer (`sixsteps.tex`, lines 2509–2517). -/
def genPTransducer (p : ℕ) :
    TwoStackTransducer (LukasiewiczStep p) Unit (GenPStack₁ p) UnaryStackLetter
      (PTandemStep p) where
  init := ⟨(), [none], [.o]⟩
  accept c := c = ⟨(), [none], [.o]⟩
  rules := genPRules p

private lemma genPRule_keys {p : ℕ} {μ : LukasiewiczStep p} {t₁ : GenPStack₁ p}
    {t₂ : UnaryStackLetter} {r : TwoStackRule _ _ _ _ _} (h : genPRule p μ t₁ t₂ = some r) :
    r.input = some μ ∧ r.src = () ∧ r.top₁ = t₁ ∧ r.top₂ = t₂ := by
  unfold genPRule at h
  split_ifs at h with h1 h2
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases t₂ <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · cases t₂ <;> cases t₁
    · cases h
    · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only at h
      split_ifs at h <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem genPTransducer_deterministic (p : ℕ) : (genPTransducer p).IsDeterministic := by
  refine ⟨fun r hr => ?_, fun r₁ hr₁ r₂ hr₂ hin hsrc ht1 ht2 => ?_⟩
  · rw [genPTransducer, genPRules, List.mem_flatMap] at hr
    rcases hr with ⟨μ, _, h1⟩
    rw [List.mem_flatMap] at h1
    rcases h1 with ⟨t₁, _, h2⟩
    rw [List.mem_filterMap] at h2
    rcases h2 with ⟨t₂, _, h3⟩
    rw [(genPRule_keys h3).1]; rfl
  · rw [genPTransducer, genPRules, List.mem_flatMap] at hr₁ hr₂
    rcases hr₁ with ⟨μ₁, _, h1₁⟩; rcases hr₂ with ⟨μ₂, _, h1₂⟩
    rw [List.mem_flatMap] at h1₁ h1₂
    rcases h1₁ with ⟨t₁₁, _, h2₁⟩; rcases h1₂ with ⟨t₁₂, _, h2₂⟩
    rw [List.mem_filterMap] at h2₁ h2₂
    rcases h2₁ with ⟨t₂₁, _, h3₁⟩; rcases h2₂ with ⟨t₂₂, _, h3₂⟩
    have hk₁ := genPRule_keys h3₁
    have hk₂ := genPRule_keys h3₂
    rw [hk₁.1, hk₂.1] at hin
    obtain rfl := Option.some.inj hin
    rw [hk₁.2.2.1, hk₂.2.2.1] at ht1; subst ht1
    rw [hk₁.2.2.2, hk₂.2.2.2] at ht2; subst ht2
    rw [h3₁] at h3₂
    exact Option.some.inj h3₂

private lemma mem_genPRules_of_genPRule {p : ℕ} {μ : LukasiewiczStep p} {t₁ : GenPStack₁ p}
    {t₂ : UnaryStackLetter}
    {r : TwoStackRule (LukasiewiczStep p) Unit (GenPStack₁ p) UnaryStackLetter (PTandemStep p)}
    (hr : genPRule p μ t₁ t₂ = some r) : r ∈ genPRules p := by
  rw [genPRules, List.mem_flatMap]
  refine ⟨μ, mem_allLukasiewiczSteps μ, List.mem_flatMap.mpr ?_⟩
  refine ⟨t₁, mem_allGenPStack₁ t₁, List.mem_filterMap.mpr ⟨t₂, by cases t₂ <;> simp, hr⟩⟩

private lemma genPTransducer_step_of_rule {p : ℕ} {μ : LukasiewiczStep p} {t₁ : GenPStack₁ p}
    {t₂ : UnaryStackLetter} {push₁ : List (GenPStack₁ p)} {push₂ : List UnaryStackLetter}
    {a : PTandemStep p}
    (hr : genPRule p μ t₁ t₂ = some ⟨some μ, (), t₁, push₁, t₂, push₂, (), [a]⟩)
    {H H' : List (StackLetter p)} {v v' : ℕ}
    (h1 : stackTopReplace? (encodeStack₁ H) t₁ push₁ = some (encodeStack₁ H'))
    (h2 : stackTopReplace? (encodeUnary v) t₂ push₂ = some (encodeUnary v')) :
    (genPTransducer p).detStep? μ ⟨(), encodeStack₁ H, encodeUnary v⟩ =
      some (⟨(), encodeStack₁ H', encodeUnary v'⟩, [a]) :=
  TwoStackTransducer.detStepList?_of_mem (genPTransducer_deterministic p).2
    (mem_genPRules_of_genPRule hr) rfl ⟨rfl, h1, h2, rfl⟩

private lemma genPTransducer_detStep_eq {p : ℕ} (μ : LukasiewiczStep p)
    (H : List (StackLetter p)) (v : ℕ) :
    (genPTransducer p).detStep? μ ⟨(), encodeStack₁ H, encodeUnary v⟩ =
      (lrStep μ H v).map fun r => (⟨(), encodeStack₁ r.1, encodeUnary r.2.1⟩, [r.2.2]) := by
  have hsame : stackTopReplace? (encodeStack₁ H) (genPTop₁ H) [genPTop₁ H] =
      some (encodeStack₁ H) := by cases H <;> simp [encodeStack₁_cons]
  by_cases htop : μ.1 = (p : ℤ)
  · rw [lrStep_def]; simp only [htop, ↓reduceDIte, Option.map_some]
    exact genPTransducer_step_of_rule
      (t₁ := genPTop₁ H) (t₂ := unaryTop v) (by simp [genPRule, htop]) hsame
      (stackTopReplace?_encodeUnary_add v p)
  · by_cases hnn : 0 ≤ μ.1
    · have hlt : μ.1.toNat < p := by have := μ.2.2; omega
      cases v with
      | zero =>
        rw [lrStep_def]; simp only [htop, ↓reduceDIte, hnn, ↓reduceIte, Option.map_some]
        exact genPTransducer_step_of_rule
          (t₁ := genPTop₁ H) (t₂ := .o) (push₁ := [genPTop₁ H])
          (push₂ := .o :: List.replicate μ.1.toNat .iota)
          (by simp [genPRule, htop, hnn]) hsame (by simp [encodeUnary])
      | succ v' =>
        rw [lrStep_def]; simp only [htop, ↓reduceDIte, hnn, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte, Nat.add_sub_cancel, Option.map_some]
        have h1 : stackTopReplace? (encodeStack₁ H) (genPTop₁ H)
            [genPTop₁ H, some ⟨μ.1.toNat, 0, hlt⟩] =
            some (encodeStack₁ (⟨μ.1.toNat, 0, hlt⟩ :: H)) := by
          cases H with
          | nil => simp [encodeStack₁]
          | cons a H' =>
            rw [genPTop₁_cons, stackTopReplace?_encodeStack₁_cons_some]
            simp [encodeStack₁_cons]
        exact genPTransducer_step_of_rule
          (t₁ := genPTop₁ H) (t₂ := .iota)
          (push₁ := [genPTop₁ H, some ⟨μ.1.toNat, 0, hlt⟩]) (push₂ := [])
          (by simp [genPRule, htop, hnn]) h1 (by simp)
    · cases v with
      | zero =>
        cases H with
        | nil =>
          rw [lrStep_def]; simp only [htop, ↓reduceDIte, hnn, ↓reduceIte, Option.map_none]
          apply TwoStackTransducer.detStepList?_eq_none_of_forall
          intro r hr_mem c' ⟨hin, happ⟩
          rw [genPTransducer, genPRules, List.mem_flatMap] at hr_mem
          rcases hr_mem with ⟨μ', _, h1⟩
          rw [List.mem_flatMap] at h1
          rcases h1 with ⟨t₁', _, h2⟩
          rw [List.mem_filterMap] at h2
          rcases h2 with ⟨t₂', _, h3⟩
          have hk := genPRule_keys h3
          rw [hk.1, Option.some.injEq] at hin; subst hin
          have ht₁ : t₁' = none := by
            have hs : (stackTopReplace? (encodeStack₁ ([] : List (StackLetter p)))
                r.top₁ r.push₁).isSome := by rw [happ.2.1]; rfl
            rwa [stackTopReplace?_encodeStack₁_match_iff, hk.2.2.1] at hs
          have ht₂ : t₂' = .o := by
            have hs : (stackTopReplace? (encodeUnary 0) r.top₂ r.push₂).isSome := by
              rw [happ.2.2.1]; rfl
            rwa [stackTopReplace?_encodeUnary_match_iff, hk.2.2.2] at hs
          subst ht₁ ht₂
          simp [genPRule, htop, hnn] at h3
        | cons a H' =>
          rw [lrStep_def]; simp only [htop, ↓reduceDIte, hnn, ↓reduceIte, Option.map_some]
          exact genPTransducer_step_of_rule
            (t₁ := some a) (t₂ := .o) (push₁ := [])
            (push₂ := .o :: List.replicate a.l .iota)
            (by simp [genPRule, htop, hnn]) (by simp) (by simp [encodeUnary])
      | succ v' =>
        cases H with
        | nil =>
          rw [lrStep_def]; simp only [htop, ↓reduceDIte, hnn, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceIte, Nat.add_sub_cancel, Option.map_some]
          exact genPTransducer_step_of_rule
            (t₁ := none) (t₂ := .iota) (push₁ := [none]) (push₂ := [])
            (by simp [genPRule, htop, hnn]) (by simp) (by simp)
        | cons a H' =>
          by_cases hsum : a.l + a.m = p - 1
          · rw [lrStep_def]; simp only [htop, ↓reduceDIte, hnn, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, ↓reduceIte, hsum, Option.map_some]
            have h2 : stackTopReplace? (encodeUnary (v' + 1)) .iota
                (.iota :: List.replicate a.l .iota) = some (encodeUnary (v' + 1 + a.l)) := by
              simpa [unaryTop_succ] using stackTopReplace?_encodeUnary_add (v' + 1) a.l
            exact genPTransducer_step_of_rule (t₁ := some a) (t₂ := .iota) (push₁ := [])
              (push₂ := .iota :: List.replicate a.l .iota)
              (by simp [genPRule, htop, hnn, hsum]) (by simp) h2
          · rw [lrStep_def]; simp only [htop, ↓reduceDIte, hnn, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, ↓reduceIte, hsum, Nat.add_sub_cancel, Option.map_some]
            have h1 : stackTopReplace? (encodeStack₁ (a :: H')) (some a)
                [some ⟨a.l, a.m + 1, by have := a.sum_lt; omega⟩] =
                some (encodeStack₁ (⟨a.l, a.m + 1, by have := a.sum_lt; omega⟩ :: H')) := by
              rw [stackTopReplace?_encodeStack₁_cons_some]
              simp [encodeStack₁_cons]
            exact genPTransducer_step_of_rule (t₁ := some a) (t₂ := .iota)
              (push₁ := [some ⟨a.l, a.m + 1, by have := a.sum_lt; omega⟩]) (push₂ := [])
              (by simp [genPRule, htop, hnn, hsum]) h1 (by simp)

/-- Multi-step simulation of `lrRunFrom` by `(genPTransducer p).detRunFrom` with `(H, v)` encoded
as `(encodeStack₁ H, encodeUnary v)`. -/
theorem genPTransducer_simulates_lrRunFrom {p : ℕ} (w : List (LukasiewiczStep p))
    (H : List (StackLetter p)) (v : ℕ) :
    (genPTransducer p).detRunFrom w ⟨(), encodeStack₁ H, encodeUnary v⟩ =
      (lrRunFrom w H v).map fun r => (r.1, ⟨(), encodeStack₁ r.2.1, encodeUnary r.2.2⟩) := by
  induction w generalizing H v with
  | nil => simp
  | cons μ w ih =>
    simp only [TwoStackTransducer.detRunFrom_cons, lrRunFrom_cons, genPTransducer_detStep_eq]
    cases lrStep μ H v with
    | none => simp
    | some x =>
      rcases x with ⟨H₁, v₁, a⟩
      simp only [Option.map_some, Option.bind_some, ih H₁ v₁]
      cases lrRunFrom w H₁ v₁ with
      | none => simp
      | some r => simp

/-- Nonemptiness invariant: every configuration reachable by `genPTransducer p` has nonempty
stacks. -/
theorem genPTransducer_stacks_nonempty {p : ℕ} {w : List (LukasiewiczStep p)}
    {wOut : List (PTandemStep p)} {cEnd : TwoStackConfig Unit (GenPStack₁ p) UnaryStackLetter}
    (htr : (genPTransducer p).TransducesFrom w (genPTransducer p).init wOut cEnd) :
    cEnd.stack₁ ≠ [] ∧ cEnd.stack₂ ≠ [] := by
  rw [TwoStackTransducer.transducesFrom_iff_detRunFrom _ (genPTransducer_deterministic p)] at htr
  change (genPTransducer p).detRunFrom w ⟨(), encodeStack₁ [], encodeUnary 0⟩ = some (wOut, cEnd)
    at htr
  rw [genPTransducer_simulates_lrRunFrom] at htr
  cases hrun : lrRunFrom w [] 0 with
  | none => rw [hrun] at htr; simp at htr
  | some r =>
    rw [hrun] at htr
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at htr
    rcases htr with ⟨_, rfl⟩
    exact ⟨encodeStack₁_ne_nil r.2.1, encodeUnary_ne_nil r.2.2⟩

/-- The general-$p$ pushdown transducer `genPTransducer p` realizes $\Phi_p$ on $p$-Łukasiewicz
words (`IsLukasiewiczWord w ∧ phiP w = some wBar`). -/
theorem genPTransducer_realizes_phiP {p : ℕ} (w : List (LukasiewiczStep p))
    (wBar : List (PTandemStep p)) :
    (genPTransducer p).Realizes w wBar ↔ IsLukasiewiczWord w ∧ phiP w = some wBar := by
  rw [TwoStackTransducer.realizes_iff]
  constructor
  · rintro ⟨cEnd, htr, hacc⟩
    rw [TwoStackTransducer.transducesFrom_iff_detRunFrom _ (genPTransducer_deterministic p)] at htr
    change (genPTransducer p).detRunFrom w ⟨(), encodeStack₁ [], encodeUnary 0⟩ =
      some (wBar, cEnd) at htr
    rw [genPTransducer_simulates_lrRunFrom] at htr
    cases hrun : lrRunFrom w [] 0 with
    | none => rw [hrun] at htr; simp at htr
    | some r =>
      rcases r with ⟨wBar', H', v'⟩
      rw [hrun] at htr
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at htr
      rcases htr with ⟨rfl, rfl⟩
      change TwoStackConfig.mk () (encodeStack₁ H') (encodeUnary v') = ⟨(), [none], [.o]⟩ at hacc
      have hH0 : H' = [] :=
        encodeStack₁_injective (by simpa using congrArg TwoStackConfig.stack₁ hacc)
      have hv0 : v' = 0 :=
        encodeUnary_injective (by simpa using congrArg TwoStackConfig.stack₂ hacc)
      subst hH0 hv0
      exact lrRunFrom_eq_some_nil_iff.mp hrun
  · intro hw
    have hrun : lrRunFrom w [] 0 = some (wBar, [], 0) := lrRunFrom_eq_some_nil_iff.mpr hw
    refine ⟨⟨(), [none], [.o]⟩, ?_, rfl⟩
    rw [TwoStackTransducer.transducesFrom_iff_detRunFrom _ (genPTransducer_deterministic p)]
    change (genPTransducer p).detRunFrom w ⟨(), encodeStack₁ [], encodeUnary 0⟩ = _
    rw [genPTransducer_simulates_lrRunFrom, hrun]
    rfl

/-- For `1 ≤ p`, `genPTransducer p` realizes the inverse relation of $\Psi_p$ on quarter-plane
$p$-tandem words. -/
theorem genPTransducer_realizes_iff_psiP {p : ℕ} (hp : 1 ≤ p) (w : List (LukasiewiczStep p))
    (wBar : List (PTandemStep p)) :
    (genPTransducer p).Realizes w wBar ↔ IsPTandemWord wBar ∧ psiP hp wBar = w := by
  rw [genPTransducer_realizes_phiP]
  constructor
  · rintro ⟨hw, hphi⟩
    obtain ⟨wBar', hrun, hpt, _⟩ := phiP_of_isLukasiewiczWord hw
    have hphi' : phiP w = some wBar' := phiP_eq_some_of_lrRunFrom hrun
    rw [hphi] at hphi'
    obtain rfl := Option.some.inj hphi'
    exact ⟨hpt, psiP_phiP_eq_of_end_eq hp w hrun⟩
  · rintro ⟨hpt, rfl⟩
    obtain ⟨_, hluk, _, hphi, _⟩ := psiP_of_isPTandemWord hp hpt
    exact ⟨hluk, hphi⟩

/-! ### Six-step pushdown transducer (`lines 2509–2528`) -/

/-- Explicit transition rule for `(b, t₁, t₂)` of the 6-step two-stack pushdown transducer
(`sixsteps.tex`, lines 2509–2528). Stack 1 encodes `h` and stack 2 encodes `v` in unary over
`{o, ι}`, omitting `(DE)` and `(DE')`. -/
def symRule : BicolMotzkinStep → UnaryStackLetter → UnaryStackLetter →
    Option (TwoStackRule BicolMotzkinStep Unit UnaryStackLetter UnaryStackLetter SymTandemStep)
  | ⟨.up, .solid⟩, t₁, t₂ =>
    some ⟨some ⟨.up, .solid⟩, (), t₁, [t₁], t₂, [t₂, .iota], (), [.north]⟩
  | ⟨.level, .solid⟩, t₁, .o =>
    some ⟨some ⟨.level, .solid⟩, (), t₁, [t₁], .o, [.o], (), [.north]⟩
  | ⟨.level, .solid⟩, t₁, .iota =>
    some ⟨some ⟨.level, .solid⟩, (), t₁, [t₁, .iota], .iota, [], (), [.southEast]⟩
  | ⟨.down, .solid⟩, .o, .o => none
  | ⟨.down, .solid⟩, .o, .iota =>
    some ⟨some ⟨.down, .solid⟩, (), .o, [.o], .iota, [], (), [.southEast]⟩
  | ⟨.down, .solid⟩, .iota, t₂ =>
    some ⟨some ⟨.down, .solid⟩, (), .iota, [], t₂, [t₂], (), [.west]⟩
  | ⟨.up, .striped⟩, t₁, t₂ =>
    some ⟨some ⟨.up, .striped⟩, (), t₁, [t₁, .iota], t₂, [t₂], (), [.east]⟩
  | ⟨.level, .striped⟩, .o, t₂ =>
    some ⟨some ⟨.level, .striped⟩, (), .o, [.o], t₂, [t₂], (), [.east]⟩
  | ⟨.level, .striped⟩, .iota, t₂ =>
    some ⟨some ⟨.level, .striped⟩, (), .iota, [], t₂, [t₂, .iota], (), [.northWest]⟩
  | ⟨.down, .striped⟩, .o, .o => none
  | ⟨.down, .striped⟩, .iota, .o =>
    some ⟨some ⟨.down, .striped⟩, (), .iota, [], .o, [.o], (), [.northWest]⟩
  | ⟨.down, .striped⟩, t₁, .iota =>
    some ⟨some ⟨.down, .striped⟩, (), t₁, [t₁], .iota, [], (), [.south]⟩

/-- All 6 input letters in `Σ_{1,bicol}`. -/
def allBicolMotzkinSteps : List BicolMotzkinStep :=
  [ ⟨.up, .solid⟩, ⟨.level, .solid⟩, ⟨.down, .solid⟩,
    ⟨.up, .striped⟩, ⟨.level, .striped⟩, ⟨.down, .striped⟩ ]

theorem mem_allBicolMotzkinSteps (b : BicolMotzkinStep) : b ∈ allBicolMotzkinSteps := by
  rcases b with ⟨s, c⟩
  cases c <;> cases s <;> decide

/-- Finite list of the 22 transition rules for the 6-step two-stack pushdown transducer. -/
def symRules :
    List (TwoStackRule BicolMotzkinStep Unit UnaryStackLetter UnaryStackLetter SymTandemStep) :=
  allBicolMotzkinSteps.flatMap fun b =>
    [UnaryStackLetter.o, UnaryStackLetter.iota].flatMap fun t₁ =>
      [UnaryStackLetter.o, UnaryStackLetter.iota].filterMap fun t₂ => symRule b t₁ t₂

/-- Two-stack pushdown transducer for the 6-step model (`sixsteps.tex`, lines 2509–2528). -/
def symTransducer :
    TwoStackTransducer BicolMotzkinStep Unit UnaryStackLetter UnaryStackLetter SymTandemStep where
  init := ⟨(), [.o], [.o]⟩
  accept c := c = ⟨(), [.o], [.o]⟩
  rules := symRules

theorem symTransducer_rules_length : symTransducer.rules.length = 22 := by decide

private lemma symRule_keys {b : BicolMotzkinStep} {t₁ t₂ : UnaryStackLetter}
    {r : TwoStackRule BicolMotzkinStep Unit UnaryStackLetter UnaryStackLetter SymTandemStep}
    (h : symRule b t₁ t₂ = some r) :
    r.input = some b ∧ r.src = () ∧ r.top₁ = t₁ ∧ r.top₂ = t₂ := by
  rcases b with ⟨s, c⟩
  cases c <;> cases s <;> cases t₁ <;> cases t₂ <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The 22-rule 6-step pushdown transducer `symTransducer` is deterministic. -/
theorem symTransducer_deterministic : symTransducer.IsDeterministic := by
  refine ⟨fun r hr => ?_, fun r₁ hr₁ r₂ hr₂ hin hsrc ht1 ht2 => ?_⟩
  · rw [symTransducer, symRules, List.mem_flatMap] at hr
    rcases hr with ⟨b, _, h1⟩
    rw [List.mem_flatMap] at h1
    rcases h1 with ⟨t₁, _, h2⟩
    rw [List.mem_filterMap] at h2
    rcases h2 with ⟨t₂, _, h3⟩
    rw [(symRule_keys h3).1]; rfl
  · rw [symTransducer, symRules, List.mem_flatMap] at hr₁ hr₂
    rcases hr₁ with ⟨b₁, _, h1₁⟩; rcases hr₂ with ⟨b₂, _, h1₂⟩
    rw [List.mem_flatMap] at h1₁ h1₂
    rcases h1₁ with ⟨t₁₁, _, h2₁⟩; rcases h1₂ with ⟨t₁₂, _, h2₂⟩
    rw [List.mem_filterMap] at h2₁ h2₂
    rcases h2₁ with ⟨t₂₁, _, h3₁⟩; rcases h2₂ with ⟨t₂₂, _, h3₂⟩
    have hk₁ := symRule_keys h3₁
    have hk₂ := symRule_keys h3₂
    rw [hk₁.1, hk₂.1] at hin
    obtain rfl := Option.some.inj hin
    rw [hk₁.2.2.1, hk₂.2.2.1] at ht1; subst ht1
    rw [hk₁.2.2.2, hk₂.2.2.2] at ht2; subst ht2
    rw [h3₁] at h3₂
    exact Option.some.inj h3₂

private lemma mem_symRules_of_symRule {b : BicolMotzkinStep} {t₁ t₂ : UnaryStackLetter}
    {r : TwoStackRule BicolMotzkinStep Unit UnaryStackLetter UnaryStackLetter SymTandemStep}
    (hr : symRule b t₁ t₂ = some r) : r ∈ symRules := by
  rw [symRules, List.mem_flatMap]
  refine ⟨b, mem_allBicolMotzkinSteps b, List.mem_flatMap.mpr ?_⟩
  refine ⟨t₁, by cases t₁ <;> simp, List.mem_filterMap.mpr ⟨t₂, by cases t₂ <;> simp, hr⟩⟩

private lemma symTransducer_step_of_rule {b : BicolMotzkinStep} {t₁ t₂ : UnaryStackLetter}
    {push₁ push₂ : List UnaryStackLetter} {a : SymTandemStep}
    (hr : symRule b t₁ t₂ = some ⟨some b, (), t₁, push₁, t₂, push₂, (), [a]⟩)
    {h v h' v' : ℕ}
    (h1 : stackTopReplace? (encodeUnary h) t₁ push₁ = some (encodeUnary h'))
    (h2 : stackTopReplace? (encodeUnary v) t₂ push₂ = some (encodeUnary v')) :
    symTransducer.detStep? b ⟨(), encodeUnary h, encodeUnary v⟩ =
      some (⟨(), encodeUnary h', encodeUnary v'⟩, [a]) :=
  TwoStackTransducer.detStepList?_of_mem symTransducer_deterministic.2
    (mem_symRules_of_symRule hr) rfl ⟨rfl, h1, h2, rfl⟩

private lemma symTransducer_none_of_zero_zero {b : BicolMotzkinStep}
    (hnone : symRule b .o .o = none) :
    symTransducer.detStep? b ⟨(), encodeUnary 0, encodeUnary 0⟩ = none := by
  apply TwoStackTransducer.detStepList?_eq_none_of_forall
  intro r hr_mem c' ⟨hin, happ⟩
  rw [symTransducer, symRules, List.mem_flatMap] at hr_mem
  rcases hr_mem with ⟨b', _, h1⟩
  rw [List.mem_flatMap] at h1
  rcases h1 with ⟨t₁', _, h2⟩
  rw [List.mem_filterMap] at h2
  rcases h2 with ⟨t₂', _, h3⟩
  have hk := symRule_keys h3
  rw [hk.1, Option.some.injEq] at hin; subst hin
  have ht₁ : t₁' = .o := by
    have hs : (stackTopReplace? (encodeUnary 0) r.top₁ r.push₁).isSome := by rw [happ.2.1]; rfl
    rwa [stackTopReplace?_encodeUnary_match_iff, hk.2.2.1] at hs
  have ht₂ : t₂' = .o := by
    have hs : (stackTopReplace? (encodeUnary 0) r.top₂ r.push₂).isSome := by rw [happ.2.2.1]; rfl
    rwa [stackTopReplace?_encodeUnary_match_iff, hk.2.2.2] at hs
  subst ht₁ ht₂
  rw [hnone] at h3
  cases h3

/-- Step-by-step simulation of `phiSymStep` by `symTransducer`. -/
theorem symTransducer_detStep_eq (b : BicolMotzkinStep) (h v : ℕ) :
    symTransducer.detStep? b ⟨(), encodeUnary h, encodeUnary v⟩ =
      (phiSymStep b h v).map fun r => (⟨(), encodeUnary r.1, encodeUnary r.2.1⟩, [r.2.2]) := by
  have hsame : ∀ m : ℕ,
      stackTopReplace? (encodeUnary m) (unaryTop m) [unaryTop m] = some (encodeUnary m) := by
    intro m; cases m with
    | zero => simp [encodeUnary]
    | succ m => simp [unaryTop_succ, encodeUnary_succ]
  have hinc : ∀ m : ℕ,
      stackTopReplace? (encodeUnary m) (unaryTop m) [unaryTop m, .iota] =
        some (encodeUnary (m + 1)) := by
    intro m; cases m with
    | zero => simp [encodeUnary]
    | succ m =>
      rw [unaryTop_succ, stackTopReplace?_encodeUnary_succ_iota]
      simp [encodeUnary_succ]
  rcases b with ⟨s, c⟩
  cases c with
  | solid =>
    cases s with
    | up =>
      rw [phiSymStep_up_solid, Option.map_some]
      exact symTransducer_step_of_rule
        (t₁ := unaryTop h) (t₂ := unaryTop v) rfl (hsame h) (hinc v)
    | level =>
      cases v with
      | zero =>
        rw [phiSymStep_level_solid_zero, Option.map_some]
        exact symTransducer_step_of_rule
          (t₁ := unaryTop h) (t₂ := .o) rfl (hsame h) (by simp)
      | succ v =>
        rw [phiSymStep_level_solid_succ, Option.map_some]
        exact symTransducer_step_of_rule
          (t₁ := unaryTop h) (t₂ := .iota) rfl (hinc h) (by simp)
    | down =>
      cases h with
      | zero =>
        cases v with
        | zero =>
          rw [phiSymStep_down_solid_zero_zero, Option.map_none]
          exact symTransducer_none_of_zero_zero rfl
        | succ v =>
          rw [phiSymStep_down_solid_zero_succ, Option.map_some]
          exact symTransducer_step_of_rule
            (t₁ := .o) (t₂ := .iota) rfl (by simp) (by simp)
      | succ h =>
        rw [phiSymStep_down_solid_succ, Option.map_some]
        exact symTransducer_step_of_rule
          (t₁ := .iota) (t₂ := unaryTop v) rfl (by simp) (hsame v)
  | striped =>
    cases s with
    | up =>
      rw [phiSymStep_up_striped, Option.map_some]
      exact symTransducer_step_of_rule
        (t₁ := unaryTop h) (t₂ := unaryTop v) rfl (hinc h) (hsame v)
    | level =>
      cases h with
      | zero =>
        rw [phiSymStep_level_striped_zero, Option.map_some]
        exact symTransducer_step_of_rule
          (t₁ := .o) (t₂ := unaryTop v) rfl (by simp) (hsame v)
      | succ h =>
        rw [phiSymStep_level_striped_succ, Option.map_some]
        exact symTransducer_step_of_rule
          (t₁ := .iota) (t₂ := unaryTop v) rfl (by simp) (hinc v)
    | down =>
      cases v with
      | zero =>
        cases h with
        | zero =>
          rw [phiSymStep_down_striped_zero_zero, Option.map_none]
          exact symTransducer_none_of_zero_zero rfl
        | succ h =>
          rw [phiSymStep_down_striped_succ_zero, Option.map_some]
          exact symTransducer_step_of_rule
            (t₁ := .iota) (t₂ := .o) rfl (by simp) (by simp)
      | succ v =>
        rw [phiSymStep_down_striped_succ, Option.map_some]
        cases h with
        | zero =>
          exact symTransducer_step_of_rule
            (t₁ := .o) (t₂ := .iota) (push₁ := [.o]) (push₂ := []) rfl (hsame 0) (by simp)
        | succ h' =>
          exact symTransducer_step_of_rule
            (t₁ := .iota) (t₂ := .iota) (push₁ := [.iota]) (push₂ := []) rfl
            (hsame (h' + 1)) (by simp)

/-- Multi-step simulation of `phiSymRunFrom` by `symTransducer.detRunFrom`. -/
theorem symTransducer_simulates_phiSymRunFrom (w : List BicolMotzkinStep) (h v : ℕ) :
    symTransducer.detRunFrom w ⟨(), encodeUnary h, encodeUnary v⟩ =
      (phiSymRunFrom w h v).map fun r => (r.1, ⟨(), encodeUnary r.2.1, encodeUnary r.2.2⟩) := by
  induction w generalizing h v with
  | nil => simp
  | cons b w ih =>
    simp only [TwoStackTransducer.detRunFrom_cons, phiSymRunFrom_cons, symTransducer_detStep_eq]
    cases phiSymStep b h v with
    | none => simp
    | some x =>
      rcases x with ⟨h₁, v₁, a⟩
      simp only [Option.map_some, Option.bind_some, ih h₁ v₁]
      cases phiSymRunFrom w h₁ v₁ with
      | none => simp
      | some r => simp

/-- Nonemptiness invariant: every configuration reachable by `symTransducer` has nonempty stacks. -/
theorem symTransducer_stacks_nonempty {w : List BicolMotzkinStep} {wOut : List SymTandemStep}
    {cEnd : TwoStackConfig Unit UnaryStackLetter UnaryStackLetter}
    (htr : symTransducer.TransducesFrom w symTransducer.init wOut cEnd) :
    cEnd.stack₁ ≠ [] ∧ cEnd.stack₂ ≠ [] := by
  rw [TwoStackTransducer.transducesFrom_iff_detRunFrom _ symTransducer_deterministic] at htr
  change symTransducer.detRunFrom w ⟨(), encodeUnary 0, encodeUnary 0⟩ = some (wOut, cEnd) at htr
  rw [symTransducer_simulates_phiSymRunFrom] at htr
  cases hrun : phiSymRunFrom w 0 0 with
  | none => rw [hrun] at htr; simp at htr
  | some r =>
    rw [hrun] at htr
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at htr
    rcases htr with ⟨_, rfl⟩
    exact ⟨encodeUnary_ne_nil r.2.1, encodeUnary_ne_nil r.2.2⟩

/-- The 22-rule 6-step pushdown transducer `symTransducer` realizes $\Phi_{1,\mathrm{sym}}$ on
bicoloured Motzkin words (`IsBicolMotzkinWord w ∧ phiSym w = some wBar`). -/
theorem symTransducer_realizes_phiSym (w : List BicolMotzkinStep) (wBar : List SymTandemStep) :
    symTransducer.Realizes w wBar ↔ IsBicolMotzkinWord w ∧ phiSym w = some wBar := by
  rw [TwoStackTransducer.realizes_iff]
  constructor
  · rintro ⟨cEnd, htr, hacc⟩
    rw [TwoStackTransducer.transducesFrom_iff_detRunFrom _ symTransducer_deterministic] at htr
    change symTransducer.detRunFrom w ⟨(), encodeUnary 0, encodeUnary 0⟩ = some (wBar, cEnd)
      at htr
    rw [symTransducer_simulates_phiSymRunFrom] at htr
    cases hrun : phiSymRunFrom w 0 0 with
    | none => rw [hrun] at htr; simp at htr
    | some r =>
      rcases r with ⟨wBar', h', v'⟩
      rw [hrun] at htr
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at htr
      rcases htr with ⟨rfl, rfl⟩
      change TwoStackConfig.mk () (encodeUnary h') (encodeUnary v') = ⟨(), [.o], [.o]⟩ at hacc
      have hh0 : h' = 0 :=
        encodeUnary_injective (by simpa using congrArg TwoStackConfig.stack₁ hacc)
      have hv0 : v' = 0 :=
        encodeUnary_injective (by simpa using congrArg TwoStackConfig.stack₂ hacc)
      subst hh0 hv0
      exact ⟨(phiSymRunFrom_eq_some_zero_iff w).mp ⟨wBar', hrun⟩,
        phiSym_eq_some_of_phiSymRunFrom hrun⟩
  · rintro ⟨hw, hphi⟩
    obtain ⟨wBar', hrun, _⟩ := phiSymRunFrom_of_isBicolMotzkinWord hw
    have hphi' : phiSym w = some wBar' := phiSym_eq_some_of_phiSymRunFrom hrun
    rw [hphi] at hphi'
    obtain rfl := Option.some.inj hphi'
    refine ⟨⟨(), [.o], [.o]⟩, ?_, rfl⟩
    rw [TwoStackTransducer.transducesFrom_iff_detRunFrom _ symTransducer_deterministic]
    change symTransducer.detRunFrom w ⟨(), encodeUnary 0, encodeUnary 0⟩ = _
    rw [symTransducer_simulates_phiSymRunFrom, hrun]
    rfl

/-- `symTransducer` realizes the inverse relation of $\Psi_{1,\mathrm{sym}}$ on 6-step
quarter-plane words. -/
theorem symTransducer_realizes_iff_psiSym (w : List BicolMotzkinStep)
    (wBar : List SymTandemStep) :
    symTransducer.Realizes w wBar ↔ IsSymTandemWord wBar ∧ psiSym wBar = w := by
  rw [symTransducer_realizes_phiSym]
  constructor
  · rintro ⟨hw, hphi⟩
    obtain ⟨wBar', hrun, hsym, _⟩ := phiSymRunFrom_of_isBicolMotzkinWord hw
    have hphi' : phiSym w = some wBar' := phiSym_eq_some_of_phiSymRunFrom hrun
    rw [hphi] at hphi'
    obtain rfl := Option.some.inj hphi'
    exact ⟨hsym, psiSym_phiSym_eq_of_end_eq w hrun⟩
  · rintro ⟨hsym, rfl⟩
    obtain ⟨_, hbm, _, hphi⟩ := psiSymRunTo_of_isSymTandemWord hsym
    exact ⟨hbm, hphi⟩

/-! ### Non-degenerate transducer realization witnesses -/

theorem tandemTransducer_ex1_realizes :
    tandemTransducer.Realizes ex1Motzkin (ex1Yamanouchi.map YamanouchiDigit.equivTandemStep) :=
  (tandemTransducer_realizes_phi1 _ _).mpr ⟨ex1_isMotzkinWord, ex1_phi1_eq⟩

theorem genPTransducer_ex5_realizes :
    (genPTransducer 5).Realizes ex5Lukasiewicz ex5Tandem :=
  (genPTransducer_realizes_phiP _ _).mpr ⟨ex5_isLukasiewiczWord, ex5_phiP_eq⟩

theorem symTransducer_exMixed_realizes :
    symTransducer.Realizes exMixedBicol exMixedSymTandem :=
  (symTransducer_realizes_phiSym _ _).mpr ⟨exMixed_isBicolMotzkinWord, exMixed_phiSym_eq⟩

end Papers.arxiv_1810_04117
