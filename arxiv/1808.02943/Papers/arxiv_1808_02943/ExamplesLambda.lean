module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dagnino, "Coaxioms: flexible
   coinductive definitions by inference systems", arXiv:1808.02943v4,
   https://arxiv.org/abs/1808.02943v4, DOI: https://doi.org/10.23638/LMCS-15(1:26)2019. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1808_02943.ProofTrees

/-!
# Call-by-Value $\lambda$-Calculus Big-Step Semantics with Divergence

This module formalizes Section 6.4 (call-by-value big-step operational semantics of the untyped
$\lambda$-calculus with divergence) from Francesco Dagnino's paper *Coaxioms: flexible
coinductive definitions by inference systems* (`arXiv:1808.02943v4`, DOI
`10.23638/LMCS-15(1:26)2019`), under standard Lean axioms.

## Main declarations

- **De Bruijn $\lambda$-calculus syntax and substitution**: `LambdaTerm` (`var`, `lam`, `app`),
  `LambdaOutcome` (`val`, `div`), `LambdaTerm.shift`, capture-avoiding `LambdaTerm.subst` and
  `LambdaTerm.subst0`, and `LambdaTerm.ClosedBelow` with stability and cancellation lemmas.
- **Big-step CBV system with coaxioms**: `EvalJudgement`, `evalRules` (rules `val`, `app`,
  `l-inf`, `r-inf`), `evalCoaxioms` (`coax`), and inversion/closure lemmas.
- **Divergent term $e_\Delta = (\lambda x.\, x\, x)\, (\lambda x.\, x\, x)$**: `omegaTerm`,
  `deltaTerm`, `subst0_selfApp_omegaTerm`, `deltaTerm_notMem_ind`, the explicit infinite proof
  tree `deltaProofTree` witnessing `deltaTerm_mem_coind` for every `v_inf : LambdaOutcome`, the
  inductive-with-coaxioms restriction `eq_div_of_deltaTerm_mem_ind_extendWith`, and the exact
  characterization `deltaTerm_mem_gen_iff` (showing `(deltaTerm, .div) ∈ evalRules.gen
  evalCoaxioms` while `(deltaTerm, .val body) ∉ evalRules.gen evalCoaxioms`).
- **Agreement on convergent computations and determinism**: `val_mem_gen_iff_mem_ind`,
  `val_deterministic`, `not_div_mem_gen_of_val_mem_ind`, `gen_deterministic`, and concrete
  convergent and divergent evaluation examples (`idTerm`, `constTerm`).

## Source correspondence

- `examples.tex` (`arXiv:1808.02943v4`, §6.4):
  - Syntax, values, and rules (`examples.tex:498-537`, Figure 4): `LambdaTerm`,
    `LambdaOutcome`, `EvalJudgement`, `evalRules`, `evalCoaxioms`.
  - Infinite derivation and coinductive non-determinism for $e_\Delta$ (`examples.tex:554-587`):
    `omegaTerm`, `deltaTerm`, `subst0_selfApp_omegaTerm`, `deltaProofTree`,
    `deltaProofTree_isProofTree`, `deltaProofTree_not_isWellFounded`, `deltaTerm_mem_coind`.
  - Inductive restriction with coaxioms and characterization in `gen` (`examples.tex:588-597`):
    `eq_div_of_deltaTerm_mem_ind_extendWith`, `deltaTerm_mem_gen_iff`, `deltaTerm_div_mem_gen`,
    `deltaTerm_val_notMem_gen`.
-/

public section

namespace Papers.arxiv_1808_02943

open Function Set

/-! ### De Bruijn $\lambda$-calculus syntax, shifting, and substitution -/

section LambdaCalculus

/-- Untyped `λ`-calculus terms in canonical de Bruijn representation (modulo `α`-renaming). -/
inductive LambdaTerm : Type where
  /-- De Bruijn variable index `n`. -/
  | var (n : ℕ) : LambdaTerm
  /-- `λ`-abstraction binding de Bruijn index `0` in `body`. -/
  | lam (body : LambdaTerm) : LambdaTerm
  /-- Function application `fn arg`. -/
  | app (fn arg : LambdaTerm) : LambdaTerm
  deriving DecidableEq

namespace LambdaTerm

instance : Inhabited LambdaTerm := ⟨.var 0⟩

/-- Shift all free de Bruijn indices `≥ c` in a term upward by `d`. -/
def shift (d c : ℕ) : LambdaTerm → LambdaTerm
  | .var n => if c ≤ n then .var (n + d) else .var n
  | .lam body => .lam (shift d (c + 1) body)
  | .app fn arg => .app (shift d c fn) (shift d c arg)

/-- Unfolding lemma for `LambdaTerm.shift` on variables. -/
@[simp, grind =] theorem shift_var (d c n : ℕ) :
    shift d c (.var n) = if c ≤ n then .var (n + d) else .var n := by rfl

/-- Unfolding lemma for `LambdaTerm.shift` on abstractions. -/
@[simp, grind =] theorem shift_lam (d c : ℕ) (body : LambdaTerm) :
    shift d c (.lam body) = .lam (shift d (c + 1) body) := by rfl

/-- Unfolding lemma for `LambdaTerm.shift` on applications. -/
@[simp, grind =] theorem shift_app (d c : ℕ) (fn arg : LambdaTerm) :
    shift d c (.app fn arg) = .app (shift d c fn) (shift d c arg) := by rfl

/-- Shifting by `0` leaves every term unchanged. -/
@[simp] theorem shift_zero (c : ℕ) : ∀ e : LambdaTerm, shift 0 c e = e
  | .var n => by simp [shift_var]
  | .lam body => by simp [shift_lam, shift_zero (c + 1) body]
  | .app fn arg => by simp [shift_app, shift_zero c fn, shift_zero c arg]

/-- Capture-avoiding de Bruijn substitution `e[k ← s]`: replaces variable index `k` by `s`
and shifts indices `> k` down by `1` because binder `k` is eliminated. -/
def subst (k : ℕ) (s : LambdaTerm) : LambdaTerm → LambdaTerm
  | .var n =>
      if n = k then s
      else if k < n then .var (n - 1)
      else .var n
  | .lam body => .lam (subst (k + 1) (shift 1 0 s) body)
  | .app fn arg => .app (subst k s fn) (subst k s arg)

/-- Unfolding lemma for `LambdaTerm.subst` on variables. -/
@[simp, grind =] theorem subst_var (k : ℕ) (s : LambdaTerm) (n : ℕ) :
    subst k s (.var n) = if n = k then s else if k < n then .var (n - 1) else .var n := by rfl

/-- Unfolding lemma for `LambdaTerm.subst` on abstractions. -/
@[simp, grind =] theorem subst_lam (k : ℕ) (s body : LambdaTerm) :
    subst k s (.lam body) = .lam (subst (k + 1) (shift 1 0 s) body) := by rfl

/-- Unfolding lemma for `LambdaTerm.subst` on applications. -/
@[simp, grind =] theorem subst_app (k : ℕ) (s fn arg : LambdaTerm) :
    subst k s (.app fn arg) = .app (subst k s fn) (subst k s arg) := by rfl

/-- Top-level capture-avoiding substitution `body[0 ← s]` used in β-reduction. -/
def subst0 (body s : LambdaTerm) : LambdaTerm :=
  subst 0 s body

/-- Definitional formula for `LambdaTerm.subst0`. -/
theorem subst0_def (body s : LambdaTerm) : subst0 body s = subst 0 s body := by rfl

/-- Substituting for variable `0` in `.var 0` returns the replacement term. -/
@[simp] theorem subst0_var_zero (s : LambdaTerm) : subst0 (.var 0) s = s := by rfl

/-- Top-level substitution distributes over application. -/
@[simp] theorem subst0_app (fn arg s : LambdaTerm) :
    subst0 (.app fn arg) s = .app (subst0 fn s) (subst0 arg s) := by rfl

/-- Substituting for a freshly shifted-away index `k` leaves the term unchanged. -/
theorem subst_shift_cancel (k : ℕ) (s : LambdaTerm) :
    ∀ e : LambdaTerm, subst k s (shift 1 k e) = e
  | .var n => by
    simp only [shift_var]
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte, subst_var]
      split_ifs with h1 h2
      · omega
      · simp
      · omega
    · simp only [hkn, ↓reduceIte, subst_var]
      split_ifs with h1 h2
      · omega
      · omega
      · rfl
  | .lam body => by
    simp only [shift_lam, subst_lam]
    exact congrArg LambdaTerm.lam (subst_shift_cancel (k + 1) (shift 1 0 s) body)
  | .app fn arg => by
    simp only [shift_app, subst_app, subst_shift_cancel k s fn, subst_shift_cancel k s arg]

/-- Predicate asserting that every free de Bruijn index in a term is strictly less than `m`. -/
def ClosedBelow (m : ℕ) : LambdaTerm → Prop
  | .var n => n < m
  | .lam body => ClosedBelow (m + 1) body
  | .app fn arg => ClosedBelow m fn ∧ ClosedBelow m arg

/-- Characterization of `ClosedBelow` on variables. -/
@[simp, grind =] theorem closedBelow_var (m n : ℕ) :
    ClosedBelow m (.var n) ↔ n < m := Iff.rfl

/-- Characterization of `ClosedBelow` on abstractions. -/
@[simp, grind =] theorem closedBelow_lam (m : ℕ) (body : LambdaTerm) :
    ClosedBelow m (.lam body) ↔ ClosedBelow (m + 1) body := Iff.rfl

/-- Characterization of `ClosedBelow` on applications. -/
@[simp, grind =] theorem closedBelow_app (m : ℕ) (fn arg : LambdaTerm) :
    ClosedBelow m (.app fn arg) ↔ ClosedBelow m fn ∧ ClosedBelow m arg := Iff.rfl

/-- Monotonicity of `ClosedBelow` in the variable bound. -/
theorem ClosedBelow.mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ∀ {e : LambdaTerm}, ClosedBelow m₁ e → ClosedBelow m₂ e
  | .var _, h => lt_of_lt_of_le h hm
  | .lam body, h => ClosedBelow.mono (Nat.add_le_add_right hm 1) (e := body) h
  | .app fn arg, ⟨hfn, harg⟩ =>
      ⟨ClosedBelow.mono hm (e := fn) hfn, ClosedBelow.mono hm (e := arg) harg⟩

/-- Shifting at or above a closedness bound has no effect. -/
theorem shift_eq_self_of_closedBelow {c : ℕ} (d : ℕ) :
    ∀ {e : LambdaTerm}, ClosedBelow c e → shift d c e = e
  | .var n, h => by simp [shift_var, Nat.not_le.mpr h]
  | .lam body, h => by
      simp [shift_lam, shift_eq_self_of_closedBelow (c := c + 1) d (e := body) h]
  | .app fn arg, ⟨hfn, harg⟩ => by
      simp [shift_app, shift_eq_self_of_closedBelow d hfn, shift_eq_self_of_closedBelow d harg]

/-- Substituting at or above a closedness bound has no effect. -/
theorem subst_eq_self_of_closedBelow {k : ℕ} (s : LambdaTerm) :
    ∀ {e : LambdaTerm}, ClosedBelow k e → subst k s e = e
  | .var n, h => by
      simp only [closedBelow_var] at h
      simp [subst_var, Nat.ne_of_lt h, Nat.not_lt.mpr h.le]
  | .lam body, h => by
      simp [subst_lam, subst_eq_self_of_closedBelow (k := k + 1) (shift 1 0 s) (e := body) h]
  | .app fn arg, ⟨hfn, harg⟩ => by
      simp [subst_app, subst_eq_self_of_closedBelow s hfn, subst_eq_self_of_closedBelow s harg]

/-- Shifting by `d` raises a free-variable bound by at most `d`. -/
theorem ClosedBelow.shift {m : ℕ} (d c : ℕ) :
    ∀ {e : LambdaTerm}, ClosedBelow m e → ClosedBelow (m + d) (LambdaTerm.shift d c e)
  | .var n, h => by
      simp only [closedBelow_var] at h
      simp only [shift_var]
      split_ifs <;> simp only [closedBelow_var] <;> omega
  | .lam body, h => by
      simpa only [shift_lam, closedBelow_lam, Nat.add_right_comm] using
        ClosedBelow.shift (m := m + 1) d (c + 1) (e := body) h
  | .app fn arg, ⟨hfn, harg⟩ =>
      ⟨ClosedBelow.shift d c hfn, ClosedBelow.shift d c harg⟩

/-- Substituting a term closed below `k` into a term closed below `k + 1` yields a term closed
below `k`. -/
theorem ClosedBelow.subst :
    ∀ {k : ℕ} {s e : LambdaTerm},
      ClosedBelow (k + 1) e → ClosedBelow k s → ClosedBelow k (LambdaTerm.subst k s e)
  | k, s, .var n, he, hs => by
      simp only [closedBelow_var] at he
      simp only [subst_var]
      split_ifs with h1 h2
      · exact hs
      · simp only [closedBelow_var]; omega
      · simp only [closedBelow_var]; omega
  | k, s, .lam body, he, hs => by
      simp only [subst_lam, closedBelow_lam] at he ⊢
      exact ClosedBelow.subst he (ClosedBelow.shift 1 0 hs)
  | k, s, .app fn arg, ⟨hfn, harg⟩, hs =>
      ⟨ClosedBelow.subst hfn hs, ClosedBelow.subst harg hs⟩

/-- Capture-avoidance sanity check: `(λx. λy. x) y` reduces to `λz. y`, preserving the outer
free variable `y` at index `0` without capture. -/
theorem subst0_capture_avoiding_example :
    subst0 (.lam (.var 1)) (.var 0) = .lam (.var 1) := by rfl

end LambdaTerm

/-- Outcomes of call-by-value big-step evaluation: either a value `λx. body` or divergence `∞`. -/
inductive LambdaOutcome : Type where
  /-- Convergent outcome representing the `λ`-abstraction value `.lam body`. -/
  | val (body : LambdaTerm) : LambdaOutcome
  /-- Divergent outcome representing `∞`. -/
  | div : LambdaOutcome
  deriving DecidableEq

end LambdaCalculus

/-! ### Big-step call-by-value inference system with coaxioms -/

section EvalSystem

/-- Evaluation judgement `(e, v_∞)` representing `e ⇒ v_∞`. -/
abbrev EvalJudgement : Type := LambdaTerm × LambdaOutcome

/-- Inference rules (`val`, `app`, `l-inf`, `r-inf`) for the call-by-value big-step semantics of
the untyped `λ`-calculus. -/
def evalRules : InferenceSystem EvalJudgement :=
  { r | (∃ body : LambdaTerm, r = InferenceRule.axiom (.lam body, .val body)) ∨
        (∃ (e₁ e₂ body argBody : LambdaTerm) (v_inf : LambdaOutcome),
          r = ⟨{(e₁, .val body), (e₂, .val argBody),
                (LambdaTerm.subst0 body (.lam argBody), v_inf)},
               (.app e₁ e₂, v_inf)⟩) ∨
        (∃ e₁ e₂ : LambdaTerm, r = ⟨{(e₁, .div)}, (.app e₁ e₂, .div)⟩) ∨
        (∃ (e₁ e₂ body : LambdaTerm),
          r = ⟨{(e₁, .val body), (e₂, .div)}, (.app e₁ e₂, .div)⟩) }

/-- Unfolding lemma for `evalRules`. -/
theorem evalRules_def : evalRules =
    { r | (∃ body : LambdaTerm, r = InferenceRule.axiom (.lam body, .val body)) ∨
          (∃ (e₁ e₂ body argBody : LambdaTerm) (v_inf : LambdaOutcome),
            r = ⟨{(e₁, .val body), (e₂, .val argBody),
                  (LambdaTerm.subst0 body (.lam argBody), v_inf)},
                 (.app e₁ e₂, v_inf)⟩) ∨
          (∃ e₁ e₂ : LambdaTerm, r = ⟨{(e₁, .div)}, (.app e₁ e₂, .div)⟩) ∨
          (∃ (e₁ e₂ body : LambdaTerm),
            r = ⟨{(e₁, .val body), (e₂, .div)}, (.app e₁ e₂, .div)⟩) } := by rfl

/-- Characterization of rule membership in `evalRules`. -/
@[simp, grind =] lemma mem_evalRules_iff {r : InferenceRule EvalJudgement} :
    r ∈ evalRules ↔
      (∃ body : LambdaTerm, r = InferenceRule.axiom (.lam body, .val body)) ∨
      (∃ (e₁ e₂ body argBody : LambdaTerm) (v_inf : LambdaOutcome),
        r = ⟨{(e₁, .val body), (e₂, .val argBody),
              (LambdaTerm.subst0 body (.lam argBody), v_inf)},
             (.app e₁ e₂, v_inf)⟩) ∨
      (∃ e₁ e₂ : LambdaTerm, r = ⟨{(e₁, .div)}, (.app e₁ e₂, .div)⟩) ∨
      (∃ (e₁ e₂ body : LambdaTerm),
        r = ⟨{(e₁, .val body), (e₂, .div)}, (.app e₁ e₂, .div)⟩) := Iff.rfl

/-- Coaxioms for `evalRules`: every expression `e` may diverge (`e ⇒ ∞`). -/
def evalCoaxioms : Set EvalJudgement := { j : EvalJudgement | j.2 = .div }

/-- Unfolding lemma for `evalCoaxioms`. -/
theorem evalCoaxioms_def : evalCoaxioms = { j : EvalJudgement | j.2 = .div } := by rfl

/-- Membership characterization for `evalCoaxioms`. -/
@[simp, grind =] lemma mem_evalCoaxioms_iff {e : LambdaTerm} {v_inf : LambdaOutcome} :
    (e, v_inf) ∈ evalCoaxioms ↔ v_inf = .div := Iff.rfl

/-- Rule `(val)` belongs to `evalRules`. -/
lemma val_rule_mem_evalRules (body : LambdaTerm) :
    InferenceRule.axiom (.lam body, .val body) ∈ evalRules :=
  Or.inl ⟨body, rfl⟩

/-- Rule `(app)` belongs to `evalRules`. -/
lemma app_rule_mem_evalRules (e₁ e₂ body argBody : LambdaTerm) (v_inf : LambdaOutcome) :
    ⟨{(e₁, .val body), (e₂, .val argBody), (LambdaTerm.subst0 body (.lam argBody), v_inf)},
      (.app e₁ e₂, v_inf)⟩ ∈ evalRules :=
  Or.inr (Or.inl ⟨e₁, e₂, body, argBody, v_inf, rfl⟩)

/-- Rule `(l-inf)` belongs to `evalRules`. -/
lemma lInf_rule_mem_evalRules (e₁ e₂ : LambdaTerm) :
    ⟨{(e₁, .div)}, (.app e₁ e₂, .div)⟩ ∈ evalRules :=
  Or.inr (Or.inr (Or.inl ⟨e₁, e₂, rfl⟩))

/-- Rule `(r-inf)` belongs to `evalRules`. -/
lemma rInf_rule_mem_evalRules (e₁ e₂ body : LambdaTerm) :
    ⟨{(e₁, .val body), (e₂, .div)}, (.app e₁ e₂, .div)⟩ ∈ evalRules :=
  Or.inr (Or.inr (Or.inr ⟨e₁, e₂, body, rfl⟩))

/-- One-step inversion on a `λ`-abstraction in `evalRules.op S`: the only derivable outcome for
`.lam body` is `.val body`. -/
theorem lam_mem_op_evalRules_iff (S : Set EvalJudgement) (body : LambdaTerm)
    (v_inf : LambdaOutcome) :
    (.lam body, v_inf) ∈ evalRules.op S ↔ v_inf = .val body := by
  constructor
  · rintro ⟨r, hr, _, hconc⟩
    rcases hr with
      ⟨b, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · simp only [InferenceRule.conclusion_axiom, Prod.mk.injEq, LambdaTerm.lam.injEq] at hconc
      exact hconc.1 ▸ hconc.2.symm
    · simp at hconc
    · simp at hconc
    · simp at hconc
  · rintro rfl
    exact ⟨InferenceRule.axiom (.lam body, .val body), val_rule_mem_evalRules body,
      Set.empty_subset S, rfl⟩

/-- Variables have no derivable outcomes in `evalRules.op S`. -/
theorem var_notMem_op_evalRules (S : Set EvalJudgement) (n : ℕ) (v_inf : LambdaOutcome) :
    (.var n, v_inf) ∉ evalRules.op S := by
  rintro ⟨r, hr, _, hconc⟩
  rcases hr with
    ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp at hconc

/-- Variables have no derivable outcomes in `evalRules.gen evalCoaxioms`. -/
theorem var_notMem_gen_evalRules (n : ℕ) (v_inf : LambdaOutcome) :
    (.var n, v_inf) ∉ evalRules.gen evalCoaxioms := by
  intro h
  rw [← InferenceSystem.isFixedPt_gen evalRules evalCoaxioms] at h
  exact var_notMem_op_evalRules _ n v_inf h

/-- One-step inversion on a `λ`-abstraction evaluating to a value in
`evalRules.extendWith evalCoaxioms`. -/
theorem lam_val_mem_op_extendWith {S : Set EvalJudgement} {body body' : LambdaTerm}
    (h : (.lam body, .val body') ∈ (evalRules.extendWith evalCoaxioms).op S) :
    body' = body := by
  obtain ⟨r, hr, _, hconc⟩ := h
  rcases hr with hr_eval | ⟨c, hc, rfl⟩
  · rcases hr_eval with
      ⟨b, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · simp only [InferenceRule.conclusion_axiom, Prod.mk.injEq, LambdaTerm.lam.injEq,
        LambdaOutcome.val.injEq] at hconc
      exact hconc.1 ▸ hconc.2.symm
    · simp at hconc
    · simp at hconc
    · simp at hconc
  · simp only [InferenceRule.conclusion_axiom] at hconc
    have hdiv : c.2 = .div := hc
    have hval : c.2 = .val body' := congrArg Prod.snd hconc
    rw [hdiv] at hval
    cases hval

/-- Inversion on a `λ`-abstraction evaluating to a value in
`(evalRules.extendWith evalCoaxioms).ind`. -/
theorem lam_val_mem_ind_extendWith {body body' : LambdaTerm}
    (h : (.lam body, .val body') ∈ (evalRules.extendWith evalCoaxioms).ind) :
    body' = body :=
  lam_val_mem_op_extendWith ((InferenceSystem.isFixedPt_ind _).ge h)

/-- Every `λ`-abstraction evaluates to itself in `evalRules.ind`. -/
theorem val_mem_ind_evalRules (body : LambdaTerm) :
    (.lam body, .val body) ∈ evalRules.ind :=
  evalRules.isClosed_ind
    ⟨InferenceRule.axiom (.lam body, .val body), val_rule_mem_evalRules body,
      Set.empty_subset _, rfl⟩

/-- Every `λ`-abstraction evaluates to itself in `evalRules.gen evalCoaxioms`. -/
theorem val_mem_gen_evalRules (body : LambdaTerm) :
    (.lam body, .val body) ∈ evalRules.gen evalCoaxioms :=
  InferenceSystem.ind_subset_gen evalRules evalCoaxioms (val_mem_ind_evalRules body)

end EvalSystem

/-! ### The divergent term $e_\Delta = (\lambda x.\, x\, x)\, (\lambda x.\, x\, x)$ -/

section OmegaAndDelta

/-- The self-application abstraction `ω := λx. x x` (`λ (.app (.var 0) (.var 0))`). -/
def omegaTerm : LambdaTerm := .lam (.app (.var 0) (.var 0))

/-- The diverging term `e_Δ := (λx. x x) (λx. x x)`. -/
def deltaTerm : LambdaTerm := .app omegaTerm omegaTerm

/-- Definitional formula for `omegaTerm`. -/
theorem omegaTerm_def : omegaTerm = .lam (.app (.var 0) (.var 0)) := by rfl

/-- Definitional formula for `deltaTerm`. -/
theorem deltaTerm_def : deltaTerm = .app omegaTerm omegaTerm := by rfl

/-- Both `omegaTerm` and `deltaTerm` are closed terms (`ClosedBelow 0`). -/
theorem omegaTerm_closedBelow : LambdaTerm.ClosedBelow 0 omegaTerm := by
  simp [omegaTerm]

/-- `deltaTerm` is a closed term (`ClosedBelow 0`). -/
theorem deltaTerm_closedBelow : LambdaTerm.ClosedBelow 0 deltaTerm := by
  simp [deltaTerm, omegaTerm]

/-- Substituting `omegaTerm` for variable `0` in the body `x x` yields `deltaTerm`. -/
theorem subst0_selfApp_omegaTerm :
    LambdaTerm.subst0 (.app (.var 0) (.var 0)) omegaTerm = deltaTerm := by rfl

private lemma omegaTerm_ne_deltaTerm : omegaTerm ≠ deltaTerm := by
  decide

private lemma omegaVal_ne_delta (v_inf : LambdaOutcome) :
    (omegaTerm, LambdaOutcome.val (.app (.var 0) (.var 0))) ≠ (deltaTerm, v_inf) := by
  intro h
  exact omegaTerm_ne_deltaTerm (congrArg Prod.fst h)

/-- Explicit infinite derivation tree for `(deltaTerm, v_inf)` in `evalRules`: the root
`(deltaTerm, v_inf)` branches via `(app)` into the leaf `(omegaTerm, .val (.app (.var 0) (.var 0)))`
and another copy of `(deltaTerm, v_inf)` ad infinitum. -/
def deltaProofTree (v_inf : LambdaOutcome) : CITree EvalJudgement where
  root := (deltaTerm, v_inf)
  paths :=
    { toTree :=
        ⟨{ α : List EvalJudgement |
            (∀ j ∈ α, j = (deltaTerm, v_inf)) ∨
              ∃ β : List EvalJudgement, (∀ j ∈ β, j = (deltaTerm, v_inf)) ∧
                α = β ++ [(omegaTerm, .val (.app (.var 0) (.var 0)))] },
          by
            intro α a h
            rcases h with hδ | ⟨β, hβ, heq⟩
            · exact Or.inl fun j hj => hδ j (List.mem_append_left [a] hj)
            · have hlen : α.length = β.length := by
                have hlen' := congrArg List.length heq
                simpa using hlen'
              obtain ⟨rfl, _⟩ := List.append_inj heq hlen
              exact Or.inl hβ⟩
      root_mem' := Or.inl fun _ h => nomatch h }

/-- Root label of `deltaProofTree v_inf`. -/
@[simp, grind =] theorem root_deltaProofTree (v_inf : LambdaOutcome) :
    (deltaProofTree v_inf).root = (deltaTerm, v_inf) := by rfl

/-- Path membership characterization for `deltaProofTree v_inf`. -/
@[simp, grind =] theorem mem_paths_deltaProofTree (v_inf : LambdaOutcome)
    (α : List EvalJudgement) :
    α ∈ (deltaProofTree v_inf).paths ↔
      (∀ j ∈ α, j = (deltaTerm, v_inf)) ∨
        ∃ β : List EvalJudgement, (∀ j ∈ β, j = (deltaTerm, v_inf)) ∧
          α = β ++ [(omegaTerm, .val (.app (.var 0) (.var 0)))] := Iff.rfl

private lemma nodeLabel_deltaProofTree_of_forall {v_inf : LambdaOutcome}
    {α : List EvalJudgement} (hα : ∀ j ∈ α, j = (deltaTerm, v_inf)) :
    (deltaProofTree v_inf).nodeLabel α = (deltaTerm, v_inf) := by
  cases α using List.reverseRecOn with
  | nil => rfl
  | append_singleton α' a =>
      rw [CITree.nodeLabel_append_singleton]
      exact hα a (by simp)

private lemma children_deltaProofTree_of_forall {v_inf : LambdaOutcome}
    {α : List EvalJudgement} (hα : ∀ j ∈ α, j = (deltaTerm, v_inf)) :
    (deltaProofTree v_inf).children α =
      {(omegaTerm, .val (.app (.var 0) (.var 0))), (deltaTerm, v_inf)} := by
  ext a
  simp only [CITree.mem_children, mem_paths_deltaProofTree, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro (hδ | ⟨β, _, heq⟩)
    · exact Or.inr (hδ a (by simp))
    · have hlen : α.length = β.length := by
        have hlen' := congrArg List.length heq
        simpa using hlen'
      obtain ⟨_, ha⟩ := List.append_inj heq hlen
      exact Or.inl (List.singleton_injective ha)
  · rintro (rfl | rfl)
    · exact Or.inr ⟨α, hα, rfl⟩
    · refine Or.inl fun j hj => ?_
      simp only [List.mem_append, List.mem_singleton] at hj
      exact hj.elim (hα j) id

private lemma children_deltaProofTree_leaf {v_inf : LambdaOutcome}
    {β : List EvalJudgement} (_ : ∀ j ∈ β, j = (deltaTerm, v_inf)) :
    (deltaProofTree v_inf).children (β ++ [(omegaTerm, .val (.app (.var 0) (.var 0)))]) = ∅ := by
  ext a
  simp only [CITree.mem_children, mem_paths_deltaProofTree, Set.mem_empty_iff_false, iff_false]
  rintro (hδ | ⟨γ, hγ, heq⟩)
  · exact omegaVal_ne_delta v_inf (hδ _ (by simp))
  · have hlen :
        (β ++ [(omegaTerm, LambdaOutcome.val (.app (.var 0) (.var 0)))]).length = γ.length := by
      have hlen' := congrArg List.length heq
      simpa using hlen'
    obtain ⟨rfl, _⟩ := List.append_inj heq hlen
    exact omegaVal_ne_delta v_inf (hγ _ (by simp))

/-- For every `v_inf : LambdaOutcome`, `deltaProofTree v_inf` is a valid proof tree in
`evalRules`. -/
theorem deltaProofTree_isProofTree (v_inf : LambdaOutcome) :
    (deltaProofTree v_inf).IsProofTree evalRules := by
  intro α hα
  rcases (mem_paths_deltaProofTree v_inf α).mp hα with hδ | ⟨β, hβ, rfl⟩
  · rw [children_deltaProofTree_of_forall hδ, nodeLabel_deltaProofTree_of_forall hδ]
    have hrule := app_rule_mem_evalRules omegaTerm omegaTerm
      (.app (.var 0) (.var 0)) (.app (.var 0) (.var 0)) v_inf
    simpa [subst0_selfApp_omegaTerm, omegaTerm_def, deltaTerm_def, Set.insert_idem] using hrule
  · rw [children_deltaProofTree_leaf hβ, CITree.nodeLabel_append_singleton]
    exact val_rule_mem_evalRules (.app (.var 0) (.var 0))

/-- For every `v_inf : LambdaOutcome`, `deltaProofTree v_inf` is infinite (not well-founded). -/
theorem deltaProofTree_not_isWellFounded (v_inf : LambdaOutcome) :
    ¬ (deltaProofTree v_inf).IsWellFounded := by
  rw [CITree.isWellFounded_def, TreeLanguage.isWellFounded_iff_forall_exists_notMem]
  push Not
  refine ⟨fun _ => (deltaTerm, v_inf), fun n => ?_⟩
  change List.ofFn (fun _ : Fin n => (deltaTerm, v_inf)) ∈ (deltaProofTree v_inf).paths
  rw [mem_paths_deltaProofTree]
  refine Or.inl fun j hj => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
  rfl

/-- Coinductive non-determinism: `(deltaTerm, v_inf) ∈ evalRules.coind` for every outcome
`v_inf : LambdaOutcome`. -/
theorem deltaTerm_mem_coind (v_inf : LambdaOutcome) :
    (deltaTerm, v_inf) ∈ evalRules.coind :=
  (mem_coind_iff_exists_proofTree evalRules (deltaTerm, v_inf)).mpr
    ⟨deltaProofTree v_inf, deltaProofTree_isProofTree v_inf, rfl⟩

/-- No outcome `v_inf` is derivable for `deltaTerm` in the purely inductive interpretation
`evalRules.ind`. -/
theorem deltaTerm_notMem_ind (v_inf : LambdaOutcome) :
    (deltaTerm, v_inf) ∉ evalRules.ind := by
  intro h
  let S : Set EvalJudgement := { j : EvalJudgement | j ∈ evalRules.ind ∧ j.1 ≠ deltaTerm }
  have hclosed : evalRules.IsClosed S := by
    rw [InferenceSystem.isClosed_iff_forall]
    intro r hr hprem
    refine ⟨evalRules.isClosed_ind ⟨r, hr, fun j hj => (hprem hj).1, rfl⟩, ?_⟩
    rcases hr with
      ⟨body, rfl⟩ | ⟨e₁, e₂, body, argBody, v, rfl⟩ | ⟨e₁, e₂, rfl⟩ | ⟨e₁, e₂, body, rfl⟩
    · simp [deltaTerm]
    · intro heq
      simp only [deltaTerm, LambdaTerm.app.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have h₁ : (omegaTerm, .val body) ∈ evalRules.ind :=
        (hprem (by simp)).1
      have h₂ : (omegaTerm, .val argBody) ∈ evalRules.ind :=
        (hprem (by simp)).1
      have hb₁ : body = .app (.var 0) (.var 0) :=
        LambdaOutcome.val.inj ((lam_mem_op_evalRules_iff evalRules.ind _ _).mp
          ((InferenceSystem.isFixedPt_ind evalRules).ge h₁))
      have hb₂ : argBody = .app (.var 0) (.var 0) :=
        LambdaOutcome.val.inj ((lam_mem_op_evalRules_iff evalRules.ind _ _).mp
          ((InferenceSystem.isFixedPt_ind evalRules).ge h₂))
      have h₃ : (LambdaTerm.subst0 body (.lam argBody), v) ∈ S :=
        hprem (by simp)
      rw [hb₁, hb₂, ← omegaTerm_def, subst0_selfApp_omegaTerm] at h₃
      exact h₃.2 rfl
    · intro heq
      simp only [deltaTerm, LambdaTerm.app.injEq] at heq
      obtain ⟨rfl, _⟩ := heq
      have h₁ : (omegaTerm, .div) ∈ evalRules.ind := (hprem (by simp)).1
      have hdiv := (lam_mem_op_evalRules_iff evalRules.ind _ _).mp
        ((InferenceSystem.isFixedPt_ind evalRules).ge h₁)
      cases hdiv
    · intro heq
      simp only [deltaTerm, LambdaTerm.app.injEq] at heq
      obtain ⟨_, rfl⟩ := heq
      have h₂ : (omegaTerm, .div) ∈ evalRules.ind := (hprem (by simp)).1
      have hdiv := (lam_mem_op_evalRules_iff evalRules.ind _ _).mp
        ((InferenceSystem.isFixedPt_ind evalRules).ge h₂)
      cases hdiv
  exact (InferenceSystem.ind_principle hclosed h).2 rfl

/-- Inductive-with-coaxioms restriction: any judgement for `deltaTerm` derivable inductively in
`evalRules.extendWith evalCoaxioms` has outcome `.div`. -/
theorem eq_div_of_deltaTerm_mem_ind_extendWith {v_inf : LambdaOutcome}
    (h : (deltaTerm, v_inf) ∈ (evalRules.extendWith evalCoaxioms).ind) :
    v_inf = .div := by
  let I' := evalRules.extendWith evalCoaxioms
  let S : Set EvalJudgement := { j : EvalJudgement | j ∈ I'.ind ∧ (j.1 = deltaTerm → j.2 = .div) }
  have hclosed : I'.IsClosed S := by
    rw [InferenceSystem.isClosed_iff_forall]
    intro r hr hprem
    refine ⟨I'.isClosed_ind ⟨r, hr, fun j hj => (hprem hj).1, rfl⟩, ?_⟩
    rcases hr with hr_eval | ⟨c, hc, rfl⟩
    · rcases hr_eval with
        ⟨body, rfl⟩ | ⟨e₁, e₂, body, argBody, v, rfl⟩ | ⟨e₁, e₂, rfl⟩ | ⟨e₁, e₂, body, rfl⟩
      · simp [deltaTerm]
      · intro heq
        simp only [deltaTerm, LambdaTerm.app.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have h₁ : (omegaTerm, .val body) ∈ S := hprem (by simp)
        have h₂ : (omegaTerm, .val argBody) ∈ S := hprem (by simp)
        have hb₁ : body = .app (.var 0) (.var 0) := lam_val_mem_ind_extendWith h₁.1
        have hb₂ : argBody = .app (.var 0) (.var 0) := lam_val_mem_ind_extendWith h₂.1
        have h₃ : (LambdaTerm.subst0 body (.lam argBody), v) ∈ S := hprem (by simp)
        rw [hb₁, hb₂, ← omegaTerm_def, subst0_selfApp_omegaTerm] at h₃
        exact h₃.2 rfl
      · intro _
        rfl
      · intro _
        rfl
    · intro _
      exact hc
  exact (InferenceSystem.ind_principle hclosed h).2 rfl

/-- Finite-proof-tree formulation of the inductive-with-coaxioms restriction for `deltaTerm`. -/
theorem eq_div_of_wf_proofTree_extendWith_deltaTerm {v_inf : LambdaOutcome}
    {t : CITree EvalJudgement} (ht : t.IsProofTree (evalRules.extendWith evalCoaxioms))
    (hwf : t.IsWellFounded) (hroot : t.root = (deltaTerm, v_inf)) :
    v_inf = .div :=
  eq_div_of_deltaTerm_mem_ind_extendWith
    ((mem_ind_iff_exists_wf_proofTree (evalRules.extendWith evalCoaxioms) (deltaTerm, v_inf)).mpr
      ⟨t, ht, hwf, hroot⟩)

/-- Exact characterization of `deltaTerm` in `evalRules.extendWith evalCoaxioms`: derivable
inductively iff `v_inf = .div`. -/
theorem deltaTerm_mem_ind_extendWith_iff (v_inf : LambdaOutcome) :
    (deltaTerm, v_inf) ∈ (evalRules.extendWith evalCoaxioms).ind ↔ v_inf = .div := by
  refine ⟨eq_div_of_deltaTerm_mem_ind_extendWith, ?_⟩
  rintro rfl
  exact InferenceSystem.isClosed_ind _
    ⟨InferenceRule.axiom (deltaTerm, .div),
      InferenceSystem.axiom_mem_extendWith (mem_evalCoaxioms_iff.mpr rfl),
      Set.empty_subset _, rfl⟩

/-- Exact characterization of `deltaTerm` in `evalRules.gen evalCoaxioms`: `(deltaTerm, v_inf)`
is derivable iff `v_inf = .div`. -/
theorem deltaTerm_mem_gen_iff (v_inf : LambdaOutcome) :
    (deltaTerm, v_inf) ∈ evalRules.gen evalCoaxioms ↔ v_inf = .div := by
  constructor
  · intro h
    exact eq_div_of_deltaTerm_mem_ind_extendWith
      (InferenceSystem.gen_subset_ind_extendWith evalRules evalCoaxioms h)
  · rintro rfl
    let S : Set EvalJudgement :=
      {(deltaTerm, .div), (omegaTerm, .val (.app (.var 0) (.var 0)))}
    have hcons : evalRules.IsConsistent S := by
      rintro j (rfl | rfl)
      · refine ⟨⟨{(omegaTerm, .val (.app (.var 0) (.var 0))), (deltaTerm, .div)},
            (deltaTerm, .div)⟩, ?_, ?_, rfl⟩
        · have hrule := app_rule_mem_evalRules omegaTerm omegaTerm
            (.app (.var 0) (.var 0)) (.app (.var 0) (.var 0)) .div
          simpa [subst0_selfApp_omegaTerm, omegaTerm_def, deltaTerm_def, Set.insert_idem]
            using hrule
        · intro x hx
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
      · exact ⟨InferenceRule.axiom (omegaTerm, .val (.app (.var 0) (.var 0))),
          val_rule_mem_evalRules (.app (.var 0) (.var 0)), Set.empty_subset _, rfl⟩
    have hsub : S ⊆ (evalRules.extendWith evalCoaxioms).ind := by
      rintro j (rfl | rfl)
      · exact (deltaTerm_mem_ind_extendWith_iff .div).mpr rfl
      · exact InferenceSystem.ind_mono (InferenceSystem.subset_extendWith evalRules evalCoaxioms)
          (InferenceSystem.isClosed_ind evalRules
            ⟨InferenceRule.axiom (omegaTerm, .val (.app (.var 0) (.var 0))),
              val_rule_mem_evalRules (.app (.var 0) (.var 0)), Set.empty_subset _, rfl⟩)
    exact InferenceSystem.bounded_coinduction hcons hsub (Or.inl rfl)

/-- `deltaTerm` diverges in `evalRules.gen evalCoaxioms`. -/
theorem deltaTerm_div_mem_gen : (deltaTerm, .div) ∈ evalRules.gen evalCoaxioms :=
  (deltaTerm_mem_gen_iff .div).mpr rfl

/-- No finite value outcome is derivable for `deltaTerm` in `evalRules.gen evalCoaxioms`. -/
theorem deltaTerm_val_notMem_gen (body : LambdaTerm) :
    (deltaTerm, .val body) ∉ evalRules.gen evalCoaxioms := by
  rw [deltaTerm_mem_gen_iff]
  intro h
  cases h

end OmegaAndDelta

/-! ### Agreement on convergent computations, determinism, and concrete examples -/

section ConvergentAgreementAndExamples

/-- Finite value judgements in `(evalRules.extendWith evalCoaxioms).ind` require no coaxioms. -/
theorem val_mem_ind_extendWith_iff {e body : LambdaTerm} :
    (e, .val body) ∈ (evalRules.extendWith evalCoaxioms).ind ↔ (e, .val body) ∈ evalRules.ind := by
  constructor
  · intro h
    let S : Set EvalJudgement :=
      { j : EvalJudgement | ∀ b : LambdaTerm, j.2 = .val b → j ∈ evalRules.ind }
    have hclosed : (evalRules.extendWith evalCoaxioms).IsClosed S := by
      rw [InferenceSystem.isClosed_iff_forall]
      intro r hr hprem b hb
      rcases hr with hr_eval | ⟨c, hc, rfl⟩
      · rcases hr_eval with
          ⟨b₀, rfl⟩ | ⟨e₁, e₂, b₁, b₂, v, rfl⟩ | ⟨e₁, e₂, rfl⟩ | ⟨e₁, e₂, b₀, rfl⟩
        · exact evalRules.isClosed_ind ⟨InferenceRule.axiom (.lam b₀, .val b₀),
            val_rule_mem_evalRules b₀, Set.empty_subset _, rfl⟩
        · have hv : v = .val b := hb
          subst hv
          have h₁ : (e₁, .val b₁) ∈ evalRules.ind := hprem (by simp) b₁ rfl
          have h₂ : (e₂, .val b₂) ∈ evalRules.ind := hprem (by simp) b₂ rfl
          have h₃ : (LambdaTerm.subst0 b₁ (.lam b₂), .val b) ∈ evalRules.ind :=
            hprem (by simp) b rfl
          refine evalRules.isClosed_ind
            ⟨⟨{(e₁, .val b₁), (e₂, .val b₂), (LambdaTerm.subst0 b₁ (.lam b₂), .val b)},
              (.app e₁ e₂, .val b)⟩,
              app_rule_mem_evalRules e₁ e₂ b₁ b₂ (.val b), ?_, rfl⟩
          intro x hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · simp at hb
        · simp at hb
      · simp only [InferenceRule.conclusion_axiom] at hb
        have hdiv : c.2 = .div := hc
        rw [hdiv] at hb
        cases hb
    exact InferenceSystem.ind_principle hclosed h body rfl
  · exact fun h =>
      InferenceSystem.ind_mono (InferenceSystem.subset_extendWith evalRules evalCoaxioms) h

/-- Convergent computations in `evalRules.gen evalCoaxioms` coincide exactly with the standard
inductive big-step CBV semantics `evalRules.ind`. -/
theorem val_mem_gen_iff_mem_ind {e body : LambdaTerm} :
    (e, .val body) ∈ evalRules.gen evalCoaxioms ↔ (e, .val body) ∈ evalRules.ind := by
  constructor
  · intro h
    exact val_mem_ind_extendWith_iff.mp
      (InferenceSystem.gen_subset_ind_extendWith evalRules evalCoaxioms h)
  · intro h
    exact InferenceSystem.ind_subset_gen evalRules evalCoaxioms h

/-- Value evaluation in `evalRules.ind` is deterministic. -/
theorem val_deterministic {e body₁ body₂ : LambdaTerm}
    (h₁ : (e, .val body₁) ∈ evalRules.ind) (h₂ : (e, .val body₂) ∈ evalRules.ind) :
    body₁ = body₂ := by
  let S : Set EvalJudgement :=
    { j : EvalJudgement | ∀ b₁ : LambdaTerm, j.2 = .val b₁ →
        ∀ b₂ : LambdaTerm, (j.1, .val b₂) ∈ evalRules.ind → b₁ = b₂ }
  have hclosed : evalRules.IsClosed S := by
    rw [InferenceSystem.isClosed_iff_forall]
    intro r hr hprem b₁ hb₁ b₂ h₂'
    rcases hr with
      ⟨b₀, rfl⟩ | ⟨e₁, e₂, body', argBody', v, rfl⟩ | ⟨e₁, e₂, rfl⟩ | ⟨e₁, e₂, b₀, rfl⟩
    · simp only [InferenceRule.conclusion_axiom] at hb₁ h₂'
      have hlam : (.lam b₀, .val b₂) ∈ evalRules.op evalRules.ind :=
        (InferenceSystem.isFixedPt_ind evalRules).ge h₂'
      rw [lam_mem_op_evalRules_iff] at hlam
      have h1' : b₁ = b₀ := LambdaOutcome.val.inj hb₁.symm
      have h2' : b₂ = b₀ := LambdaOutcome.val.inj hlam
      exact h1'.trans h2'.symm
    · have hv : v = .val b₁ := hb₁
      subst hv
      have hop : (.app e₁ e₂, .val b₂) ∈ evalRules.op evalRules.ind :=
        (InferenceSystem.isFixedPt_ind evalRules).ge h₂'
      obtain ⟨r₂, hr₂, hr₂_prem, hr₂_conc⟩ := hop
      rcases hr₂ with
        ⟨_, rfl⟩ | ⟨e₁', e₂', body'', argBody'', v', rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · simp at hr₂_conc
      · simp only [Prod.mk.injEq, LambdaTerm.app.injEq] at hr₂_conc
        obtain ⟨⟨he₁, he₂⟩, hv'⟩ := hr₂_conc
        rw [he₁, he₂, hv'] at hr₂_prem
        have hp₁ : (e₁, .val body') ∈ S := hprem (by simp)
        have hq₁ : (e₁, .val body'') ∈ evalRules.ind := hr₂_prem (by simp)
        have hbody : body' = body'' := hp₁ body' rfl body'' hq₁
        have hp₂ : (e₂, .val argBody') ∈ S := hprem (by simp)
        have hq₂ : (e₂, .val argBody'') ∈ evalRules.ind := hr₂_prem (by simp)
        have harg : argBody' = argBody'' := hp₂ argBody' rfl argBody'' hq₂
        have hq₃ : (LambdaTerm.subst0 body'' (.lam argBody''), .val b₂) ∈ evalRules.ind :=
          hr₂_prem (by simp)
        have hsub : (LambdaTerm.subst0 body' (.lam argBody'), .val b₂) ∈ evalRules.ind := by
          rw [hbody, harg]
          exact hq₃
        have hp₃ : (LambdaTerm.subst0 body' (.lam argBody'), .val b₁) ∈ S := hprem (by simp)
        exact hp₃ b₁ rfl b₂ hsub
      · simp at hr₂_conc
      · simp at hr₂_conc
    · simp at hb₁
    · simp at hb₁
  exact InferenceSystem.ind_principle hclosed h₁ body₁ rfl body₂ h₂

/-- A term that converges in `evalRules.ind` cannot diverge in `evalRules.gen evalCoaxioms`. -/
theorem not_div_mem_gen_of_val_mem_ind {e body : LambdaTerm}
    (h : (e, .val body) ∈ evalRules.ind) : (e, .div) ∉ evalRules.gen evalCoaxioms := by
  let S : Set EvalJudgement :=
    { j : EvalJudgement | j ∈ evalRules.ind ∧
        (∀ b : LambdaTerm, j.2 = .val b → (j.1, .div) ∉ evalRules.gen evalCoaxioms) }
  have hclosed : evalRules.IsClosed S := by
    rw [InferenceSystem.isClosed_iff_forall]
    intro r hr hprem
    refine ⟨evalRules.isClosed_ind ⟨r, hr, fun j hj => (hprem hj).1, rfl⟩, ?_⟩
    rcases hr with
      ⟨b₀, rfl⟩ | ⟨e₁, e₂, b₁, b₂, v, rfl⟩ | ⟨e₁, e₂, rfl⟩ | ⟨e₁, e₂, b₀, rfl⟩
    · intro b _ hdiv
      rw [← InferenceSystem.isFixedPt_gen evalRules evalCoaxioms] at hdiv
      simp only [InferenceRule.conclusion_axiom] at hdiv
      rw [lam_mem_op_evalRules_iff] at hdiv
      cases hdiv
    · intro b hv hdiv
      have hv_eq : v = .val b := hv
      subst hv_eq
      rw [← InferenceSystem.isFixedPt_gen evalRules evalCoaxioms] at hdiv
      obtain ⟨r₂, hr₂, hr₂_prem, hr₂_conc⟩ := hdiv
      rcases hr₂ with
        ⟨_, rfl⟩ | ⟨e₁', e₂', b₁', b₂', v', rfl⟩ | ⟨e₁', e₂', rfl⟩ | ⟨e₁', e₂', b₀', rfl⟩
      · simp at hr₂_conc
      · simp only [Prod.mk.injEq, LambdaTerm.app.injEq] at hr₂_conc
        obtain ⟨⟨he₁, he₂⟩, hv'⟩ := hr₂_conc
        rw [he₁, he₂, hv'] at hr₂_prem
        have hq₁ : (e₁, .val b₁') ∈ evalRules.gen evalCoaxioms := hr₂_prem (by simp)
        have hq₂ : (e₂, .val b₂') ∈ evalRules.gen evalCoaxioms := hr₂_prem (by simp)
        have hb₁_ind : (e₁, .val b₁') ∈ evalRules.ind := val_mem_gen_iff_mem_ind.mp hq₁
        have hb₂_ind : (e₂, .val b₂') ∈ evalRules.ind := val_mem_gen_iff_mem_ind.mp hq₂
        have hp₁ : (e₁, .val b₁) ∈ S := hprem (by simp)
        have hp₂ : (e₂, .val b₂) ∈ S := hprem (by simp)
        have hb₁_eq : b₁' = b₁ := val_deterministic hb₁_ind hp₁.1
        have hb₂_eq : b₂' = b₂ := val_deterministic hb₂_ind hp₂.1
        have hq₃ : (LambdaTerm.subst0 b₁' (.lam b₂'), .div) ∈ evalRules.gen evalCoaxioms :=
          hr₂_prem (by simp)
        have hsub_gen : (LambdaTerm.subst0 b₁ (.lam b₂), .div) ∈ evalRules.gen evalCoaxioms := by
          rw [← hb₁_eq, ← hb₂_eq]
          exact hq₃
        have hp₃ : (LambdaTerm.subst0 b₁ (.lam b₂), .val b) ∈ S := hprem (by simp)
        exact hp₃.2 b rfl hsub_gen
      · simp only [Prod.mk.injEq, LambdaTerm.app.injEq] at hr₂_conc
        obtain ⟨⟨he₁, _⟩, _⟩ := hr₂_conc
        rw [he₁] at hr₂_prem
        have hp₁ : (e₁, .val b₁) ∈ S := hprem (by simp)
        have hq₁ : (e₁, .div) ∈ evalRules.gen evalCoaxioms := hr₂_prem (by simp)
        exact hp₁.2 b₁ rfl hq₁
      · simp only [Prod.mk.injEq, LambdaTerm.app.injEq] at hr₂_conc
        obtain ⟨⟨_, he₂⟩, _⟩ := hr₂_conc
        rw [he₂] at hr₂_prem
        have hp₂ : (e₂, .val b₂) ∈ S := hprem (by simp)
        have hq₂ : (e₂, .div) ∈ evalRules.gen evalCoaxioms := hr₂_prem (by simp)
        exact hp₂.2 b₂ rfl hq₂
    · intro _ hdiv
      simp at hdiv
    · intro _ hdiv
      simp at hdiv
  exact (InferenceSystem.ind_principle hclosed h).2 body rfl

/-- Evaluation in `evalRules.gen evalCoaxioms` is deterministic: every expression has at most one
derivable outcome. -/
theorem gen_deterministic {e : LambdaTerm} {v₁ v₂ : LambdaOutcome}
    (h₁ : (e, v₁) ∈ evalRules.gen evalCoaxioms)
    (h₂ : (e, v₂) ∈ evalRules.gen evalCoaxioms) : v₁ = v₂ := by
  cases v₁ with
  | val b₁ =>
    cases v₂ with
    | val b₂ =>
      exact congrArg LambdaOutcome.val
        (val_deterministic (val_mem_gen_iff_mem_ind.mp h₁) (val_mem_gen_iff_mem_ind.mp h₂))
    | div =>
      exact absurd h₂ (not_div_mem_gen_of_val_mem_ind (val_mem_gen_iff_mem_ind.mp h₁))
  | div =>
    cases v₂ with
    | val b₂ =>
      exact absurd h₁ (not_div_mem_gen_of_val_mem_ind (val_mem_gen_iff_mem_ind.mp h₂))
    | div => rfl

/-- The identity abstraction `λx. x` (`.lam (.var 0)`). -/
def idTerm : LambdaTerm := .lam (.var 0)

/-- The constant abstraction `λx. λy. x` (`.lam (.lam (.var 1))`). -/
def constTerm : LambdaTerm := .lam (.lam (.var 1))

/-- In standard inductive CBV semantics, `(λx. x) (λx. x)` evaluates to `λx. x`. -/
theorem id_app_id_mem_ind : (.app idTerm idTerm, .val (.var 0)) ∈ evalRules.ind := by
  refine evalRules.isClosed_ind
    ⟨⟨{(idTerm, .val (.var 0)), (LambdaTerm.subst0 (.var 0) idTerm, .val (.var 0))},
      (.app idTerm idTerm, .val (.var 0))⟩, ?_, ?_, rfl⟩
  · simpa [idTerm, Set.insert_idem] using
      app_rule_mem_evalRules idTerm idTerm (.var 0) (.var 0) (.val (.var 0))
  · intro j hj
    rcases hj with rfl | rfl <;> exact val_mem_ind_evalRules (.var 0)

/-- In `evalRules.gen evalCoaxioms`, `(λx. x) (λx. x)` evaluates to `λx. x`. -/
theorem id_app_id_mem_gen :
    (.app idTerm idTerm, .val (.var 0)) ∈ evalRules.gen evalCoaxioms :=
  val_mem_gen_iff_mem_ind.mpr id_app_id_mem_ind

private lemma const_app_id_mem_ind : (.app constTerm idTerm, .val idTerm) ∈ evalRules.ind := by
  refine evalRules.isClosed_ind
    ⟨⟨{(constTerm, .val (.lam (.var 1))), (idTerm, .val (.var 0)),
        (LambdaTerm.subst0 (.lam (.var 1)) idTerm, .val idTerm)},
      (.app constTerm idTerm, .val idTerm)⟩,
      app_rule_mem_evalRules constTerm idTerm (.lam (.var 1)) (.var 0) (.val idTerm),
      ?_, rfl⟩
  intro j hj
  rcases hj with rfl | rfl | rfl
  · exact val_mem_ind_evalRules (.lam (.var 1))
  · exact val_mem_ind_evalRules (.var 0)
  · exact val_mem_ind_evalRules idTerm

/-- Convergent CBV example with value discarding: `(λx. λy. x) (λz. z) (λw. w w)` evaluates to
`λz. z` in `evalRules.gen evalCoaxioms`. -/
theorem const_id_omega_mem_gen :
    (.app (.app constTerm idTerm) omegaTerm, .val (.var 0)) ∈ evalRules.gen evalCoaxioms := by
  refine val_mem_gen_iff_mem_ind.mpr ?_
  refine evalRules.isClosed_ind
    ⟨⟨{(.app constTerm idTerm, .val idTerm),
        (omegaTerm, .val (.app (.var 0) (.var 0))),
        (LambdaTerm.subst0 idTerm omegaTerm, .val (.var 0))},
      (.app (.app constTerm idTerm) omegaTerm, .val (.var 0))⟩,
      app_rule_mem_evalRules (.app constTerm idTerm) omegaTerm
        idTerm (.app (.var 0) (.var 0)) (.val (.var 0)),
      ?_, rfl⟩
  intro j hj
  rcases hj with rfl | rfl | rfl
  · exact const_app_id_mem_ind
  · exact val_mem_ind_evalRules (.app (.var 0) (.var 0))
  · exact val_mem_ind_evalRules (.var 0)

/-- Call-by-value divergence example via `(r-inf)`: `(λx. λy. x) (λz. z) e_Δ` diverges in
`evalRules.gen evalCoaxioms`. -/
theorem const_id_delta_div_mem_gen :
    (.app (.app constTerm idTerm) deltaTerm, .div) ∈ evalRules.gen evalCoaxioms := by
  refine InferenceSystem.isClosed_gen evalRules evalCoaxioms
    ⟨⟨{(.app constTerm idTerm, .val idTerm), (deltaTerm, .div)},
      (.app (.app constTerm idTerm) deltaTerm, .div)⟩,
      rInf_rule_mem_evalRules (.app constTerm idTerm) deltaTerm idTerm, ?_, rfl⟩
  intro j hj
  rcases hj with rfl | rfl
  · exact InferenceSystem.ind_subset_gen evalRules evalCoaxioms const_app_id_mem_ind
  · exact deltaTerm_div_mem_gen

/-- Call-by-value divergence example via `(l-inf)`: `e_Δ (λx. x)` diverges in
`evalRules.gen evalCoaxioms`. -/
theorem delta_app_id_div_mem_gen :
    (.app deltaTerm idTerm, .div) ∈ evalRules.gen evalCoaxioms := by
  refine InferenceSystem.isClosed_gen evalRules evalCoaxioms
    ⟨⟨{(deltaTerm, .div)}, (.app deltaTerm idTerm, .div)⟩,
      lInf_rule_mem_evalRules deltaTerm idTerm, ?_, rfl⟩
  intro j hj
  rcases hj with rfl
  exact deltaTerm_div_mem_gen

end ConvergentAgreementAndExamples

end Papers.arxiv_1808_02943
