module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noam Zeilberger, "A sequent calculus for a semi-associative law", arXiv:1803.10080v3 (LMCS Vol. 15,
Issue 1, 2019, DOI: 10.23638/LMCS-15(1:9)2019), https://arxiv.org/abs/1803.10080. Original paper
copyright (c) 2018-2019 Noam Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1803_10080.ContextLattice
public import PaperLib.Combinatorics.Analytic.ImplicitTreeSeries
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Counting Intervals in Tamari Lattices and the Tutte–Chapoton Formula (Section 3)

This module formalizes Section 3 of *A sequent calculus for a
semi-associative law*: counting Tamari intervals `\mathcal{I}_n = {(A, B) ∈ Y_n × Y_n | A ≤ B}`
via focused derivations, deriving the two-variable generating function system for `L(z, x)` and
`R(z, x)` (Propositions 3.1–3.3), establishing the discrete-difference form (3.3) and
Chapoton's equation (3.4) for `Φ(z, x) = R(z, x) - x`, and proving the
Tutte–Chapoton formula `|\mathcal{I}_n| = 2(4n+1)!/((n+1)!(3n+2)!)` (Theorem 3.4)
completely unconditionally in Lean via the Brown–Tutte quadratic method and division-free
Lagrange–Bürmann inversion (`PowerSeries.nsmul_coeff_succ_subst_implicitTreeSeries`).

## Main declarations

* `TamariInterval`: the finite type `\mathcal{I}_n = {(A, B) ∈ Y_n × Y_n | A ≤ B}` of
  intervals in the Tamari lattice `Y_n`.
* `FocDerivTuple`, `IrrFocDerivTuple`, `focDerivCount`,
  `irrFocDerivCount`: focused derivations of size `n` and context length `k` (arbitrary and
  irreducible) and their counts `ℓ_{n,k}`, `r_{n,k}`.
* `seriesL`, `seriesR`, `seriesL1`, `seriesR1`,
  `seriesChapoton`: formal power series `L(z, x), R(z, x) ∈ (ℚ[x])⟦z⟧`,
  `L_1(z), R(z, 1) ∈ ℚ⟦z⟧`, and `Φ(z, x) = R(z, x) - x`.
* `coeff_seriesL1_eq_card_tamariInterval`: Proposition 3.1 (`L_1(z)` is the OGF of
  `\mathcal{I}_n`).
* `seriesL_functional_eq`, `seriesR_functional_eq`: Proposition 3.2
  (equations (3.1) and (3.2)).
* `seriesL1_eq_seriesR1`, `tamariIntervalEquivIrrFocDeriv`: Proposition 3.3,
  including the constructive `maxDecomp` bijection.
* `seriesL_discrete_diff_eq`, `chapoton_functional_eq`: equations (3.3)
  and (3.4).
* `card_tamariInterval`, `factorial_mul_card_tamariInterval`:
  **Theorem 3.4 (Tutte–Chapoton formula):**
  `Fintype.card (TamariInterval n) = 2 * (4 * n + 1)! / ((n + 1)! * (3 * n + 2)!)` and the exact
  divisibility-free form
  `(n + 1)! * (3 * n + 2)! * Fintype.card (TamariInterval n) = 2 * (4 * n + 1)!`.
* `card_tamariInterval_three`, `card_tamariInterval_four`: Section 0.3 benchmark
  counts `|\mathcal{I}_3| = 13` and `|\mathcal{I}_4| = 68`.

## Source correspondence

Corresponds to `tamari-lmcs.tex` (`arXiv:1803.10080v3`):
* Equation (0.1) & Section 0.3 examples: `card_tamariInterval`,
  `card_tamariInterval_three`, `card_tamariInterval_four`.
* Proposition 3.1 (Section 3): `coeff_seriesL1_eq_card_tamariInterval`.
* Proposition 3.2 (equations (3.1), (3.2)):
  `seriesL_functional_eq`, `seriesR_functional_eq`.
* Proposition 3.3: `seriesL1_eq_seriesR1`,
  `tamariIntervalEquivIrrFocDeriv`.
* Equations (3.3) and (3.4):
  `seriesL_discrete_diff_eq`, `chapoton_functional_eq`.
* Theorem 3.4: `card_tamariInterval`,
  `factorial_mul_card_tamariInterval`.
-/

@[expose] public section

namespace Papers.arxiv_1803_10080

open scoped Finset Nat PowerSeries

/-! ### Tamari intervals and focused derivation counts `ℓ_{n,k}` and `r_{n,k}` -/

section CombinatorialCounts

/-- The set `\mathcal{I}_n = {(A, B) ∈ Y_n × Y_n | A ≤ B}` of intervals in the Tamari lattice
`Y_n = TamariTree n`. -/
abbrev TamariInterval (n : ℕ) : Type :=
  { p : TamariTree n × TamariTree n // p.1 ≤ p.2 }

noncomputable instance instFintypeTamariInterval (n : ℕ) : Fintype (TamariInterval n) := by
  classical exact Subtype.fintype _

/-- Unlabelled focused derivations whose conclusion has right-hand formula of size `n` and
left-hand context of length `k` (equivalently over any fixed frontier of length `n + 1`, by
frontier invariance). -/
abbrev FocDerivTuple (n k : ℕ) : Type :=
  Σ (Γ : Context Unit) (A : Formula Unit),
    PLift (A.size = n ∧ Γ.length = k) × FocDeriv Γ A

/-- Unlabelled focused derivations with irreducible left-hand context of length `k` and right-hand
formula of size `n`. -/
abbrev IrrFocDerivTuple (n k : ℕ) : Type :=
  Σ (Γ : Context Unit) (A : Formula Unit),
    PLift (A.size = n ∧ Γ.length = k ∧ Context.IsIrreducible Γ) × FocDeriv Γ A

private theorem frontier_unit_eq_replicate (A : Formula Unit) :
    A.frontier = List.replicate (A.size + 1) () := by
  apply List.ext_getElem
  · simp
  · intro _ _ _; rfl

private theorem context_frontier_unit_eq_replicate {Γ : Context Unit} {A : Formula Unit}
    (d : FocDeriv Γ A) :
    Context.frontier Γ = List.replicate (A.size + 1) () := by
  rw [d.frontier_eq, frontier_unit_eq_replicate]

/-- Encode a `FocDerivTuple n k` injectively into `TamariForest n × TamariTree n`. -/
def focDerivTupleToProd {n k : ℕ} (t : FocDerivTuple n k) :
    TamariForest n × TamariTree n :=
  (⟨t.1, by rw [context_frontier_unit_eq_replicate t.2.2.2, t.2.2.1.down.1]⟩,
   ⟨t.2.1, t.2.2.1.down.1⟩)

theorem focDerivTupleToProd_injective {n k : ℕ} :
    Function.Injective (focDerivTupleToProd (n := n) (k := k)) := by
  rintro ⟨Γ₁, A₁, ⟨⟨h₁⟩, d₁⟩⟩ ⟨Γ₂, A₂, ⟨⟨h₂⟩, d₂⟩⟩ heq
  simp only [focDerivTupleToProd, Prod.mk.injEq] at heq
  have hΓ : Γ₁ = Γ₂ := congrArg ContextFrontier.ctx heq.1
  have hA : A₁ = A₂ := congrArg Subtype.val heq.2
  subst hΓ; subst hA
  have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst hd; rfl

noncomputable instance instFintypeFocDerivTuple (n k : ℕ) : Fintype (FocDerivTuple n k) :=
  Fintype.ofInjective focDerivTupleToProd focDerivTupleToProd_injective

/-- Embed `IrrFocDerivTuple n k` into `FocDerivTuple n k`. -/
def irrFocDerivTupleToFoc {n k : ℕ} (t : IrrFocDerivTuple n k) : FocDerivTuple n k :=
  ⟨t.1, t.2.1, ⟨⟨t.2.2.1.down.1, t.2.2.1.down.2.1⟩⟩, t.2.2.2⟩

theorem irrFocDerivTupleToFoc_injective {n k : ℕ} :
    Function.Injective (irrFocDerivTupleToFoc (n := n) (k := k)) := by
  rintro ⟨Γ₁, A₁, ⟨⟨h₁⟩, d₁⟩⟩ ⟨Γ₂, A₂, ⟨⟨h₂⟩, d₂⟩⟩ heq
  cases heq; rfl

noncomputable instance instFintypeIrrFocDerivTuple (n k : ℕ) : Fintype (IrrFocDerivTuple n k) :=
  Fintype.ofInjective irrFocDerivTupleToFoc irrFocDerivTupleToFoc_injective

/-- The number `ℓ_{n,k}` of focused derivations of size `n` and context length `k`. -/
noncomputable def focDerivCount (n k : ℕ) : ℕ :=
  Fintype.card (FocDerivTuple n k)

/-- The number `r_{n,k}` of focused derivations of size `n` and irreducible context
of length `k`. -/
noncomputable def irrFocDerivCount (n k : ℕ) : ℕ :=
  Fintype.card (IrrFocDerivTuple n k)

theorem focDerivCount_zero_right (n : ℕ) : focDerivCount n 0 = 0 := by
  rw [focDerivCount, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨Γ, _, ⟨⟨_, hlen⟩, d⟩⟩ ↦ d.context_ne_nil (List.eq_nil_of_length_eq_zero hlen)⟩

theorem irrFocDerivCount_zero_right (n : ℕ) : irrFocDerivCount n 0 = 0 := by
  rw [irrFocDerivCount, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨Γ, _, ⟨⟨_, hlen, _⟩, d⟩⟩ ↦ d.context_ne_nil (List.eq_nil_of_length_eq_zero hlen)⟩

theorem focDerivCount_eq_zero_of_gt {n k : ℕ} (hgt : n + 1 < k) : focDerivCount n k = 0 := by
  rw [focDerivCount, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨Γ, _, ⟨⟨hsz, hlen⟩, d⟩⟩ ↦ ?_⟩
  have hle := Context.length_le_length_frontier Γ
  rw [d.frontier_eq, Formula.length_frontier, hsz, hlen] at hle
  omega

theorem irrFocDerivCount_eq_zero_of_gt {n k : ℕ} (hgt : n + 1 < k) : irrFocDerivCount n k = 0 := by
  rw [irrFocDerivCount, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨Γ, _, ⟨⟨hsz, hlen, _⟩, d⟩⟩ ↦ ?_⟩
  have hle := Context.length_le_length_frontier Γ
  rw [d.frontier_eq, Formula.length_frontier, hsz, hlen] at hle
  omega

/-- Canonical bijection between `TamariInterval n` and `FocDerivTuple n 1` via the Coherence
Theorem. -/
noncomputable def tamariIntervalEquivFocDerivOne (n : ℕ) :
    TamariInterval n ≃ FocDerivTuple n 1 where
  toFun p :=
    have hd : FocDerivable [p.1.1.1] p.1.2.1 := focusing_completeness (completeness p.2)
    ⟨[p.1.1.1], p.1.2.1, ⟨⟨p.1.2.2, rfl⟩⟩, Classical.choice hd⟩
  invFun t :=
    match t with
    | ⟨[], _, ⟨⟨_, hlen⟩⟩, _⟩ => absurd hlen (by simp)
    | ⟨[A], B, ⟨⟨hsz, _⟩⟩, d⟩ =>
      have hle : TamariLE A B := derivable_singleton_iff_tamariLE.mp ⟨d.toDeriv⟩
      have hszA : A.size = n := hle.size_eq.trans hsz
      ⟨(⟨A, hszA⟩, ⟨B, hsz⟩), hle⟩
    | ⟨_ :: _ :: _, _, ⟨⟨_, hlen⟩⟩, _⟩ => absurd hlen (by simp)
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv t := by
    rcases t with ⟨Γ, B, ⟨⟨hsz, hlen⟩⟩, d⟩
    rcases List.length_eq_one_iff.mp hlen with ⟨A, rfl⟩
    dsimp only
    exact congrArg (fun d' ↦ (⟨[A], B, ⟨⟨hsz, rfl⟩⟩, d'⟩ : FocDerivTuple n 1))
      (Subsingleton.elim _ d)

/-- Singleton-context focused derivation count equals the number of Tamari intervals:
`ℓ_{n, 1} = |\mathcal{I}_n|`. -/
theorem focDerivCount_one_eq_card_tamariInterval (n : ℕ) :
    focDerivCount n 1 = Fintype.card (TamariInterval n) :=
  (Fintype.card_congr (tamariIntervalEquivFocDerivOne n)).symm

/-- Inductive decomposition of `FocDerivTuple n (k + 1)` into `•L` derivations
(`FocDerivTuple n (k + 2)`) and irreducible focused derivations (`IrrFocDerivTuple n (k + 1)`). -/
def focDerivTupleEquivSum (n k : ℕ) :
    FocDerivTuple n (k + 1) ≃ FocDerivTuple n (k + 2) ⊕ IrrFocDerivTuple n (k + 1) where
  toFun
    | ⟨Γ, C, ⟨⟨hsz, hlen⟩⟩, d⟩ =>
      if hirr : Context.IsIrreducible Γ then
        Sum.inr ⟨Γ, C, ⟨⟨hsz, hlen, hirr⟩⟩, d⟩
      else
        match d with
        | .mulL (A := A) (B := B) (Δ := Δ) d' =>
          Sum.inl ⟨A :: B :: Δ, C, ⟨⟨hsz, by simp only [List.length_cons] at hlen ⊢; omega⟩⟩, d'⟩
        | .mulRFoc hΓ₁ d₁ _ =>
          False.elim (hirr (Context.isIrreducible_append_of_ne_nil hΓ₁ d₁.context_ne_nil _))
        | .idAtm p => False.elim (hirr (Context.isIrreducible_atom p []))
  invFun
    | Sum.inl ⟨Γ, C, ⟨⟨hsz, hlen⟩⟩, d⟩ =>
      match Γ, hlen, d with
      | A :: B :: Δ, hlen, d =>
        ⟨Formula.mul A B :: Δ, C, ⟨⟨hsz, by simp only [List.length_cons] at hlen ⊢; omega⟩⟩,
          .mulL d⟩
      | [], hlen, _ => absurd hlen (by simp)
      | [_], hlen, _ => absurd hlen (by simp)
    | Sum.inr ⟨Γ, C, ⟨⟨hsz, hlen, _⟩⟩, d⟩ =>
      ⟨Γ, C, ⟨⟨hsz, hlen⟩⟩, d⟩
  left_inv t := by
    rcases t with ⟨Γ, C, ⟨⟨hsz, hlen⟩⟩, d⟩
    by_cases hirr : Context.IsIrreducible Γ
    · simp [hirr]
    · cases d with
      | mulL d' => simp [hirr]
      | mulRFoc hΓ₁ d₁ _ =>
        exact False.elim (hirr (Context.isIrreducible_append_of_ne_nil hΓ₁ d₁.context_ne_nil _))
      | idAtm p => exact False.elim (hirr (Context.isIrreducible_atom p []))
  right_inv s := by
    rcases s with ⟨Γ, C, ⟨⟨hsz, hlen⟩⟩, d⟩ | ⟨Γ, C, ⟨⟨hsz, hlen, hirr⟩⟩, d⟩
    · cases Γ with
      | nil => simp at hlen
      | cons A rest =>
        cases rest with
        | nil => simp at hlen
        | cons B Δ =>
          dsimp only
          rw [dite_eq_right (Context.not_isIrreducible_mul A B Δ)]
    · dsimp only
      rw [dite_eq_left hirr]

/-- Combinatorial recurrence for `ℓ_{n, k + 1}` decomposing focused derivations into left-rule
and irreducible-context contributions: `ℓ_{n, k + 1} = ℓ_{n, k + 2} + r_{n, k + 1}`. -/
theorem focDerivCount_succ_eq (n k : ℕ) :
    focDerivCount n (k + 1) = focDerivCount n (k + 2) + irrFocDerivCount n (k + 1) := by
  simpa [focDerivCount, irrFocDerivCount, Fintype.card_sum] using
    Fintype.card_congr (focDerivTupleEquivSum n k)

/-- Base case `r_{0, k}`: only `idAtm ()` exists when `A.size = 0`, so `r_{0, 1} = 1` and
`r_{0, k} = 0` for `k ≠ 1`. -/
theorem irrFocDerivCount_zero_left (k : ℕ) :
    irrFocDerivCount 0 k = if k = 1 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    rw [irrFocDerivCount, Fintype.card_eq_one_iff]
    refine ⟨⟨[Formula.atom ()], Formula.atom (), ⟨⟨rfl, rfl, Context.isIrreducible_atom () []⟩⟩,
      .idAtm ()⟩, fun ⟨Γ, A, ⟨⟨hsz, hlen, hirr⟩⟩, d⟩ ↦ ?_⟩
    cases d with
    | mulL _ => exact False.elim (Context.not_isIrreducible_mul _ _ _ hirr)
    | mulRFoc _ _ _ => simp at hsz
    | idAtm u => cases u; rfl
  · rw [irrFocDerivCount, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨Γ, A, ⟨⟨hsz, hlen, hirr⟩⟩, d⟩ ↦ ?_⟩
    cases d with
    | mulL _ => exact False.elim (Context.not_isIrreducible_mul _ _ _ hirr)
    | mulRFoc _ _ _ => simp at hsz
    | idAtm _ => exact hk (by simpa using hlen.symm)

/-- Inductive decomposition of `IrrFocDerivTuple (n + 1) k` via `•R^foc`: every irreducible focused
derivation of size `n + 1` and context length `k` decomposes uniquely into an irreducible focused
derivation of size `a`, length `i` and an arbitrary focused derivation of size `b`, length `j` with
`a + b = n` and `i + j = k`. -/
def irrFocDerivTupleSuccEquiv (n k : ℕ) :
    IrrFocDerivTuple (n + 1) k ≃
      Σ (ab : Finset.antidiagonal n) (ij : Finset.antidiagonal k),
        IrrFocDerivTuple ab.1.1 ij.1.1 × FocDerivTuple ab.1.2 ij.1.2 where
  toFun
    | ⟨_, _, ⟨⟨hsz, hlen, hirr⟩⟩, d⟩ =>
      match d with
      | .mulL _ => False.elim (Context.not_isIrreducible_mul _ _ _ hirr)
      | .idAtm _ => absurd hsz (by simp)
      | .mulRFoc (Γ := Γ₁) (Δ := Γ₂) (A := A₁) (B := A₂) hΓ₁ d₁ d₂ =>
        have hab : A₁.size + A₂.size = n := by simp at hsz; omega
        have hij : Γ₁.length + Γ₂.length = k := by simpa [List.length_append] using hlen
        ⟨⟨(A₁.size, A₂.size), Finset.mem_antidiagonal.mpr hab⟩,
         ⟨(Γ₁.length, Γ₂.length), Finset.mem_antidiagonal.mpr hij⟩,
         ⟨Γ₁, A₁, ⟨⟨rfl, rfl, hΓ₁⟩⟩, d₁⟩, ⟨Γ₂, A₂, ⟨⟨rfl, rfl⟩⟩, d₂⟩⟩
  invFun
    | ⟨⟨(_, _), hab⟩, ⟨(_, _), hij⟩,
       ⟨Γ₁, A₁, ⟨⟨hsz₁, hlen₁, hΓ₁⟩⟩, d₁⟩, ⟨Γ₂, A₂, ⟨⟨hsz₂, hlen₂⟩⟩, d₂⟩⟩ =>
      have hab' : A₁.size + A₂.size = n := by rw [hsz₁, hsz₂]; exact Finset.mem_antidiagonal.mp hab
      have hij' : Γ₁.length + Γ₂.length = k := by
        rw [hlen₁, hlen₂]; exact Finset.mem_antidiagonal.mp hij
      ⟨Γ₁ ++ Γ₂, Formula.mul A₁ A₂,
        ⟨⟨by simp; omega,
          by simp [hij'],
          Context.isIrreducible_append_of_ne_nil hΓ₁ d₁.context_ne_nil Γ₂⟩⟩,
        .mulRFoc hΓ₁ d₁ d₂⟩
  left_inv t := by
    rcases t with ⟨Γ, C, ⟨⟨hsz, hlen, hirr⟩⟩, d⟩
    cases d with
    | mulL _ => exact False.elim (Context.not_isIrreducible_mul _ _ _ hirr)
    | idAtm _ => simp at hsz
    | mulRFoc hΓ₁ d₁ d₂ => rfl
  right_inv s := by
    rcases s with ⟨⟨⟨a, b⟩, hab⟩, ⟨⟨i, j⟩, hij⟩,
      ⟨Γ₁, A₁, ⟨⟨hsz₁, hlen₁, hΓ₁⟩⟩, d₁⟩, ⟨Γ₂, A₂, ⟨⟨hsz₂, hlen₂⟩⟩, d₂⟩⟩
    change (⟨⟨(A₁.size, A₂.size), _⟩, ⟨(Γ₁.length, Γ₂.length), _⟩,
      ⟨Γ₁, A₁, ⟨⟨rfl, rfl, hΓ₁⟩⟩, d₁⟩, ⟨Γ₂, A₂, ⟨⟨rfl, rfl⟩⟩, d₂⟩⟩ :
      Σ (ab : Finset.antidiagonal n) (ij : Finset.antidiagonal k),
        IrrFocDerivTuple ab.1.1 ij.1.1 × FocDerivTuple ab.1.2 ij.1.2) =
      ⟨⟨(a, b), hab⟩, ⟨(i, j), hij⟩,
        ⟨Γ₁, A₁, ⟨⟨hsz₁, hlen₁, hΓ₁⟩⟩, d₁⟩, ⟨Γ₂, A₂, ⟨⟨hsz₂, hlen₂⟩⟩, d₂⟩⟩
    have ha : A₁.size = a := hsz₁
    have hb : A₂.size = b := hsz₂
    have hi : Γ₁.length = i := hlen₁
    have hj : Γ₂.length = j := hlen₂
    cases ha; cases hb; cases hi; cases hj
    rfl

/-- Combinatorial convolution recurrence for `r_{n + 1, k}` from the focused right rule `•R^foc`:
`r_{n + 1, k} = ∑_{a+b=n} ∑_{i+j=k} r_{a, i} * ℓ_{b, j}`. -/
theorem irrFocDerivCount_succ_left (n k : ℕ) :
    irrFocDerivCount (n + 1) k =
      ∑ ab ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal k,
        irrFocDerivCount ab.1 ij.1 * focDerivCount ab.2 ij.2 := by
  have h := Fintype.card_congr (irrFocDerivTupleSuccEquiv n k)
  rw [irrFocDerivCount, h, Fintype.card_sigma]
  rw [Finset.univ_eq_attach, ← Finset.sum_attach (Finset.antidiagonal n)]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [Fintype.card_sigma, Finset.univ_eq_attach, ← Finset.sum_attach (Finset.antidiagonal k)]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Fintype.card_prod, irrFocDerivCount, focDerivCount]

/-- Constructive bijection between intervals `TamariInterval n` and focused derivations with
irreducible context of arbitrary length `Σ k : Fin (n + 2), IrrFocDerivTuple n k.1`, sending
`(A, B)` to `ψ[A] ⟹ B` and `(Γ^irr, B)` to `(φ[Γ^irr], B)`. -/
noncomputable def tamariIntervalEquivIrrFocDeriv (n : ℕ) :
    TamariInterval n ≃ Σ k : Fin (n + 2), IrrFocDerivTuple n k.1 where
  toFun p :=
    have hd : Derivable p.1.1.1.maxDecomp p.1.2.1 := by
      have h := ((Formula.isMaxDecomp_maxDecomp p.1.1.1).derivable_cons_iff [] p.1.2.1).mp
        (completeness p.2)
      simpa using h
    have hfd : FocDerivable p.1.1.1.maxDecomp p.1.2.1 := focusing_completeness hd
    have hlen_lt : p.1.1.1.maxDecomp.length < n + 2 := by
      have h1 := Context.length_le_length_frontier p.1.1.1.maxDecomp
      rw [Formula.frontier_maxDecomp, Formula.length_frontier, p.1.1.2] at h1
      omega
    ⟨⟨p.1.1.1.maxDecomp.length, hlen_lt⟩,
     ⟨p.1.1.1.maxDecomp, p.1.2.1,
       ⟨⟨p.1.2.2, rfl, Formula.isIrreducible_maxDecomp p.1.1.1⟩⟩, Classical.choice hfd⟩⟩
  invFun s :=
    let Γ := s.2.1
    let B := s.2.2.1
    let hsz := s.2.2.2.1.down.1
    let d := s.2.2.2.2
    have hle : TamariLE (Context.toFormula Γ d.context_ne_nil) B :=
      soundness ⟨d.toDeriv⟩
    have hszA : (Context.toFormula Γ d.context_ne_nil).size = n := hle.size_eq.trans hsz
    ⟨(⟨Context.toFormula Γ d.context_ne_nil, hszA⟩, ⟨B, hsz⟩), hle⟩
  left_inv p := by
    apply Subtype.ext
    ext1
    · exact Subtype.ext (Formula.toFormula_maxDecomp p.1.1.1)
    · rfl
  right_inv s := by
    rcases s with ⟨⟨k, hk⟩, ⟨Γ, B, ⟨⟨hsz, hlen, hirr⟩⟩, d⟩⟩
    have hmax : (Context.toFormula Γ d.context_ne_nil).maxDecomp = Γ :=
      Formula.maxDecomp_toFormula hirr d.context_ne_nil
    dsimp only
    have hgen : ∀ (Γ' : Context Unit) (hΓ' : Γ' = Γ) (h1 : Γ'.length < n + 2)
        (hirr' : Context.IsIrreducible Γ') (d' : FocDeriv Γ' B),
        (⟨⟨Γ'.length, h1⟩, ⟨Γ', B, ⟨⟨hsz, rfl, hirr'⟩⟩, d'⟩⟩ :
          Σ k : Fin (n + 2), IrrFocDerivTuple n k.1) =
        ⟨⟨k, hk⟩, ⟨Γ, B, ⟨⟨hsz, hlen, hirr⟩⟩, d⟩⟩ := by
      intro Γ' hΓ' h1 hirr' d'
      subst hΓ'
      have hkeq : List.length Γ' = k := hlen
      cases hkeq
      have hd' : d' = d := Subsingleton.elim d' d
      subst hd'; rfl
    exact hgen _ hmax _ (Formula.isIrreducible_maxDecomp _) _

/-- Total irreducible-context focused derivation count at size `n` equals `|\mathcal{I}_n|`:
`|\mathcal{I}_n| = ∑_{k=0}^{n+1} r_{n, k}`. -/
theorem card_tamariInterval_eq_sum_irrFocDerivCount (n : ℕ) :
    Fintype.card (TamariInterval n) = ∑ k ∈ Finset.range (n + 2), irrFocDerivCount n k := by
  have h := Fintype.card_congr (tamariIntervalEquivIrrFocDeriv n)
  rw [h, Fintype.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ irrFocDerivCount n k) (n + 2)

end CombinatorialCounts

/-! ### Formal Power Series `L(z, x)`, `R(z, x)`, Functional Equations, and Chapoton's Equation -/

section GeneratingSeries

open Polynomial

/-- The degree-`n` polynomial `L_n(x) = ∑_{k=0}^{n+1} ℓ_{n, k} x^k ∈ ℚ[x]`. -/
noncomputable def polyL (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 2), Polynomial.monomial k (focDerivCount n k : ℚ)

/-- The degree-`n` polynomial `R_n(x) = ∑_{k=0}^{n+1} r_{n, k} x^k ∈ ℚ[x]`. -/
noncomputable def polyR (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 2), Polynomial.monomial k (irrFocDerivCount n k : ℚ)

theorem coeff_polyL (n k : ℕ) : (polyL n).coeff k = (focDerivCount n k : ℚ) := by
  rw [polyL, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hk : k < n + 2
  · rw [Finset.sum_ite_eq' (Finset.range (n + 2)) k, ite_eq_left (Finset.mem_range.mpr hk)]
  · rw [Finset.sum_ite_eq' (Finset.range (n + 2)) k, ite_eq_right (by simp [hk])]
    rw [focDerivCount_eq_zero_of_gt (by omega)]; simp

theorem coeff_polyR (n k : ℕ) : (polyR n).coeff k = (irrFocDerivCount n k : ℚ) := by
  rw [polyR, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hk : k < n + 2
  · rw [Finset.sum_ite_eq' (Finset.range (n + 2)) k, ite_eq_left (Finset.mem_range.mpr hk)]
  · rw [Finset.sum_ite_eq' (Finset.range (n + 2)) k, ite_eq_right (by simp [hk])]
    rw [irrFocDerivCount_eq_zero_of_gt (by omega)]; simp

theorem polyR_zero : polyR 0 = Polynomial.X := by
  ext k
  rw [coeff_polyR, irrFocDerivCount_zero_left, Polynomial.coeff_X]
  split_ifs with h1 h2
  · simp
  · omega
  · omega
  · simp

/-- Formal power series `L(z, x) = ∑_n L_n(x) z^n ∈ (ℚ[x])⟦z⟧`. -/
noncomputable def seriesL : (Polynomial ℚ)⟦X⟧ :=
  PowerSeries.mk polyL

/-- Formal power series `R(z, x) = ∑_n R_n(x) z^n ∈ (ℚ[x])⟦z⟧`. -/
noncomputable def seriesR : (Polynomial ℚ)⟦X⟧ :=
  PowerSeries.mk polyR

/-- The coefficient `L_1(z) = [x^1] L(z, x) ∈ ℚ⟦z⟧`. -/
noncomputable def seriesL1 : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (polyL n).coeff 1

/-- The specialization `R(z, 1) ∈ ℚ⟦z⟧`, obtained by evaluating each polynomial coefficient `R_n(x)`
at `x = 1`. -/
noncomputable def seriesR1 : ℚ⟦X⟧ :=
  seriesR.map (Polynomial.evalRingHom 1)

/-- Chapoton's generating series `Φ(z, x) = R(z, x) - x ∈ (ℚ[x])⟦z⟧`. -/
noncomputable def seriesChapoton : (Polynomial ℚ)⟦X⟧ :=
  seriesR - PowerSeries.C Polynomial.X

@[simp]
theorem coeff_seriesL (n : ℕ) : PowerSeries.coeff n seriesL = polyL n :=
  PowerSeries.coeff_mk n polyL

@[simp]
theorem coeff_seriesR (n : ℕ) : PowerSeries.coeff n seriesR = polyR n :=
  PowerSeries.coeff_mk n polyR

@[simp]
theorem coeff_seriesL1 (n : ℕ) : PowerSeries.coeff n seriesL1 = (focDerivCount n 1 : ℚ) := by
  rw [seriesL1, PowerSeries.coeff_mk, coeff_polyL]

/-- Ordinary generating function identity for `L_1(z)`: the `z^n` coefficient of `L_1(z)` equals
the number of intervals in `TamariTree n`, `[z^n] L_1(z) = |\mathcal{I}_n|`. -/
theorem coeff_seriesL1_eq_card_tamariInterval (n : ℕ) :
    PowerSeries.coeff n seriesL1 = (Fintype.card (TamariInterval n) : ℚ) := by
  rw [coeff_seriesL1, focDerivCount_one_eq_card_tamariInterval]

/-- Generating series equality `L_1(z) = R(z, 1)` in `ℚ⟦z⟧`. -/
theorem seriesL1_eq_seriesR1 : seriesL1 = seriesR1 := by
  ext n
  rw [coeff_seriesL1_eq_card_tamariInterval, seriesR1, PowerSeries.coeff_map, coeff_seriesR,
    Polynomial.coe_evalRingHom, polyR, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one]
  rw [card_tamariInterval_eq_sum_irrFocDerivCount, Nat.cast_sum]

/-- Functional equation for `L(z, x)` in cleared-denominator polynomial form:
`x * L(z, x) = (L(z, x) - x * L_1(z)) + x * R(z, x)` in `(ℚ[x])⟦z⟧`. -/
theorem seriesL_functional_eq :
    PowerSeries.C Polynomial.X * seriesL =
      (seriesL - PowerSeries.C Polynomial.X * seriesL1.map Polynomial.C) +
        PowerSeries.C Polynomial.X * seriesR := by
  ext n k
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, coeff_seriesL,
    coeff_seriesR, coeff_seriesL1, Polynomial.coeff_add, Polynomial.coeff_sub]
  cases k with
  | zero =>
    simp [coeff_polyL, focDerivCount_zero_right]
  | succ k' =>
    simp only [Polynomial.coeff_X_mul, coeff_polyL, coeff_polyR, Polynomial.coeff_C]
    cases k' with
    | zero =>
      simp [focDerivCount_zero_right, irrFocDerivCount_zero_right]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
      have h := focDerivCount_succ_eq n m
      have hq : (focDerivCount n (m + 1) : ℚ) =
          (focDerivCount n (m + 2) : ℚ) + (irrFocDerivCount n (m + 1) : ℚ) := by
        exact_mod_cast h
      linarith

/-- Functional equation for `R(z, x)`:
`R(z, x) = z * R(z, x) * L(z, x) + x` in `(ℚ[x])⟦z⟧`. -/
theorem seriesR_functional_eq :
    seriesR = PowerSeries.X * seriesR * seriesL + PowerSeries.C Polynomial.X := by
  ext n k
  cases n with
  | zero =>
    simp [coeff_seriesR, polyR_zero]
  | succ m =>
    rw [map_add, coeff_seriesR, coeff_polyR, irrFocDerivCount_succ_left,
      PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero m), add_zero, mul_assoc,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, ← Polynomial.lcoeff_apply, map_sum,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [Polynomial.lcoeff_apply, coeff_seriesR, coeff_seriesL, Polynomial.coeff_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [coeff_polyR, coeff_polyL, Nat.cast_mul]

/-- Discrete-difference relation between `L(z, x)` and `R(z, x)`:
`(x - 1) * L(z, x) = x * (R(z, x) - R(z, 1))` in `(ℚ[x])⟦z⟧`. -/
theorem seriesL_discrete_diff_eq :
    PowerSeries.C (Polynomial.X - 1) * seriesL =
      PowerSeries.C Polynomial.X * (seriesR - seriesR1.map Polynomial.C) := by
  have hL := seriesL_functional_eq
  rw [seriesL1_eq_seriesR1] at hL
  calc
    PowerSeries.C (Polynomial.X - 1) * seriesL
        = PowerSeries.C Polynomial.X * seriesL - seriesL := by
          rw [map_sub, map_one, sub_mul, one_mul]
    _ = ((seriesL - PowerSeries.C Polynomial.X * seriesR1.map Polynomial.C) +
          PowerSeries.C Polynomial.X * seriesR) - seriesL := by rw [hL]
    _ = PowerSeries.C Polynomial.X * (seriesR - seriesR1.map Polynomial.C) := by ring

/-- **Catalytic quadratic equation for `R(z, x)`:**
`(x - 1) * R(z, x) = x * (x - 1) + z * x * R(z, x) * (R(z, x) - R(z, 1))` in `(ℚ[x])⟦z⟧`. -/
theorem seriesR_catalytic_eq :
    PowerSeries.C (Polynomial.X - 1) * seriesR =
      PowerSeries.C (Polynomial.X * (Polynomial.X - 1)) +
        PowerSeries.X * PowerSeries.C Polynomial.X * seriesR *
          (seriesR - seriesR1.map Polynomial.C) := by
  have hR := congrArg (PowerSeries.C (Polynomial.X - 1) * ·) seriesR_functional_eq
  have hL := seriesL_discrete_diff_eq
  calc
    PowerSeries.C (Polynomial.X - 1) * seriesR
        = PowerSeries.C (Polynomial.X - 1) *
            (PowerSeries.X * seriesR * seriesL + PowerSeries.C Polynomial.X) := hR
    _ = PowerSeries.C (Polynomial.X * (Polynomial.X - 1)) +
          PowerSeries.X * seriesR * (PowerSeries.C (Polynomial.X - 1) * seriesL) := by
          rw [mul_add, ← map_mul, mul_comm (Polynomial.X - 1) Polynomial.X]; ring
    _ = PowerSeries.C (Polynomial.X * (Polynomial.X - 1)) +
          PowerSeries.X * seriesR *
            (PowerSeries.C Polynomial.X * (seriesR - seriesR1.map Polynomial.C)) := by
          rw [hL]
    _ = PowerSeries.C (Polynomial.X * (Polynomial.X - 1)) +
          PowerSeries.X * PowerSeries.C Polynomial.X * seriesR *
            (seriesR - seriesR1.map Polynomial.C) := by ring

/-- Chapoton's functional equation for `Φ(z, x) = R(z, x) - x` and `Φ(z, 1) = R(z, 1) - 1`:
`(x - 1) * Φ(z, x) = x * z * (x + Φ(z, x)) * ((x - 1) + (Φ(z, x) - Φ(z, 1)))` in `(ℚ[x])⟦z⟧`
(the denominator-cleared form of
`Φ(z, x) = x^2 z (1 + Φ(z, x)/x) (1 + (Φ(z, x) - Φ(z, 1))/(x - 1))`). -/
theorem chapoton_functional_eq :
    let Φ₁ : ℚ⟦X⟧ := seriesR1 - 1
    PowerSeries.C (Polynomial.X - 1) * seriesChapoton =
      PowerSeries.C Polynomial.X * PowerSeries.X *
        (PowerSeries.C Polynomial.X + seriesChapoton) *
        (PowerSeries.C (Polynomial.X - 1) + (seriesChapoton - Φ₁.map Polynomial.C)) := by
  intro Φ₁
  have hR_eq : seriesR = PowerSeries.C Polynomial.X + seriesChapoton := by
    simp [seriesChapoton]
  have hdiff : seriesR - seriesR1.map Polynomial.C =
      PowerSeries.C (Polynomial.X - 1) + (seriesChapoton - Φ₁.map Polynomial.C) := by
    have h1 : Φ₁.map Polynomial.C = seriesR1.map Polynomial.C - 1 := by
      simp [Φ₁]
    rw [h1, hR_eq, map_sub, map_one]
    ring
  have hcat := seriesR_catalytic_eq
  rw [hdiff, hR_eq] at hcat
  have hmul : PowerSeries.C ((Polynomial.X : Polynomial ℚ) * (Polynomial.X - 1)) =
      PowerSeries.C ((Polynomial.X : Polynomial ℚ) - 1) *
        PowerSeries.C (Polynomial.X : Polynomial ℚ) := by
    rw [← map_mul, mul_comm]
  rw [hmul] at hcat
  linear_combination hcat

end GeneratingSeries

/-! ### Quadratic Method and Lagrange–Bürmann Inversion for Theorem 3.4 -/

section TutteChapoton

open Polynomial

/-- Evaluate a polynomial-coefficient formal power series `F ∈ (ℚ[x])⟦z⟧` at an arbitrary power
series `U ∈ ℚ⟦z⟧` (including `U(0) ≠ 0`), returning `∑_n (F_n.aeval U) * z^n ∈ ℚ⟦z⟧`: the `z^m`
coefficient only sums `n ≤ m`, so no constant-term vanishing hypothesis on `U` is needed. -/
noncomputable def evalAtSeries (U : ℚ⟦X⟧) (F : (Polynomial ℚ)⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun m ↦
    ∑ n ∈ Finset.range (m + 1),
      PowerSeries.coeff (m - n) (Polynomial.aeval U (PowerSeries.coeff n F))

private theorem coeff_evalAtSeries (U : ℚ⟦X⟧) (F : (Polynomial ℚ)⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (evalAtSeries U F) =
      ∑ n ∈ Finset.range (m + 1),
        PowerSeries.coeff (m - n) (Polynomial.aeval U (PowerSeries.coeff n F)) :=
  PowerSeries.coeff_mk m _

private theorem evalAtSeries_add (U : ℚ⟦X⟧) (F G : (Polynomial ℚ)⟦X⟧) :
    evalAtSeries U (F + G) = evalAtSeries U F + evalAtSeries U G := by
  ext m
  simp only [coeff_evalAtSeries, map_add, Finset.sum_add_distrib]

private theorem evalAtSeries_sub (U : ℚ⟦X⟧) (F G : (Polynomial ℚ)⟦X⟧) :
    evalAtSeries U (F - G) = evalAtSeries U F - evalAtSeries U G := by
  ext m
  simp only [coeff_evalAtSeries, map_sub, Finset.sum_sub_distrib]

private theorem evalAtSeries_C (U : ℚ⟦X⟧) (p : Polynomial ℚ) :
    evalAtSeries U (PowerSeries.C p) = Polynomial.aeval U p := by
  ext m
  rw [coeff_evalAtSeries, Finset.sum_eq_single 0]
  · simp
  · intro n _ hn0
    rw [PowerSeries.coeff_C, ite_eq_right hn0, map_zero, map_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0

private theorem evalAtSeries_X (U : ℚ⟦X⟧) :
    evalAtSeries U (PowerSeries.X : (Polynomial ℚ)⟦X⟧) = PowerSeries.X := by
  ext m
  cases m with
  | zero =>
    rw [coeff_evalAtSeries]
    simp
  | succ m' =>
    rw [coeff_evalAtSeries, Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro n _ hn1
      rw [PowerSeries.coeff_X, ite_eq_right hn1, map_zero, map_zero]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

private theorem evalAtSeries_map_C (U : ℚ⟦X⟧) (f : ℚ⟦X⟧) :
    evalAtSeries U (f.map Polynomial.C) = f := by
  ext m
  rw [coeff_evalAtSeries]
  have hterm : ∀ n ∈ Finset.range (m + 1),
      PowerSeries.coeff (m - n) (Polynomial.aeval U (PowerSeries.coeff n (f.map Polynomial.C))) =
        if n = m then PowerSeries.coeff m f else 0 := by
    intro n hn
    rw [PowerSeries.coeff_map, Polynomial.aeval_C, PowerSeries.algebraMap_eq]
    split_ifs with hnm
    · subst hnm; simp
    · have hpos : m - n ≠ 0 := by have := Finset.mem_range.mp hn; omega
      rw [PowerSeries.coeff_C, ite_eq_right hpos]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (m + 1)) m,
    ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self m))]

private theorem evalAtSeries_mul (U : ℚ⟦X⟧) (F G : (Polynomial ℚ)⟦X⟧) :
    evalAtSeries U (F * G) = evalAtSeries U F * evalAtSeries U G := by
  ext m
  rw [coeff_evalAtSeries, PowerSeries.coeff_mul]
  let f : ℕ → ℕ → ℚ := fun a c ↦ PowerSeries.coeff c (Polynomial.aeval U (PowerSeries.coeff a F))
  let g : ℕ → ℕ → ℚ := fun b d ↦ PowerSeries.coeff d (Polynomial.aeval U (PowerSeries.coeff b G))
  have hLHS :
      ∑ n ∈ Finset.range (m + 1),
        PowerSeries.coeff (m - n) (Polynomial.aeval U (PowerSeries.coeff n (F * G))) =
      ∑ p ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal p.1,
        ∑ r ∈ Finset.antidiagonal p.2, f q.1 r.1 * g q.2 r.2 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun n k ↦ ∑ q ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal k, f q.1 r.1 * g q.2 r.2)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [PowerSeries.coeff_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [map_mul, PowerSeries.coeff_mul]
  have hRHS :
      ∑ p ∈ Finset.antidiagonal m,
        PowerSeries.coeff p.1 (evalAtSeries U F) * PowerSeries.coeff p.2 (evalAtSeries U G) =
      ∑ p ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal p.1,
        ∑ r ∈ Finset.antidiagonal p.2, f q.1 q.2 * g r.1 r.2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_evalAtSeries, coeff_evalAtSeries,
      ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c ↦ f a c),
      ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun b d ↦ g b d),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hLHS, hRHS]
  let S := Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ
    Finset.range (m + 1) ×ˢ Finset.range (m + 1)
  have h_eq1 :
      (∑ p ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal p.1,
        ∑ r ∈ Finset.antidiagonal p.2, f q.1 r.1 * g q.2 r.2) =
      ∑ t ∈ S.filter (fun t ↦ t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = m),
        f t.1 t.2.2.1 * g t.2.1 t.2.2.2 := by
    have hs1 :
        (∑ p ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal p.1,
          ∑ r ∈ Finset.antidiagonal p.2, f q.1 r.1 * g q.2 r.2) =
        ∑ x ∈ ((Finset.antidiagonal m).sigma (fun p ↦ Finset.antidiagonal p.1)).sigma
            (fun pq ↦ Finset.antidiagonal pq.1.2),
          f x.1.2.1 x.2.1 * g x.1.2.2 x.2.2 := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
    rw [hs1]
    refine Finset.sum_nbij
      (fun x ↦ (x.1.2.1, x.1.2.2, x.2.1, x.2.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
      rcases Finset.mem_sigma.mp hx1 with ⟨hp, hq⟩
      rw [Finset.mem_antidiagonal] at hp hq hx2
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases Finset.mem_sigma.mp hx₁ with ⟨hx₁a, hx₁b⟩
      rcases Finset.mem_sigma.mp hx₁a with ⟨hp₁, hq₁⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨hx₂a, hx₂b⟩
      rcases Finset.mem_sigma.mp hx₂a with ⟨hp₂, hq₂⟩
      rw [Finset.mem_antidiagonal] at hp₁ hq₁ hx₁b hp₂ hq₂ hx₂b
      rcases x₁ with ⟨⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩, ⟨r₁, r₂⟩⟩
      rcases x₂ with ⟨⟨⟨p₁', p₂'⟩, ⟨q₁', q₂'⟩⟩, ⟨r₁', r₂'⟩⟩
      dsimp only at hp₁ hq₁ hx₁b hp₂ hq₂ hx₂b heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      have hp1 : p₁ = p₁' := by omega
      have hp2 : p₂ = p₂' := by omega
      subst hp1; subst hp2; rfl
    · intro t ht
      have ht' : t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = m := (Finset.mem_filter.mp ht).2
      refine ⟨⟨⟨(t.1 + t.2.1, t.2.2.1 + t.2.2.2), (t.1, t.2.1)⟩, (t.2.2.1, t.2.2.2)⟩, ?_, rfl⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr
        ⟨Finset.mem_antidiagonal.mpr (by dsimp only; omega), Finset.mem_antidiagonal.mpr rfl⟩,
        Finset.mem_antidiagonal.mpr rfl⟩
  have h_eq2 :
      (∑ p ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal p.1,
        ∑ r ∈ Finset.antidiagonal p.2, f q.1 q.2 * g r.1 r.2) =
      ∑ t ∈ S.filter (fun t ↦ t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = m),
        f t.1 t.2.2.1 * g t.2.1 t.2.2.2 := by
    have hs2 :
        (∑ p ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal p.1,
          ∑ r ∈ Finset.antidiagonal p.2, f q.1 q.2 * g r.1 r.2) =
        ∑ x ∈ ((Finset.antidiagonal m).sigma (fun p ↦ Finset.antidiagonal p.1)).sigma
            (fun pq ↦ Finset.antidiagonal pq.1.2),
          f x.1.2.1 x.1.2.2 * g x.2.1 x.2.2 := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
    rw [hs2]
    refine Finset.sum_nbij
      (fun x ↦ (x.1.2.1, x.2.1, x.1.2.2, x.2.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
      rcases Finset.mem_sigma.mp hx1 with ⟨hp, hq⟩
      rw [Finset.mem_antidiagonal] at hp hq hx2
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases Finset.mem_sigma.mp hx₁ with ⟨hx₁a, hx₁b⟩
      rcases Finset.mem_sigma.mp hx₁a with ⟨hp₁, hq₁⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨hx₂a, hx₂b⟩
      rcases Finset.mem_sigma.mp hx₂a with ⟨hp₂, hq₂⟩
      rw [Finset.mem_antidiagonal] at hp₁ hq₁ hx₁b hp₂ hq₂ hx₂b
      rcases x₁ with ⟨⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩, ⟨r₁, r₂⟩⟩
      rcases x₂ with ⟨⟨⟨p₁', p₂'⟩, ⟨q₁', q₂'⟩⟩, ⟨r₁', r₂'⟩⟩
      dsimp only at hp₁ hq₁ hx₁b hp₂ hq₂ hx₂b heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      have hp1 : p₁ = p₁' := by omega
      have hp2 : p₂ = p₂' := by omega
      subst hp1; subst hp2; rfl
    · intro t ht
      have ht' : t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = m := (Finset.mem_filter.mp ht).2
      refine ⟨⟨⟨(t.1 + t.2.2.1, t.2.1 + t.2.2.2), (t.1, t.2.2.1)⟩, (t.2.1, t.2.2.2)⟩, ?_, rfl⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr
        ⟨Finset.mem_antidiagonal.mpr (by dsimp only; omega), Finset.mem_antidiagonal.mpr rfl⟩,
        Finset.mem_antidiagonal.mpr rfl⟩
  rw [h_eq1, h_eq2]

private theorem evalAtSeries_pow (U : ℚ⟦X⟧) (F : (Polynomial ℚ)⟦X⟧) (k : ℕ) :
    evalAtSeries U (F ^ k) = (evalAtSeries U F) ^ k := by
  induction k with
  | zero =>
    change evalAtSeries U (PowerSeries.C 1) = 1
    rw [evalAtSeries_C, map_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, evalAtSeries_mul, ih]

private theorem evalAtSeries_congr_upto {U₁ U₂ : ℚ⟦X⟧} {m : ℕ}
    (h : ∀ k ≤ m, PowerSeries.coeff k U₁ = PowerSeries.coeff k U₂)
    (F : (Polynomial ℚ)⟦X⟧) :
    PowerSeries.coeff m (evalAtSeries U₁ F) = PowerSeries.coeff m (evalAtSeries U₂ F) := by
  have hpow : ∀ (d : ℕ) (k : ℕ), k ≤ m →
      PowerSeries.coeff k (U₁ ^ d) = PowerSeries.coeff k (U₂ ^ d) := by
    intro d
    induction d with
    | zero => intro _ _; rfl
    | succ d ih =>
      intro k hk
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have := Finset.mem_antidiagonal.mp hij
      rw [ih ij.1 (by omega), h ij.2 (by omega)]
  have haeval : ∀ (p : Polynomial ℚ) (k : ℕ), k ≤ m →
      PowerSeries.coeff k (Polynomial.aeval U₁ p) =
        PowerSeries.coeff k (Polynomial.aeval U₂ p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      intro k hk; simp only [map_add, ihp k hk, ihq k hk]
    | monomial d c =>
      intro k hk
      simp only [Polynomial.aeval_monomial, PowerSeries.algebraMap_eq, PowerSeries.coeff_C_mul]
      rw [hpow d k hk]
  rw [coeff_evalAtSeries, coeff_evalAtSeries]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  exact haeval _ (m - n) (by omega)

/-- Formal partial derivative `∂/∂x` acting coefficientwise on `(ℚ[x])⟦z⟧`. -/
noncomputable def derivX (F : (Polynomial ℚ)⟦X⟧) : (Polynomial ℚ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ Polynomial.derivative (PowerSeries.coeff n F)

private theorem coeff_derivX (F : (Polynomial ℚ)⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (derivX F) = Polynomial.derivative (PowerSeries.coeff n F) :=
  PowerSeries.coeff_mk n _

private theorem derivX_add (F G : (Polynomial ℚ)⟦X⟧) :
    derivX (F + G) = derivX F + derivX G := by
  ext n; simp [coeff_derivX]

private theorem derivX_sub (F G : (Polynomial ℚ)⟦X⟧) :
    derivX (F - G) = derivX F - derivX G := by
  ext n; simp [coeff_derivX]

private theorem derivX_C (p : Polynomial ℚ) :
    derivX (PowerSeries.C p) = PowerSeries.C (Polynomial.derivative p) := by
  ext n
  rw [coeff_derivX, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp

private theorem derivX_X : derivX (PowerSeries.X : (Polynomial ℚ)⟦X⟧) = 0 := by
  ext n
  rw [coeff_derivX, PowerSeries.coeff_X]
  split_ifs <;> simp

private theorem derivX_map_C (f : ℚ⟦X⟧) : derivX (f.map Polynomial.C) = 0 := by
  ext n
  simp [coeff_derivX]

private theorem derivX_mul (F G : (Polynomial ℚ)⟦X⟧) :
    derivX (F * G) = derivX F * G + F * derivX G := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivX, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, Polynomial.derivative_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [Polynomial.derivative_mul, coeff_derivX, coeff_derivX]

private theorem derivX_sq (F : (Polynomial ℚ)⟦X⟧) :
    derivX (F ^ 2) = 2 * F * derivX F := by
  rw [sq, derivX_mul]; ring

/-- Quadratic-method completion of the square for `R(z, x)`:
letting `A(z, x) = 2 z x R(z, x) - (x - 1 + z x R(z, 1))`, we have
`A(z, x)^2 = (x - 1 + z x R(z, 1))^2 - 4 z x^2 (x - 1)` in `(ℚ[x])⟦z⟧`. -/
private noncomputable def quadA : (Polynomial ℚ)⟦X⟧ :=
  2 * PowerSeries.X * PowerSeries.C Polynomial.X * seriesR -
    (PowerSeries.C (Polynomial.X - 1) +
      PowerSeries.X * PowerSeries.C Polynomial.X * seriesR1.map Polynomial.C)

private noncomputable def quadDisc : (Polynomial ℚ)⟦X⟧ :=
  (PowerSeries.C (Polynomial.X - 1) +
      PowerSeries.X * PowerSeries.C Polynomial.X * seriesR1.map Polynomial.C) ^ 2 -
    4 * PowerSeries.X * PowerSeries.C (Polynomial.X ^ 2 * (Polynomial.X - 1))

private theorem quadA_sq_eq_quadDisc : quadA ^ 2 = quadDisc := by
  have hcat := seriesR_catalytic_eq
  have h1 : PowerSeries.C ((Polynomial.X : Polynomial ℚ) ^ 2 * (Polynomial.X - 1)) =
      PowerSeries.C (Polynomial.X : Polynomial ℚ) *
        PowerSeries.C ((Polynomial.X : Polynomial ℚ) * (Polynomial.X - 1)) := by
    rw [← map_mul]; ring_nf
  unfold quadA quadDisc
  rw [h1]
  linear_combination -4 * PowerSeries.X * PowerSeries.C Polynomial.X * hcat

/-- Recursive construction of the unique formal power series `U(z) = 1 + O(z) ∈ ℚ⟦z⟧` solving the
double-root equation `A(z, U(z)) = 0`, i.e., `U = 1 + z * (2 * U * R(z, U) - U * R(z, 1))`. -/
private noncomputable def quadRootApprox : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 =>
    let Uₙ : ℚ⟦X⟧ := (quadRootApprox n : ℚ⟦X⟧)
    let rhs_coeff : ℚ := PowerSeries.coeff n
      (2 * Uₙ * evalAtSeries Uₙ seriesR - Uₙ * seriesR1)
    quadRootApprox n + Polynomial.monomial (n + 1) rhs_coeff

private theorem coeff_quadRootApprox_of_gt {n k : ℕ} (hk : n < k) :
    (quadRootApprox n).coeff k = 0 := by
  induction n with
  | zero =>
    rw [quadRootApprox, Polynomial.coeff_one, ite_eq_right (by omega)]
  | succ n ih =>
    rw [quadRootApprox, Polynomial.coeff_add, Polynomial.coeff_monomial, Finsupp.single_apply,
      ite_eq_right (by omega), add_zero, ih (by omega)]

private theorem coeff_quadRootApprox_of_le {k n : ℕ} (hkn : k ≤ n) :
    (quadRootApprox n).coeff k = (quadRootApprox k).coeff k := by
  induction n with
  | zero => rw [Nat.le_zero.mp hkn]
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · rfl
    · rw [quadRootApprox, Polynomial.coeff_add, Polynomial.coeff_monomial, Finsupp.single_apply,
        ite_eq_right (by omega), add_zero, ih (by omega)]

/-- The formal power series `U(z) = 1 + z + 4z^2 + ... ∈ ℚ⟦z⟧` satisfying `A(z, U(z)) = 0`. -/
private noncomputable def quadRootU : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (quadRootApprox n).coeff n

private theorem constantCoeff_quadRootU : PowerSeries.constantCoeff quadRootU = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, quadRootU, PowerSeries.coeff_mk,
    quadRootApprox, Polynomial.coeff_one, ite_eq_left rfl]

private theorem quadRootU_fixed_point :
    quadRootU = 1 + PowerSeries.X *
      (2 * quadRootU * evalAtSeries quadRootU seriesR - quadRootU * seriesR1) := by
  ext m
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_quadRootU]
    simp
  | succ n =>
    rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
      PowerSeries.coeff_succ_X_mul]
    have hLHS : PowerSeries.coeff (n + 1) quadRootU =
        PowerSeries.coeff n
          (2 * (quadRootApprox n : ℚ⟦X⟧) * evalAtSeries (quadRootApprox n : ℚ⟦X⟧) seriesR -
            (quadRootApprox n : ℚ⟦X⟧) * seriesR1) := by
      rw [quadRootU, PowerSeries.coeff_mk, quadRootApprox, Polynomial.coeff_add,
        coeff_quadRootApprox_of_gt (Nat.lt_succ_self n), zero_add, Polynomial.coeff_monomial,
        Finsupp.single_apply, ite_eq_left rfl]
    rw [hLHS]
    let Uₙ : ℚ⟦X⟧ := (quadRootApprox n : ℚ⟦X⟧)
    have hagree : ∀ k ≤ n, PowerSeries.coeff k Uₙ = PowerSeries.coeff k quadRootU := by
      intro k hk
      rw [Polynomial.coeff_coe, coeff_quadRootApprox_of_le hk, quadRootU, PowerSeries.coeff_mk]
    have hR_agree : ∀ k ≤ n, PowerSeries.coeff k (evalAtSeries Uₙ seriesR) =
        PowerSeries.coeff k (evalAtSeries quadRootU seriesR) := fun k hk ↦
      evalAtSeries_congr_upto (fun j hj ↦ hagree j (hj.trans hk)) seriesR
    have hmul1 : PowerSeries.coeff n (2 * Uₙ * evalAtSeries Uₙ seriesR) =
        PowerSeries.coeff n (2 * quadRootU * evalAtSeries quadRootU seriesR) := by
      rw [mul_assoc, mul_assoc, show (2 : ℚ⟦X⟧) = PowerSeries.C 2 from rfl,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
      congr 1
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun cd hcd ↦ ?_
      have := Finset.mem_antidiagonal.mp hcd
      rw [hagree cd.1 (by omega), hR_agree cd.2 (by omega)]
    have hmul2 : PowerSeries.coeff n (Uₙ * seriesR1) =
        PowerSeries.coeff n (quadRootU * seriesR1) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have := Finset.mem_antidiagonal.mp hab
      rw [hagree ab.1 (by omega)]
    rw [map_sub, map_sub, hmul1, hmul2]

private theorem evalAtSeries_quadRootU_quadA : evalAtSeries quadRootU quadA = 0 := by
  unfold quadA
  rw [evalAtSeries_sub, evalAtSeries_add, evalAtSeries_mul, evalAtSeries_mul, evalAtSeries_mul,
    evalAtSeries_mul, evalAtSeries_mul, evalAtSeries_C, evalAtSeries_C, evalAtSeries_X,
    evalAtSeries_map_C]
  have h2 : evalAtSeries quadRootU (2 : (Polynomial ℚ)⟦X⟧) = 2 := by
    change evalAtSeries quadRootU (PowerSeries.C (2 : Polynomial ℚ)) = 2
    rw [evalAtSeries_C, map_ofNat]
  rw [h2]
  simp only [Polynomial.aeval_X, map_sub, map_one]
  have hfp := quadRootU_fixed_point
  linear_combination -hfp

private theorem quadRootU_ne_zero : quadRootU ≠ 0 := by
  intro h
  have := congrArg PowerSeries.constantCoeff h
  rw [constantCoeff_quadRootU, map_zero] at this
  exact one_ne_zero this

/-- **Brown–Tutte quadratic method parametrization:** setting `V = U - 1`, we have
`V(0) = 0`, `V = z * (1 + V)^4` (so `V = PowerSeries.implicitTreeSeries ((1 + X)^4)`), and
`R(z, 1) = 1 + V - V^2 - V^3` in `ℚ⟦z⟧`. -/
theorem seriesR1_eq_implicitTree_poly :
    let V : ℚ⟦X⟧ := PowerSeries.implicitTreeSeries ((1 + PowerSeries.X) ^ 4)
    seriesR1 = 1 + V - V ^ 2 - V ^ 3 := by
  let U : ℚ⟦X⟧ := quadRootU
  let S : ℚ⟦X⟧ := evalAtSeries U seriesR
  let W : ℚ⟦X⟧ := seriesR1
  let Q : ℚ⟦X⟧ := U - 1 + PowerSeries.X * U * W
  have hA0 : 2 * PowerSeries.X * U * S - Q = 0 := by
    have h := evalAtSeries_quadRootU_quadA
    unfold quadA at h
    rw [evalAtSeries_sub, evalAtSeries_add, evalAtSeries_mul, evalAtSeries_mul, evalAtSeries_mul,
      evalAtSeries_mul, evalAtSeries_mul, evalAtSeries_C, evalAtSeries_C, evalAtSeries_X,
      evalAtSeries_map_C] at h
    have h2 : evalAtSeries U (2 : (Polynomial ℚ)⟦X⟧) = 2 := by
      change evalAtSeries U (PowerSeries.C (2 : Polynomial ℚ)) = 2
      rw [evalAtSeries_C, map_ofNat]
    rw [h2] at h
    simpa [U, S, W, Q, Polynomial.aeval_X] using h
  have hQ_eq : Q = 2 * PowerSeries.X * U * S := by linear_combination -hA0
  have hD0 : Q ^ 2 - 4 * PowerSeries.X * (U ^ 2 * (U - 1)) = 0 := by
    have h := congrArg (evalAtSeries U) quadA_sq_eq_quadDisc
    rw [evalAtSeries_pow, evalAtSeries_quadRootU_quadA, zero_pow (by norm_num)] at h
    unfold quadDisc at h
    rw [evalAtSeries_sub, evalAtSeries_pow, evalAtSeries_add, evalAtSeries_mul, evalAtSeries_mul,
      evalAtSeries_mul, evalAtSeries_mul, evalAtSeries_C, evalAtSeries_C, evalAtSeries_C,
      evalAtSeries_X, evalAtSeries_map_C] at h
    have h4 : evalAtSeries U (4 : (Polynomial ℚ)⟦X⟧) = 4 := by
      change evalAtSeries U (PowerSeries.C (4 : Polynomial ℚ)) = 4
      rw [evalAtSeries_C, map_ofNat]
    rw [h4] at h
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X] at h
    exact h.symm
  have hDx0 : 2 * Q * (1 + PowerSeries.X * W) - 4 * PowerSeries.X * (3 * U ^ 2 - 2 * U) = 0 := by
    have hd := congrArg derivX quadA_sq_eq_quadDisc
    rw [derivX_sq] at hd
    have hderiv_D : derivX quadDisc =
        2 * (PowerSeries.C (Polynomial.X - 1) +
            PowerSeries.X * PowerSeries.C Polynomial.X * seriesR1.map Polynomial.C) *
          (1 + PowerSeries.X * seriesR1.map Polynomial.C) -
        4 * PowerSeries.X * PowerSeries.C (3 * Polynomial.X ^ 2 - 2 * Polynomial.X) := by
      unfold quadDisc
      rw [derivX_sub, derivX_sq, derivX_add, derivX_C, derivX_mul, derivX_mul, derivX_X,
        derivX_C, derivX_map_C, derivX_mul, derivX_mul]
      have hd4 : derivX (4 : (Polynomial ℚ)⟦X⟧) = 0 := by
        change derivX (PowerSeries.C (4 : Polynomial ℚ)) = 0
        rw [derivX_C, Polynomial.derivative_ofNat, map_zero]
      rw [hd4, derivX_X, derivX_C]
      have hpoly1 : Polynomial.derivative (Polynomial.X - 1 : Polynomial ℚ) = 1 := by simp
      have hpoly2 : Polynomial.derivative (Polynomial.X : Polynomial ℚ) = 1 := by simp
      have hpoly3 : Polynomial.derivative (Polynomial.X ^ 2 * (Polynomial.X - 1) : Polynomial ℚ) =
          3 * Polynomial.X ^ 2 - 2 * Polynomial.X := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_one]
        simp only [Nat.cast_ofNat, map_ofNat, Nat.add_one_sub_one, pow_one, mul_one, sub_zero]
        ring
      rw [hpoly1, hpoly2, hpoly3]
      simp only [map_one, zero_mul, add_zero, zero_add, mul_zero, mul_one]
    rw [hderiv_D] at hd
    have hev := congrArg (evalAtSeries U) hd
    rw [evalAtSeries_mul, evalAtSeries_mul, evalAtSeries_quadRootU_quadA, mul_zero, zero_mul] at hev
    rw [evalAtSeries_sub, evalAtSeries_mul, evalAtSeries_mul, evalAtSeries_add, evalAtSeries_add,
      evalAtSeries_mul, evalAtSeries_mul, evalAtSeries_mul, evalAtSeries_mul, evalAtSeries_mul,
      evalAtSeries_C, evalAtSeries_C, evalAtSeries_C, evalAtSeries_X, evalAtSeries_map_C] at hev
    have h1 : evalAtSeries U (1 : (Polynomial ℚ)⟦X⟧) = 1 := by
      change evalAtSeries U (PowerSeries.C 1) = 1; rw [evalAtSeries_C, map_one]
    have h2 : evalAtSeries U (2 : (Polynomial ℚ)⟦X⟧) = 2 := by
      change evalAtSeries U (PowerSeries.C 2) = 2; rw [evalAtSeries_C, map_ofNat]
    have h4 : evalAtSeries U (4 : (Polynomial ℚ)⟦X⟧) = 4 := by
      change evalAtSeries U (PowerSeries.C 4) = 4; rw [evalAtSeries_C, map_ofNat]
    rw [h1, h2, h4] at hev
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X] at hev
    exact hev.symm
  have hX_ne : (PowerSeries.X : ℚ⟦X⟧) ≠ 0 := PowerSeries.X_ne_zero
  have hU_ne : U ≠ 0 := quadRootU_ne_zero
  have h4_ne : (4 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h0 := congrArg PowerSeries.constantCoeff h
    rw [map_ofNat, map_zero] at h0
    norm_num at h0
  have hEqA : PowerSeries.X * S ^ 2 = U - 1 := by
    have h1 : 4 * PowerSeries.X * U ^ 2 * (PowerSeries.X * S ^ 2 - (U - 1)) = 0 := by
      rw [hQ_eq] at hD0
      linear_combination hD0
    have hfac_ne : (4 * PowerSeries.X * U ^ 2 : ℚ⟦X⟧) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h4_ne hX_ne) (pow_ne_zero 2 hU_ne)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hfac_ne)
  have hEqB : S * (1 + PowerSeries.X * W) = 3 * U - 2 := by
    have h1 : 4 * PowerSeries.X * U * (S * (1 + PowerSeries.X * W) - (3 * U - 2)) = 0 := by
      rw [hQ_eq] at hDx0
      linear_combination hDx0
    have hfac_ne : (4 * PowerSeries.X * U : ℚ⟦X⟧) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h4_ne hX_ne) hU_ne
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hfac_ne)
  have hEqC : U * W = S * (2 * U - S) := by
    have h1 : PowerSeries.X * (U * W - S * (2 * U - S)) = 0 := by
      have hQ2 : U - 1 + PowerSeries.X * U * W = 2 * PowerSeries.X * U * S := hQ_eq
      linear_combination hQ2 + hEqA
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hX_ne)
  have hEqD : S = U ^ 2 := by
    have h1 : S * (U + PowerSeries.X * (U * W)) = U * (3 * U - 2) := by
      linear_combination U * hEqB
    rw [hEqC] at h1
    linear_combination h1 - (2 * U - S) * hEqA
  have hV_eq : U - 1 = PowerSeries.implicitTreeSeries ((1 + PowerSeries.X) ^ 4) := by
    rw [PowerSeries.eq_implicitTreeSeries_iff]
    have hV0 : PowerSeries.constantCoeff (U - 1) = 0 := by
      rw [map_sub, constantCoeff_quadRootU, map_one, sub_self]
    refine ⟨hV0, ?_⟩
    have hsubst : ((1 + PowerSeries.X : ℚ⟦X⟧) ^ 4).subst (U - 1) = U ^ 4 := by
      have hhs : PowerSeries.HasSubst (U - 1) := .of_constantCoeff_zero' hV0
      rw [← PowerSeries.coe_substAlgHom hhs, map_pow, map_add, map_one,
        PowerSeries.coe_substAlgHom, PowerSeries.subst_X hhs]
      ring
    rw [hsubst]
    rw [hEqD] at hEqA
    linear_combination -hEqA
  have hUW : U * W = U * (U ^ 2 * (2 - U)) := by
    rw [hEqC, hEqD]; ring
  have hW : W = U ^ 2 * (2 - U) := mul_left_cancel₀ hU_ne hUW
  change W = _
  rw [hW, ← hV_eq]
  ring

private theorem binomial_tutte_ge_two (k : ℕ) :
    let m := k + 2
    ((m + 2) ! * (3 * m + 5) ! : ℤ) *
      ((Nat.choose (4 * m + 4) m : ℤ) - 2 * Nat.choose (4 * m + 4) (m - 1) -
        3 * Nat.choose (4 * m + 4) (m - 2)) =
    (m + 1 : ℤ) * (2 * (4 * m + 5) ! : ℤ) := by
  intro m
  have h0 : (Nat.choose (4 * m + 4) m : ℤ) * (m ! : ℤ) * ((3 * m + 4) ! : ℤ) =
      ((4 * m + 4) ! : ℤ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show m ≤ 4 * m + 4 by omega)
    rw [show 4 * m + 4 - m = 3 * m + 4 by omega] at hnat
    exact_mod_cast hnat
  have h1 : (Nat.choose (4 * m + 4) (m - 1) : ℤ) * ((m - 1) ! : ℤ) * ((3 * m + 5) ! : ℤ) =
      ((4 * m + 4) ! : ℤ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show m - 1 ≤ 4 * m + 4 by omega)
    rw [show 4 * m + 4 - (m - 1) = 3 * m + 5 by omega] at hnat
    exact_mod_cast hnat
  have h2 : (Nat.choose (4 * m + 4) (m - 2) : ℤ) * ((m - 2) ! : ℤ) * ((3 * m + 6) ! : ℤ) =
      ((4 * m + 4) ! : ℤ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show m - 2 ≤ 4 * m + 4 by omega)
    rw [show 4 * m + 4 - (m - 2) = 3 * m + 6 by omega] at hnat
    exact_mod_cast hnat
  have hf_m1 : (m ! : ℤ) = (m : ℤ) * ((m - 1) ! : ℤ) := by
    have hnat : m ! = m * (m - 1) ! := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1, Nat.factorial_succ]
      rw [← hm1]
    exact_mod_cast hnat
  have hf_m2 : ((m - 1) ! : ℤ) = ((m - 1 : ℕ) : ℤ) * ((m - 2) ! : ℤ) := by
    have hnat : (m - 1) ! = (m - 1) * (m - 2) ! := by
      have hm2 : m - 1 = (m - 2) + 1 := by omega
      conv_lhs => rw [hm2, Nat.factorial_succ]
      rw [← hm2]
    exact_mod_cast hnat
  have hf_m2' : (m ! : ℤ) = (m : ℤ) * ((m - 1 : ℕ) : ℤ) * ((m - 2) ! : ℤ) := by
    rw [hf_m1, hf_m2]; ring
  have hf_m_plus2 : ((m + 2) ! : ℤ) = (m + 2 : ℤ) * (m + 1 : ℤ) * (m ! : ℤ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hf_3m5 : ((3 * m + 5) ! : ℤ) = (3 * m + 5 : ℤ) * ((3 * m + 4) ! : ℤ) := by
    rw [show 3 * m + 5 = (3 * m + 4) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hf_3m6 : ((3 * m + 6) ! : ℤ) = (3 * m + 6 : ℤ) * ((3 * m + 5) ! : ℤ) := by
    rw [show 3 * m + 6 = (3 * m + 5) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hf_4m5 : ((4 * m + 5) ! : ℤ) = (4 * m + 5 : ℤ) * ((4 * m + 4) ! : ℤ) := by
    rw [show 4 * m + 5 = (4 * m + 4) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hm1_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hmul_ne : ((3 * m + 6 : ℤ)) ≠ 0 := by omega
  apply mul_left_cancel₀ hmul_ne
  have hA : (3 * m + 6 : ℤ) * ((m + 2) ! * (3 * m + 5) ! : ℤ) * (Nat.choose (4 * m + 4) m : ℤ) =
      (m + 2 : ℤ) * (m + 1 : ℤ) * (3 * m + 6 : ℤ) * (3 * m + 5 : ℤ) * ((4 * m + 4) ! : ℤ) := by
    rw [← h0, hf_m_plus2, hf_3m5]; ring
  have hB : (3 * m + 6 : ℤ) * ((m + 2) ! * (3 * m + 5) ! : ℤ) *
        (Nat.choose (4 * m + 4) (m - 1) : ℤ) =
      (m + 2 : ℤ) * (m + 1 : ℤ) * (m : ℤ) * (3 * m + 6 : ℤ) * ((4 * m + 4) ! : ℤ) := by
    rw [← h1, hf_m_plus2, hf_m1]; ring
  have hC : (3 * m + 6 : ℤ) * ((m + 2) ! * (3 * m + 5) ! : ℤ) *
        (Nat.choose (4 * m + 4) (m - 2) : ℤ) =
      (m + 2 : ℤ) * (m + 1 : ℤ) * (m : ℤ) * ((m : ℤ) - 1) * ((4 * m + 4) ! : ℤ) := by
    rw [← h2, hf_m_plus2, hf_m2', hf_3m6, hm1_cast]; ring
  calc
    (3 * m + 6 : ℤ) * (((m + 2) ! * (3 * m + 5) ! : ℤ) *
        ((Nat.choose (4 * m + 4) m : ℤ) - 2 * Nat.choose (4 * m + 4) (m - 1) -
          3 * Nat.choose (4 * m + 4) (m - 2)))
        = (3 * m + 6 : ℤ) * ((m + 2) ! * (3 * m + 5) ! : ℤ) * (Nat.choose (4 * m + 4) m : ℤ) -
          2 * ((3 * m + 6 : ℤ) * ((m + 2) ! * (3 * m + 5) ! : ℤ) *
            (Nat.choose (4 * m + 4) (m - 1) : ℤ)) -
          3 * ((3 * m + 6 : ℤ) * ((m + 2) ! * (3 * m + 5) ! : ℤ) *
            (Nat.choose (4 * m + 4) (m - 2) : ℤ)) := by ring
    _ = (m + 2 : ℤ) * (m + 1 : ℤ) * (3 * m + 6 : ℤ) * (3 * m + 5 : ℤ) * ((4 * m + 4) ! : ℤ) -
        2 * ((m + 2 : ℤ) * (m + 1 : ℤ) * (m : ℤ) * (3 * m + 6 : ℤ) * ((4 * m + 4) ! : ℤ)) -
        3 * ((m + 2 : ℤ) * (m + 1 : ℤ) * (m : ℤ) * ((m : ℤ) - 1) * ((4 * m + 4) ! : ℤ)) := by
      rw [hA, hB, hC]
    _ = (3 * m + 6 : ℤ) * ((m + 1 : ℤ) * (2 * ((4 * m + 5 : ℤ) * ((4 * m + 4) ! : ℤ)))) := by
      ring
    _ = (3 * m + 6 : ℤ) * ((m + 1 : ℤ) * (2 * (4 * m + 5) ! : ℤ)) := by rw [← hf_4m5]

/-- **Divisibility-free Tutte–Chapoton formula:**
for every `n : ℕ`, `(n + 1)! * (3n + 2)! * |\mathcal{I}_n| = 2 * (4n + 1)!`. -/
theorem factorial_mul_card_tamariInterval (n : ℕ) :
    (n + 1)! * (3 * n + 2)! * Fintype.card (TamariInterval n) = 2 * (4 * n + 1)! := by
  have hL1 : PowerSeries.coeff n seriesR1 = (Fintype.card (TamariInterval n) : ℚ) := by
    rw [← seriesL1_eq_seriesR1, coeff_seriesL1_eq_card_tamariInterval]
  let psi : ℚ⟦X⟧ := (1 + PowerSeries.X) ^ 4
  let g : ℚ⟦X⟧ := 1 + PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3
  have hR1_subst : seriesR1 = g.subst (PowerSeries.implicitTreeSeries psi) := by
    have hV := PowerSeries.hasSubst_implicitTreeSeries psi
    rw [seriesR1_eq_implicitTree_poly]
    change 1 + PowerSeries.implicitTreeSeries psi - PowerSeries.implicitTreeSeries psi ^ 2 -
        PowerSeries.implicitTreeSeries psi ^ 3 = _
    rw [show g = 1 + PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 from rfl,
      ← PowerSeries.coe_substAlgHom hV, map_sub, map_sub, map_add, map_one, map_pow, map_pow,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X hV]
  cases n with
  | zero =>
    have h0 : PowerSeries.coeff 0 seriesR1 = 1 := by
      rw [seriesR1_eq_implicitTree_poly, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [PowerSeries.constantCoeff_implicitTreeSeries]
    rw [h0] at hL1
    have hcard : Fintype.card (TamariInterval 0) = 1 := by exact_mod_cast hL1.symm
    rw [hcard]; norm_num
  | succ m =>
    have hLB := PowerSeries.nsmul_coeff_succ_subst_implicitTreeSeries psi g m
    rw [← hR1_subst, hL1, nsmul_eq_mul] at hLB
    have hdg : PowerSeries.derivative g = 1 - 2 * PowerSeries.X - 3 * PowerSeries.X ^ 2 := by
      dsimp only [g]
      rw [map_sub, map_sub, map_add, PowerSeries.derivative_one, PowerSeries.derivative_X,
        PowerSeries.derivative_pow, PowerSeries.derivative_pow, PowerSeries.derivative_X]
      simp only [Nat.cast_ofNat, mul_one, zero_add]
      ring
    have hpsi_pow : psi ^ (m + 1) = (1 + PowerSeries.X : ℚ⟦X⟧) ^ (4 * m + 4) := by
      dsimp only [psi]
      rw [← pow_mul, show 4 * (m + 1) = 4 * m + 4 by omega]
    rw [hdg, hpsi_pow] at hLB
    have hcoeff_binom : ∀ r : ℕ,
        PowerSeries.coeff r ((1 + PowerSeries.X : ℚ⟦X⟧) ^ (4 * m + 4)) =
          (Nat.choose (4 * m + 4) r : ℚ) := by
      intro r
      rw [add_comm, add_pow]
      simp only [one_pow, mul_one, map_sum]
      by_cases hr : r < 4 * m + 4 + 1
      · rw [Finset.sum_eq_single r]
        · rw [show ((Nat.choose (4 * m + 4) r : ℕ) : ℚ⟦X⟧) =
              PowerSeries.C (Nat.choose (4 * m + 4) r : ℚ) from rfl,
            PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow, ite_eq_left rfl, one_mul]
        · intro k _ hkr
          rw [show ((Nat.choose (4 * m + 4) k : ℕ) : ℚ⟦X⟧) =
              PowerSeries.C (Nat.choose (4 * m + 4) k : ℚ) from rfl,
            PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow, ite_eq_right (Ne.symm hkr), zero_mul]
        · intro hnr; exact absurd (Finset.mem_range.mpr hr) hnr
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        rw [show ((Nat.choose (4 * m + 4) k : ℕ) : ℚ⟦X⟧) =
            PowerSeries.C (Nat.choose (4 * m + 4) k : ℚ) from rfl,
          PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow, ite_eq_right (by omega), zero_mul]
    have hRHS_expand :
        PowerSeries.coeff m ((1 - 2 * PowerSeries.X - 3 * PowerSeries.X ^ 2) *
          (1 + PowerSeries.X : ℚ⟦X⟧) ^ (4 * m + 4)) =
        (Nat.choose (4 * m + 4) m : ℚ) -
          (if 1 ≤ m then 2 * (Nat.choose (4 * m + 4) (m - 1) : ℚ) else 0) -
          (if 2 ≤ m then 3 * (Nat.choose (4 * m + 4) (m - 2) : ℚ) else 0) := by
      rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, hcoeff_binom m]
      congr 1
      · congr 1
        rw [mul_assoc, show (2 : ℚ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]
        cases m with
        | zero => simp
        | succ m' => simp [PowerSeries.coeff_succ_X_mul, hcoeff_binom m']
      · rw [mul_assoc, show (3 : ℚ⟦X⟧) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul]
        cases m with
        | zero =>
          simp [PowerSeries.coeff_X_pow_mul']
        | succ m' =>
          cases m' with
          | zero =>
            simp [PowerSeries.coeff_X_pow_mul']
          | succ m'' =>
            simp [PowerSeries.coeff_X_pow_mul', hcoeff_binom m'']
    rw [hRHS_expand] at hLB
    rcases m with _ | _ | k
    · norm_num at hLB
      have hcard : Fintype.card (TamariInterval 1) = 1 := by exact_mod_cast hLB
      rw [hcard]; norm_num
    · norm_num at hLB
      have hcard : Fintype.card (TamariInterval 2) = 3 := by
        have h3 : (Fintype.card (TamariInterval 2) : ℚ) = 3 := by linarith
        exact_mod_cast h3
      rw [hcard]; norm_num
    · simp only [show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega, ↓reduceIte] at hLB
      have hZ := binomial_tutte_ge_two k
      have hQ : (((k + 2 + 2) ! * (3 * (k + 2) + 5) ! : ℕ) : ℚ) *
            ((Nat.choose (4 * (k + 2) + 4) (k + 2) : ℚ) -
              2 * Nat.choose (4 * (k + 2) + 4) (k + 2 - 1) -
              3 * Nat.choose (4 * (k + 2) + 4) (k + 2 - 2)) =
          ((k + 2 + 1 : ℕ) : ℚ) * ((2 * (4 * (k + 2) + 5) ! : ℕ) : ℚ) := by
        exact_mod_cast hZ
      rw [← hLB] at hQ
      have hmul : ((k + 2 + 1 : ℕ) : ℚ) *
            (((k + 2 + 2) ! * (3 * (k + 2) + 5) ! *
              Fintype.card (TamariInterval (k + 2 + 1)) : ℕ) : ℚ) =
          ((k + 2 + 1 : ℕ) : ℚ) * ((2 * (4 * (k + 2) + 5) ! : ℕ) : ℚ) := by
        push_cast at hQ ⊢; linarith
      have hne : ((k + 2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hEqQ := mul_left_cancel₀ hne hmul
      have hEqN : (k + 2 + 2)! * (3 * (k + 2) + 5)! * Fintype.card (TamariInterval (k + 2 + 1)) =
          2 * (4 * (k + 2) + 5)! := by exact_mod_cast hEqQ
      simpa [show k + 2 + 1 + 1 = k + 2 + 2 by omega,
        show 3 * (k + 2 + 1) + 2 = 3 * (k + 2) + 5 by omega,
        show 4 * (k + 2 + 1) + 1 = 4 * (k + 2) + 5 by omega] using hEqN

/-- **Tutte–Chapoton formula:**
the number of intervals in the Tamari lattice `Y_n` equals `2 * (4n + 1)! / ((n + 1)! * (3n + 2)!)`,
with exact divisibility `(n + 1)! * (3n + 2)! ∣ 2 * (4n + 1)!`. -/
theorem card_tamariInterval (n : ℕ) :
    Fintype.card (TamariInterval n) = 2 * (4 * n + 1)! / ((n + 1)! * (3 * n + 2)!) := by
  have h := factorial_mul_card_tamariInterval n
  have hpos : 0 < (n + 1)! * (3 * n + 2)! :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  rw [← h, Nat.mul_div_cancel_left _ hpos]

/-- Exact divisibility witnessing that the quotient in `card_tamariInterval` has zero remainder. -/
theorem dvd_two_mul_factorial_tamariInterval (n : ℕ) :
    (n + 1)! * (3 * n + 2)! ∣ 2 * (4 * n + 1)! :=
  ⟨Fintype.card (TamariInterval n), (factorial_mul_card_tamariInterval n).symm⟩

/-- Benchmark count of Tamari intervals of size `3`: `|\mathcal{I}_3| = 13`. -/
theorem card_tamariInterval_three : Fintype.card (TamariInterval 3) = 13 := by
  rw [card_tamariInterval]; decide

/-- Benchmark count of Tamari intervals of size `4`: `|\mathcal{I}_4| = 68`. -/
theorem card_tamariInterval_four : Fintype.card (TamariInterval 4) = 68 := by
  rw [card_tamariInterval]; decide

end TutteChapoton

end Papers.arxiv_1803_10080
