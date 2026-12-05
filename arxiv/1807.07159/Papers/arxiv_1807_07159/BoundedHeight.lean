module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Spiwack, "Circuits via topoi",
   arXiv:1807.07159, https://arxiv.org/abs/1807.07159. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.OmegaCompletePartialOrder
public import Mathlib.Order.WithBot

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Basic

/-!
# Constructive Bounded-Height Domains (Section 1.1)

This module formalizes Section 1.1 ("Constructive domain semantics") of Arnaud Spiwack,
*Circuits via topoi* (`arXiv:1807.07159`, `main.tex:92-215`).

## Main definitions

- `HasHeightBound`: a partial order `D` has height bounded by `b : ℕ` if every increasing chain
  `c : Fin n →o D` with `b < n` admits indices `i < j` with `c j ≤ c i`
  (Definition 1, `main.tex:104-106`).
- `Flat`: the flat (discrete) partial order on a type `α` where `x ≤ y ↔ x = y`
  (Definition 2, `main.tex:139-141`).
- `por`: parallel OR on `WithBot (Flat Bool)` (`main.tex:167-185`).
- `WLPO`, `LPO`, `MarkovPrinciple`: constructive omniscience principles in Remark 1
  (`main.tex:190-192`).

## Main results

- `isLeast_fixedPoints_iterate_heightBound`, `isLeast_preFixedPoints_iterate_heightBound`,
  `exists_isLeast_fixedPoints`: Fixed-point property for bounded-height domains with `⊥`
  (Theorem 1, `main.tex:118-131`).
- `hasHeightBound_flat`: flat domains have height bounded by `1` (Definition 2, `main.tex:139-141`).
- `hasHeightBound_withBot`: lifting a domain of height bound `b` to `WithBot D` gives height
  bound `b + 1` (Definition 3, `main.tex:153-155`).
- `hasHeightBound_prod`: the Cartesian product of domains with height bounds `b₁` and `b₂` has
  height bounded by `b₁ * b₂` (Lemma 1, `main.tex:200-209`).
- `wlpo_of_omegaSup_withBot_flat_punit` and `lpo_of_markov_of_omegaSup_withBot_flat_punit`:
  constructive non-`ω`-cpo characterization of `WithBot (Flat PUnit)`
  (Remark 1, `main.tex:190-192`).
-/

public section

namespace Papers.arxiv_1807_07159

universe u v

/-! ### Bounded-height domains (Definition 1) -/

/-- A partially ordered set `D` has height bounded by `b : ℕ` if every increasing chain of length
`n > b` contains indices `i < j` with `c j ≤ c i` (Definition 1, `main.tex:104-106`). -/
def HasHeightBound (D : Type u) [PartialOrder D] (b : ℕ) : Prop :=
  ∀ (n : ℕ) (c : Fin n →o D), b < n → ∃ i j : Fin n, i < j ∧ c j ≤ c i

/-- Unfolding characterization of `HasHeightBound`. -/
theorem hasHeightBound_iff {D : Type u} [PartialOrder D] {b : ℕ} :
    HasHeightBound D b ↔
      ∀ (n : ℕ) (c : Fin n →o D), b < n → ∃ i j : Fin n, i < j ∧ c j ≤ c i :=
  Iff.rfl

/-- Equivalent characterization of `HasHeightBound`: every increasing chain of length `n > b`
contains `i < j` such that `c i = c k` for all `i ≤ k ≤ j` (`main.tex:105`). -/
theorem hasHeightBound_iff_forall_eq_between {D : Type u} [PartialOrder D] {b : ℕ} :
    HasHeightBound D b ↔
      ∀ (n : ℕ) (c : Fin n →o D), b < n →
        ∃ i j : Fin n, i < j ∧ ∀ k : Fin n, i ≤ k → k ≤ j → c i = c k := by
  constructor
  · intro hb n c hn
    obtain ⟨i, j, hij, hle⟩ := hb n c hn
    refine ⟨i, j, hij, fun k hik hkj ↦ ?_⟩
    exact le_antisymm (c.monotone hik) (le_trans (c.monotone hkj) hle)
  · intro hb n c hn
    obtain ⟨i, j, hij, heq⟩ := hb n c hn
    exact ⟨i, j, hij, le_of_eq (heq j (le_of_lt hij) le_rfl).symm⟩

/-- Equivalent characterization of `HasHeightBound`: every increasing chain of length `n > b`
repeats at two consecutive indices `i` and `i + 1`. -/
theorem hasHeightBound_iff_exists_adj_eq {D : Type u} [PartialOrder D] {b : ℕ} :
    HasHeightBound D b ↔
      ∀ (n : ℕ) (c : Fin n →o D), b < n →
        ∃ (i : ℕ) (hi : i + 1 < n), c ⟨i, by omega⟩ = c ⟨i + 1, hi⟩ := by
  constructor
  · intro hb n c hn
    obtain ⟨i, j, hij, hle⟩ := hb n c hn
    have hi : i.val + 1 < n := lt_of_le_of_lt hij j.isLt
    refine ⟨i.val, hi, le_antisymm ?_ ?_⟩
    · exact c.monotone (show (i : Fin n) ≤ ⟨i.val + 1, hi⟩ from Nat.le_succ i.val)
    · exact le_trans (c.monotone (show (⟨i.val + 1, hi⟩ : Fin n) ≤ j from hij)) hle
  · intro hb n c hn
    obtain ⟨i, hi, heq⟩ := hb n c hn
    exact ⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, Nat.lt_succ_self i, le_of_eq heq.symm⟩

/-- Being a height bound is monotone in the bound `b` (`main.tex:373`). -/
theorem HasHeightBound.mono {D : Type u} [PartialOrder D] {b₁ b₂ : ℕ}
    (hb : HasHeightBound D b₁) (hle : b₁ ≤ b₂) : HasHeightBound D b₂ :=
  fun n c hn ↦ hb n c (lt_of_le_of_lt hle hn)

/-- A domain has height bound `0` if and only if it is empty (`main.tex:145`). -/
theorem hasHeightBound_zero_iff_isEmpty {D : Type u} [PartialOrder D] :
    HasHeightBound D 0 ↔ IsEmpty D := by
  constructor
  · intro h
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨i, j, hij, _⟩ := h 1 (OrderHom.const (Fin 1) x) Nat.zero_lt_one
    exact absurd hij (by omega)
  · intro h n c hn
    exact (h.false (c ⟨0, hn⟩)).elim

/-- Any nonempty bounded-height domain has a strictly positive height bound. -/
theorem HasHeightBound.pos_of_nonempty {D : Type u} [PartialOrder D] {b : ℕ}
    [Nonempty D] (hb : HasHeightBound D b) : 0 < b := by
  cases b with
  | zero =>
    exfalso
    exact (hasHeightBound_zero_iff_isEmpty.mp hb).false (Classical.arbitrary D)
  | succ k => exact Nat.succ_pos k

/-- Every subsingleton partial order has height bounded by `1`. -/
theorem hasHeightBound_of_subsingleton (D : Type u) [PartialOrder D] [Subsingleton D] :
    HasHeightBound D 1 := by
  intro n c hn
  refine ⟨⟨0, by omega⟩, ⟨1, hn⟩, by simp, le_of_eq (Subsingleton.elim _ _)⟩

/-- `PUnit` has height bounded by `1`. -/
theorem hasHeightBound_punit : HasHeightBound PUnit.{u + 1} 1 :=
  hasHeightBound_of_subsingleton PUnit.{u + 1}

/-- Height bounds transfer across order isomorphisms. -/
theorem HasHeightBound.of_orderIso {D₁ : Type u} {D₂ : Type v}
    [PartialOrder D₁] [PartialOrder D₂] {b : ℕ}
    (hb : HasHeightBound D₁ b) (e : D₁ ≃o D₂) : HasHeightBound D₂ b := by
  intro n c hn
  let f : D₂ →o D₁ := ⟨e.symm, e.symm.monotone⟩
  obtain ⟨i, j, hij, hle⟩ := hb n (f.comp c) hn
  refine ⟨i, j, hij, ?_⟩
  have h1 : e (e.symm (c j)) ≤ e (e.symm (c i)) := e.monotone hle
  simpa using h1

/-! ### Fixed-point property (Theorem 1) -/

private lemma iterate_bot_le_iterate_bot {D : Type u} [PartialOrder D] [OrderBot D]
    (f : D →o D) {m n : ℕ} (h : m ≤ n) : f^[m] ⊥ ≤ f^[n] ⊥ := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hstep : ∀ r : ℕ, f^[r] ⊥ ≤ f^[r + 1] ⊥ := by
      intro r
      induction r with
      | zero => exact bot_le
      | succ r ihr =>
        simpa only [Function.iterate_succ_apply'] using f.monotone ihr
    exact le_trans ih (hstep k)

private lemma iterate_eq_of_iterate_succ_eq {α : Type u} (f : α → α) {a : α} {i : ℕ}
    (h : f^[i + 1] a = f^[i] a) : ∀ k : ℕ, f^[i + k] a = f^[i] a := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
    simpa only [Function.iterate_succ_apply'] using h

/-- For a monotone endomap `f` on a bounded-height domain with `⊥`, the `b`-th iterate `f^[b] ⊥`
is a fixed point of `f` (Theorem 1, `main.tex:118-127`). -/
theorem isFixedPt_iterate_heightBound {D : Type u} [PartialOrder D] [OrderBot D] {b : ℕ}
    (hb : HasHeightBound D b) (f : D →o D) : Function.IsFixedPt f (f^[b] ⊥) := by
  let c : Fin (b + 1) →o D :=
    ⟨fun k ↦ f^[k.val] ⊥, fun _ _ h ↦ iterate_bot_le_iterate_bot f h⟩
  obtain ⟨i, hi, heq⟩ := (hasHeightBound_iff_exists_adj_eq.mp hb) (b + 1) c (Nat.lt_succ_self b)
  have hfix : f^[i + 1] ⊥ = f^[i] ⊥ := heq.symm
  have hstab := iterate_eq_of_iterate_succ_eq f hfix
  have hb_eq : f^[b] ⊥ = f^[i] ⊥ := by
    have hle : i ≤ b := by omega
    rw [← Nat.add_sub_of_le hle, hstab (b - i)]
  have hsucc : f (f^[b] ⊥) = f^[b + 1] ⊥ := (Function.iterate_succ_apply' f b ⊥).symm
  rw [Function.IsFixedPt, hsucc, hb_eq]
  have hle : i ≤ b + 1 := by omega
  rw [← Nat.add_sub_of_le hle, hstab (b + 1 - i)]

/-- For any pre-fixed point `x` of a monotone map `f` (i.e. `f x ≤ x`), every iterate `f^[k] ⊥`
lies below `x` (`main.tex:126, 131`). -/
theorem iterate_bot_le_of_map_le {D : Type u} [PartialOrder D] [OrderBot D]
    (f : D →o D) {x : D} (hx : f x ≤ x) (k : ℕ) : f^[k] ⊥ ≤ x := by
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (f.monotone ih) hx

/-- `f^[b] ⊥` is the least pre-fixed point of `f` (`main.tex:131`). -/
theorem isLeast_preFixedPoints_iterate_heightBound {D : Type u} [PartialOrder D] [OrderBot D]
    {b : ℕ} (hb : HasHeightBound D b) (f : D →o D) :
    IsLeast {x : D | f x ≤ x} (f^[b] ⊥) :=
  ⟨le_of_eq (isFixedPt_iterate_heightBound hb f),
    fun _ hx ↦ iterate_bot_le_of_map_le f hx b⟩

/-- `f^[b] ⊥` is the least fixed point of `f` (Theorem 1, `main.tex:118-127`). -/
theorem isLeast_fixedPoints_iterate_heightBound {D : Type u} [PartialOrder D] [OrderBot D]
    {b : ℕ} (hb : HasHeightBound D b) (f : D →o D) :
    IsLeast (Function.fixedPoints f) (f^[b] ⊥) :=
  ⟨isFixedPt_iterate_heightBound hb f,
    fun _ hx ↦ iterate_bot_le_of_map_le f (le_of_eq hx) b⟩

/-- **Theorem 1 (Fixed-point property, `main.tex:118-120`)**: Every increasing function `f : D →o D`
on a bounded-height domain `D` with smallest element `⊥` has a smallest fixed point. -/
theorem exists_isLeast_fixedPoints {D : Type u} [PartialOrder D] [OrderBot D] {b : ℕ}
    (hb : HasHeightBound D b) (f : D →o D) :
    ∃ x : D, IsLeast (Function.fixedPoints f) x :=
  ⟨f^[b] ⊥, isLeast_fixedPoints_iterate_heightBound hb f⟩

/-- The least fixed point `f^[b] ⊥` does not depend on the choice of height bound `b`. -/
theorem iterate_heightBound_eq_of_hasHeightBound {D : Type u} [PartialOrder D] [OrderBot D]
    {b₁ b₂ : ℕ} (hb₁ : HasHeightBound D b₁) (hb₂ : HasHeightBound D b₂) (f : D →o D) :
    f^[b₁] ⊥ = f^[b₂] ⊥ :=
  le_antisymm
    ((isLeast_fixedPoints_iterate_heightBound hb₁ f).2
      (isFixedPt_iterate_heightBound hb₂ f))
    ((isLeast_fixedPoints_iterate_heightBound hb₂ f).2
      (isFixedPt_iterate_heightBound hb₁ f))

/-! ### Flat domains (Definition 2) -/

/-- A type `α` equipped with the flat (discrete) partial order `x ≤ y ↔ x = y`
(Definition 2, `main.tex:139-141`). -/
@[ext]
structure Flat (α : Type u) where
  /-- Construct an element of the flat domain over `α`. -/
  of ::
  /-- Extract the underlying value of a flat domain element. -/
  val : α
  deriving DecidableEq

/-- Equivalence between `Flat α` and `α`. -/
@[expose]
def Flat.equiv (α : Type u) : Flat α ≃ α where
  toFun := Flat.val
  invFun := Flat.of
  left_inv _ := rfl
  right_inv _ := rfl

instance Flat.instPartialOrder (α : Type u) : PartialOrder (Flat α) where
  le x y := x = y
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  lt_iff_le_not_ge _ _ := by
    constructor
    · intro h; exact h.elim
    · rintro ⟨h, hne⟩; exact hne h.symm
  le_antisymm _ _ h _ := h

instance Flat.instInhabited {α : Type u} [Inhabited α] : Inhabited (Flat α) :=
  ⟨Flat.of default⟩

/-- Order relation in a flat domain: `x ≤ y ↔ x = y` (`main.tex:140`). -/
@[simp]
theorem Flat.le_iff {α : Type u} {x y : Flat α} : x ≤ y ↔ x = y := Iff.rfl

/-- Strict order relation in a flat domain is empty. -/
@[simp]
theorem Flat.not_lt {α : Type u} (x y : Flat α) : ¬ (x < y) := id

/-- **Definition 2 (Flat domains, `main.tex:139-141`)**: Every flat domain has height bounded
by `1`. -/
theorem hasHeightBound_flat (α : Type u) : HasHeightBound (Flat α) 1 := by
  intro n c hn
  refine ⟨⟨0, by omega⟩, ⟨1, hn⟩, by simp, ?_⟩
  have hle : c ⟨0, by omega⟩ ≤ c ⟨1, hn⟩ := c.monotone (by simp)
  exact le_of_eq (Flat.le_iff.mp hle).symm

/-- A flat domain has height bound `0` if and only if its underlying type is empty
(`main.tex:145`). -/
theorem hasHeightBound_flat_zero_iff (α : Type u) :
    HasHeightBound (Flat α) 0 ↔ IsEmpty α := by
  rw [hasHeightBound_zero_iff_isEmpty]
  exact (Flat.equiv α).isEmpty_congr

/-! ### Lifted domains (Definition 3) and lifted flat domains -/

/-- **Definition 3 (Lifted domains, `main.tex:153-155`)**: If `D` has height bounded by `b`, then
the lifted domain `WithBot D` has height bounded by `b + 1`. -/
theorem hasHeightBound_withBot {D : Type u} [PartialOrder D] {b : ℕ}
    (hb : HasHeightBound D b) : HasHeightBound (WithBot D) (b + 1) := by
  intro n c hn
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  cases hx1 : c ⟨1, h1⟩ with
  | bot =>
    have hx0 : c ⟨0, h0⟩ = ⊥ :=
      le_antisymm (le_trans (c.monotone (by simp)) (le_of_eq hx1)) bot_le
    refine ⟨⟨0, h0⟩, ⟨1, h1⟩, by simp, ?_⟩
    rw [hx0, hx1]
  | coe a₁ =>
    have hne : ∀ k : Fin (n - 1), c ⟨k.val + 1, by omega⟩ ≠ ⊥ := by
      intro k hbot
      have hle : c ⟨1, h1⟩ ≤ c ⟨k.val + 1, by omega⟩ :=
        c.monotone (show (⟨1, h1⟩ : Fin n) ≤ ⟨k.val + 1, by omega⟩ by
          change 1 ≤ k.val + 1; omega)
      rw [hx1, hbot] at hle
      exact WithBot.coe_ne_bot (le_antisymm hle bot_le)
    let c' : Fin (n - 1) →o D :=
      { toFun := fun k ↦ (c ⟨k.val + 1, by omega⟩).unbot (hne k)
        monotone' := by
          intro j k hjk
          rw [← WithBot.coe_le_coe, WithBot.coe_unbot, WithBot.coe_unbot]
          exact c.monotone (show (⟨j.val + 1, by omega⟩ : Fin n) ≤ ⟨k.val + 1, by omega⟩ by
            change j.val + 1 ≤ k.val + 1; omega) }
    obtain ⟨i, j, hij, hle⟩ := hb (n - 1) c' (by omega)
    refine ⟨⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩, ?_, ?_⟩
    · change i.val + 1 < j.val + 1; omega
    · have hcoe : ((c' j : D) : WithBot D) ≤ (c' i : D) := WithBot.coe_le_coe.mpr hle
      have hj : ((c' j : D) : WithBot D) = c ⟨j.val + 1, by omega⟩ := WithBot.coe_unbot _ _
      have hi' : ((c' i : D) : WithBot D) = c ⟨i.val + 1, by omega⟩ := WithBot.coe_unbot _ _
      rwa [hj, hi'] at hcoe

/-- Every lifted flat domain `WithBot (Flat α)` has height bounded by `2`. -/
theorem hasHeightBound_withBot_flat (α : Type u) : HasHeightBound (WithBot (Flat α)) 2 :=
  hasHeightBound_withBot (hasHeightBound_flat α)

/-- In a lifted flat domain, every monotone function `f` with `f ⊥ ≠ ⊥` is constant
(`main.tex:159`). -/
theorem liftedFlat_apply_eq_apply_bot {α : Type u} {β : Type v}
    (f : WithBot (Flat α) →o WithBot (Flat β)) (hbot : f ⊥ ≠ ⊥) (a : WithBot (Flat α)) :
    f a = f ⊥ := by
  have hle : f ⊥ ≤ f a := f.monotone bot_le
  cases hfb : f ⊥ with
  | bot => exact absurd hfb hbot
  | coe y =>
    cases hfa : f a with
    | bot =>
      rw [hfb, hfa] at hle
      exact (WithBot.coe_ne_bot (le_antisymm hle bot_le)).elim
    | coe z =>
      rw [hfb, hfa] at hle
      exact congrArg WithBot.some (Flat.le_iff.mp (WithBot.coe_le_coe.mp hle)).symm

/-- If a monotone endomap on a lifted flat domain has two distinct fixed points, then `f ⊥ = ⊥`
and its least fixed point is `⊥` (`main.tex:159`). -/
theorem liftedFlat_apply_bot_eq_bot_of_two_fixedPoints {α : Type u}
    (f : WithBot (Flat α) →o WithBot (Flat α)) {x y : WithBot (Flat α)}
    (hx : f x = x) (hy : f y = y) (hne : x ≠ y) :
    f ⊥ = ⊥ ∧ IsLeast (Function.fixedPoints f) ⊥ := by
  have hbot : f ⊥ = ⊥ := by
    by_contra hne_bot
    have hx' : x = f ⊥ := hx.symm.trans (liftedFlat_apply_eq_apply_bot f hne_bot x)
    have hy' : y = f ⊥ := hy.symm.trans (liftedFlat_apply_eq_apply_bot f hne_bot y)
    exact hne (hx'.trans hy'.symm)
  exact ⟨hbot, hbot, fun _ _ ↦ bot_le⟩

/-! ### Parallel OR example (`main.tex:167-185`) -/

/-- Parallel OR on lifted flat booleans `WithBot (Flat Bool)` (`main.tex:167-175`). -/
@[expose]
def porFun : WithBot (Flat Bool) × WithBot (Flat Bool) → WithBot (Flat Bool)
  | (some ⟨true⟩, _) => some ⟨true⟩
  | (_, some ⟨true⟩) => some ⟨true⟩
  | (some ⟨false⟩, some ⟨false⟩) => some ⟨false⟩
  | _ => ⊥

private lemma withBot_flat_le_of_eq {α : Type u} {x y : WithBot (Flat α)}
    (h : x ≤ y) : x = ⊥ ∨ x = y := by
  cases x with
  | bot => exact Or.inl rfl
  | coe a =>
    cases y with
    | bot => exact (WithBot.coe_ne_bot (le_antisymm h bot_le)).elim
    | coe b =>
      exact Or.inr (congrArg WithBot.some (Flat.le_iff.mp (WithBot.coe_le_coe.mp h)))

/-- Parallel OR as a monotone map `WithBot (Flat Bool) × WithBot (Flat Bool) →o WithBot (Flat Bool)`
(`main.tex:167-175`). -/
def por : WithBot (Flat Bool) × WithBot (Flat Bool) →o WithBot (Flat Bool) where
  toFun := porFun
  monotone' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
    rcases withBot_flat_le_of_eq ha with rfl | rfl <;>
      rcases withBot_flat_le_of_eq hb with rfl | rfl
    · exact bot_le
    · cases b₁ with
      | bot => exact bot_le
      | coe b =>
        cases b with
        | of v =>
          cases v
          · exact bot_le
          · cases a₂ with
            | bot => exact le_rfl
            | coe a => cases a with | of u => cases u <;> exact le_rfl
    · cases a₁ with
      | bot => exact bot_le
      | coe a =>
        cases a with
        | of v =>
          cases v
          · exact bot_le
          · exact le_rfl
    · exact le_rfl

/-- Truth-table evaluation of `por` when the first input is `true`. -/
@[simp]
theorem por_true_left (y : WithBot (Flat Bool)) :
    por (↑(Flat.of true), y) = ↑(Flat.of true) := by rfl

/-- Truth-table evaluation of `por` when the second input is `true`. -/
@[simp]
theorem por_true_right (x : WithBot (Flat Bool)) :
    por (x, ↑(Flat.of true)) = ↑(Flat.of true) := by
  rcases x with _ | ⟨⟨_ | _⟩⟩ <;> rfl

/-- Truth-table evaluation of `por` on `(false, false)`. -/
@[simp]
theorem por_false_false :
    por (↑(Flat.of false), ↑(Flat.of false)) = ↑(Flat.of false) := by rfl

/-- Truth-table evaluation of `por` on `(⊥, false)`. -/
@[simp]
theorem por_bot_false : por (⊥, ↑(Flat.of false)) = ⊥ := by rfl

/-- Truth-table evaluation of `por` on `(false, ⊥)`. -/
@[simp]
theorem por_false_bot : por (↑(Flat.of false), ⊥) = ⊥ := by rfl

/-- Truth-table evaluation of `por` on `(⊥, ⊥)`. -/
@[simp]
theorem por_bot_bot : por (⊥, ⊥) = ⊥ := by rfl

/-- Feedback loop through parallel OR with one input tied to `true` has least fixed point `true`
(`main.tex:179-185`). -/
theorem por_feedback_true_isLeast :
    IsLeast (Function.fixedPoints (fun x ↦ por (↑(Flat.of true), x))) (↑(Flat.of true)) := by
  let f : WithBot (Flat Bool) →o WithBot (Flat Bool) :=
    ⟨fun x ↦ por (↑(Flat.of true), x), fun _ _ h ↦ por.monotone ⟨le_rfl, h⟩⟩
  have h := isLeast_fixedPoints_iterate_heightBound (hasHeightBound_withBot_flat Bool) f
  simpa [f] using h

/-! ### Constructive non-ω-cpo remark (Remark 1, `main.tex:190-192`) -/

/-- Constructive Weak Limited Principle of Omniscience (`WLPO`): deciding whether an infinite
boolean sequence is identically `false` (`main.tex:191` footnote). -/
@[expose]
def WLPO : Type :=
  ∀ f : ℕ → Bool, PSum (∀ n, f n = false) (¬ (∀ n, f n = false))

/-- Constructive Limited Principle of Omniscience (`LPO`): deciding whether an infinite boolean
sequence is identically `false` or contains a `true` (`main.tex:191`). -/
@[expose]
def LPO : Type :=
  ∀ f : ℕ → Bool, PSum (∀ n, f n = false) {n : ℕ // f n = true}

/-- Constructive Markov's Principle for boolean sequences (`main.tex:191` footnote). -/
@[expose]
def MarkovPrinciple : Type :=
  ∀ f : ℕ → Bool, ¬ (∀ n, f n = false) → {n : ℕ // f n = true}

/-- Constructive characterization of `⊥` as least upper bound of an `ω`-chain in
`WithBot (Flat PUnit)` (`main.tex:191`). -/
theorem isLUB_withBot_flat_punit_bot_iff
    (c : OmegaCompletePartialOrder.Chain (WithBot (Flat PUnit))) :
    IsLUB (Set.range c) ⊥ ↔ ∀ n, c n = ⊥ := by
  constructor
  · intro h n
    have hle : c n ≤ ⊥ := h.1 ⟨n, rfl⟩
    exact le_antisymm hle bot_le
  · intro h
    refine ⟨?_, fun _ _ ↦ bot_le⟩
    rintro _ ⟨n, rfl⟩
    exact le_of_eq (h n)

/-- Constructive characterization of `↑(Flat.of PUnit.unit)` as least upper bound of an `ω`-chain
in `WithBot (Flat PUnit)` (`main.tex:191`). -/
theorem isLUB_withBot_flat_punit_coe_iff
    (c : OmegaCompletePartialOrder.Chain (WithBot (Flat PUnit))) :
    IsLUB (Set.range c) (↑(Flat.of PUnit.unit)) ↔ ¬ (∀ n, c n = ⊥) := by
  constructor
  · intro h hall
    have hub : ⊥ ∈ upperBounds (Set.range c) := by
      rintro _ ⟨n, rfl⟩
      exact le_of_eq (hall n)
    have hle : (↑(Flat.of PUnit.unit) : WithBot (Flat PUnit)) ≤ ⊥ := h.2 hub
    exact WithBot.coe_ne_bot (le_antisymm hle bot_le)
  · intro hnot
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      cases c n with
      | bot => exact bot_le
      | coe u =>
        cases u with
        | of v => cases v; exact le_rfl
    · intro u hu
      cases u with
      | bot =>
        exfalso
        exact hnot (fun n ↦ le_antisymm (hu ⟨n, rfl⟩) bot_le)
      | coe v =>
        cases v with
        | of w => cases w; exact le_rfl

private def boolSeqToChain (f : ℕ → Bool) :
    OmegaCompletePartialOrder.Chain (WithBot (Flat PUnit)) where
  toFun n := if (List.range (n + 1)).any f then ↑(Flat.of PUnit.unit) else ⊥
  monotone' := by
    intro m n hmn
    dsimp only
    split
    · rename_i hm
      have hn : (List.range (n + 1)).any f = true := by
        rw [List.any_eq_true] at hm ⊢
        obtain ⟨k, hk, hfk⟩ := hm
        rw [List.mem_range] at hk
        exact ⟨k, List.mem_range.mpr (by omega), hfk⟩
      simp only [hn, ↓reduceIte, le_rfl]
    · exact bot_le

private lemma boolSeqToChain_apply (f : ℕ → Bool) (n : ℕ) :
    boolSeqToChain f n = if (List.range (n + 1)).any f then ↑(Flat.of PUnit.unit) else ⊥ :=
  rfl

private theorem boolSeqToChain_all_bot_iff (f : ℕ → Bool) :
    (∀ n, boolSeqToChain f n = ⊥) ↔ ∀ n, f n = false := by
  constructor
  · intro h n
    have hn := h n
    rw [boolSeqToChain_apply] at hn
    cases hfn : f n with
    | false => rfl
    | true =>
      have hany : (List.range (n + 1)).any f = true :=
        List.any_eq_true.mpr ⟨n, List.mem_range.mpr (Nat.lt_succ_self n), hfn⟩
      simp only [hany, ↓reduceIte] at hn
      exact (WithBot.coe_ne_bot hn).elim
  · intro h n
    rw [boolSeqToChain_apply]
    have hany : (List.range (n + 1)).any f = false := by
      cases hval : (List.range (n + 1)).any f with
      | false => rfl
      | true =>
        obtain ⟨k, _, hfk⟩ := List.any_eq_true.mp hval
        rw [h k] at hfk
        exact Bool.noConfusion hfk
    simp only [hany, Bool.false_eq_true, ↓reduceIte]

/-- **Remark 1 (`main.tex:190-192`, footnote)**: Constructively, equipping `WithBot (Flat PUnit)`
with an `ω`-chain supremum operation implies `WLPO`. -/
def wlpo_of_omegaSup_withBot_flat_punit
    (hω : ∀ c : OmegaCompletePartialOrder.Chain (WithBot (Flat PUnit)),
      {u : WithBot (Flat PUnit) // IsLUB (Set.range c) u}) : WLPO := by
  intro f
  let c := boolSeqToChain f
  obtain ⟨u, hlub⟩ := hω c
  cases u with
  | bot =>
    exact PSum.inl ((boolSeqToChain_all_bot_iff f).mp
      ((isLUB_withBot_flat_punit_bot_iff c).mp hlub))
  | coe v =>
    cases v with
    | of w =>
      cases w
      exact PSum.inr (fun hf ↦ (isLUB_withBot_flat_punit_coe_iff c).mp hlub
        ((boolSeqToChain_all_bot_iff f).mpr hf))

/-- **Remark 1 (`main.tex:190-192`)**: Together with Markov's principle, equipping
`WithBot (Flat PUnit)` with an `ω`-chain supremum operation implies `LPO`. -/
def lpo_of_markov_of_omegaSup_withBot_flat_punit
    (hMP : MarkovPrinciple)
    (hω : ∀ c : OmegaCompletePartialOrder.Chain (WithBot (Flat PUnit)),
      {u : WithBot (Flat PUnit) // IsLUB (Set.range c) u}) : LPO := by
  intro f
  match wlpo_of_omegaSup_withBot_flat_punit hω f with
  | PSum.inl hall => exact PSum.inl hall
  | PSum.inr hnot => exact PSum.inr (hMP f hnot)

/-- Constructive converse of Remark 1: `LPO` suffices to equip `WithBot (Flat PUnit)` with an
`OmegaCompletePartialOrder` structure extending its canonical partial order. -/
@[instance_reducible]
def omegaCompletePartialOrder_withBot_flat_punit_of_lpo
    (hLPO : LPO) : OmegaCompletePartialOrder (WithBot (Flat PUnit)) where
  ωSup c :=
    let f : ℕ → Bool := fun n ↦ match c n with
      | ⊥ => false
      | some _ => true
    match hLPO f with
    | PSum.inl _ => ⊥
    | PSum.inr _ => ↑(Flat.of PUnit.unit)
  le_ωSup c n := by
    dsimp only
    split
    · rename_i hall _
      have hfn := hall n
      cases hcn : c n with
      | bot => exact bot_le
      | coe _ =>
        simp only [hcn] at hfn
        exact Bool.noConfusion hfn
    · cases c n with
      | bot => exact bot_le
      | coe u => cases u with | of v => cases v; exact le_rfl
  ωSup_le c u hu := by
    dsimp only
    split
    · exact bot_le
    · rename_i hex _
      obtain ⟨k, hfk⟩ := hex
      cases hck : c k with
      | bot =>
        simp only [hck] at hfk
        exact Bool.noConfusion hfk
      | coe v =>
        cases v with
        | of w =>
          cases w
          have hle : c k ≤ u := hu k
          rw [hck] at hle
          exact hle

/-! ### Cartesian product of bounded-height domains (Lemma 1) -/

/-- **Lemma 1 (Cartesian product of domains, `main.tex:200-209`)**: If `D₁` and `D₂` have heights
bounded by `b₁` and `b₂`, then `D₁ × D₂` has height bounded by `b₁ * b₂`. -/
theorem hasHeightBound_prod {D₁ : Type u} {D₂ : Type v}
    [PartialOrder D₁] [PartialOrder D₂] {b₁ b₂ : ℕ}
    (h₁ : HasHeightBound D₁ b₁) (h₂ : HasHeightBound D₂ b₂) :
    HasHeightBound (D₁ × D₂) (b₁ * b₂) := by
  intro n c hn
  have hmul : ∀ k : Fin (b₁ + 1), k.val * b₂ < n := fun k ↦
    lt_of_le_of_lt (Nat.mul_le_mul_right b₂ (Nat.lt_succ_iff.mp k.isLt)) hn
  let c₁ : Fin (b₁ + 1) →o D₁ :=
    { toFun := fun k ↦ (c ⟨k.val * b₂, hmul k⟩).1
      monotone' := by
        intro j k hjk
        exact (c.monotone (show (⟨j.val * b₂, hmul j⟩ : Fin n) ≤ ⟨k.val * b₂, hmul k⟩ from
          Nat.mul_le_mul_right b₂ hjk)).1 }
  obtain ⟨i, j, hij, hle₁⟩ := h₁ (b₁ + 1) c₁ (Nat.lt_succ_self b₁)
  have hslice : ∀ r : Fin (b₂ + 1), i.val * b₂ + r.val < n := by
    intro r
    have hi_le : i.val + 1 ≤ b₁ := by
      have hj_le : j.val ≤ b₁ := Nat.lt_succ_iff.mp j.isLt
      have hij' : i.val < j.val := hij
      omega
    have hr_le : r.val ≤ b₂ := Nat.lt_succ_iff.mp r.isLt
    calc i.val * b₂ + r.val
        ≤ i.val * b₂ + b₂ := Nat.add_le_add_left hr_le _
      _ = (i.val + 1) * b₂ := by rw [Nat.succ_mul]
      _ ≤ b₁ * b₂ := Nat.mul_le_mul_right b₂ hi_le
      _ < n := hn
  let c₂ : Fin (b₂ + 1) →o D₂ :=
    { toFun := fun r ↦ (c ⟨i.val * b₂ + r.val, hslice r⟩).2
      monotone' := by
        intro r₁ r₂ hr
        exact (c.monotone (show (⟨i.val * b₂ + r₁.val, hslice r₁⟩ : Fin n) ≤
          ⟨i.val * b₂ + r₂.val, hslice r₂⟩ from Nat.add_le_add_left hr _)).2 }
  obtain ⟨r₁, r₂, hr, hle₂⟩ := h₂ (b₂ + 1) c₂ (Nat.lt_succ_self b₂)
  refine ⟨⟨i.val * b₂ + r₁.val, hslice r₁⟩, ⟨i.val * b₂ + r₂.val, hslice r₂⟩, ?_, ?_, ?_⟩
  · change i.val * b₂ + r₁.val < i.val * b₂ + r₂.val
    exact Nat.add_lt_add_left hr _
  · have hbound_r₂ : i.val * b₂ + r₂.val ≤ j.val * b₂ := by
      have hi1 : i.val + 1 ≤ j.val := hij
      have hr2 : r₂.val ≤ b₂ := Nat.lt_succ_iff.mp r₂.isLt
      calc i.val * b₂ + r₂.val
          ≤ i.val * b₂ + b₂ := Nat.add_le_add_left hr2 _
        _ = (i.val + 1) * b₂ := by rw [Nat.succ_mul]
        _ ≤ j.val * b₂ := Nat.mul_le_mul_right b₂ hi1
    have hstep1 : (c ⟨i.val * b₂ + r₂.val, hslice r₂⟩).1 ≤ (c ⟨j.val * b₂, hmul j⟩).1 :=
      (c.monotone (show (⟨i.val * b₂ + r₂.val, hslice r₂⟩ : Fin n) ≤ ⟨j.val * b₂, hmul j⟩ from
        hbound_r₂)).1
    have hstep2 : (c ⟨i.val * b₂, hmul i⟩).1 ≤ (c ⟨i.val * b₂ + r₁.val, hslice r₁⟩).1 :=
      (c.monotone (show (⟨i.val * b₂, hmul i⟩ : Fin n) ≤ ⟨i.val * b₂ + r₁.val, hslice r₁⟩ from
        Nat.le_add_right _ _)).1
    exact le_trans (le_trans hstep1 hle₁) hstep2
  · exact hle₂

/-- The finite power `Fin k → D` of a domain of height bound `b` has height bounded by `b ^ k`
(`main.tex:381`). -/
theorem hasHeightBound_fin_fun {D : Type u} [PartialOrder D] {b : ℕ}
    (hb : HasHeightBound D b) : ∀ k : ℕ, HasHeightBound (Fin k → D) (b ^ k)
  | 0 => by
    rw [Nat.pow_zero]
    exact hasHeightBound_of_subsingleton (Fin 0 → D)
  | k + 1 => by
    rw [Nat.pow_succ, Nat.mul_comm]
    let e : (D × (Fin k → D)) ≃o (Fin (k + 1) → D) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, Fin.tail f)
        left_inv := fun ⟨x, f⟩ ↦ by ext <;> simp
        right_inv := fun f ↦ by
          ext i
          cases i using Fin.cases with
          | zero => simp
          | succ j => simp [Fin.tail]
        map_rel_iff' := by
          intro p q
          constructor
          · intro h
            exact ⟨by simpa using h 0, fun j ↦ by simpa using h j.succ⟩
          · rintro ⟨h0, ht⟩ i
            cases i using Fin.cases with
            | zero => simpa using h0
            | succ j => simpa using ht j }
    exact (hasHeightBound_prod hb (hasHeightBound_fin_fun hb k)).of_orderIso e

end Papers.arxiv_1807_07159

end
