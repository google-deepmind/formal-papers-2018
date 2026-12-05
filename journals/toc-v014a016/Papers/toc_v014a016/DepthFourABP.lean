module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kayal, Chandan Saha, Sébastien
   Tavenas, "On the Size of Homogeneous and of Depth-Four Formulas with Low Individual Degree",
   toc-v014a016, DOI: https://doi.org/10.4086/toc.2018.v014a016. Original paper copyright (c)
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.toc_v014a016.Defs
public import Papers.toc_v014a016.Circuits
public import Papers.toc_v014a016.RandomRestrictions

import CslibFrontier.Computability.Circuit.Arithmetic.WordPolynomial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Multi-r-ic ABP for `IMMP` (Theorem 1.6 Upper Bound)

Constructs the explicit `O(N * r)`-sized uniform layered multi-`r`-ic algebraic branching program
`immPowABP` computing `immPow K n α k r` (Eq. (8.7) of Kayal, Saha, and Tavenas, `toc-v014a016`),
proving its vertex count, multi-`r`-icity, and polynomial correctness.

## Main definitions

* `Papers.toc_v014a016.immPowABP`: uniform layered multi-`r`-ic ABP computing `immPow`.

## Main results

* `Papers.toc_v014a016.immPowABP_size`: exact vertex count
  `((2 * α + 3) * k) * (n + (r - 1) * n^2) + 1`.
* `Papers.toc_v014a016.immPowABP_isMultiR`: `immPowABP` is multi-`r`-ic.
* `Papers.toc_v014a016.immPowABP_polynomial`: `immPowABP` computes `immPow K n α k r`.
-/

public section

namespace Papers.toc_v014a016

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Multi-r-ic ABP for `IMMP` and Theorem 1.6 -/

section Theorem16

variable {K : Type*}

/-- Uniform layered multi-`r`-ic ABP computing `immPow K n α k r` (Eq. (8.7)) for `1 ≤ k`,
`1 ≤ r`, `[NeZero n]`. Each of the `D = (2 * α + 3) * k` layers occupies a contiguous block of
`B = n + (r - 1) * n^2` vertices (`n` state vertices + `(r - 1) * n^2` edge-subdivision vertices),
so total vertex count is `D * (n + (r - 1) * n^2) + 1 = O(N * r)`. -/
def immPowABP (K : Type*) (n α k r : ℕ) [NeZero n] (_hk : 1 ≤ k) (_hr : 1 ≤ r) :
    MultiRABP K (Fin ((2 * α + 3) * k) × Fin n × Fin n) where
  numInner := (2 * α + 3) * k * (n + (r - 1) * n * n) - 1
  edge u w :=
    let D := (2 * α + 3) * k
    let B := n + (r - 1) * n * n
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hB_pos : 0 < B := by positivity
    if hu : u.val < D * B then
      let l := u.val / B
      let ru := u.val % B
      have hl : l < D := (Nat.div_lt_iff_lt_mul hB_pos).mpr hu
      if hru : ru < n then
        -- `u` is state `(l, a)` with `a = ru`.
        let a : Fin n := ⟨ru, hru⟩
        if hexp1 : immPowExp α r l = 1 ∨ r = 1 then
          -- Direct edge to next layer state (or sink if `l + 1 = D`).
          if hl_last : l + 1 < D then
            if hw : w.val / B = l + 1 ∧ w.val % B < n then
              some (Sum.inl (⟨l, hl⟩, a, ⟨w.val % B, hw.2⟩))
            else none
          else if hw : w.val = D * B then
            some (Sum.inl (⟨l, hl⟩, a, 0))
          else none
        else
          -- Start of length-`r` subdivision chain: `u → mid l 0 a b`.
          if hw : w.val / B = l ∧ n ≤ w.val % B ∧ w.val % B < n + n * n then
            let idx := w.val % B - n
            if hmatch : idx / n = a.val then
              some (Sum.inl (⟨l, hl⟩, a, ⟨idx % n, Nat.mod_lt _ hn_pos⟩))
            else none
          else none
      else if hexp1 : immPowExp α r l = 1 ∨ r = 1 then none
      else
        -- `u` is intermediate vertex `mid l s a b`: `s = (ru - n) / n^2`, `idx = (ru - n) % n^2`.
        let off := ru - n
        let s := off / (n * n)
        let idx := off % (n * n)
        let a : Fin n :=
          ⟨idx / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr (Nat.mod_lt _ (by positivity))⟩
        let b : Fin n := ⟨idx % n, Nat.mod_lt _ hn_pos⟩
        if hs : s + 1 < r - 1 then
          if hw : w.val = u.val + n * n then
            some (Sum.inl (⟨l, hl⟩, a, b))
          else none
        else if hl_last : l + 1 < D then
          if hw : w.val = (l + 1) * B + b.val then
            some (Sum.inl (⟨l, hl⟩, a, b))
          else none
        else if hw : w.val = D * B ∧ b.val = 0 then
          some (Sum.inl (⟨l, hl⟩, a, 0))
        else none
    else none
  strict_upper u w hwu := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hB_pos : 0 < n + (r - 1) * n * n := by positivity
    have hle : w.val ≤ u.val := hwu
    dsimp only
    split_ifs with hu hru hexp1 hl_last hw1 hw2 hw3 hmatch hexp2 hs hw4 hl_last2 hw5 hw6
    · exfalso
      have hdiv : w.val / (n + (r - 1) * n * n) ≤ u.val / (n + (r - 1) * n * n) :=
        Nat.div_le_div_right hle
      omega
    · rfl
    · omega
    · rfl
    · exfalso
      have hu_dm := Nat.div_add_mod u.val (n + (r - 1) * n * n)
      have hw_dm := Nat.div_add_mod w.val (n + (r - 1) * n * n)
      rw [hw3.1] at hw_dm
      omega
    · rfl
    · rfl
    · rfl
    · exfalso
      have : 0 < n * n := Nat.mul_pos hn_pos hn_pos
      omega
    · rfl
    · exfalso
      have hu_dm := Nat.div_add_mod u.val (n + (r - 1) * n * n)
      have hu_mod : u.val % (n + (r - 1) * n * n) < n + (r - 1) * n * n :=
        Nat.mod_lt u.val hB_pos
      have h1 : (u.val / (n + (r - 1) * n * n) + 1) * (n + (r - 1) * n * n) =
          (n + (r - 1) * n * n) * (u.val / (n + (r - 1) * n * n)) + (n + (r - 1) * n * n) := by
        ring
      omega
    · rfl
    · omega
    · rfl
    · rfl

/-- Exact vertex count of `immPowABP`: `((2 * α + 3) * k) * (n + (r - 1) * n^2) + 1`. -/
theorem immPowABP_size (K : Type*) (n α k r : ℕ) [NeZero n] (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (immPowABP K n α k r hk hr).size = (2 * α + 3) * k * (n + (r - 1) * n * n) + 1 := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hpos : 1 ≤ (2 * α + 3) * k * (n + (r - 1) * n * n) :=
    Nat.mul_pos (Nat.mul_pos (by omega) hk) (by omega)
  rw [MultiRABP.size_eq]
  simp only [immPowABP]
  omega

/-! #### Arithmetic and Edge-Classification Helpers for `immPowABP` -/

private theorem mul_div_add_mod_eq (x B : ℕ) : x / B * B + x % B = x := by
  rw [mul_comm]
  exact Nat.div_add_mod x B

private theorem div_mod_of_lt {B q rem : ℕ} (hrem : rem < B) :
    (q * B + rem) / B = q ∧ (q * B + rem) % B = rem := by
  have hB : 0 < B := by omega
  exact ⟨by rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hrem, add_zero],
    by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]⟩

private theorem div_eq_of_mul_le_lt {B q x : ℕ} (hB : 0 < B)
    (hlo : q * B ≤ x) (hhi : x < (q + 1) * B) : x / B = q := by
  have hdm := mul_div_add_mod_eq x B
  have hmod := Nat.mod_lt x hB
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (x / B + 1) * B ≤ q * B := Nat.mul_le_mul_right B hlt
    rw [Nat.add_mul, one_mul] at h1
    omega
  · have h1 : (q + 1) * B ≤ x / B * B := Nat.mul_le_mul_right B hgt
    omega

private theorem mul_add_lt_mul_self {n : ℕ} (a b : Fin n) : a.val * n + b.val < n * n := by
  calc a.val * n + b.val < a.val * n + n := Nat.add_lt_add_left b.isLt _
    _ = (a.val + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right n a.isLt

private theorem mid_off_lt {n r s : ℕ} (hs : s < r - 1) (a b : Fin n) :
    n + s * (n * n) + a.val * n + b.val < n + (r - 1) * n * n := by
  have ha := mul_add_lt_mul_self a b
  have hmul : (s + 1) * (n * n) ≤ (r - 1) * (n * n) := Nat.mul_le_mul_right _ hs
  rw [Nat.add_mul, one_mul] at hmul
  have hassoc : (r - 1) * n * n = (r - 1) * (n * n) := mul_assoc _ _ _
  omega

private theorem block_lt_DB {D B l off : ℕ} (hl : l < D) (hoff : off < B) :
    l * B + off < D * B := by
  have h1 : (l + 1) * B ≤ D * B := Nat.mul_le_mul_right B hl
  rw [Nat.add_mul, one_mul] at h1
  omega

private theorem immPowABP_numInner_add_two (K : Type*) (n α k r : ℕ) [NeZero n]
    (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (immPowABP K n α k r hk hr).numInner + 2 =
      (2 * α + 3) * k * (n + (r - 1) * n * n) + 1 :=
  immPowABP_size K n α k r hk hr

private theorem immPowABP_dims (K : Type*) (n α k r : ℕ) [NeZero n]
    (hk : 1 ≤ k) (hr : 1 ≤ r) :
    0 < n ∧ 0 < (2 * α + 3) * k ∧ 0 < n + (r - 1) * n * n ∧
    (immPowABP K n α k r hk hr).numInner + 2 =
      (2 * α + 3) * k * (n + (r - 1) * n * n) + 1 := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  exact ⟨hn_pos, Nat.mul_pos (by omega) hk, by positivity,
    immPowABP_numInner_add_two K n α k r hk hr⟩

/-- Complete classification of active edges in `immPowABP`. -/
private theorem immPowABP_edge_eq_some (K : Type*) (n α k r : ℕ) [NeZero n]
    (hk : 1 ≤ k) (hr : 1 ≤ r)
    {u w : Fin ((immPowABP K n α k r hk hr).numInner + 2)}
    {y : (Fin ((2 * α + 3) * k) × Fin n × Fin n) ⊕ K}
    (h : (immPowABP K n α k r hk hr).edge u w = some y) :
    let D := (2 * α + 3) * k
    let B := n + (r - 1) * n * n
    ∃ (l : Fin D) (a b : Fin n), y = Sum.inl (l, a, b) ∧
      ((u.val = l.val * B + a.val ∧ (immPowExp α r l.val = 1 ∨ r = 1) ∧
          ((l.val + 1 < D ∧ w.val = (l.val + 1) * B + b.val) ∨
           (l.val + 1 = D ∧ w.val = D * B ∧ b = 0))) ∨
       (u.val = l.val * B + a.val ∧ ¬ (immPowExp α r l.val = 1 ∨ r = 1) ∧
          w.val = l.val * B + n + a.val * n + b.val) ∨
       (¬ (immPowExp α r l.val = 1 ∨ r = 1) ∧
          ∃ s : ℕ, s < r - 1 ∧
            u.val = l.val * B + n + s * (n * n) + a.val * n + b.val ∧
            ((s + 1 < r - 1 ∧ w.val = u.val + n * n) ∨
             (s + 1 = r - 1 ∧ l.val + 1 < D ∧ w.val = (l.val + 1) * B + b.val) ∨
             (s + 1 = r - 1 ∧ l.val + 1 = D ∧ w.val = D * B ∧ b = 0)))) := by
  intro D B
  have hD : D = (2 * α + 3) * k := rfl
  have hB : B = n + (r - 1) * n * n := rfl
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hB_pos : 0 < B := by positivity
  simp only [immPowABP, ← hD, ← hB] at h
  split_ifs at h with hu hru hexp1 hl_last hw1 hw2 hw3 hmatch hexp2 hs hw4 hl_last2 hw5 hw6
  · -- Branch 1: direct state-to-state edge
    have hl : u.val / B < D := (Nat.div_lt_iff_lt_mul hB_pos).mpr hu
    refine ⟨⟨u.val / B, hl⟩, ⟨u.val % B, hru⟩, ⟨w.val % B, hw1.2⟩,
      (Option.some.inj h).symm, Or.inl ⟨?_, hexp1, Or.inl ⟨hl_last, ?_⟩⟩⟩
    · exact (mul_div_add_mod_eq u.val B).symm
    · have hdw := mul_div_add_mod_eq w.val B
      rw [hw1.1] at hdw; exact hdw.symm
  · -- Branch 2: direct state-to-sink edge
    have hl : u.val / B < D := (Nat.div_lt_iff_lt_mul hB_pos).mpr hu
    refine ⟨⟨u.val / B, hl⟩, ⟨u.val % B, hru⟩, 0, (Option.some.inj h).symm,
      Or.inl ⟨(mul_div_add_mod_eq u.val B).symm, hexp1,
        Or.inr ⟨by dsimp only; omega, hw2, rfl⟩⟩⟩
  · -- Branch 3: state to first subdivision vertex `mid l 0 a b`
    have hl : u.val / B < D := (Nat.div_lt_iff_lt_mul hB_pos).mpr hu
    refine ⟨⟨u.val / B, hl⟩, ⟨u.val % B, hru⟩,
      ⟨(w.val % B - n) % n, Nat.mod_lt _ hn_pos⟩, (Option.some.inj h).symm,
      Or.inr (Or.inl ⟨(mul_div_add_mod_eq u.val B).symm, hexp1, ?_⟩)⟩
    dsimp only
    have hdw := mul_div_add_mod_eq w.val B
    have hdi := mul_div_add_mod_eq (w.val % B - n) n
    rw [hw3.1] at hdw
    rw [hmatch] at hdi
    omega
  · -- Branch 4: `mid l s a b → mid l (s + 1) a b`
    have hl : u.val / B < D := (Nat.div_lt_iff_lt_mul hB_pos).mpr hu
    let off := u.val % B - n
    let s := off / (n * n)
    let idx := off % (n * n)
    have ha_lt : idx / n < n :=
      (Nat.div_lt_iff_lt_mul hn_pos).mpr (Nat.mod_lt _ (Nat.mul_pos hn_pos hn_pos))
    refine ⟨⟨u.val / B, hl⟩, ⟨idx / n, ha_lt⟩, ⟨idx % n, Nat.mod_lt _ hn_pos⟩,
      (Option.some.inj h).symm,
      Or.inr (Or.inr ⟨hexp2, s, by dsimp only [s, off]; omega, ?_, Or.inl ⟨hs, hw4⟩⟩)⟩
    have hdu := mul_div_add_mod_eq u.val B
    have hdo := mul_div_add_mod_eq (u.val % B - n) (n * n)
    have hdi := mul_div_add_mod_eq ((u.val % B - n) % (n * n)) n
    dsimp only [s, idx, off]
    omega
  · -- Branch 5: `mid l (r - 2) a b → state (l + 1) b`
    have hl : u.val / B < D := (Nat.div_lt_iff_lt_mul hB_pos).mpr hu
    let off := u.val % B - n
    let s := off / (n * n)
    let idx := off % (n * n)
    have ha_lt : idx / n < n :=
      (Nat.div_lt_iff_lt_mul hn_pos).mpr (Nat.mod_lt _ (Nat.mul_pos hn_pos hn_pos))
    have hs_lt : s < r - 1 := by
      dsimp only [s, off]
      rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hn_pos hn_pos)]
      have hmod := Nat.mod_lt u.val hB_pos
      have hassoc : (r - 1) * n * n = (r - 1) * (n * n) := mul_assoc _ _ _
      omega
    refine ⟨⟨u.val / B, hl⟩, ⟨idx / n, ha_lt⟩, ⟨idx % n, Nat.mod_lt _ hn_pos⟩,
      (Option.some.inj h).symm,
      Or.inr (Or.inr ⟨hexp2, s, hs_lt, ?_,
        Or.inr (Or.inl ⟨by dsimp only [s, off] at hs_lt ⊢; omega, hl_last2, hw5⟩)⟩)⟩
    have hdu := mul_div_add_mod_eq u.val B
    have hdo := mul_div_add_mod_eq (u.val % B - n) (n * n)
    have hdi := mul_div_add_mod_eq ((u.val % B - n) % (n * n)) n
    dsimp only [s, idx, off]
    omega
  · -- Branch 6: `mid (D - 1) (r - 2) a 0 → sink`
    have hl : u.val / B < D := (Nat.div_lt_iff_lt_mul hB_pos).mpr hu
    let off := u.val % B - n
    let s := off / (n * n)
    let idx := off % (n * n)
    have ha_lt : idx / n < n :=
      (Nat.div_lt_iff_lt_mul hn_pos).mpr (Nat.mod_lt _ (Nat.mul_pos hn_pos hn_pos))
    have hs_lt : s < r - 1 := by
      dsimp only [s, off]
      rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hn_pos hn_pos)]
      have hmod := Nat.mod_lt u.val hB_pos
      have hassoc : (r - 1) * n * n = (r - 1) * (n * n) := mul_assoc _ _ _
      omega
    refine ⟨⟨u.val / B, hl⟩, ⟨idx / n, ha_lt⟩, 0, (Option.some.inj h).symm,
      Or.inr (Or.inr ⟨hexp2, s, hs_lt, ?_,
        Or.inr (Or.inr ⟨by dsimp only [s, off] at hs_lt ⊢; omega,
          by dsimp only; omega, hw6.1, rfl⟩)⟩)⟩
    have hdu := mul_div_add_mod_eq u.val B
    have hdo := mul_div_add_mod_eq (u.val % B - n) (n * n)
    have hdi := mul_div_add_mod_eq ((u.val % B - n) % (n * n)) n
    rw [hw6.2] at hdi
    dsimp only [s, idx, off]
    simp only [Fin.val_zero]
    omega

/-! #### Multi-r-icity of `immPowABP` -/

/-- `immPowABP` is multi-`r`-ic (`IsMultiR r`). -/
theorem immPowABP_isMultiR (K : Type*) (n α k r : ℕ) [NeZero n] (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (immPowABP K n α k r hk hr).IsMultiR r := by
  intro ⟨l₀, a₀, b₀⟩
  let D := (2 * α + 3) * k
  let B := n + (r - 1) * n * n
  let P := immPowABP K n α k r hk hr
  obtain ⟨hn_pos, _, (hB_pos : 0 < B), _⟩ := immPowABP_dims K n α k r hk hr
  have hD_def : D = (2 * α + 3) * k := rfl
  have hB_def : B = n + (r - 1) * n * n := rfl
  have hbound : ∀ (m : ℕ) (hm : m < P.numInner + 2),
      let d := P.vertexFormalDeg (l₀, a₀, b₀) ⟨m, hm⟩
      (m < l₀.val * B + n → d = 0) ∧
      (l₀.val * B + n ≤ m → m < (l₀.val + 1) * B → d ≤ (m % B - n) / (n * n) + 1) ∧
      d ≤ r := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      cases m with
      | zero =>
        have hz : P.vertexFormalDeg (l₀, a₀, b₀) ⟨0, hm⟩ = 0 := P.vertexFormalDeg_zero _
        exact ⟨fun _ ↦ hz, fun _ _ ↦ by rw [hz]; exact Nat.zero_le _,
          by rw [hz]; exact Nat.zero_le _⟩
      | succ m' =>
        rw [P.vertexFormalDeg_succ (l₀, a₀, b₀) m' hm]
        refine ⟨fun hlt ↦ ?_, fun hge hlt ↦ ?_, ?_⟩
        · -- Part 1: `m' + 1 < l₀ * B + n`
          apply Nat.eq_zero_of_le_zero
          rw [Finset.sup_le_iff]
          intro u _
          have hu_ih := ih u.val u.isLt (Nat.lt_trans u.isLt hm)
          have hu_lt : u.val < l₀.val * B + n := by omega
          cases he : P.edge ⟨u.val, Nat.lt_trans u.isLt hm⟩ ⟨m' + 1, hm⟩ with
          | none => exact le_rfl
          | some s =>
            obtain ⟨l, a, b, rfl, hcases⟩ := immPowABP_edge_eq_some K n α k r hk hr he
            simp only [← hD_def, ← hB_def] at hcases
            by_cases hxeq : (l, a, b) = (l₀, a₀, b₀)
            · rcases Prod.mk.inj hxeq with ⟨rfl, hrest⟩
              rcases hcases with ⟨_, _, ⟨_, hwm⟩ | ⟨hlD, hwm, _⟩⟩ | ⟨_, _, hwm⟩ |
                ⟨_, s, _, hu_eq, _⟩
              · have h1 : (l.val + 1) * B = l.val * B + B := by ring
                omega
              · have h2 : (l.val + 1) * B ≤ D * B := Nat.mul_le_mul_right B l.isLt
                have h3 : (l.val + 1) * B = l.val * B + B := by ring
                omega
              · omega
              · omega
            · simp only [hxeq, ↓reduceIte, add_zero]
              exact (hu_ih.1 hu_lt).le
        · -- Part 2: `l₀ * B + n ≤ m' + 1 < (l₀ + 1) * B`
          rw [Finset.sup_le_iff]
          intro u _
          have hu_ih := ih u.val u.isLt (Nat.lt_trans u.isLt hm)
          have hdiv_m : (m' + 1) / B = l₀.val :=
            div_eq_of_mul_le_lt hB_pos (by omega) hlt
          have hdm := mul_div_add_mod_eq (m' + 1) B
          rw [hdiv_m] at hdm
          cases he : P.edge ⟨u.val, Nat.lt_trans u.isLt hm⟩ ⟨m' + 1, hm⟩ with
          | none => exact Nat.zero_le _
          | some s =>
            obtain ⟨l, a, b, rfl, hcases⟩ := immPowABP_edge_eq_some K n α k r hk hr he
            simp only [← hD_def, ← hB_def] at hcases
            by_cases hxeq : (l, a, b) = (l₀, a₀, b₀)
            · simp only [hxeq, ↓reduceIte]
              have hll : l = l₀ := congrArg Prod.fst hxeq
              subst hll
              rcases hcases with ⟨hu_eq, _, ⟨_, hwm⟩ | ⟨_, hwm, _⟩⟩ |
                ⟨hu_eq, _, hwm⟩ | ⟨_, s, hs, hu_eq, ⟨_, hwm⟩ | ⟨_, _, hwm⟩ | ⟨_, _, hwm, _⟩⟩
              · omega
              · have h1 : (l.val + 1) * B ≤ D * B := Nat.mul_le_mul_right B l.isLt
                omega
              · have hu_lt : u.val < l.val * B + n := by have := a.isLt; omega
                rw [hu_ih.1 hu_lt]
                exact Nat.add_le_add_right (Nat.zero_le _) 1
              · have hu_ge : l.val * B + n ≤ u.val := by omega
                have hu_lt : u.val < (l.val + 1) * B := by
                  have h1 : n + s * (n * n) + a.val * n + b.val < B := mid_off_lt hs a b
                  have h2 : (l.val + 1) * B = l.val * B + B := by ring
                  omega
                have hu2 := hu_ih.2.1 hu_ge hu_lt
                have hdiv_u : u.val / B = l.val :=
                  div_eq_of_mul_le_lt hB_pos (by omega) hu_lt
                have hdu := mul_div_add_mod_eq u.val B
                rw [hdiv_u] at hdu
                have hsub : (m' + 1) % B - n = (u.val % B - n) + n * n := by omega
                have hdiv_s : ((m' + 1) % B - n) / (n * n) = (u.val % B - n) / (n * n) + 1 := by
                  rw [hsub, Nat.add_div_right _ (Nat.mul_pos hn_pos hn_pos)]
                omega
              · omega
              · have h1 : (l.val + 1) * B ≤ D * B := Nat.mul_le_mul_right B l.isLt
                omega
            · simp only [hxeq, ↓reduceIte, add_zero]
              by_cases hu_lt : u.val < l₀.val * B + n
              · rw [hu_ih.1 hu_lt]; exact Nat.zero_le _
              · have hu2 := hu_ih.2.1 (by omega) (by omega)
                have hdiv_u : u.val / B = l₀.val :=
                  div_eq_of_mul_le_lt hB_pos (by omega) (by omega)
                have hdu := mul_div_add_mod_eq u.val B
                rw [hdiv_u] at hdu
                have hdiv_le : (u.val % B - n) / (n * n) ≤ ((m' + 1) % B - n) / (n * n) :=
                  Nat.div_le_div_right (by omega)
                omega
        · -- Part 3: `vertexFormalDeg ≤ r`
          rw [Finset.sup_le_iff]
          intro u _
          have hu_ih := ih u.val u.isLt (Nat.lt_trans u.isLt hm)
          cases he : P.edge ⟨u.val, Nat.lt_trans u.isLt hm⟩ ⟨m' + 1, hm⟩ with
          | none => exact Nat.zero_le _
          | some s =>
            obtain ⟨l, a, b, rfl, hcases⟩ := immPowABP_edge_eq_some K n α k r hk hr he
            simp only [← hD_def, ← hB_def] at hcases
            by_cases hxeq : (l, a, b) = (l₀, a₀, b₀)
            · simp only [hxeq, ↓reduceIte]
              have hll : l = l₀ := congrArg Prod.fst hxeq
              subst hll
              rcases hcases with ⟨hu_eq, _, _⟩ | ⟨hu_eq, _, _⟩ | ⟨_, s, hs, hu_eq, _⟩
              · have hu_lt : u.val < l.val * B + n := by have := a.isLt; omega
                rw [hu_ih.1 hu_lt]; omega
              · have hu_lt : u.val < l.val * B + n := by have := a.isLt; omega
                rw [hu_ih.1 hu_lt]; omega
              · have hu_ge : l.val * B + n ≤ u.val := by omega
                have hoff : n + s * (n * n) + a.val * n + b.val < B := mid_off_lt hs a b
                have hu_lt : u.val < (l.val + 1) * B := by
                  have h2 : (l.val + 1) * B = l.val * B + B := by ring
                  omega
                have hu2 := hu_ih.2.1 hu_ge hu_lt
                have hdm_u := div_mod_of_lt (q := l.val) hoff
                have hu_eq' : u.val = l.val * B + (n + s * (n * n) + a.val * n + b.val) := by
                  omega
                rw [← hu_eq'] at hdm_u
                have hu_mod := hdm_u.2
                have ha_lt := mul_add_lt_mul_self a b
                have hs_eq : (u.val % B - n) / (n * n) = s := by
                  have hrew : u.val % B - n = s * (n * n) + (a.val * n + b.val) := by omega
                  rw [hrew]
                  exact (div_mod_of_lt ha_lt).1
                omega
            · simp only [hxeq, ↓reduceIte, add_zero]
              exact hu_ih.2.2
  exact (hbound (P.numInner + 1) (Nat.lt_succ_self _)).2.2

/-! #### Positive-Edge Adjacency Lemmas for `immPowABP` -/

private theorem immPowABP_adjMatrix_state_mid0 [CommRing K] (n α k r : ℕ) [NeZero n]
    (hk : 1 ≤ k) (hr : 1 ≤ r) (l : Fin ((2 * α + 3) * k))
    (hexp : ¬ (immPowExp α r l.val = 1 ∨ r = 1)) (a b : Fin n)
    (hu_lt : l.val * (n + (r - 1) * n * n) + a.val <
      (immPowABP K n α k r hk hr).numInner + 2)
    (hw_lt : l.val * (n + (r - 1) * n * n) + n + 0 * (n * n) + a.val * n + b.val <
      (immPowABP K n α k r hk hr).numInner + 2) :
    (immPowABP K n α k r hk hr).adjMatrix ⟨_, hu_lt⟩ ⟨_, hw_lt⟩ = X (l, a, b) := by
  let D := (2 * α + 3) * k
  let B := n + (r - 1) * n * n
  have hD : D = (2 * α + 3) * k := rfl
  have hB : B = n + (r - 1) * n * n := rfl
  have hr2 : 2 ≤ r := by by_contra h; exact hexp (Or.inr (by omega))
  have ha_B : a.val < B := by have := a.isLt; omega
  have hu_DB : l.val * B + a.val < D * B := block_lt_DB l.isLt ha_B
  have hu_dm := div_mod_of_lt (q := l.val) ha_B
  have hoff : n + a.val * n + b.val < B := by
    have := mid_off_lt (n := n) (r := r) (s := 0) (by omega) a b; omega
  have hw_eq : l.val * B + n + 0 * (n * n) + a.val * n + b.val =
      l.val * B + (n + a.val * n + b.val) := by omega
  have hw_dm := div_mod_of_lt (q := l.val) hoff
  rw [← hw_eq] at hw_dm
  have ha_lt := mul_add_lt_mul_self a b
  have hw_div := hw_dm.1
  have hw_mod := hw_dm.2
  have hidx_eq : (l.val * B + n + 0 * (n * n) + a.val * n + b.val) % B - n =
      a.val * n + b.val := by omega
  have hidx_dm := div_mod_of_lt (q := a.val) b.isLt
  rw [← hidx_eq] at hidx_dm
  have hw_cond : (l.val * B + n + 0 * (n * n) + a.val * n + b.val) / B = l.val ∧
      n ≤ (l.val * B + n + 0 * (n * n) + a.val * n + b.val) % B ∧
      (l.val * B + n + 0 * (n * n) + a.val * n + b.val) % B < n + n * n := by omega
  rw [MultiRABP.adjMatrix_apply]
  simp only [immPowABP, ← hD, ← hB, hu_DB, hu_dm.1, hu_dm.2, a.isLt, hexp, hw_cond,
    hidx_dm.1, hidx_dm.2, and_self, ↓reduceDIte]

private theorem immPowABP_adjMatrix_mid_mid [CommRing K] (n α k r : ℕ) [NeZero n]
    (hk : 1 ≤ k) (hr : 1 ≤ r) (l : Fin ((2 * α + 3) * k))
    (hexp : ¬ (immPowExp α r l.val = 1 ∨ r = 1)) {s : ℕ} (hs : s + 1 < r - 1) (a b : Fin n)
    (hu_lt : l.val * (n + (r - 1) * n * n) + n + s * (n * n) + a.val * n + b.val <
      (immPowABP K n α k r hk hr).numInner + 2)
    (hw_lt : l.val * (n + (r - 1) * n * n) + n + (s + 1) * (n * n) + a.val * n + b.val <
      (immPowABP K n α k r hk hr).numInner + 2) :
    (immPowABP K n α k r hk hr).adjMatrix ⟨_, hu_lt⟩ ⟨_, hw_lt⟩ = X (l, a, b) := by
  let D := (2 * α + 3) * k
  let B := n + (r - 1) * n * n
  have hD : D = (2 * α + 3) * k := rfl
  have hB : B = n + (r - 1) * n * n := rfl
  have hoff : n + s * (n * n) + a.val * n + b.val < B :=
    mid_off_lt (n := n) (r := r) (by omega : s < r - 1) a b
  have hu_eq : l.val * B + n + s * (n * n) + a.val * n + b.val =
      l.val * B + (n + s * (n * n) + a.val * n + b.val) := by omega
  have hu_DB : l.val * B + n + s * (n * n) + a.val * n + b.val < D * B := by
    rw [hu_eq]; exact block_lt_DB l.isLt hoff
  have hu_dm := div_mod_of_lt (q := l.val) hoff
  rw [← hu_eq] at hu_dm
  have hu_mod := hu_dm.2
  have hnot_lt : ¬ (l.val * B + n + s * (n * n) + a.val * n + b.val) % B < n := by omega
  have ha_lt := mul_add_lt_mul_self a b
  have hoff_eq : (l.val * B + n + s * (n * n) + a.val * n + b.val) % B - n =
      s * (n * n) + (a.val * n + b.val) := by omega
  have hs_dm := div_mod_of_lt (q := s) ha_lt
  rw [← hoff_eq] at hs_dm
  have hab_dm := div_mod_of_lt (q := a.val) b.isLt
  have hw_eq : l.val * B + n + (s + 1) * (n * n) + a.val * n + b.val =
      l.val * B + n + s * (n * n) + a.val * n + b.val + n * n := by ring
  rw [MultiRABP.adjMatrix_apply]
  simp only [immPowABP, ← hD, ← hB, hu_DB, hu_dm.1, hnot_lt, hexp, hs_dm.1, hs, hw_eq,
    hs_dm.2, hab_dm.1, hab_dm.2, ↓reduceDIte]

private theorem immPowABP_adjMatrix_state_state [CommRing K] (n α k r : ℕ) [NeZero n]
    (hk : 1 ≤ k) (hr : 1 ≤ r) {l : ℕ} (hl : l + 1 < (2 * α + 3) * k)
    (hexp : immPowExp α r l = 1 ∨ r = 1) (a b : Fin n)
    (hu_lt : l * (n + (r - 1) * n * n) + a.val < (immPowABP K n α k r hk hr).numInner + 2)
    (hw_lt : (l + 1) * (n + (r - 1) * n * n) + b.val <
      (immPowABP K n α k r hk hr).numInner + 2) :
    (immPowABP K n α k r hk hr).adjMatrix ⟨_, hu_lt⟩ ⟨_, hw_lt⟩ =
      X (⟨l, by omega⟩, a, b) := by
  set D := (2 * α + 3) * k with hD
  set B := n + (r - 1) * n * n with hB
  have ha_B : a.val < B := by have := a.isLt; omega
  have hb_B : b.val < B := by have := b.isLt; omega
  have hu_DB : l * B + a.val < D * B := block_lt_DB (by omega) ha_B
  have hu_dm := div_mod_of_lt (q := l) ha_B
  have hw_dm := div_mod_of_lt (q := l + 1) hb_B
  rw [MultiRABP.adjMatrix_apply]
  simp only [immPowABP, ← hD, ← hB, hu_DB, hu_dm.1, hu_dm.2, a.isLt, hexp, hl, hw_dm.1,
    hw_dm.2, b.isLt, and_self, ↓reduceDIte]

private theorem immPowABP_adjMatrix_mid_state [CommRing K] (n α k r : ℕ) [NeZero n]
    (hk : 1 ≤ k) (hr : 1 ≤ r) {l : ℕ} (hl : l + 1 < (2 * α + 3) * k)
    (hexp : ¬ (immPowExp α r l = 1 ∨ r = 1)) (a b : Fin n)
    (hu_lt : l * (n + (r - 1) * n * n) + n + (r - 2) * (n * n) + a.val * n + b.val <
      (immPowABP K n α k r hk hr).numInner + 2)
    (hw_lt : (l + 1) * (n + (r - 1) * n * n) + b.val <
      (immPowABP K n α k r hk hr).numInner + 2) :
    (immPowABP K n α k r hk hr).adjMatrix ⟨_, hu_lt⟩ ⟨_, hw_lt⟩ =
      X (⟨l, by omega⟩, a, b) := by
  set D := (2 * α + 3) * k with hD
  set B := n + (r - 1) * n * n with hB
  have hr2 : 2 ≤ r := by by_contra h; exact hexp (Or.inr (by omega))
  have hoff : n + (r - 2) * (n * n) + a.val * n + b.val < B :=
    mid_off_lt (n := n) (r := r) (s := r - 2) (by omega) a b
  have hu_eq : l * B + n + (r - 2) * (n * n) + a.val * n + b.val =
      l * B + (n + (r - 2) * (n * n) + a.val * n + b.val) := by omega
  have hu_DB : l * B + n + (r - 2) * (n * n) + a.val * n + b.val < D * B := by
    rw [hu_eq]; exact block_lt_DB (by omega) hoff
  have hu_dm := div_mod_of_lt (q := l) hoff
  rw [← hu_eq] at hu_dm
  have hu_mod := hu_dm.2
  have hnot_lt : ¬ (l * B + n + (r - 2) * (n * n) + a.val * n + b.val) % B < n := by omega
  have ha_lt := mul_add_lt_mul_self a b
  have hoff_eq : (l * B + n + (r - 2) * (n * n) + a.val * n + b.val) % B - n =
      (r - 2) * (n * n) + (a.val * n + b.val) := by omega
  have hs_dm := div_mod_of_lt (q := r - 2) ha_lt
  rw [← hoff_eq] at hs_dm
  have hab_dm := div_mod_of_lt (q := a.val) b.isLt
  have hnot_hs : ¬ (r - 2 + 1 < r - 1) := by omega
  rw [MultiRABP.adjMatrix_apply]
  simp only [immPowABP, ← hD, ← hB, hu_DB, hu_dm.1, hnot_lt, hexp, hs_dm.1, hnot_hs, hl,
    hs_dm.2, hab_dm.1, hab_dm.2, ↓reduceDIte]

private theorem immPowABP_adjMatrix_state_sink [CommRing K] (n α k r : ℕ) [NeZero n]
    (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hexp : immPowExp α r ((2 * α + 3) * k - 1) = 1 ∨ r = 1) (a : Fin n)
    (hu_lt : ((2 * α + 3) * k - 1) * (n + (r - 1) * n * n) + a.val <
      (immPowABP K n α k r hk hr).numInner + 2) :
    (immPowABP K n α k r hk hr).adjMatrix ⟨_, hu_lt⟩
      (Fin.last ((immPowABP K n α k r hk hr).numInner + 1)) =
      X (⟨(2 * α + 3) * k - 1,
        by have : 0 < (2 * α + 3) * k := Nat.mul_pos (by omega) hk; omega⟩, a, 0) := by
  set D := (2 * α + 3) * k with hD
  set B := n + (r - 1) * n * n with hB
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hD_pos : 0 < D := Nat.mul_pos (by omega) hk
  have hB_pos : 0 < B := by positivity
  have hDB_pos : 1 ≤ D * B := Nat.mul_pos hD_pos hB_pos
  have ha_B : a.val < B := by have := a.isLt; omega
  have hu_DB : (D - 1) * B + a.val < D * B := block_lt_DB (by omega) ha_B
  have hu_dm := div_mod_of_lt (q := D - 1) ha_B
  have hnot_last : ¬ (D - 1 + 1 < D) := by omega
  have hlast : D * B - 1 + 1 = D * B := by omega
  rw [MultiRABP.adjMatrix_apply]
  simp only [immPowABP, Fin.val_last, ← hD, ← hB, hlast, hu_DB, hu_dm.1, hu_dm.2, a.isLt,
    hexp, hnot_last, ↓reduceDIte]

private theorem immPowABP_adjMatrix_mid_sink [CommRing K] (n α k r : ℕ) [NeZero n]
    (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hexp : ¬ (immPowExp α r ((2 * α + 3) * k - 1) = 1 ∨ r = 1)) (a : Fin n)
    (hu_lt : ((2 * α + 3) * k - 1) * (n + (r - 1) * n * n) + n +
      (r - 2) * (n * n) + a.val * n + 0 < (immPowABP K n α k r hk hr).numInner + 2) :
    (immPowABP K n α k r hk hr).adjMatrix ⟨_, hu_lt⟩
      (Fin.last ((immPowABP K n α k r hk hr).numInner + 1)) =
      X (⟨(2 * α + 3) * k - 1,
        by have : 0 < (2 * α + 3) * k := Nat.mul_pos (by omega) hk; omega⟩, a, 0) := by
  set D := (2 * α + 3) * k with hD
  set B := n + (r - 1) * n * n with hB
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hD_pos : 0 < D := Nat.mul_pos (by omega) hk
  have hB_pos : 0 < B := by positivity
  have hDB_pos : 1 ≤ D * B := Nat.mul_pos hD_pos hB_pos
  have hr2 : 2 ≤ r := by by_contra h; exact hexp (Or.inr (by omega))
  have hoff : n + (r - 2) * (n * n) + a.val * n + 0 < B := by
    have := mid_off_lt (n := n) (r := r) (s := r - 2) (by omega) a 0
    simp only [Fin.val_zero] at this; omega
  have hu_eq : (D - 1) * B + n + (r - 2) * (n * n) + a.val * n + 0 =
      (D - 1) * B + (n + (r - 2) * (n * n) + a.val * n + 0) := by omega
  have hu_DB : (D - 1) * B + n + (r - 2) * (n * n) + a.val * n + 0 < D * B := by
    rw [hu_eq]; exact block_lt_DB (by omega) hoff
  have hu_dm := div_mod_of_lt (q := D - 1) hoff
  rw [← hu_eq] at hu_dm
  have hu_mod := hu_dm.2
  have hnot_lt : ¬ ((D - 1) * B + n + (r - 2) * (n * n) + a.val * n + 0) % B < n := by omega
  have ha_lt : a.val * n + 0 < n * n := by
    have := mul_add_lt_mul_self a (0 : Fin n); simp only [Fin.val_zero] at this; exact this
  have hoff_eq : ((D - 1) * B + n + (r - 2) * (n * n) + a.val * n + 0) % B - n =
      (r - 2) * (n * n) + (a.val * n + 0) := by omega
  have hs_dm := div_mod_of_lt (q := r - 2) ha_lt
  rw [← hoff_eq] at hs_dm
  have hab_dm := div_mod_of_lt (q := a.val) hn_pos
  have hnot_hs : ¬ (r - 2 + 1 < r - 1) := by omega
  have hnot_last : ¬ (D - 1 + 1 < D) := by omega
  have hlast : D * B - 1 + 1 = D * B := by omega
  rw [MultiRABP.adjMatrix_apply]
  simp only [immPowABP, Fin.val_last, ← hD, ← hB, hlast, hu_DB, hu_dm.1, hnot_lt, hexp, hs_dm.1,
    hnot_hs, hnot_last, hs_dm.2, hab_dm.1, hab_dm.2, and_self, ↓reduceDIte]

/-! #### Path-Sum Induction and Polynomial Correctness of `immPowABP` -/

/-- Path sum at intermediate subdivision vertex `mid l s a b` equals
`pathSum (state l a) * X (l, a, b) ^ (s + 1)`. -/
private theorem immPowABP_pathSum_mid [CommRing K] (n α k r : ℕ) [NeZero n]
    (hk : 1 ≤ k) (hr : 1 ≤ r) (l : Fin ((2 * α + 3) * k))
    (hexp : ¬ (immPowExp α r l.val = 1 ∨ r = 1)) (s : ℕ) (hs : s < r - 1) (a b : Fin n)
    (hw_lt : l.val * (n + (r - 1) * n * n) + n + s * (n * n) + a.val * n + b.val <
      (immPowABP K n α k r hk hr).numInner + 2)
    (hu0_lt : l.val * (n + (r - 1) * n * n) + a.val <
      (immPowABP K n α k r hk hr).numInner + 2) :
    (immPowABP K n α k r hk hr).pathSum ⟨_, hw_lt⟩ =
      (immPowABP K n α k r hk hr).pathSum ⟨_, hu0_lt⟩ *
        (X (l, a, b) : MvPolynomial _ K) ^ (s + 1) := by
  let P := immPowABP K n α k r hk hr
  let D := (2 * α + 3) * k
  let B := n + (r - 1) * n * n
  obtain ⟨hn_pos, _, _, (hlen : P.numInner + 2 = D * B + 1)⟩ := immPowABP_dims K n α k r hk hr
  have hD_def : D = (2 * α + 3) * k := rfl
  have hB_def : B = n + (r - 1) * n * n := rfl
  induction s with
  | zero =>
    let w : Fin (P.numInner + 2) := ⟨l.val * B + n + 0 * (n * n) + a.val * n + b.val, hw_lt⟩
    let u0 : Fin (P.numInner + 2) := ⟨l.val * B + a.val, hu0_lt⟩
    have hw_ne : w ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; simp only [w, Fin.val_zero] at this; omega
    have hq := congrArg (fun q ↦ q w) P.pathSum_eq
    simp only [Pi.add_apply, Pi.single_eq_of_ne hw_ne, zero_add, Matrix.vecMul, dotProduct] at hq
    change P.pathSum w = P.pathSum u0 * (X (l, a, b) : MvPolynomial _ K) ^ (0 + 1)
    rw [hq, Finset.sum_eq_single u0]
    · rw [zero_add, pow_one, immPowABP_adjMatrix_state_mid0 n α k r hk hr l hexp a b]
    · intro u _ hne
      have hzero : P.adjMatrix u w = 0 := by
        rw [MultiRABP.adjMatrix_apply]
        cases he : P.edge u w with
        | none => rfl
        | some y =>
          exfalso
          obtain ⟨l', a', b', rfl, hcases⟩ := immPowABP_edge_eq_some K n α k r hk hr he
          simp only [← hD_def, ← hB_def] at hcases
          have hw_off : n + a.val * n + b.val < B := by
            have := mid_off_lt hs a b; omega
          have hw_eq : w.val = l.val * B + (n + a.val * n + b.val) := by simp [w]; omega
          have hw_dm := div_mod_of_lt (q := l.val) hw_off
          rw [← hw_eq] at hw_dm
          rcases hcases with ⟨_, _, ⟨_, hwm⟩ | ⟨_, hwm, _⟩⟩ | ⟨hu_eq, _, hwm⟩ |
            ⟨_, s', hs', hu_eq, ⟨_, hwm⟩ | ⟨_, _, hwm⟩ | ⟨_, _, hwm, _⟩⟩
          · have hdm' := div_mod_of_lt (q := l'.val + 1)
              (show b'.val < B by have := b'.isLt; omega)
            rw [← hwm] at hdm'; have := b'.isLt; omega
          · have h1 : l.val * B + (n + a.val * n + b.val) < D * B := block_lt_DB l.isLt hw_off
            omega
          · have hw_off' : n + a'.val * n + b'.val < B := by
              have := mid_off_lt hs a' b'; omega
            have hw_eq' : w.val = l'.val * B + (n + a'.val * n + b'.val) := by omega
            have hdm' := div_mod_of_lt (q := l'.val) hw_off'
            rw [← hw_eq'] at hdm'
            have hl_eq : l'.val = l.val := by omega
            have hab_eq : a'.val * n + b'.val = a.val * n + b.val := by omega
            have h1 := div_mod_of_lt (q := a.val) b.isLt
            have h2 := div_mod_of_lt (q := a'.val) b'.isLt
            rw [hab_eq] at h2
            have ha_eq : a'.val = a.val := by omega
            apply hne; apply Fin.ext; simp only [u0]; rw [hu_eq, hl_eq, ha_eq]
          · have hw_off' : n + (s' + 1) * (n * n) + a'.val * n + b'.val < B :=
              mid_off_lt (show s' + 1 < r - 1 by omega) a' b'
            have hw_eq' : w.val =
                l'.val * B + (n + (s' + 1) * (n * n) + a'.val * n + b'.val) := by
              rw [hwm, hu_eq]; ring
            have hdm' := div_mod_of_lt (q := l'.val) hw_off'
            rw [← hw_eq'] at hdm'
            have ha_lt := mul_add_lt_mul_self a b
            have hnn : 1 * (n * n) ≤ (s' + 1) * (n * n) := Nat.mul_le_mul_right _ (by omega)
            omega
          · have hdm' := div_mod_of_lt (q := l'.val + 1)
              (show b'.val < B by have := b'.isLt; omega)
            rw [← hwm] at hdm'; have := b'.isLt; omega
          · have h1 : l.val * B + (n + a.val * n + b.val) < D * B := block_lt_DB l.isLt hw_off
            omega
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ s ih =>
    let w : Fin (P.numInner + 2) :=
      ⟨l.val * B + n + (s + 1) * (n * n) + a.val * n + b.val, hw_lt⟩
    let u0 : Fin (P.numInner + 2) := ⟨l.val * B + a.val, hu0_lt⟩
    have hprev_lt : l.val * B + n + s * (n * n) + a.val * n + b.val < P.numInner + 2 := by
      have h1 : l.val * B + (n + s * (n * n) + a.val * n + b.val) < D * B :=
        block_lt_DB l.isLt (mid_off_lt (by omega) a b)
      omega
    let prev : Fin (P.numInner + 2) :=
      ⟨l.val * B + n + s * (n * n) + a.val * n + b.val, hprev_lt⟩
    have hw_ne : w ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; simp only [w, Fin.val_zero] at this; omega
    have hq := congrArg (fun q ↦ q w) P.pathSum_eq
    simp only [Pi.add_apply, Pi.single_eq_of_ne hw_ne, zero_add, Matrix.vecMul, dotProduct] at hq
    change P.pathSum w = P.pathSum u0 * (X (l, a, b) : MvPolynomial _ K) ^ (s + 1 + 1)
    rw [hq, Finset.sum_eq_single prev]
    · rw [ih (by omega) hprev_lt, mul_assoc,
        immPowABP_adjMatrix_mid_mid n α k r hk hr l hexp hs a b, ← pow_succ]
    · intro u _ hne
      have hzero : P.adjMatrix u w = 0 := by
        rw [MultiRABP.adjMatrix_apply]
        cases he : P.edge u w with
        | none => rfl
        | some y =>
          exfalso
          obtain ⟨l', a', b', rfl, hcases⟩ := immPowABP_edge_eq_some K n α k r hk hr he
          simp only [← hD_def, ← hB_def] at hcases
          have hw_off : n + (s + 1) * (n * n) + a.val * n + b.val < B := mid_off_lt hs a b
          have hw_eq : w.val = l.val * B + (n + (s + 1) * (n * n) + a.val * n + b.val) := by
            simp [w]; omega
          have hw_dm := div_mod_of_lt (q := l.val) hw_off
          rw [← hw_eq] at hw_dm
          rcases hcases with ⟨_, _, ⟨_, hwm⟩ | ⟨_, hwm, _⟩⟩ | ⟨_, _, hwm⟩ |
            ⟨_, s', hs', hu_eq, ⟨_, hwm⟩ | ⟨_, _, hwm⟩ | ⟨_, _, hwm, _⟩⟩
          · have hdm' := div_mod_of_lt (q := l'.val + 1)
              (show b'.val < B by have := b'.isLt; omega)
            rw [← hwm] at hdm'; have := b'.isLt; omega
          · have h1 : l.val * B + (n + (s + 1) * (n * n) + a.val * n + b.val) < D * B :=
              block_lt_DB l.isLt hw_off
            omega
          · have hw_off' : n + a'.val * n + b'.val < B := by
              have := mid_off_lt (by omega : 0 < r - 1) a' b'; omega
            have hw_eq' : w.val = l'.val * B + (n + a'.val * n + b'.val) := by omega
            have hdm' := div_mod_of_lt (q := l'.val) hw_off'
            rw [← hw_eq'] at hdm'
            have ha'_lt := mul_add_lt_mul_self a' b'
            have hnn : 1 * (n * n) ≤ (s + 1) * (n * n) := Nat.mul_le_mul_right _ (by omega)
            omega
          · apply hne; apply Fin.ext; simp only [prev]
            have hw_val : w.val = l.val * B + n + s * (n * n) + a.val * n + b.val + n * n := by
              simp only [w]; ring
            omega
          · have hdm' := div_mod_of_lt (q := l'.val + 1)
              (show b'.val < B by have := b'.isLt; omega)
            rw [← hwm] at hdm'; have := b'.isLt; omega
          · have h1 : l.val * B + (n + (s + 1) * (n * n) + a.val * n + b.val) < D * B :=
              block_lt_DB l.isLt hw_off
            omega
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Layer-by-layer path sum for state vertices `(l, a)` of `immPowABP`. -/
private theorem immPowABP_pathSum_layer [CommRing K] (n α k r : ℕ) [NeZero n]
    (hk : 1 ≤ k) (hr : 1 ≤ r) (l : ℕ) (hl : l < (2 * α + 3) * k) (a : Fin n)
    (hw_lt : l * (n + (r - 1) * n * n) + a.val < (immPowABP K n α k r hk hr).numInner + 2) :
    (immPowABP K n α k r hk hr).pathSum ⟨_, hw_lt⟩ =
      (List.ofFn fun i : Fin l ↦
        (MvPolynomial.aeval fun v : Fin ((2 * α + 3) * k) × Fin n × Fin n ↦
          (X v : MvPolynomial _ K) ^ immPowExp α r v.1.val).mapMatrix
            (immMatrix K n ((2 * α + 3) * k) ⟨i.val, Nat.lt_trans i.isLt hl⟩)).prod 0 a := by
  let P := immPowABP K n α k r hk hr
  let D := (2 * α + 3) * k
  let B := n + (r - 1) * n * n
  obtain ⟨hn_pos, _, _, (hlen : P.numInner + 2 = D * B + 1)⟩ := immPowABP_dims K n α k r hk hr
  have hD_def : D = (2 * α + 3) * k := rfl
  have hB_def : B = n + (r - 1) * n * n := rfl
  let φ : MvPolynomial (Fin D × Fin n × Fin n) K →ₐ[K] MvPolynomial (Fin D × Fin n × Fin n) K :=
    MvPolynomial.aeval fun v ↦ (X v : MvPolynomial _ K) ^ immPowExp α r v.1.val
  let M : Fin D → Matrix (Fin n) (Fin n) (MvPolynomial (Fin D × Fin n × Fin n) K) :=
    fun j ↦ φ.mapMatrix (immMatrix K n D j)
  have hM_apply : ∀ (j : Fin D) (x y : Fin n),
      M j x y = (X (j, x, y) : MvPolynomial _ K) ^ immPowExp α r j.val := fun j x y ↦ by
    simp [M, φ, immMatrix]
  induction l generalizing a with
  | zero =>
    by_cases ha0 : a = 0
    · subst ha0
      have hp0 : P.pathSum ⟨0 * B + (0 : Fin n).val, hw_lt⟩ = 1 := by
        convert P.pathSum_zero; simp
      rw [hp0]; simp
    · let w : Fin (P.numInner + 2) := ⟨0 * B + a.val, hw_lt⟩
      have hw_ne : w ≠ 0 := fun h ↦ ha0 (Fin.ext (by
        have := congrArg Fin.val h; simp only [w, Fin.val_zero, zero_mul, zero_add] at this
        exact this))
      have hq := congrArg (fun q ↦ q w) P.pathSum_eq
      simp only [Pi.add_apply, Pi.single_eq_of_ne hw_ne, zero_add, Matrix.vecMul, dotProduct] at hq
      have hzero : ∀ u : Fin (P.numInner + 2), P.adjMatrix u w = 0 := fun u ↦ by
        rw [MultiRABP.adjMatrix_apply]
        cases he : P.edge u w with
        | none => rfl
        | some y =>
          exfalso
          obtain ⟨l', a', b', rfl, hcases⟩ := immPowABP_edge_eq_some K n α k r hk hr he
          simp only [← hD_def, ← hB_def] at hcases
          have hw_val : w.val = a.val := by simp [w]
          have ha_lt : a.val < n := a.isLt
          have hB_ge : n ≤ B := by omega
          rcases hcases with ⟨_, _, ⟨_, hwm⟩ | ⟨_, hwm, _⟩⟩ | ⟨_, _, hwm⟩ |
            ⟨_, s', _, hu_eq, ⟨_, hwm⟩ | ⟨_, _, hwm⟩ | ⟨_, _, hwm, _⟩⟩
          · have h1 : B ≤ (l'.val + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos _)
            omega
          · have h1 : B ≤ D * B := Nat.le_mul_of_pos_left B (by omega)
            omega
          · omega
          · omega
          · have h1 : B ≤ (l'.val + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos _)
            omega
          · have h1 : B ≤ D * B := Nat.le_mul_of_pos_left B (by omega)
            omega
      have hsum0 : ∑ u : Fin (P.numInner + 2), P.pathSum u * P.adjMatrix u w = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by rw [hzero u, mul_zero]
      change P.pathSum w = _
      rw [hq, hsum0]
      simp [Ne.symm ha0]
  | succ l ih =>
    let w : Fin (P.numInner + 2) := ⟨(l + 1) * B + a.val, hw_lt⟩
    have hw_ne : w ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; simp only [w, Fin.val_zero] at this
      have hB_pos : 0 < B := by positivity
      have h1 : B ≤ (l + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos _)
      omega
    have hq := congrArg (fun q ↦ q w) P.pathSum_eq
    simp only [Pi.add_apply, Pi.single_eq_of_ne hw_ne, zero_add, Matrix.vecMul, dotProduct] at hq
    have hprod_succ :
        (List.ofFn fun i : Fin (l + 1) ↦ M ⟨i.val, Nat.lt_trans i.isLt hl⟩).prod =
          (List.ofFn fun i : Fin l ↦ M ⟨i.val, Nat.lt_trans i.isLt (by omega)⟩).prod *
            M ⟨l, by omega⟩ := by
      simp only [List.ofFn_succ', List.prod_concat]; rfl
    change P.pathSum w =
      (List.ofFn fun i : Fin (l + 1) ↦ M ⟨i.val, Nat.lt_trans i.isLt hl⟩).prod 0 a
    rw [hq, hprod_succ, Matrix.mul_apply]
    have hw_dm := div_mod_of_lt (q := l + 1) (show a.val < B by have := a.isLt; omega)
    by_cases hexp1 : immPowExp α r l = 1 ∨ r = 1
    · -- Incoming edges from `state l c`
      let prevV : Fin n → Fin (P.numInner + 2) := fun c ↦
        ⟨l * B + c.val, by
          have h1 : l * B + c.val < D * B :=
            block_lt_DB (show l < D by omega) (show c.val < B by have := c.isLt; omega)
          omega⟩
      have hprev_inj : Function.Injective prevV := fun c₁ c₂ h ↦ by
        have hv := congrArg Fin.val h; simp only [prevV] at hv; exact Fin.ext (by omega)
      have hzero_out : ∀ u : Fin (P.numInner + 2),
          u ∉ Finset.univ.image prevV → P.adjMatrix u w = 0 := fun u hu ↦ by
        rw [MultiRABP.adjMatrix_apply]
        cases he : P.edge u w with
        | none => rfl
        | some y =>
          exfalso
          obtain ⟨l', a', b', rfl, hcases⟩ := immPowABP_edge_eq_some K n α k r hk hr he
          simp only [← hD_def, ← hB_def] at hcases
          rcases hcases with ⟨hu_eq, _, ⟨_, hwm⟩ | ⟨_, hwm, _⟩⟩ | ⟨_, _, hwm⟩ |
            ⟨hexp', s', hs', hu_eq, ⟨hs1, hwm⟩ | ⟨_, _, hwm⟩ | ⟨_, _, hwm, _⟩⟩
          · have hdm' := div_mod_of_lt (q := l'.val + 1)
              (show b'.val < B by have := b'.isLt; omega)
            rw [← hwm] at hdm'
            have hl_eq : l'.val = l := by simp only [w] at hdm'; omega
            apply hu
            exact Finset.mem_image.mpr
              ⟨a', Finset.mem_univ _, Fin.ext (by simp [prevV, hu_eq, hl_eq])⟩
          · have h1 : (l + 1) * B + a.val < D * B :=
              block_lt_DB hl (show a.val < B by have := a.isLt; omega)
            simp only [w] at hwm; omega
          · have hw_off' : n + a'.val * n + b'.val < B := by
              have hr2 : 2 ≤ r := by by_contra h; exact ‹¬ _› (Or.inr (by omega))
              have := mid_off_lt (n := n) (r := r) (s := 0) (by omega) a' b'; omega
            have hdm' := div_mod_of_lt (q := l'.val) hw_off'
            have hw_eq' : w.val = l'.val * B + (n + a'.val * n + b'.val) := by omega
            rw [← hw_eq'] at hdm'; simp only [w] at hdm'; have := a.isLt; omega
          · have hw_off' : n + (s' + 1) * (n * n) + a'.val * n + b'.val < B :=
              mid_off_lt hs1 a' b'
            have hw_eq' : w.val =
                l'.val * B + (n + (s' + 1) * (n * n) + a'.val * n + b'.val) := by
              rw [hwm, hu_eq]; ring
            have hdm' := div_mod_of_lt (q := l'.val) hw_off'
            rw [← hw_eq'] at hdm'; simp only [w] at hdm'; have := a.isLt; omega
          · have hdm' := div_mod_of_lt (q := l'.val + 1)
              (show b'.val < B by have := b'.isLt; omega)
            rw [← hwm] at hdm'; simp only [w] at hdm'
            have hl_eq : l'.val = l := by omega
            rw [hl_eq] at hexp'; exact hexp' hexp1
          · have h1 : (l + 1) * B + a.val < D * B :=
              block_lt_DB hl (show a.val < B by have := a.isLt; omega)
            simp only [w] at hwm; omega
      rw [← Finset.sum_subset (Finset.subset_univ _)
          (fun u _ hu ↦ by rw [hzero_out u hu, mul_zero]),
        Finset.sum_image (fun c₁ _ c₂ _ h ↦ hprev_inj h)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [ih (by omega) c (prevV c).isLt, hM_apply ⟨l, by omega⟩ c a]
      have hexp_eq : immPowExp α r l = 1 := by
        rcases hexp1 with h1 | hr1
        · exact h1
        · subst hr1; exact immPowExp_one α l
      rw [hexp_eq, pow_one, immPowABP_adjMatrix_state_state n α k r hk hr hl hexp1 c a]
    · -- Incoming edges from `mid l (r - 2) c a`
      have hr2 : 2 ≤ r := by by_contra h; exact hexp1 (Or.inr (by omega))
      have hexp_r : immPowExp α r l = r :=
        immPowExp_eq_of_ne_one fun h ↦ hexp1 (Or.inl h)
      let prevM : Fin n → Fin (P.numInner + 2) := fun c ↦
        ⟨l * B + n + (r - 2) * (n * n) + c.val * n + a.val, by
          have h1 : l * B + (n + (r - 2) * (n * n) + c.val * n + a.val) < D * B :=
            block_lt_DB (show l < D by omega) (mid_off_lt (by omega : r - 2 < r - 1) c a)
          omega⟩
      have hprevM_inj : Function.Injective prevM := fun c₁ c₂ h ↦ by
        have hv := congrArg Fin.val h; simp only [prevM] at hv
        exact Fin.ext (by nlinarith only [hv, hn_pos])
      have hzero_out : ∀ u : Fin (P.numInner + 2),
          u ∉ Finset.univ.image prevM → P.adjMatrix u w = 0 := fun u hu ↦ by
        rw [MultiRABP.adjMatrix_apply]
        cases he : P.edge u w with
        | none => rfl
        | some y =>
          exfalso
          obtain ⟨l', a', b', rfl, hcases⟩ := immPowABP_edge_eq_some K n α k r hk hr he
          simp only [← hD_def, ← hB_def] at hcases
          rcases hcases with ⟨_, hexp', ⟨_, hwm⟩ | ⟨_, hwm, _⟩⟩ | ⟨_, _, hwm⟩ |
            ⟨_, s', hs', hu_eq, ⟨hs1, hwm⟩ | ⟨hs_last, _, hwm⟩ | ⟨_, _, hwm, _⟩⟩
          · have hdm' := div_mod_of_lt (q := l'.val + 1)
              (show b'.val < B by have := b'.isLt; omega)
            rw [← hwm] at hdm'; simp only [w] at hdm'
            have hl_eq : l'.val = l := by omega
            rw [hl_eq] at hexp'; exact hexp1 hexp'
          · have h1 : (l + 1) * B + a.val < D * B :=
              block_lt_DB hl (show a.val < B by have := a.isLt; omega)
            simp only [w] at hwm; omega
          · have hw_off' : n + a'.val * n + b'.val < B := by
              have := mid_off_lt (n := n) (r := r) (s := 0) (by omega) a' b'; omega
            have hdm' := div_mod_of_lt (q := l'.val) hw_off'
            have hw_eq' : w.val = l'.val * B + (n + a'.val * n + b'.val) := by omega
            rw [← hw_eq'] at hdm'; simp only [w] at hdm'; have := a.isLt; omega
          · have hw_off' : n + (s' + 1) * (n * n) + a'.val * n + b'.val < B :=
              mid_off_lt hs1 a' b'
            have hw_eq' : w.val =
                l'.val * B + (n + (s' + 1) * (n * n) + a'.val * n + b'.val) := by
              rw [hwm, hu_eq]; ring
            have hdm' := div_mod_of_lt (q := l'.val) hw_off'
            rw [← hw_eq'] at hdm'; simp only [w] at hdm'; have := a.isLt; omega
          · have hdm' := div_mod_of_lt (q := l'.val + 1)
              (show b'.val < B by have := b'.isLt; omega)
            rw [← hwm] at hdm'; simp only [w] at hdm'
            have hl_eq : l'.val = l := by omega
            have hb_eq : b'.val = a.val := by omega
            have hs_eq : s' = r - 2 := by omega
            apply hu
            exact Finset.mem_image.mpr
              ⟨a', Finset.mem_univ _, Fin.ext (by simp [prevM, hu_eq, hl_eq, hs_eq, hb_eq])⟩
          · have h1 : (l + 1) * B + a.val < D * B :=
              block_lt_DB hl (show a.val < B by have := a.isLt; omega)
            simp only [w] at hwm; omega
      rw [← Finset.sum_subset (Finset.subset_univ _)
          (fun u _ hu ↦ by rw [hzero_out u hu, mul_zero]),
        Finset.sum_image (fun c₁ _ c₂ _ h ↦ hprevM_inj h)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hu0_lt : l * B + c.val < P.numInner + 2 := by
        have h1 : l * B + c.val < D * B :=
          block_lt_DB (show l < D by omega) (show c.val < B by have := c.isLt; omega)
        omega
      have hmid_val := immPowABP_pathSum_mid (K := K) n α k r hk hr ⟨l, by omega⟩ hexp1
        (r - 2) (by omega) c a (prevM c).isLt hu0_lt
      have hrsub : r - 2 + 1 = r - 1 := by omega
      have hprev_eq : P.pathSum (prevM c) =
          P.pathSum ⟨l * B + c.val, hu0_lt⟩ *
            (X (⟨l, by omega⟩, c, a) : MvPolynomial _ K) ^ (r - 1) := by
        simpa [prevM, hrsub] using hmid_val
      rw [hprev_eq, ih (by omega) c hu0_lt, hM_apply ⟨l, by omega⟩ c a, hexp_r, mul_assoc,
        immPowABP_adjMatrix_mid_state n α k r hk hr hl hexp1 c a, ← pow_succ,
        show r - 1 + 1 = r by omega]

/-- `immPowABP K n α k r hk hr` computes `immPow K n α k r`. -/
theorem immPowABP_polynomial [CommRing K] (n α k r : ℕ) [NeZero n] (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (immPowABP K n α k r hk hr).polynomial = immPow K n α k r := by
  classical
  let P := immPowABP K n α k r hk hr
  let D := (2 * α + 3) * k
  let B := n + (r - 1) * n * n
  obtain ⟨hn_pos, (hD_pos : 0 < D), (hB_pos : 0 < B), (hlen : P.numInner + 2 = D * B + 1)⟩ :=
    immPowABP_dims K n α k r hk hr
  have hD_def : D = (2 * α + 3) * k := rfl
  have hB_def : B = n + (r - 1) * n * n := rfl
  let φ : MvPolynomial (Fin D × Fin n × Fin n) K →ₐ[K] MvPolynomial (Fin D × Fin n × Fin n) K :=
    MvPolynomial.aeval fun v ↦ (X v : MvPolynomial _ K) ^ immPowExp α r v.1.val
  let M : Fin D → Matrix (Fin n) (Fin n) (MvPolynomial (Fin D × Fin n × Fin n) K) :=
    fun j ↦ φ.mapMatrix (immMatrix K n D j)
  have hM_apply : ∀ (j : Fin D) (x y : Fin n),
      M j x y = (X (j, x, y) : MvPolynomial _ K) ^ immPowExp α r j.val := fun j x y ↦ by
    simp [M, φ, immMatrix]
  let sink : Fin (P.numInner + 2) := Fin.last (P.numInner + 1)
  have hsink_val : sink.val = D * B := by simp only [sink, Fin.val_last]; omega
  have hsink_ne : sink ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; rw [hsink_val, Fin.val_zero] at this
    have : 0 < D * B := Nat.mul_pos hD_pos hB_pos; omega
  have hq := congrArg (fun q ↦ q sink) P.pathSum_eq
  simp only [Pi.add_apply, Pi.single_eq_of_ne hsink_ne, zero_add, Matrix.vecMul, dotProduct] at hq
  have himm_eq : immPow K n α k r =
      ((List.ofFn fun i : Fin (D - 1) ↦ M ⟨i.val, by omega⟩).prod *
        M ⟨D - 1, by omega⟩) 0 0 := by
    rw [immPow_eq_prod]
    have h2 : (List.ofFn M).prod =
        (List.ofFn fun i : Fin (D - 1 + 1) ↦ M ⟨i.val, by omega⟩).prod := by
      congr 1
      refine List.ext_getElem (by simp; omega) (fun i hi1 hi2 ↦ by
        rw [List.getElem_ofFn, List.getElem_ofFn])
    change (List.ofFn M).prod 0 0 = _
    rw [h2, List.ofFn_succ', List.prod_concat]
    rfl
  rw [MultiRABP.polynomial_eq_pathSum_last]
  change P.pathSum sink = immPow K n α k r
  rw [hq, himm_eq, Matrix.mul_apply]
  by_cases hexp1 : immPowExp α r (D - 1) = 1 ∨ r = 1
  · let prevV : Fin n → Fin (P.numInner + 2) := fun c ↦
      ⟨(D - 1) * B + c.val, by
        have h1 : (D - 1) * B + c.val < D * B :=
          block_lt_DB (show D - 1 < D by omega) (show c.val < B by have := c.isLt; omega)
        omega⟩
    have hprev_inj : Function.Injective prevV := fun c₁ c₂ h ↦ by
      have hv := congrArg Fin.val h; simp only [prevV] at hv; exact Fin.ext (by omega)
    have hzero_out : ∀ u : Fin (P.numInner + 2),
        u ∉ Finset.univ.image prevV → P.adjMatrix u sink = 0 := fun u hu ↦ by
      rw [MultiRABP.adjMatrix_apply]
      cases he : P.edge u sink with
      | none => rfl
      | some y =>
        exfalso
        obtain ⟨l', a', b', rfl, hcases⟩ := immPowABP_edge_eq_some K n α k r hk hr he
        simp only [← hD_def, ← hB_def] at hcases
        rcases hcases with ⟨hu_eq, _, ⟨hl_lt, hwm⟩ | ⟨hl_eq, _, _⟩⟩ | ⟨_, _, hwm⟩ |
          ⟨hexp', s', _, hu_eq, ⟨hs1, hwm⟩ | ⟨_, hl_lt, hwm⟩ | ⟨_, hl_eq, _, _⟩⟩
        · have h1 : (l'.val + 1) * B + b'.val < D * B :=
            block_lt_DB hl_lt (show b'.val < B by have := b'.isLt; omega)
          omega
        · apply hu
          exact Finset.mem_image.mpr
            ⟨a', Finset.mem_univ _, Fin.ext (by simp [prevV, hu_eq, show l'.val = D - 1 by omega])⟩
        · have hr2 : 2 ≤ r := by by_contra h; exact ‹¬ _› (Or.inr (by omega))
          have h1 : l'.val * B + (n + 0 * (n * n) + a'.val * n + b'.val) < D * B :=
            block_lt_DB l'.isLt (mid_off_lt (n := n) (r := r) (s := 0) (by omega) a' b')
          omega
        · have h1 : l'.val * B + (n + (s' + 1) * (n * n) + a'.val * n + b'.val) < D * B :=
            block_lt_DB l'.isLt (mid_off_lt hs1 a' b')
          have hwm' : sink.val =
              l'.val * B + (n + (s' + 1) * (n * n) + a'.val * n + b'.val) := by
            rw [hwm, hu_eq]; ring
          omega
        · have h1 : (l'.val + 1) * B + b'.val < D * B :=
            block_lt_DB hl_lt (show b'.val < B by have := b'.isLt; omega)
          omega
        · have hl' : l'.val = D - 1 := by omega
          rw [hl'] at hexp'; exact hexp' hexp1
    rw [← Finset.sum_subset (Finset.subset_univ _)
        (fun u _ hu ↦ by rw [hzero_out u hu, mul_zero]),
      Finset.sum_image (fun c₁ _ c₂ _ h ↦ hprev_inj h)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [immPowABP_pathSum_layer n α k r hk hr (D - 1) (by omega) c (prevV c).isLt,
      hM_apply ⟨D - 1, by omega⟩ c 0]
    have hexp_eq : immPowExp α r (D - 1) = 1 := by
      rcases hexp1 with h1 | hr1
      · exact h1
      · subst hr1; exact immPowExp_one α (D - 1)
    rw [hexp_eq, pow_one, immPowABP_adjMatrix_state_sink n α k r hk hr hexp1 c]
  · have hr2 : 2 ≤ r := by by_contra h; exact hexp1 (Or.inr (by omega))
    have hexp_r : immPowExp α r (D - 1) = r :=
      immPowExp_eq_of_ne_one fun h ↦ hexp1 (Or.inl h)
    let prevM : Fin n → Fin (P.numInner + 2) := fun c ↦
      ⟨(D - 1) * B + n + (r - 2) * (n * n) + c.val * n + 0, by
        have h1 : (D - 1) * B + (n + (r - 2) * (n * n) + c.val * n + (0 : Fin n).val) < D * B :=
          block_lt_DB (show D - 1 < D by omega)
            (mid_off_lt (n := n) (r := r) (s := r - 2) (by omega) c 0)
        simp only [Fin.val_zero] at h1; omega⟩
    have hprevM_inj : Function.Injective prevM := fun c₁ c₂ h ↦ by
      have hv := congrArg Fin.val h; simp only [prevM] at hv
      exact Fin.ext (by nlinarith only [hv, hn_pos])
    have hzero_out : ∀ u : Fin (P.numInner + 2),
        u ∉ Finset.univ.image prevM → P.adjMatrix u sink = 0 := fun u hu ↦ by
      rw [MultiRABP.adjMatrix_apply]
      cases he : P.edge u sink with
      | none => rfl
      | some y =>
        exfalso
        obtain ⟨l', a', b', rfl, hcases⟩ := immPowABP_edge_eq_some K n α k r hk hr he
        simp only [← hD_def, ← hB_def] at hcases
        rcases hcases with ⟨_, hexp', ⟨hl_lt, hwm⟩ | ⟨hl_eq, _, _⟩⟩ | ⟨_, _, hwm⟩ |
          ⟨_, s', _, hu_eq, ⟨hs1, hwm⟩ | ⟨_, hl_lt, hwm⟩ | ⟨hs_last, hl_eq, _, rfl⟩⟩
        · have h1 : (l'.val + 1) * B + b'.val < D * B :=
            block_lt_DB hl_lt (show b'.val < B by have := b'.isLt; omega)
          omega
        · have hl' : l'.val = D - 1 := by omega
          rw [hl'] at hexp'; exact hexp1 hexp'
        · have h1 : l'.val * B + (n + 0 * (n * n) + a'.val * n + b'.val) < D * B :=
            block_lt_DB l'.isLt (mid_off_lt (n := n) (r := r) (s := 0) (by omega) a' b')
          omega
        · have h1 : l'.val * B + (n + (s' + 1) * (n * n) + a'.val * n + b'.val) < D * B :=
            block_lt_DB l'.isLt (mid_off_lt hs1 a' b')
          have hwm' : sink.val =
              l'.val * B + (n + (s' + 1) * (n * n) + a'.val * n + b'.val) := by
            rw [hwm, hu_eq]; ring
          omega
        · have h1 : (l'.val + 1) * B + b'.val < D * B :=
            block_lt_DB hl_lt (show b'.val < B by have := b'.isLt; omega)
          omega
        · apply hu
          exact Finset.mem_image.mpr ⟨a', Finset.mem_univ _, Fin.ext (by
            simp only [prevM, hu_eq, Fin.val_zero, show l'.val = D - 1 by omega,
              show s' = r - 2 by omega])⟩
    rw [← Finset.sum_subset (Finset.subset_univ _)
        (fun u _ hu ↦ by rw [hzero_out u hu, mul_zero]),
      Finset.sum_image (fun c₁ _ c₂ _ h ↦ hprevM_inj h)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hu0_lt : (D - 1) * B + c.val < P.numInner + 2 := by
      have h1 : (D - 1) * B + c.val < D * B :=
        block_lt_DB (show D - 1 < D by omega) (show c.val < B by have := c.isLt; omega)
      omega
    have hmid_val := immPowABP_pathSum_mid (K := K) n α k r hk hr ⟨D - 1, by omega⟩ hexp1
      (r - 2) (by omega) c 0 (prevM c).isLt hu0_lt
    have hrsub : r - 2 + 1 = r - 1 := by omega
    have hprev_eq : P.pathSum (prevM c) =
        P.pathSum ⟨(D - 1) * B + c.val, hu0_lt⟩ *
          (X (⟨D - 1, by omega⟩, c, 0) : MvPolynomial _ K) ^ (r - 1) := by
      simpa [prevM, hrsub] using hmid_val
    rw [hprev_eq, immPowABP_pathSum_layer n α k r hk hr (D - 1) (by omega) c hu0_lt,
      hM_apply ⟨D - 1, by omega⟩ c 0, hexp_r, mul_assoc,
      immPowABP_adjMatrix_mid_sink n α k r hk hr hexp1 c, ← pow_succ,
      show r - 1 + 1 = r by omega]

end Theorem16

end Papers.toc_v014a016
