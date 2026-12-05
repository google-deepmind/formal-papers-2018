module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K Ayad, Giulia Bernardini,
   Roberto Grossi, Costas S. Iliopoulos, Nadia Pisanti, Solon P. Pissis, Giovanna Rosone,
   "Longest Property-Preserved Common Factor", arXiv:1810.02099,
   https://arxiv.org/abs/1810.02099. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_02099.WordRAM.Primitives
public import Papers.arxiv_1810_02099.WordRAM.DC3Math

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DC3 Base Case and Downward Reduction Step on the Word RAM

Implements the two downward components of Kärkkäinen–Sanders DC3 suffix array construction in
`Memory.Prog` with zero local work (`Realizes .exact ... (fun _ _ => 0)`):

1. `dc3BaseProg`: direct suffix array construction for short positive-integer strings (`n ≤ 3`).
2. `dc3DownStepProg`: for `4 ≤ n`, generates the `dc3M n` sample positions (`p % 3 ≠ 0`, plus
   dummy `n` when `n % 3 = 1`), radix-sorts their length-3 triples in 3 stable passes of
   `countingSortOffsetProg`, and writes the `1`-based lexicographic triple names into the reduced
   string `R[0..dc3M n)`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.CountingSort Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Helper: reading a `List ℕ` from a memory slice -/

/-- Reads the length-`n` list starting at `base` from memory function `mem`. -/
@[expose] def memList (mem : ℕ → ℕ) (base n : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin n => mem (base + i.1))

theorem memList_length (mem : ℕ → ℕ) (base n : ℕ) : (memList mem base n).length = n := by
  simp [memList]

theorem memList_getElem (mem : ℕ → ℕ) (base n : ℕ) {i : ℕ} (hi : i < (memList mem base n).length) :
    (memList mem base n)[i] = mem (base + i) := by
  simp [memList]

theorem dc3At_memList (mem : ℕ → ℕ) (base n p : ℕ) :
    dc3At (memList mem base n) p = if p < n then mem (base + p) else 0 := by
  by_cases h : p < n
  · rw [ite_eq_left h, dc3At_of_lt (by rw [memList_length]; exact h)]
    exact memList_getElem mem base n (by simpa [memList_length] using h)
  · rw [ite_eq_right h, dc3At_eq_zero_of_ge _ (by rw [memList_length]; omega)]

/-! ## Base Case (`n ≤ 3`): `dc3BaseProg` -/

/-- Computes the suffix array of `sBase[0..n)` into `saBase[0..n)` for `n ≤ 3`. -/
def dc3BaseProg (d : ℕ × ℕ × ℕ) : Memory.Prog Unit := do
  let sBase := d.1
  let n := d.2.1
  let saBase := d.2.2
  if n = 0 then
    pure ()
  else if n = 1 then do
    Memory.write saBase 0
    pure ()
  else if n = 2 then do
    let a ← Memory.read sBase
    let b ← Memory.read (sBase + 1)
    if a < b then do
      Memory.write saBase 0
      Memory.write (saBase + 1) 1
      pure ()
    else do
      Memory.write saBase 1
      Memory.write (saBase + 1) 0
      pure ()
  else do
    let a ← Memory.read sBase
    let b ← Memory.read (sBase + 1)
    let c ← Memory.read (sBase + 2)
    let lt01 := if a < b then 1 else if a = b then (if b < c then 1 else 0) else 0
    let lt12 := if b < c then 1 else 0
    let lt02 := if a < c then 1 else 0
    if lt01 = 1 then
      if lt12 = 1 then do
        Memory.write saBase 0
        Memory.write (saBase + 1) 1
        Memory.write (saBase + 2) 2
        pure ()
      else if lt02 = 1 then do
        Memory.write saBase 0
        Memory.write (saBase + 1) 2
        Memory.write (saBase + 2) 1
        pure ()
      else do
        Memory.write saBase 2
        Memory.write (saBase + 1) 0
        Memory.write (saBase + 2) 1
        pure ()
    else
      if lt02 = 1 then do
        Memory.write saBase 1
        Memory.write (saBase + 1) 0
        Memory.write (saBase + 2) 2
        pure ()
      else if lt12 = 1 then do
        Memory.write saBase 1
        Memory.write (saBase + 1) 2
        Memory.write (saBase + 2) 0
        pure ()
      else do
        Memory.write saBase 2
        Memory.write (saBase + 1) 1
        Memory.write (saBase + 2) 0
        pure ()

private theorem list_lt_pair (a b : ℕ) : [a, b] < [b] ↔ a < b := by
  constructor
  · intro h
    cases h with
    | rel hlt => exact hlt
    | cons h2 => cases h2
  · intro h; exact List.Lex.rel h

private theorem list_lt_pair_rev (a b : ℕ) : [b] < [a, b] ↔ b ≤ a := by
  constructor
  · intro h
    cases h with
    | rel hlt => exact le_of_lt hlt
    | cons _ => exact le_rfl
  · intro h
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact List.Lex.cons List.Lex.nil
    · exact List.Lex.rel hlt

private theorem list_lt_3_01 (a b c : ℕ) : [a, b, c] < [b, c] ↔ a < b ∨ (a = b ∧ b < c) := by
  constructor
  · intro h
    cases h with
    | rel hlt => exact Or.inl hlt
    | cons h2 =>
      cases h2 with
      | rel hlt => exact Or.inr ⟨rfl, hlt⟩
      | cons h3 => cases h3
  · intro h
    rcases h with hlt | ⟨rfl, hlt⟩
    · exact List.Lex.rel hlt
    · exact List.Lex.cons (List.Lex.rel hlt)

private theorem list_lt_3_10 (a b c : ℕ) : [b, c] < [a, b, c] ↔ b < a ∨ (b = a ∧ c ≤ b) := by
  constructor
  · intro h
    cases h with
    | rel hlt => exact Or.inl hlt
    | cons h2 =>
      cases h2 with
      | rel hlt => exact Or.inr ⟨rfl, le_of_lt hlt⟩
      | cons _ => exact Or.inr ⟨rfl, le_rfl⟩
  · intro h
    rcases h with hlt | ⟨rfl, hle⟩
    · exact List.Lex.rel hlt
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact List.Lex.cons (List.Lex.cons List.Lex.nil)
      · exact List.Lex.cons (List.Lex.rel hlt)

private theorem list_lt_3_02 (a b c : ℕ) : [a, b, c] < [c] ↔ a < c := by
  constructor
  · intro h
    cases h with
    | rel hlt => exact hlt
    | cons h2 => cases h2
  · intro h; exact List.Lex.rel h

private theorem list_lt_3_20 (a b c : ℕ) : [c] < [a, b, c] ↔ c ≤ a := by
  constructor
  · intro h
    cases h with
    | rel hlt => exact le_of_lt hlt
    | cons _ => exact le_rfl
  · intro h
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact List.Lex.cons List.Lex.nil
    · exact List.Lex.rel hlt

/-- Complete specification of `dc3BaseProg` for `n ≤ 3`. -/
theorem dc3BaseProg_spec {sBase n saBase : ℕ} {s : Memory.State}
    (hn : n ≤ 3) (hdisj : sBase + n ≤ saBase ∨ saBase + n ≤ sBase) :
    let prog := dc3BaseProg (sBase, n, saBase)
    let s' := (Memory.spec 0).clientState s prog
    IsSuffixArray (memList s.mem sBase n) (memList s'.mem saBase n) ∧
    (∀ addr, (addr < saBase ∨ saBase + n ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 6 := by
  dsimp only; unfold dc3BaseProg; dsimp only
  have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl
  · simp only [↓reduceIte, memoryCost_pure]
    refine ⟨⟨by simp [memList], by simp [memList]⟩, fun _ _ => rfl, rfl, by omega⟩
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    have hs1 : (Memory.spec 0).clientState s (do Memory.write saBase 0; pure ()) =
        ⟨Function.update s.mem saBase 0, s.frontier⟩ := by
      simp [StateTransitionSpec.clientState, client_simps]
    rw [hs1]
    refine ⟨?_, fun addr haddr => Function.update_of_ne (by omega) _ _, rfl, ?_⟩
    · apply isSuffixArray_of_strictMono (by simp [memList])
      · intro r hr; simp only [memList_length] at hr
        obtain rfl : r = 0 := by omega
        simp [memList]
      · intro r₁ r₂ h1 h2; simp only [memList_length] at h2; omega
    · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    set a := s.mem sBase; set b := s.mem (sBase + 1)
    have hS : memList s.mem sBase 2 = [a, b] := by
      simp [memList, List.ofFn_succ, a, b]
    by_cases hab : a < b
    · have hs2 : (Memory.spec 0).clientState s (do
          let a_1 ← Memory.read sBase; let b_1 ← Memory.read (sBase + 1)
          if a_1 < b_1 then do Memory.write saBase 0; Memory.write (saBase + 1) 1; pure ()
          else do Memory.write saBase 1; Memory.write (saBase + 1) 0; pure ()) =
          ⟨Function.update (Function.update s.mem saBase 0) (saBase + 1) 1, s.frontier⟩ := by
        simp [StateTransitionSpec.clientState, client_simps, a, b, hab]
      rw [hs2]
      refine ⟨?_, fun addr haddr => by
          dsimp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
        rfl, ?_⟩
      · apply isSuffixArray_of_strictMono (by simp [memList])
        · intro r hr; simp only [memList_length] at hr
          have hr' : r = 0 ∨ r = 1 := by omega
          rcases hr' with rfl | rfl <;> simp [memList]
        · intro r₁ r₂ h1 h2; simp only [memList_length] at h2
          obtain rfl : r₁ = 0 := by omega
          obtain rfl : r₂ = 1 := by omega
          simp only [hS]
          simp [memList, list_lt_pair, hab]
      · refine (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
          memoryCost_ite_le
            (memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
              (memoryCost_pure _ _).le)
            (memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
              (memoryCost_pure _ _).le)).trans (by omega)
    · have hs2 : (Memory.spec 0).clientState s (do
          let a_1 ← Memory.read sBase; let b_1 ← Memory.read (sBase + 1)
          if a_1 < b_1 then do Memory.write saBase 0; Memory.write (saBase + 1) 1; pure ()
          else do Memory.write saBase 1; Memory.write (saBase + 1) 0; pure ()) =
          ⟨Function.update (Function.update s.mem saBase 1) (saBase + 1) 0, s.frontier⟩ := by
        simp [StateTransitionSpec.clientState, client_simps, a, b, hab]
      rw [hs2]
      refine ⟨?_, fun addr haddr => by
          dsimp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
        rfl, ?_⟩
      · apply isSuffixArray_of_strictMono (by simp [memList])
        · intro r hr; simp only [memList_length] at hr
          have hr' : r = 0 ∨ r = 1 := by omega
          rcases hr' with rfl | rfl <;> simp [memList]
        · intro r₁ r₂ h1 h2; simp only [memList_length] at h2
          obtain rfl : r₁ = 0 := by omega
          obtain rfl : r₂ = 1 := by omega
          simp only [hS]
          simp [memList, list_lt_pair_rev]; omega
      · refine (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
          memoryCost_ite_le
            (memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
              (memoryCost_pure _ _).le)
            (memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
              (memoryCost_pure _ _).le)).trans (by omega)
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    set a := s.mem sBase; set b := s.mem (sBase + 1); set c := s.mem (sBase + 2)
    have hS : memList s.mem sBase 3 = [a, b, c] := by
      simp [memList, List.ofFn_succ, a, b, c]
    have hcheck3 : ∀ u v w : ℕ, u < 3 → v < 3 → w < 3 →
        [a, b, c].drop u < [a, b, c].drop v → [a, b, c].drop v < [a, b, c].drop w →
        let m' := Function.update (Function.update (Function.update s.mem saBase u)
          (saBase + 1) v) (saBase + 2) w
        IsSuffixArray (memList s.mem sBase 3) (memList m' saBase 3) ∧
        (∀ addr, (addr < saBase ∨ saBase + 3 ≤ addr) → m' addr = s.mem addr) := by
      intro u v w hu hv hw huv hvw
      have huw : [a, b, c].drop u < [a, b, c].drop w := lt_trans huv hvw
      refine ⟨?_, fun addr haddr => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]⟩
      apply isSuffixArray_of_strictMono (by simp [memList])
      · intro r hr; simp only [memList_length] at hr
        have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hr' with rfl | rfl | rfl <;> simp [memList, hu, hv, hw]
      · intro r₁ r₂ h1 h2; simp only [memList_length] at h2; simp only [hS]
        have hr' : (r₁ = 0 ∧ r₂ = 1) ∨ (r₁ = 0 ∧ r₂ = 2) ∨ (r₁ = 1 ∧ r₂ = 2) := by omega
        rcases hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [memList, huv, huw, hvw]
    have hcost3 : ∀ u v w : ℕ, memoryCost (do
        Memory.write saBase u
        Memory.write (saBase + 1) v
        Memory.write (saBase + 2) w
        pure ()) s ≤ 3 := fun u v w => by
      rw [memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
    have hmc : memoryCost (do
        let a_1 ← Memory.read sBase
        let b_1 ← Memory.read (sBase + 1)
        let c_1 ← Memory.read (sBase + 2)
        let lt01 := if a_1 < b_1 then 1 else if a_1 = b_1 then if b_1 < c_1 then 1 else 0 else 0
        let lt12 := if b_1 < c_1 then 1 else 0
        let lt02 := if a_1 < c_1 then 1 else 0
        if lt01 = 1 then
          if lt12 = 1 then do
            Memory.write saBase 0; Memory.write (saBase + 1) 1; Memory.write (saBase + 2) 2; pure ()
          else if lt02 = 1 then do
            Memory.write saBase 0; Memory.write (saBase + 1) 2; Memory.write (saBase + 2) 1; pure ()
          else do
            Memory.write saBase 2; Memory.write (saBase + 1) 0; Memory.write (saBase + 2) 1; pure ()
        else if lt02 = 1 then do
          Memory.write saBase 1; Memory.write (saBase + 1) 0; Memory.write (saBase + 2) 2; pure ()
        else if lt12 = 1 then do
          Memory.write saBase 1; Memory.write (saBase + 1) 2; Memory.write (saBase + 2) 0; pure ()
        else do
          Memory.write saBase 2; Memory.write (saBase + 1) 1; Memory.write (saBase + 2) 0; pure ())
        s ≤ 6 := by
      refine (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
        memoryCost_read_bind_le fun _ _ => memoryCost_ite_le
          (memoryCost_ite_le (hcost3 0 1 2) (memoryCost_ite_le (hcost3 0 2 1) (hcost3 2 0 1)))
          (memoryCost_ite_le (hcost3 1 0 2) (memoryCost_ite_le (hcost3 1 2 0) (hcost3 2 1 0))))
        |>.trans (by omega)
    set lt01 := if a < b then 1 else if a = b then if b < c then 1 else 0 else 0
    set lt12 := if b < c then 1 else 0
    set lt02 := if a < c then 1 else 0
    have h01_iff : lt01 = 1 ↔ a < b ∨ (a = b ∧ b < c) := by
      dsimp only [lt01]
      by_cases h1 : a < b <;> by_cases h2 : a = b <;> by_cases h3 : b < c <;>
        simp [h1, h2, h3]
    have h12_iff : lt12 = 1 ↔ b < c := by
      dsimp only [lt12]; by_cases h : b < c <;> simp [h]
    have h02_iff : lt02 = 1 ↔ a < c := by
      dsimp only [lt02]; by_cases h : a < c <;> simp [h]
    have hst_eval : ∀ u v w, (Memory.spec 0).clientState s (do
        Memory.write saBase u; Memory.write (saBase + 1) v; Memory.write (saBase + 2) w; pure ()) =
        ⟨Function.update (Function.update (Function.update s.mem saBase u) (saBase + 1) v)
          (saBase + 2) w, s.frontier⟩ := fun u v w => by
      simp [StateTransitionSpec.clientState, client_simps]
    have hpeel : (Memory.spec 0).clientState s (do
        let a_1 ← Memory.read sBase; let b_1 ← Memory.read (sBase + 1)
        let c_1 ← Memory.read (sBase + 2)
        let lt01' := if a_1 < b_1 then 1 else if a_1 = b_1 then if b_1 < c_1 then 1 else 0 else 0
        let lt12' := if b_1 < c_1 then 1 else 0
        let lt02' := if a_1 < c_1 then 1 else 0
        if lt01' = 1 then
          if lt12' = 1 then do
            Memory.write saBase 0; Memory.write (saBase + 1) 1; Memory.write (saBase + 2) 2; pure ()
          else if lt02' = 1 then do
            Memory.write saBase 0; Memory.write (saBase + 1) 2; Memory.write (saBase + 2) 1; pure ()
          else do
            Memory.write saBase 2; Memory.write (saBase + 1) 0; Memory.write (saBase + 2) 1; pure ()
        else if lt02' = 1 then do
          Memory.write saBase 1; Memory.write (saBase + 1) 0; Memory.write (saBase + 2) 2; pure ()
        else if lt12' = 1 then do
          Memory.write saBase 1; Memory.write (saBase + 1) 2; Memory.write (saBase + 2) 0; pure ()
        else do
          Memory.write saBase 2; Memory.write (saBase + 1) 1
          Memory.write (saBase + 2) 0; pure ()) =
        (Memory.spec 0).clientState s (
          if lt01 = 1 then
            if lt12 = 1 then do
              Memory.write saBase 0; Memory.write (saBase + 1) 1
              Memory.write (saBase + 2) 2; pure ()
            else if lt02 = 1 then do
              Memory.write saBase 0; Memory.write (saBase + 1) 2
              Memory.write (saBase + 2) 1; pure ()
            else do
              Memory.write saBase 2; Memory.write (saBase + 1) 0
              Memory.write (saBase + 2) 1; pure ()
          else if lt02 = 1 then do
            Memory.write saBase 1; Memory.write (saBase + 1) 0; Memory.write (saBase + 2) 2; pure ()
          else if lt12 = 1 then do
            Memory.write saBase 1; Memory.write (saBase + 1) 2; Memory.write (saBase + 2) 0; pure ()
          else do
            Memory.write saBase 2; Memory.write (saBase + 1) 1
            Memory.write (saBase + 2) 0; pure ()) := by
      rw [clientState_bind_read, clientState_bind_read, clientState_bind_read]
    rw [hpeel]
    by_cases h01 : lt01 = 1
    · rw [ite_eq_left h01]
      by_cases h12 : lt12 = 1
      · rw [ite_eq_left h12, hst_eval]
        have hc := hcheck3 0 1 2 (by omega) (by omega) (by omega)
          ((list_lt_3_01 a b c).mpr (h01_iff.mp h01)) ((list_lt_pair b c).mpr (h12_iff.mp h12))
        exact ⟨hc.1, hc.2, rfl, hmc⟩
      · rw [ite_eq_right h12]
        by_cases h02 : lt02 = 1
        · rw [ite_eq_left h02, hst_eval]
          have hc := hcheck3 0 2 1 (by omega) (by omega) (by omega)
            ((list_lt_3_02 a b c).mpr (h02_iff.mp h02))
            ((list_lt_pair_rev b c).mpr (by have := mt h12_iff.mpr h12; omega))
          exact ⟨hc.1, hc.2, rfl, hmc⟩
        · rw [ite_eq_right h02, hst_eval]
          have hc := hcheck3 2 0 1 (by omega) (by omega) (by omega)
            ((list_lt_3_20 a b c).mpr (by have := mt h02_iff.mpr h02; omega))
            ((list_lt_3_01 a b c).mpr (h01_iff.mp h01))
          exact ⟨hc.1, hc.2, rfl, hmc⟩
    · rw [ite_eq_right h01]
      by_cases h02 : lt02 = 1
      · rw [ite_eq_left h02, hst_eval]
        have hc := hcheck3 1 0 2 (by omega) (by omega) (by omega)
          ((list_lt_3_10 a b c).mpr (by have := mt h01_iff.mpr h01; omega))
          ((list_lt_3_02 a b c).mpr (h02_iff.mp h02))
        exact ⟨hc.1, hc.2, rfl, hmc⟩
      · rw [ite_eq_right h02]
        by_cases h12 : lt12 = 1
        · rw [ite_eq_left h12, hst_eval]
          have hc := hcheck3 1 2 0 (by omega) (by omega) (by omega)
            ((list_lt_pair b c).mpr (h12_iff.mp h12))
            ((list_lt_3_20 a b c).mpr (by have := mt h02_iff.mpr h02; omega))
          exact ⟨hc.1, hc.2, rfl, hmc⟩
        · rw [ite_eq_right h12, hst_eval]
          have hc := hcheck3 2 1 0 (by omega) (by omega) (by omega)
            ((list_lt_pair_rev b c).mpr (by have := mt h12_iff.mpr h12; omega))
            ((list_lt_3_10 a b c).mpr (by have := mt h01_iff.mpr h01; omega))
          exact ⟨hc.1, hc.2, rfl, hmc⟩

/-- Exact Word-RAM realization of `dc3BaseProg` with zero local work. -/
theorem dc3BaseProg_realizes :
    Realizes .exact dc3BaseProg (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ =>
        d.2.1 ≤ 3 ∧ Fits w (d.1 + d.2.1) ∧ Fits w (d.2.2 + d.2.1) ∧ Fits w 3)
      (fun _ _ => 0) := by
  unfold dc3BaseProg; realize
  all_goals
    obtain ⟨hn, hfs, hfsa, hf3⟩ := h
    first
    | exact hfs.of_le (by omega)
    | exact hfsa.of_le (by omega)

/-- Admissibility of `dc3BaseProg`. -/
theorem validHistory_dc3BaseProg {w sBase n saBase : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hn : n ≤ 3)
    (hs : sBase + n ≤ s.frontier) (hsa : saBase + n ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (dc3BaseProg (sBase, n, saBase))) := by
  unfold dc3BaseProg; dsimp only
  refine validHistory_ite (fun _ => validHistory_pure _ _ _) fun h0 => ?_
  refine validHistory_ite (fun h1 => validHistory_write_bind (by omega) (fits_zero w)
    (validHistory_pure _ _ _)) fun h1 => ?_
  refine validHistory_ite (fun h2 => ?_) fun h2 => ?_
  · refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
    have hf1 : Fits w 1 := hwf.frontier_fits.of_le (by omega)
    exact validHistory_ite
      (fun _ => validHistory_write_bind (by omega) (fits_zero w)
        (validHistory_write_bind (by dsimp only; omega) hf1 (validHistory_pure _ _ _)))
      (fun _ => validHistory_write_bind (by omega) hf1
        (validHistory_write_bind (by dsimp only; omega) (fits_zero w) (validHistory_pure _ _ _)))
  · have hn3 : n = 3 := by omega
    have hf1 : Fits w 1 := hwf.frontier_fits.of_le (by omega)
    have hf2 : Fits w 2 := hwf.frontier_fits.of_le (by omega)
    have hw3 : ∀ u v z : ℕ, u < 3 → v < 3 → z < 3 →
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (do
          Memory.write saBase u
          Memory.write (saBase + 1) v
          Memory.write (saBase + 2) z
          pure ())) := fun u v z hu hv hz =>
      validHistory_write_bind (by omega) (hwf.frontier_fits.of_le (by omega))
        (validHistory_write_bind (by dsimp only; omega) (hwf.frontier_fits.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) (hwf.frontier_fits.of_le (by omega))
            (validHistory_pure _ _ _)))
    refine validHistory_read_bind (by omega)
      (validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_))
    exact validHistory_ite
      (fun _ => validHistory_ite (fun _ => hw3 0 1 2 (by omega) (by omega) (by omega))
        (fun _ => validHistory_ite (fun _ => hw3 0 2 1 (by omega) (by omega) (by omega))
          (fun _ => hw3 2 0 1 (by omega) (by omega) (by omega))))
      (fun _ => validHistory_ite (fun _ => hw3 1 0 2 (by omega) (by omega) (by omega))
        (fun _ => validHistory_ite (fun _ => hw3 1 2 0 (by omega) (by omega) (by omega))
          (fun _ => hw3 2 1 0 (by omega) (by omega) (by omega))))

/-! ## Downward Reduction Step (`4 ≤ n`): `dc3DownStepProg` -/

/-- Arguments for `dc3DownStepProg`: reduces `sBase[0..n)` (`4 ≤ n`, alphabet `< curK`) into
`rBase[0..dc3M n)` using scratch buffers `bufA[0..n)`, `bufB[0..n)`, and `cntBase[0..curK)`. -/
structure DC3DownArgs where
  /-- Base address of current string `S[0..n)`. -/
  sBase : ℕ
  /-- Length `n ≥ 4` of `S`. -/
  n : ℕ
  /-- Strict upper bound on characters of `S` (`∀ i < n, 1 ≤ S[i] < curK`). -/
  curK : ℕ
  /-- Output base address for the reduced string `R[0..dc3M n)`. -/
  rBase : ℕ
  /-- Scratch buffer A of length `≥ dc3M n`. -/
  bufA : ℕ
  /-- Scratch buffer B of length `≥ dc3M n`. -/
  bufB : ℕ
  /-- Bucket array of length `≥ curK`. -/
  cntBase : ℕ

/-- Tuple encoding of `DC3DownArgs` for `WordEncoding`. -/
@[expose] def DC3DownArgs.equiv : DC3DownArgs ≃ ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ where
  toFun a := (a.sBase, a.n, a.curK, a.rBase, a.bufA, a.bufB, a.cntBase)
  invFun := fun (sBase, n, curK, rBase, bufA, bufB, cntBase) =>
    ⟨sBase, n, curK, rBase, bufA, bufB, cntBase⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding DC3DownArgs := .ofEquiv DC3DownArgs.equiv

/-- Disjointness and input-range preconditions for `dc3DownStepProg`. -/
structure DC3DownValid (a : DC3DownArgs) (mem : ℕ → ℕ) : Prop where
  /-- Current string has length at least `4`. -/
  n_ge : 4 ≤ a.n
  /-- Every character of `S` is positive. -/
  all_pos : ∀ i < a.n, 1 ≤ mem (a.sBase + i)
  /-- Every character of `S` is strictly below `a.curK`. -/
  char_lt : ∀ i < a.n, mem (a.sBase + i) < a.curK
  /-- `S` and `R` are disjoint. -/
  s_r_disj : a.sBase + a.n ≤ a.rBase ∨ a.rBase + dc3M a.n ≤ a.sBase
  /-- `S` and `bufA` are disjoint. -/
  s_a_disj : a.sBase + a.n ≤ a.bufA ∨ a.bufA + dc3M a.n ≤ a.sBase
  /-- `S` and `bufB` are disjoint. -/
  s_b_disj : a.sBase + a.n ≤ a.bufB ∨ a.bufB + dc3M a.n ≤ a.sBase
  /-- `S` and `cnt` are disjoint. -/
  s_c_disj : a.sBase + a.n ≤ a.cntBase ∨ a.cntBase + a.curK ≤ a.sBase
  /-- `R` and `bufA` are disjoint. -/
  r_a_disj : a.rBase + dc3M a.n ≤ a.bufA ∨ a.bufA + dc3M a.n ≤ a.rBase
  /-- `R` and `bufB` are disjoint. -/
  r_b_disj : a.rBase + dc3M a.n ≤ a.bufB ∨ a.bufB + dc3M a.n ≤ a.rBase
  /-- `R` and `cnt` are disjoint. -/
  r_c_disj : a.rBase + dc3M a.n ≤ a.cntBase ∨ a.cntBase + a.curK ≤ a.rBase
  /-- `bufA` and `bufB` are disjoint. -/
  a_b_disj : a.bufA + dc3M a.n ≤ a.bufB ∨ a.bufB + dc3M a.n ≤ a.bufA
  /-- `bufA` and `cnt` are disjoint. -/
  a_c_disj : a.bufA + dc3M a.n ≤ a.cntBase ∨ a.cntBase + a.curK ≤ a.bufA
  /-- `bufB` and `cnt` are disjoint. -/
  b_c_disj : a.bufB + dc3M a.n ≤ a.cntBase ∨ a.cntBase + a.curK ≤ a.bufB

private def dc3GenSampleStep (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let bufA := d.1.1
  let n0 := d.1.2
  let t := d.2
  let p := if t < n0 then 3 * t + 1 else 3 * (t - n0) + 2
  Memory.write (bufA + t) p
  pure (t + 1)

private def dc3ReadChar (d : ℕ × ℕ × ℕ) : Memory.Prog ℕ := do
  if d.2.2 < d.2.1 then Memory.read (d.1 + d.2.2) else pure 0

private def dc3NameStep (d : (DC3DownArgs × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    Memory.Prog (ℕ × ℕ × ℕ × ℕ × ℕ) := do
  let a := d.1.1
  let n0 := d.1.2
  let r := d.2.1
  let curName := d.2.2.1
  let prev0 := d.2.2.2.1
  let prev1 := d.2.2.2.2.1
  let prev2 := d.2.2.2.2.2
  let p ← Memory.read (a.bufB + r)
  let c0 ← dc3ReadChar (a.sBase, a.n, p)
  let c1 ← dc3ReadChar (a.sBase, a.n, p + 1)
  let c2 ← dc3ReadChar (a.sBase, a.n, p + 2)
  let same := if c0 = prev0 then if c1 = prev1 then if c2 = prev2 then 1 else 0 else 0 else 0
  let nextName := if same = 1 then curName else curName + 1
  let idx := if p % 3 = 1 then p / 3 else n0 + p / 3
  Memory.write (a.rBase + idx) nextName
  pure (r + 1, nextName, c0, c1, c2)

/-- Downward DC3 reduction step: radix-sorts all `dc3M a.n` sample triples of `a.sBase[0..a.n)`
and writes their `1`-based lexicographic ranks into `a.rBase[0..dc3M a.n)`. -/
def dc3DownStepProg (a : DC3DownArgs) : Memory.Prog Unit := do
  let n0 := (a.n + 2) / 3
  let m := n0 + a.n / 3
  let _ ← iterate dc3GenSampleStep (a.bufA, n0) m 0
  countingSortOffsetProg ⟨m, a.curK, a.sBase, a.n, 2, a.bufA, a.cntBase, a.bufB⟩
  countingSortOffsetProg ⟨m, a.curK, a.sBase, a.n, 1, a.bufB, a.cntBase, a.bufA⟩
  countingSortOffsetProg ⟨m, a.curK, a.sBase, a.n, 0, a.bufA, a.cntBase, a.bufB⟩
  let p0 ← Memory.read a.bufB
  let c0 ← dc3ReadChar (a.sBase, a.n, p0)
  let c1 ← dc3ReadChar (a.sBase, a.n, p0 + 1)
  let c2 ← dc3ReadChar (a.sBase, a.n, p0 + 2)
  let idx0 := if p0 % 3 = 1 then p0 / 3 else n0 + p0 / 3
  Memory.write (a.rBase + idx0) 1
  let _ ← iterate dc3NameStep (a, n0) (m - 1) (1, 1, c0, c1, c2)
  pure ()

private theorem dc3GenSampleStep_realizes :
    Realizes .exact dc3GenSampleStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let bufA := d.1.1; let n0 := d.1.2; let t := d.2
        Fits w (bufA + t) ∧ Fits w (t + 1) ∧ Fits w 3 ∧
        (t < n0 → Fits w (3 * t + 1)) ∧ (n0 ≤ t → Fits w (3 * (t - n0) + 2)))
      (fun _ _ => 0) := by
  unfold dc3GenSampleStep; realize
  all_goals
    obtain ⟨hfb, hft, hf3, hlt, hge⟩ := h
    first
    | exact hfb.of_le (by omega)
    | exact hft.of_le (by omega)
    | exact hf3.of_le (by omega)
    | exact (hlt hc).of_le (by omega)
    | exact (hge (by omega)).of_le (by omega)
    | omega

private theorem dc3ReadChar_spec (sBase n idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dc3ReadChar (sBase, n, idx)) =
      dc3At (memList s.mem sBase n) idx ∧
    (Memory.spec 0).clientState s (dc3ReadChar (sBase, n, idx)) = s ∧
    memoryCost (dc3ReadChar (sBase, n, idx)) s ≤ 1 := by
  unfold dc3ReadChar; rw [dc3At_memList]; dsimp only
  by_cases h : idx < n
  · simp [h, StateTransitionSpec.clientResult, StateTransitionSpec.clientState, client_simps,
      memoryCost_read]
  · simp [h, StateTransitionSpec.clientResult, StateTransitionSpec.clientState, client_simps,
      memoryCost_pure]

private theorem dc3ReadChar_realizes :
    Realizes .exact dc3ReadChar (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1 + d.2.1))
      (fun _ _ => 0) := by
  unfold dc3ReadChar; realize
  exact h.of_le (by omega)

private theorem validHistory_dc3ReadChar {w sBase n idx : ℕ} {s : Memory.State}
    (hs : sBase + n ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (dc3ReadChar (sBase, n, idx))) := by
  unfold dc3ReadChar; dsimp only
  exact validHistory_ite (fun h => validHistory_read (by omega)) (fun _ => validHistory_pure _ _ _)

private theorem dc3NameStep_realizes :
    Realizes .exact dc3NameStep
      (WordEncoding.encode (α := (DC3DownArgs × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ × ℕ × ℕ))
      (fun w d s =>
        let a := d.1.1; let n0 := d.1.2; let r := d.2.1; let curName := d.2.2.1
        n0 = dc3N0 a.n ∧ 4 ≤ a.n ∧ r < dc3M a.n ∧ curName ≤ r ∧
        s.mem (a.bufB + r) ≤ a.n ∧
        Fits w (a.sBase + a.n + 2) ∧ Fits w (a.bufB + dc3M a.n) ∧ Fits w (a.rBase + dc3M a.n))
      (fun _ _ => 0) := by
  unfold dc3NameStep
  realize [dc3ReadChar_realizes]
  all_goals
    obtain ⟨hn0, hn4, hrm, hcn, hp_le, hfs, hfb, hfr⟩ := h
    have ⟨_, _, _, hm_le, hsum_m, _⟩ := dc3M_bounds hn4
    have hidx_else : d.1.2 + s.mem (d.1.1.bufB + d.2.1) / 3 ≤ dc3M d.1.1.n := by
      rw [hn0]; omega
    have hidx_le : (if s.mem (d.1.1.bufB + d.2.1) % 3 = 1 then s.mem (d.1.1.bufB + d.2.1) / 3
        else d.1.2 + s.mem (d.1.1.bufB + d.2.1) / 3) ≤ dc3M d.1.1.n := by
      split_ifs <;> omega
    first
    | decide
    | exact hfs.of_le (by omega)
    | exact hfb.of_le (by omega)
    | exact hfr.of_le (by omega)

/-- Single stable counting-sort pass helper on an array of sample positions `≤ n`. -/
private theorem dc3_radix_pass_preserves {S : List ℕ} {m off : ℕ}
    {inArr outArr : ℕ → ℕ} {key : ℕ → ℕ}
    (hkey : ∀ i < m, key i = dc3At S (inArr i + off))
    (hout : ∀ i < m, outArr (position key m i) = inArr i)
    (hin_val : ∀ r < m, inArr r ≤ S.length ∧ (inArr r < S.length → inArr r % 3 ≠ 0) ∧
      (inArr r = S.length → S.length % 3 = 1))
    (hin_inj : ∀ r₁ < m, ∀ r₂ < m, inArr r₁ = inArr r₂ → r₁ = r₂)
    {prevLt prevEq : ℕ → ℕ → Prop}
    (hin_mono : ∀ r₁ r₂, r₁ < r₂ → r₂ < m →
      prevLt (inArr r₁) (inArr r₂) ∨ prevEq (inArr r₁) (inArr r₂)) :
    (∀ r < m, outArr r ≤ S.length ∧ (outArr r < S.length → outArr r % 3 ≠ 0) ∧
      (outArr r = S.length → S.length % 3 = 1)) ∧
    (∀ r₁ < m, ∀ r₂ < m, outArr r₁ = outArr r₂ → r₁ = r₂) ∧
    (∀ r₁ r₂, r₁ < r₂ → r₂ < m →
      dc3At S (outArr r₁ + off) < dc3At S (outArr r₂ + off) ∨
        (dc3At S (outArr r₁ + off) = dc3At S (outArr r₂ + off) ∧
          (prevLt (outArr r₁) (outArr r₂) ∨ prevEq (outArr r₁) (outArr r₂)))) := by
  have hbij := position_bijective key m
  refine ⟨fun r hr => ?_, fun r₁ hr₁ r₂ hr₂ heq => ?_, fun r₁ r₂ h12 hr₂ => ?_⟩
  · obtain ⟨i, hi⟩ := hbij.surjective ⟨r, hr⟩
    have hpe : position key m i.1 = r := congrArg Fin.val hi
    rw [← hpe, hout i.1 i.2]; exact hin_val i.1 i.2
  · obtain ⟨i₁, hi₁⟩ := hbij.surjective ⟨r₁, hr₁⟩
    obtain ⟨i₂, hi₂⟩ := hbij.surjective ⟨r₂, hr₂⟩
    have hp1 : position key m i₁.1 = r₁ := congrArg Fin.val hi₁
    have hp2 : position key m i₂.1 = r₂ := congrArg Fin.val hi₂
    rw [← hp1, ← hp2, hout i₁.1 i₁.2, hout i₂.1 i₂.2] at heq
    have hi12 := hin_inj i₁.1 i₁.2 i₂.1 i₂.2 heq
    rw [← hp1, ← hp2, hi12]
  · obtain ⟨i₁, hi₁⟩ := hbij.surjective ⟨r₁, by omega⟩
    obtain ⟨i₂, hi₂⟩ := hbij.surjective ⟨r₂, hr₂⟩
    have hp1 : position key m i₁.1 = r₁ := congrArg Fin.val hi₁
    have hp2 : position key m i₂.1 = r₂ := congrArg Fin.val hi₂
    rw [← hp1, ← hp2, hout i₁.1 i₁.2, hout i₂.1 i₂.2]
    have hpos_lt : position key m i₁.1 < position key m i₂.1 := by omega
    rw [← hkey i₁.1 i₁.2, ← hkey i₂.1 i₂.2]
    rcases lt_trichotomy (key i₁.1) (key i₂.1) with hlt | heq | hgt
    · exact Or.inl hlt
    · right
      refine ⟨heq, hin_mono i₁.1 i₂.1 ?_ i₂.2⟩
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with h | h
      · rw [h] at hpos_lt; omega
      · have := position_lt_same key m h heq.symm; omega
    · exfalso; have := position_lt_key key i₂.2 hgt; omega

private theorem dc3Down_csortValid_ab {a : DC3DownArgs} {s u : Memory.State} {off : ℕ}
    (hv : DC3DownValid a s.mem) (hu : ∀ i < a.n, u.mem (a.sBase + i) = s.mem (a.sBase + i)) :
    CSortValid ⟨dc3M a.n, a.curK, a.sBase, a.n, off, a.bufA, a.cntBase, a.bufB⟩ u.mem := by
  have hK_pos : 0 < a.curK := by
    have := hv.all_pos 0 (by have := hv.n_ge; omega)
    have := hv.char_lt 0 (by have := hv.n_ge; omega); omega
  exact ⟨hv.s_c_disj, hv.s_b_disj, hv.a_c_disj, hv.a_b_disj,
    by dsimp only; rcases hv.b_c_disj with h | h <;> omega,
    fun i _ => csortKey_lt_of_bound hK_pos (fun p hp => by
      dsimp only at hp ⊢; rw [hu p hp]; exact hv.char_lt p hp)⟩

private theorem dc3Down_csortValid_ba {a : DC3DownArgs} {s u : Memory.State} {off : ℕ}
    (hv : DC3DownValid a s.mem) (hu : ∀ i < a.n, u.mem (a.sBase + i) = s.mem (a.sBase + i)) :
    CSortValid ⟨dc3M a.n, a.curK, a.sBase, a.n, off, a.bufB, a.cntBase, a.bufA⟩ u.mem := by
  have hK_pos : 0 < a.curK := by
    have := hv.all_pos 0 (by have := hv.n_ge; omega)
    have := hv.char_lt 0 (by have := hv.n_ge; omega); omega
  exact ⟨hv.s_c_disj, hv.s_a_disj, hv.b_c_disj,
    by dsimp only; rcases hv.a_b_disj with h | h <;> omega,
    by dsimp only; rcases hv.a_c_disj with h | h <;> omega,
    fun i _ => csortKey_lt_of_bound hK_pos (fun p hp => by
      dsimp only at hp ⊢; rw [hu p hp]; exact hv.char_lt p hp)⟩

/-- Complete specification of `dc3DownStepProg`: computes a valid reduced string `R` at
`a.rBase[0..dc3M a.n)` with `AllPos R` and entries `≤ dc3M a.n`, preserving all memory outside
`rBase`, `bufA`, `bufB`, and `cntBase`, in at most `34 * a.n + 9 * a.curK` memory operations. -/
theorem dc3DownStepProg_spec {a : DC3DownArgs} {s : Memory.State} (hv : DC3DownValid a s.mem) :
    let prog := dc3DownStepProg a
    let s' := (Memory.spec 0).clientState s prog
    let S := memList s.mem a.sBase a.n
    let R := memList s'.mem a.rBase (dc3M a.n)
    IsDC3Reduced S R ∧ AllPos R ∧ (∀ t (ht : t < R.length), R[t] ≤ dc3M a.n) ∧
    (∀ addr, (addr < a.rBase ∨ a.rBase + dc3M a.n ≤ addr) →
      (addr < a.bufA ∨ a.bufA + dc3M a.n ≤ addr) →
      (addr < a.bufB ∨ a.bufB + dc3M a.n ≤ addr) →
      (addr < a.cntBase ∨ a.cntBase + a.curK ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 34 * a.n + 9 * a.curK := by
  have hn4 := hv.n_ge
  set n0 := dc3N0 a.n
  set m := dc3M a.n
  have ⟨_, _, hm_pos, hm_le, _, _⟩ := dc3M_bounds hn4
  have hK_pos : 1 < a.curK := by
    have h1 := hv.all_pos 0 (by omega); have h2 := hv.char_lt 0 (by omega); omega
  set S := memList s.mem a.sBase a.n
  -- Step 1: Generate sample positions in `bufA[0..m)`
  set s1 := (Memory.spec 0).clientState s (iterate dc3GenSampleStep (a.bufA, n0) m 0)
  have hs1 : (∀ t < m, s1.mem (a.bufA + t) = dc3Pos a.n t) ∧
      (∀ addr, (addr < a.bufA ∨ a.bufA + m ≤ addr) → s1.mem addr = s.mem addr) ∧
      s1.frontier = s.frontier := by
    have hinv := iterate_invariant_of dc3GenSampleStep (a.bufA, n0)
      (fun rem (t : ℕ) u => t + rem = m ∧
        (∀ j < t, u.mem (a.bufA + j) = dc3Pos a.n j) ∧
        (∀ addr, (addr < a.bufA ∨ a.bufA + m ≤ addr) → u.mem addr = s.mem addr) ∧
        u.frontier = s.frontier)
      (fun rem t u ⟨hsum, hdone, hpres, hfr⟩ => by
        unfold dc3GenSampleStep
        rw [clientResult_bind_write, clientResult_pure, clientState_bind_write, clientState_pure]
        refine ⟨by omega, fun j hj => ?_, fun addr haddr => ?_, hfr⟩
        · dsimp only
          rcases eq_or_ne j t with rfl | hne
          · rw [Function.update_self]; rfl
          · rw [Function.update_of_ne (by omega)]; exact hdone j (by omega)
        · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
      (n := m) (a := 0) (s := s)
      ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
    exact ⟨fun t ht => hinv.2.1 t (by have := hinv.1; omega), hinv.2.2.1, hinv.2.2.2⟩
  have hcost1 : memoryCost (iterate dc3GenSampleStep (a.bufA, n0) m 0) s ≤ m := by
    have := memoryCost_iterate_le_of dc3GenSampleStep 1 (a.bufA, n0) (fun _ _ => by
      unfold dc3GenSampleStep; exact memoryCost_write_bind_le fun _ _ => by simp) m 0 s
    omega
  -- Helper: S is preserved across `s1`, `s2`, `s3`, `s4`
  have hs1_S : ∀ i < a.n, s1.mem (a.sBase + i) = s.mem (a.sBase + i) := fun i hi =>
    hs1.2.1 _ (by rcases hv.s_a_disj with h | h <;> omega)
  have hcs_key_S : ∀ (off : ℕ) (inB outB : ℕ) (u : Memory.State),
      (∀ i < a.n, u.mem (a.sBase + i) = s.mem (a.sBase + i)) →
      ∀ i < m, csortKey ⟨m, a.curK, a.sBase, a.n, off, inB, a.cntBase, outB⟩ u.mem i =
        dc3At S (u.mem (inB + i) + off) := fun off inB outB u hu i _ => by
    rw [dc3At_memList]
    by_cases hlt : u.mem (inB + i) + off < a.n
    · rw [csortKey_of_lt (a := ⟨m, a.curK, a.sBase, a.n, off, inB, a.cntBase, outB⟩) hlt,
        ite_eq_left hlt]; exact hu _ hlt
    · rw [csortKey_of_ge (a := ⟨m, a.curK, a.sBase, a.n, off, inB, a.cntBase, outB⟩)
        (not_lt.mp hlt), ite_eq_right hlt]
  have hS_lt : ∀ p, dc3At S p < a.curK := fun p => by
    rw [dc3At_memList]; split_ifs with hlt
    · exact hv.char_lt p hlt
    · omega
  -- Pass 1: off = 2, `bufA → bufB`
  let cs2 : CSortArgs := ⟨m, a.curK, a.sBase, a.n, 2, a.bufA, a.cntBase, a.bufB⟩
  have hv2 : CSortValid cs2 s1.mem := dc3Down_csortValid_ab hv hs1_S
  set s2 := (Memory.spec 0).clientState s1 (countingSortOffsetProg cs2)
  have hs2 := countingSortOffsetProg_spec hv2
  have hs2_S : ∀ i < a.n, s2.mem (a.sBase + i) = s.mem (a.sBase + i) := fun i hi =>
    (hs2.2.1 _ (by dsimp only [cs2]; rcases hv.s_c_disj with h | h <;> omega)
      (by dsimp only [cs2]; rcases hv.s_b_disj with h | h <;> omega)).trans (hs1_S i hi)
  have hp2 := dc3_radix_pass_preserves (S := S) (m := m) (off := 2)
    (inArr := fun i => s1.mem (a.bufA + i)) (outArr := fun i => s2.mem (a.bufB + i))
    (key := csortKey cs2 s1.mem) (hcs_key_S 2 a.bufA a.bufB s1 hs1_S) hs2.1
    (fun r hr => by
      rw [hs1.1 r hr, memList_length]
      refine ⟨dc3Pos_le_n hr, fun _ => dc3Pos_mod_ne_zero,
        fun heq => (dc3Pos_eq_n_iff hr).mp heq |>.1⟩)
    (fun r₁ hr₁ r₂ hr₂ heq => by
      rw [hs1.1 r₁ hr₁, hs1.1 r₂ hr₂] at heq; exact dc3Pos_injective hr₁ hr₂ heq)
    (prevLt := fun _ _ => False) (prevEq := fun _ _ => True) (fun _ _ _ _ => Or.inr trivial)
  -- Pass 2: off = 1, `bufB → bufA`
  let cs1 : CSortArgs := ⟨m, a.curK, a.sBase, a.n, 1, a.bufB, a.cntBase, a.bufA⟩
  have hv1 : CSortValid cs1 s2.mem := dc3Down_csortValid_ba hv hs2_S
  set s3 := (Memory.spec 0).clientState s2 (countingSortOffsetProg cs1)
  have hs3 := countingSortOffsetProg_spec hv1
  have hs3_S : ∀ i < a.n, s3.mem (a.sBase + i) = s.mem (a.sBase + i) := fun i hi =>
    (hs3.2.1 _ (by dsimp only [cs1]; rcases hv.s_c_disj with h | h <;> omega)
      (by dsimp only [cs1]; rcases hv.s_a_disj with h | h <;> omega)).trans (hs2_S i hi)
  have hp1 := dc3_radix_pass_preserves (S := S) (m := m) (off := 1)
    (inArr := fun i => s2.mem (a.bufB + i)) (outArr := fun i => s3.mem (a.bufA + i))
    (key := csortKey cs1 s2.mem) (hcs_key_S 1 a.bufB a.bufA s2 hs2_S) hs3.1
    hp2.1 hp2.2.1
    (prevLt := fun p₁ p₂ => dc3At S (p₁ + 2) < dc3At S (p₂ + 2))
    (prevEq := fun p₁ p₂ => dc3At S (p₁ + 2) = dc3At S (p₂ + 2))
    (fun r₁ r₂ h12 hr₂ => by
      rcases hp2.2.2 r₁ r₂ h12 hr₂ with hlt | ⟨heq, _⟩
      · exact Or.inl hlt
      · exact Or.inr heq)
  -- Pass 3: off = 0, `bufA → bufB`
  let cs0 : CSortArgs := ⟨m, a.curK, a.sBase, a.n, 0, a.bufA, a.cntBase, a.bufB⟩
  have hv0 : CSortValid cs0 s3.mem :=
    ⟨hv.s_c_disj, hv.s_b_disj, hv.a_c_disj, hv.a_b_disj,
      by dsimp only [cs0]; rcases hv.b_c_disj with h | h <;> omega,
      fun i hi => by rw [hcs_key_S 0 a.bufA a.bufB s3 hs3_S i hi]; exact hS_lt _⟩
  set s4 := (Memory.spec 0).clientState s3 (countingSortOffsetProg cs0)
  have hs4 := countingSortOffsetProg_spec hv0
  have hs4_S : ∀ i < a.n, s4.mem (a.sBase + i) = s.mem (a.sBase + i) := fun i hi =>
    (hs4.2.1 _ (by dsimp only [cs0]; rcases hv.s_c_disj with h | h <;> omega)
      (by dsimp only [cs0]; rcases hv.s_b_disj with h | h <;> omega)).trans (hs3_S i hi)
  have hp0 := dc3_radix_pass_preserves (S := S) (m := m) (off := 0)
    (inArr := fun i => s3.mem (a.bufA + i)) (outArr := fun i => s4.mem (a.bufB + i))
    (key := csortKey cs0 s3.mem) (hcs_key_S 0 a.bufA a.bufB s3 hs3_S) hs4.1
    hp1.1 hp1.2.1
    (prevLt := fun p₁ p₂ => dc3At S (p₁ + 1) < dc3At S (p₂ + 1) ∨
      (dc3At S (p₁ + 1) = dc3At S (p₂ + 1) ∧ dc3At S (p₁ + 2) < dc3At S (p₂ + 2)))
    (prevEq := fun p₁ p₂ => dc3At S (p₁ + 1) = dc3At S (p₂ + 1) ∧
      dc3At S (p₁ + 2) = dc3At S (p₂ + 2))
    (fun r₁ r₂ h12 hr₂ => by
      rcases hp1.2.2 r₁ r₂ h12 hr₂ with hlt | ⟨heq, hrest⟩
      · exact Or.inl (Or.inl hlt)
      · rcases hrest with hlt2 | heq2
        · exact Or.inl (Or.inr ⟨heq, hlt2⟩)
        · exact Or.inr ⟨heq, heq2⟩)
  -- `sorted r := dc3Idx a.n (s4.mem (a.bufB + r))` is a triple-sorted bijection of `0..m-1`
  set sorted : ℕ → ℕ := fun r => dc3Idx a.n (s4.mem (a.bufB + r))
  have hsorted_pos : ∀ r < m, sorted r < m ∧ dc3Pos a.n (sorted r) = s4.mem (a.bufB + r) := by
    intro r hr
    obtain ⟨hle, hmod, hmod1⟩ := hp0.1 r hr
    rw [memList_length] at hle hmod hmod1
    have hmod' : s4.mem (a.bufB + r) % 3 ≠ 0 := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hmod hlt
      · have := hmod1 heq; omega
    exact dc3Pos_dc3Idx hle hmod' hmod1
  have hsorted_inj : ∀ r₁ < m, ∀ r₂ < m, sorted r₁ = sorted r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := (hsorted_pos r₁ hr₁).2
    have h2 := (hsorted_pos r₂ hr₂).2
    rw [heq] at h1
    exact hp0.2.1 r₁ hr₁ r₂ hr₂ (h1.symm.trans h2)
  have hsorted_mono : ∀ r₁ r₂, r₁ < r₂ → r₂ < m →
      dc3TripleLt S (dc3Pos S.length (sorted r₁)) (dc3Pos S.length (sorted r₂)) ∨
        dc3TripleEq S (dc3Pos S.length (sorted r₁)) (dc3Pos S.length (sorted r₂)) := by
    intro r₁ r₂ h12 hr₂
    rw [memList_length, (hsorted_pos r₁ (by omega)).2, (hsorted_pos r₂ hr₂).2]
    have h := hp0.2.2 r₁ r₂ h12 hr₂
    simp only [Nat.add_zero] at h
    rcases h with hlt | ⟨heq, hrest⟩
    · exact Or.inl (dc3TripleLt_of_fst_lt hlt)
    · rcases hrest with hlt1 | ⟨heq1, heq2⟩
      · exact Or.inl (dc3TripleLt_of_fst_eq heq hlt1)
      · exact Or.inr (dc3TripleEq_of_eqs heq heq1 heq2)
  -- Pure recursive `name : ℕ → ℕ` matching the naming scan
  let name : ℕ → ℕ := fun r => Nat.rec 1 (fun k acc =>
    if dc3TripleEq S (dc3Pos S.length (sorted (k + 1))) (dc3Pos S.length (sorted k))
    then acc else acc + 1) r
  have hname0 : name 0 = 1 := rfl
  have hname_step : ∀ r, r + 1 < m →
      name (r + 1) =
        if dc3TripleEq S (dc3Pos S.length (sorted (r + 1))) (dc3Pos S.length (sorted r))
        then name r else name r + 1 := fun _ _ => rfl
  -- Step 5: First write + `iterate dc3NameStep`
  set p0 := s4.mem a.bufB
  have hs4_S_list : memList s4.mem a.sBase a.n = S := by
    apply List.ext_getElem (by simp [S, memList_length])
    intro i hi _; rw [memList_getElem, memList_getElem]
    exact hs4_S i (by simpa [memList_length] using hi)
  have hidx_eq : ∀ p, (if p % 3 = 1 then p / 3 else n0 + p / 3) = dc3Idx a.n p := fun _ => rfl
  set s5 : Memory.State := ⟨Function.update s4.mem (a.rBase + sorted 0) 1, s4.frontier⟩
  have hinv5 := iterate_invariant_of dc3NameStep (a, n0)
    (fun rem (st : ℕ × ℕ × ℕ × ℕ × ℕ) u =>
      st.1 + rem = m ∧ 1 ≤ st.1 ∧ st.2.1 = name (st.1 - 1) ∧
      st.2.2.1 = dc3At S (s4.mem (a.bufB + (st.1 - 1))) ∧
      st.2.2.2.1 = dc3At S (s4.mem (a.bufB + (st.1 - 1)) + 1) ∧
      st.2.2.2.2 = dc3At S (s4.mem (a.bufB + (st.1 - 1)) + 2) ∧
      (∀ r < st.1, u.mem (a.rBase + sorted r) = name r) ∧
      (∀ addr, (addr < a.rBase ∨ a.rBase + m ≤ addr) → u.mem addr = s4.mem addr) ∧
      u.frontier = s4.frontier)
    (fun rem st u ⟨hsum, hr1, hnm, hp0', hp1', hp2', hdone, hpres, hfr⟩ => by
      have hr_lt : st.1 < m := by omega
      have hu_bufB : u.mem (a.bufB + st.1) = s4.mem (a.bufB + st.1) :=
        hpres _ (by rcases hv.r_b_disj with h | h <;> omega)
      have hu_S : memList u.mem a.sBase a.n = S := by
        apply List.ext_getElem (by simp [S, memList_length])
        intro i hi _
        rw [memList_getElem, memList_getElem]
        rw [memList_length] at hi
        exact (hpres _ (by rcases hv.s_r_disj with h | h <;> omega)).trans (hs4_S i hi)
      have hsame_iff : (dc3At S (s4.mem (a.bufB + st.1)) = st.2.2.1 ∧
          dc3At S (s4.mem (a.bufB + st.1) + 1) = st.2.2.2.1 ∧
          dc3At S (s4.mem (a.bufB + st.1) + 2) = st.2.2.2.2) ↔
          dc3TripleEq S (dc3Pos S.length (sorted st.1)) (dc3Pos S.length (sorted (st.1 - 1))) := by
        rw [hp0', hp1', hp2', memList_length, (hsorted_pos st.1 hr_lt).2,
          (hsorted_pos (st.1 - 1) (by omega)).2]; rfl
      have hnext_eq : (if (if dc3At S (s4.mem (a.bufB + st.1)) = st.2.2.1 then
            if dc3At S (s4.mem (a.bufB + st.1) + 1) = st.2.2.2.1 then
              if dc3At S (s4.mem (a.bufB + st.1) + 2) = st.2.2.2.2 then 1 else 0 else 0 else 0) = 1
          then st.2.1 else st.2.1 + 1) = name st.1 := by
        have hst_eq : st.1 = (st.1 - 1) + 1 := by omega
        conv_rhs => rw [hst_eq, hname_step (st.1 - 1) (by omega)]
        rw [← hst_eq]
        by_cases heq : dc3TripleEq S (dc3Pos S.length (sorted st.1))
            (dc3Pos S.length (sorted (st.1 - 1)))
        · have ⟨h0, h1, h2⟩ := hsame_iff.mpr heq
          rw [ite_eq_left heq, hnm]; simp [h0, h1, h2]
        · have hne : ¬ (dc3At S (s4.mem (a.bufB + st.1)) = st.2.2.1 ∧
              dc3At S (s4.mem (a.bufB + st.1) + 1) = st.2.2.2.1 ∧
              dc3At S (s4.mem (a.bufB + st.1) + 2) = st.2.2.2.2) := fun h => heq (hsame_iff.mp h)
          rw [ite_eq_right heq, hnm]
          by_cases h0 : dc3At S (s4.mem (a.bufB + st.1)) = st.2.2.1
          · by_cases h1 : dc3At S (s4.mem (a.bufB + st.1) + 1) = st.2.2.2.1
            · by_cases h2 : dc3At S (s4.mem (a.bufB + st.1) + 2) = st.2.2.2.2
              · exact absurd ⟨h0, h1, h2⟩ hne
              · simp [h0, h1, h2]
            · simp [h0, h1]
          · simp [h0]
      unfold dc3NameStep; dsimp only
      rw [clientResult_bind_read, hu_bufB,
        clientResult_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
        clientResult_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
        clientResult_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
        clientResult_bind_write, clientResult_pure,
        clientState_bind_read, hu_bufB,
        clientState_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
        clientState_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
        clientState_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
        clientState_bind_write, clientState_pure, hu_S, hnext_eq, hidx_eq]
      refine ⟨by omega, by omega, by simp, by simp, by simp, by simp, fun r hr => ?_,
        fun addr haddr => ?_, hfr⟩
      · dsimp only
        change (Function.update u.mem (a.rBase + sorted st.1) (name st.1)) (a.rBase + sorted r) = _
        rcases eq_or_ne r st.1 with rfl | hne
        · rw [Function.update_self]
        · have hne_s : sorted r ≠ sorted st.1 :=
            fun heq => hne (hsorted_inj r (by omega) st.1 hr_lt heq)
          rw [Function.update_of_ne (by omega)]; exact hdone r (by omega)
      · dsimp only
        change (Function.update u.mem (a.rBase + sorted st.1) (name st.1)) addr = _
        have hs_lt := (hsorted_pos st.1 hr_lt).1
        rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
    (n := m - 1) (a := (1, 1, dc3At S p0, dc3At S (p0 + 1), dc3At S (p0 + 2))) (s := s5)
    ⟨by omega, le_rfl, rfl, by simp [p0], by simp [p0], by simp [p0],
      (fun r hr => by obtain rfl : r = 0 := (by omega); simp [s5, hname0]),
      (fun addr haddr => by
        dsimp only [s5]; have := (hsorted_pos 0 (by omega)).1
        exact Function.update_of_ne (by omega) _ _), rfl⟩
  have hcost_name : memoryCost (iterate dc3NameStep (a, n0) (m - 1)
      (1, 1, dc3At S p0, dc3At S (p0 + 1), dc3At S (p0 + 2))) s5 ≤ 5 * (m - 1) :=
    memoryCost_iterate_le_of dc3NameStep 5 (a, n0) (fun _ _ => by
      unfold dc3NameStep; dsimp only
      refine (memoryCost_read_bind_le fun _ _ =>
        memoryCost_bind_le (dc3ReadChar_spec _ _ _ _).2.2 fun _ _ =>
        memoryCost_bind_le (dc3ReadChar_spec _ _ _ _).2.2 fun _ _ =>
        memoryCost_bind_le (dc3ReadChar_spec _ _ _ _).2.2 fun _ _ =>
        memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le).trans (by omega))
      (m - 1) _ s5
  -- Stitch all steps together for `dc3DownStepProg`
  have hs1_def :
      (Memory.spec 0).clientState s (iterate dc3GenSampleStep (a.bufA, n0) m 0) = s1 := rfl
  have hs2_def : (Memory.spec 0).clientState s1 (countingSortOffsetProg cs2) = s2 := rfl
  have hs3_def : (Memory.spec 0).clientState s2 (countingSortOffsetProg cs1) = s3 := rfl
  have hs4_def : (Memory.spec 0).clientState s3 (countingSortOffsetProg cs0) = s4 := rfl
  have hs'_eq : (Memory.spec 0).clientState s (dc3DownStepProg a) =
      (Memory.spec 0).clientState s5 (iterate dc3NameStep (a, n0) (m - 1)
        (1, 1, dc3At S p0, dc3At S (p0 + 1), dc3At S (p0 + 2))) := by
    unfold dc3DownStepProg; dsimp only
    rw [clientState_bind, show (a.n + 2) / 3 = n0 from rfl,
      show n0 + a.n / 3 = m from rfl, hs1_def,
      clientState_bind, show CSortArgs.mk m a.curK a.sBase a.n 2 a.bufA a.cntBase a.bufB = cs2
        from rfl, hs2_def,
      clientState_bind, show CSortArgs.mk m a.curK a.sBase a.n 1 a.bufB a.cntBase a.bufA = cs1
        from rfl, hs3_def,
      clientState_bind, show CSortArgs.mk m a.curK a.sBase a.n 0 a.bufA a.cntBase a.bufB = cs0
        from rfl, hs4_def,
      clientState_bind_read,
      clientState_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
      clientState_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
      clientState_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
      clientState_bind_write, clientState_bind, clientState_pure, hs4_S_list]
    simp only [s5, sorted, p0, Nat.add_zero, hidx_eq]
  have hSlen : S.length = a.n := memList_length _ _ _
  have hred := isDC3Reduced_of_sorted_triples (S := S)
    (R := memList ((Memory.spec 0).clientState s (dc3DownStepProg a)).mem a.rBase m)
    (by rw [hSlen]; omega) (sorted := sorted) (name := name)
    (by rw [memList_length, hSlen])
    (fun r hr => by rw [hSlen] at hr ⊢; exact (hsorted_pos r hr).1)
    (fun r₁ hr₁ r₂ hr₂ => by rw [hSlen] at hr₁ hr₂; exact hsorted_inj r₁ hr₁ r₂ hr₂)
    (fun r₁ r₂ h12 hr₂ => by rw [hSlen] at hr₂; exact hsorted_mono r₁ r₂ h12 hr₂)
    hname0 (fun _ _ => rfl)
    (fun r hr => by
      rw [memList_getElem, hs'_eq]
      exact hinv5.2.2.2.2.2.2.1 r (by have := hinv5.1; rw [hSlen] at hr; omega))
  dsimp only
  refine ⟨hred.1, hred.2.1, fun t ht => ?_, fun addr hr ha hb hc => ?_, ?_, ?_⟩
  · have := hred.2.2 t (by simpa [hSlen] using ht)
    rwa [hSlen] at this
  · rw [hs'_eq]
    exact (hinv5.2.2.2.2.2.2.2.1 addr hr).trans
      ((hs4.2.1 addr hc hb).trans ((hs3.2.1 addr hc ha).trans
        ((hs2.2.1 addr hc hb).trans (hs1.2.1 addr ha))))
  · rw [hs'_eq]
    exact hinv5.2.2.2.2.2.2.2.2.trans (hs4.2.2.trans (hs3.2.2.trans (hs2.2.2.trans hs1.2.2)))
  · unfold dc3DownStepProg; dsimp only
    rw [memoryCost_bind', show (a.n + 2) / 3 = n0 from rfl,
      show n0 + a.n / 3 = m from rfl, hs1_def,
      memoryCost_bind', show CSortArgs.mk m a.curK a.sBase a.n 2 a.bufA a.cntBase a.bufB = cs2
        from rfl, hs2_def,
      memoryCost_bind', show CSortArgs.mk m a.curK a.sBase a.n 1 a.bufB a.cntBase a.bufA = cs1
        from rfl, hs3_def,
      memoryCost_bind', show CSortArgs.mk m a.curK a.sBase a.n 0 a.bufA a.cntBase a.bufB = cs0
        from rfl, hs4_def,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
      memoryCost_bind', (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
      memoryCost_bind', (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
      memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind', memoryCost_pure,
      hs4_S_list]
    have hc2 := memoryCost_countingSortOffsetProg_le cs2 s1
    have hc1 := memoryCost_countingSortOffsetProg_le cs1 s2
    have hc0 := memoryCost_countingSortOffsetProg_le cs0 s3
    have hcr0 := (dc3ReadChar_spec a.sBase a.n (s4.mem a.bufB) s4).2.2
    have hcr1 := (dc3ReadChar_spec a.sBase a.n (s4.mem a.bufB + 1) s4).2.2
    have hcr2 := (dc3ReadChar_spec a.sBase a.n (s4.mem a.bufB + 2) s4).2.2
    dsimp only [cs2, cs1, cs0, s5, sorted, p0] at hc2 hc1 hc0 hcost1 hcost_name hcr0 hcr1 hcr2 ⊢
    simp only [Nat.add_zero, hidx_eq] at hcost_name ⊢
    omega

/-- Exact Word-RAM realization of `dc3DownStepProg` with zero local work. -/
theorem dc3DownStepProg_realizes :
    Realizes .exact dc3DownStepProg (WordEncoding.encode (α := DC3DownArgs))
      (WordEncoding.encode (α := Unit))
      (fun w a s =>
        DC3DownValid a s.mem ∧
        Fits w (a.sBase + a.n + 2) ∧ Fits w (a.rBase + dc3M a.n) ∧
        Fits w (a.bufA + dc3M a.n) ∧ Fits w (a.bufB + dc3M a.n) ∧
        Fits w (a.cntBase + a.curK))
      (fun _ _ => 0) := by
  have hsetup : ∀ {w : ℕ} {a : DC3DownArgs} {s : Memory.State},
      DC3DownValid a s.mem →
      Fits w (a.sBase + a.n + 2) → Fits w (a.rBase + dc3M a.n) →
      Fits w (a.bufA + dc3M a.n) → Fits w (a.bufB + dc3M a.n) → Fits w (a.cntBase + a.curK) →
      let m := dc3M a.n
      let s1 := (Memory.spec 0).clientState s (iterate dc3GenSampleStep (a.bufA, dc3N0 a.n) m 0)
      let cs2 : CSortArgs := ⟨m, a.curK, a.sBase, a.n, 2, a.bufA, a.cntBase, a.bufB⟩
      let s2 := (Memory.spec 0).clientState s1 (countingSortOffsetProg cs2)
      let cs1 : CSortArgs := ⟨m, a.curK, a.sBase, a.n, 1, a.bufB, a.cntBase, a.bufA⟩
      let s3 := (Memory.spec 0).clientState s2 (countingSortOffsetProg cs1)
      let cs0 : CSortArgs := ⟨m, a.curK, a.sBase, a.n, 0, a.bufA, a.cntBase, a.bufB⟩
      let s4 := (Memory.spec 0).clientState s3 (countingSortOffsetProg cs0)
      CSortValid cs2 s1.mem ∧ (∀ i < m, s1.mem (a.bufA + i) ≤ a.n ∧
        s1.mem (a.bufA + i) % 3 ≠ 0 ∧ (s1.mem (a.bufA + i) = a.n → a.n % 3 = 1)) ∧
      CSortValid cs1 s2.mem ∧ (∀ i < m, s2.mem (a.bufB + i) ≤ a.n ∧
        s2.mem (a.bufB + i) % 3 ≠ 0 ∧ (s2.mem (a.bufB + i) = a.n → a.n % 3 = 1)) ∧
      CSortValid cs0 s3.mem ∧ (∀ i < m, s3.mem (a.bufA + i) ≤ a.n ∧
        s3.mem (a.bufA + i) % 3 ≠ 0 ∧ (s3.mem (a.bufA + i) = a.n → a.n % 3 = 1)) ∧
      (∀ i < m, s4.mem (a.bufB + i) ≤ a.n ∧ s4.mem (a.bufB + i) % 3 ≠ 0 ∧
        (s4.mem (a.bufB + i) = a.n → a.n % 3 = 1)) := by
    intro w a s hv _ _ _ _ _
    have hn4 := hv.n_ge
    have hK_pos : 1 < a.curK := by
      have h1 := hv.all_pos 0 (by omega); have h2 := hv.char_lt 0 (by omega); omega
    set m := dc3M a.n
    set s1 := (Memory.spec 0).clientState s (iterate dc3GenSampleStep (a.bufA, dc3N0 a.n) m 0)
    have hs1 : (∀ t < m, s1.mem (a.bufA + t) = dc3Pos a.n t) ∧
        (∀ addr, (addr < a.bufA ∨ a.bufA + m ≤ addr) → s1.mem addr = s.mem addr) := by
      have hinv := iterate_invariant_of dc3GenSampleStep (a.bufA, dc3N0 a.n)
        (fun rem (t : ℕ) u => t + rem = m ∧
          (∀ j < t, u.mem (a.bufA + j) = dc3Pos a.n j) ∧
          (∀ addr, (addr < a.bufA ∨ a.bufA + m ≤ addr) → u.mem addr = s.mem addr))
        (fun rem t u ⟨hsum, hdone, hpres⟩ => by
          unfold dc3GenSampleStep
          rw [clientResult_bind_write, clientResult_pure, clientState_bind_write, clientState_pure]
          refine ⟨by omega, fun j hj => ?_, fun addr haddr => ?_⟩
          · dsimp only
            rcases eq_or_ne j t with rfl | hne
            · rw [Function.update_self]; rfl
            · rw [Function.update_of_ne (by omega)]; exact hdone j (by omega)
          · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
        (n := m) (a := 0) (s := s)
        ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
      exact ⟨fun t ht => hinv.2.1 t (by have := hinv.1; omega), hinv.2.2⟩
    have hs1_S : ∀ i < a.n, s1.mem (a.sBase + i) = s.mem (a.sBase + i) := fun i hi =>
      hs1.2 _ (by rcases hv.s_a_disj with h | h <;> omega)
    have hs1_le : ∀ i < m, s1.mem (a.bufA + i) ≤ a.n ∧ s1.mem (a.bufA + i) % 3 ≠ 0 ∧
        (s1.mem (a.bufA + i) = a.n → a.n % 3 = 1) := fun i hi => by
      rw [hs1.1 i hi]
      exact ⟨dc3Pos_le_n hi, dc3Pos_mod_ne_zero, fun heq => ((dc3Pos_eq_n_iff hi).mp heq).1⟩
    let cs2 : CSortArgs := ⟨m, a.curK, a.sBase, a.n, 2, a.bufA, a.cntBase, a.bufB⟩
    have hv2 : CSortValid cs2 s1.mem := dc3Down_csortValid_ab hv hs1_S
    set s2 := (Memory.spec 0).clientState s1 (countingSortOffsetProg cs2)
    have hs2 := countingSortOffsetProg_spec hv2
    have hs2_S : ∀ i < a.n, s2.mem (a.sBase + i) = s.mem (a.sBase + i) := fun i hi =>
      (hs2.2.1 _ (by dsimp only [cs2]; rcases hv.s_c_disj with h | h <;> omega)
        (by dsimp only [cs2]; rcases hv.s_b_disj with h | h <;> omega)).trans (hs1_S i hi)
    have hs2_le : ∀ i < m, s2.mem (a.bufB + i) ≤ a.n ∧ s2.mem (a.bufB + i) % 3 ≠ 0 ∧
        (s2.mem (a.bufB + i) = a.n → a.n % 3 = 1) := fun i hi => by
      obtain ⟨j, hj⟩ := (position_bijective (csortKey cs2 s1.mem) m).surjective ⟨i, hi⟩
      have hpe : position (csortKey cs2 s1.mem) m j.1 = i := congrArg Fin.val hj
      rw [← hpe, hs2.1 j.1 j.2]; exact hs1_le j.1 j.2
    let cs1 : CSortArgs := ⟨m, a.curK, a.sBase, a.n, 1, a.bufB, a.cntBase, a.bufA⟩
    have hv1 : CSortValid cs1 s2.mem := dc3Down_csortValid_ba hv hs2_S
    set s3 := (Memory.spec 0).clientState s2 (countingSortOffsetProg cs1)
    have hs3 := countingSortOffsetProg_spec hv1
    have hs3_S : ∀ i < a.n, s3.mem (a.sBase + i) = s.mem (a.sBase + i) := fun i hi =>
      (hs3.2.1 _ (by dsimp only [cs1]; rcases hv.s_c_disj with h | h <;> omega)
        (by dsimp only [cs1]; rcases hv.s_a_disj with h | h <;> omega)).trans (hs2_S i hi)
    have hs3_le : ∀ i < m, s3.mem (a.bufA + i) ≤ a.n ∧ s3.mem (a.bufA + i) % 3 ≠ 0 ∧
        (s3.mem (a.bufA + i) = a.n → a.n % 3 = 1) := fun i hi => by
      obtain ⟨j, hj⟩ := (position_bijective (csortKey cs1 s2.mem) m).surjective ⟨i, hi⟩
      have hpe : position (csortKey cs1 s2.mem) m j.1 = i := congrArg Fin.val hj
      rw [← hpe, hs3.1 j.1 j.2]; exact hs2_le j.1 j.2
    let cs0 : CSortArgs := ⟨m, a.curK, a.sBase, a.n, 0, a.bufA, a.cntBase, a.bufB⟩
    have hv0 : CSortValid cs0 s3.mem := dc3Down_csortValid_ab hv hs3_S
    set s4 := (Memory.spec 0).clientState s3 (countingSortOffsetProg cs0)
    have hs4 := countingSortOffsetProg_spec hv0
    have hs4_le : ∀ i < m, s4.mem (a.bufB + i) ≤ a.n ∧ s4.mem (a.bufB + i) % 3 ≠ 0 ∧
        (s4.mem (a.bufB + i) = a.n → a.n % 3 = 1) := fun i hi => by
      obtain ⟨j, hj⟩ := (position_bijective (csortKey cs0 s3.mem) m).surjective ⟨i, hi⟩
      have hpe : position (csortKey cs0 s3.mem) m j.1 = i := congrArg Fin.val hj
      rw [← hpe, hs4.1 j.1 j.2]; exact hs3_le j.1 j.2
    exact ⟨hv2, hs1_le, hv1, hs2_le, hv0, hs3_le, hs4_le⟩
  unfold dc3DownStepProg
  realize [dc3GenSampleStep_realizes, countingSortOffsetProg_realizes, dc3ReadChar_realizes,
    dc3NameStep_realizes]
  all_goals
    obtain ⟨hv, hfs, hfr, hfa, hfb, hfc⟩ := h
    have hn4 := hv.n_ge
    have ⟨_, _, hm_pos, hm_le, hsum_m, hn0_val⟩ := dc3M_bounds hn4
    have hm_eq : (d.n + 2) / 3 + d.n / 3 = dc3M d.n := rfl
    have hn0_eq : (d.n + 2) / 3 = dc3N0 d.n := rfl
    try simp only [(dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1]
    try first
      | decide | exact hfs.of_le (by omega)
      | exact hfa.of_le (by omega) | exact hfb.of_le (by omega)
      | exact hfc.of_le (by omega) | omega
  · refine iterationSafe_of_stepInv _ _ w _ (fun rem (t : ℕ) _ => t + rem = dc3M d.n) ?_ ?_
    · intro rem t u hsum; dsimp only
      refine ⟨⟨⟨by decide, hfs.of_le (by omega), hfs.of_le (by omega)⟩,
        hfa.of_le (by omega), hfa.of_le (by omega), hfs.of_le (by omega),
        fun hlt => hfs.of_le (by omega),
        fun hge => hfs.of_le (by omega)⟩, ?_⟩
      unfold dc3GenSampleStep; rw [clientResult_bind_write, clientResult_pure]; omega
    · exact Nat.zero_add _
  · exact (hsetup hv hfs hfr hfa hfb hfc).1
  · intro i hi
    have h1 := ((hsetup hv hfs hfr hfa hfb hfc).2.1 i hi).1
    rw [hm_eq, hn0_eq]; exact ⟨hfs.of_le (by omega), hfs.of_le (by omega)⟩
  · exact (hsetup hv hfs hfr hfa hfb hfc).2.2.1
  · intro i hi
    have h2 := ((hsetup hv hfs hfr hfa hfb hfc).2.2.2.1 i hi).1
    rw [hm_eq, hn0_eq]; exact ⟨hfs.of_le (by omega), hfs.of_le (by omega)⟩
  · exact (hsetup hv hfs hfr hfa hfb hfc).2.2.2.2.1
  · intro i hi
    have h3 := ((hsetup hv hfs hfr hfa hfb hfc).2.2.2.2.2.1 i hi).1
    rw [hm_eq, hn0_eq]; exact ⟨hfs.of_le (by omega), hfs.of_le (by omega)⟩
  all_goals
    have hs4_le := (hsetup hv hfs hfr hfa hfb hfc).2.2.2.2.2.2
    have ⟨hp0, hp0_mod, hp0_eq⟩ := hs4_le 0 (by omega)
    simp only [Nat.add_zero] at hp0 hp0_mod hp0_eq
    have hidx0_lt' := dc3Idx_ite_lt hp0 hp0_mod hp0_eq
    have hidx0_else : ∀ x ≤ d.n, dc3N0 d.n + x / 3 ≤ dc3M d.n := fun x hx => by omega
    have hidx0_else' := hidx0_else _ hp0
    try first
      | exact hfs.of_le (by simp only [hm_eq, hn0_eq]; omega)
      | exact hfr.of_le (by simp only [hm_eq, hn0_eq]; omega)
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (st : ℕ × ℕ × ℕ × ℕ × ℕ) u =>
      st.1 + rem = dc3M d.n ∧ st.2.1 ≤ st.1 ∧
      ∀ r < dc3M d.n, u.mem (d.bufB + r) ≤ d.n ∧ u.mem (d.bufB + r) % 3 ≠ 0 ∧
        (u.mem (d.bufB + r) = d.n → d.n % 3 = 1))
    ?_ ?_
  · intro rem st u ⟨hsum, hcn, hbu⟩
    dsimp only
    refine ⟨⟨⟨by decide, hfs.of_le (by omega), hfs.of_le (by omega)⟩,
      hn4, by omega, hcn, (hbu st.1 (by omega)).1, hfs, hfb, hfr⟩, ?_⟩
    unfold dc3NameStep; dsimp only
    rw [clientResult_bind_read,
      clientResult_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
      clientResult_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
      clientResult_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
      clientResult_bind_write, clientResult_pure,
      clientState_bind_read,
      clientState_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
      clientState_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
      clientState_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
      clientState_bind_write, clientState_pure]
    refine ⟨by omega, by dsimp only; split_ifs <;> omega, fun r hr => ?_⟩
    dsimp only
    have ⟨hp, hp_mod, hp_eq⟩ := hbu st.1 (by omega)
    have hidx_lt' := dc3Idx_ite_lt hp hp_mod hp_eq
    rw [Function.update_of_ne (by simp only [hn0_eq]; rcases hv.r_b_disj with h | h <;> omega)]
    exact hbu r hr
  · refine ⟨by omega, le_rfl, fun r hr => ?_⟩
    dsimp only
    rw [Function.update_of_ne
      (by simp only [hm_eq, hn0_eq]; rcases hv.r_b_disj with h | h <;> omega)]
    exact hs4_le r hr

/-- Admissibility of `dc3DownStepProg`. -/
theorem validHistory_dc3DownStepProg {w : ℕ} {a : DC3DownArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : DC3DownValid a s.mem)
    (hs : a.sBase + a.n ≤ s.frontier) (hr : a.rBase + dc3M a.n ≤ s.frontier)
    (ha : a.bufA + dc3M a.n ≤ s.frontier) (hb : a.bufB + dc3M a.n ≤ s.frontier)
    (hc : a.cntBase + a.curK ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (dc3DownStepProg a)) := by
  have hn4 := hv.n_ge
  set n0 := dc3N0 a.n
  set m := dc3M a.n
  have ⟨_, _, hm_pos, hm_le, _, _⟩ := dc3M_bounds hn4
  have hK_pos : 1 < a.curK := by
    have h1 := hv.all_pos 0 (by omega); have h2 := hv.char_lt 0 (by omega); omega
  unfold dc3DownStepProg; dsimp only
  -- Step 1: `iterate dc3GenSampleStep`
  have hv_gen : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (iterate dc3GenSampleStep (a.bufA, n0) m 0)) := by
    have haux : ∀ rem t (u : Memory.State), t + rem = m → u.frontier = s.frontier →
        (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (iterate dc3GenSampleStep (a.bufA, n0) rem t)) := by
      intro rem; induction rem with
      | zero => intro _ _ _ _; exact validHistory_pure _ _ _
      | succ rem ih =>
        intro t u hsum hfru
        have hv1 : (Memory.spec w).ValidHistory u
            ((Memory.spec w).clientHistory u (dc3GenSampleStep ((a.bufA, n0), t))) := by
          unfold dc3GenSampleStep; dsimp only
          refine validHistory_write_bind (by omega) ?_ (validHistory_pure _ _ _)
          exact hwf.frontier_fits.of_le (by
            have hle := dc3Pos_le_n (n := a.n) (t := t) (by omega)
            have hite : (if t < n0 then 3 * t + 1 else 3 * (t - n0) + 2) = dc3Pos a.n t := by
              split_ifs with ht
              · exact (dc3Pos_of_lt ht).symm
              · exact (dc3Pos_of_ge (not_lt.mp ht)).symm
            omega)
        refine validHistory_bind_step hv1 ?_
        unfold dc3GenSampleStep
        rw [clientResult_bind_write, clientResult_pure, clientState_bind_write, clientState_pure]
        exact ih (t + 1) _ (by omega) hfru
    exact haux m 0 s (Nat.zero_add _) rfl
  refine validHistory_bind_step hv_gen ?_
  set s1 := (Memory.spec 0).clientState s (iterate dc3GenSampleStep (a.bufA, n0) m 0)
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf hv_gen
  have hs1 : (∀ t < m, s1.mem (a.bufA + t) = dc3Pos a.n t) ∧
      (∀ addr, (addr < a.bufA ∨ a.bufA + m ≤ addr) → s1.mem addr = s.mem addr) ∧
      s1.frontier = s.frontier := by
    have hinv := iterate_invariant_of dc3GenSampleStep (a.bufA, n0)
      (fun rem (t : ℕ) u => t + rem = m ∧
        (∀ j < t, u.mem (a.bufA + j) = dc3Pos a.n j) ∧
        (∀ addr, (addr < a.bufA ∨ a.bufA + m ≤ addr) → u.mem addr = s.mem addr) ∧
        u.frontier = s.frontier)
      (fun rem t u ⟨hsum, hdone, hpres, hfr⟩ => by
        unfold dc3GenSampleStep
        rw [clientResult_bind_write, clientResult_pure, clientState_bind_write, clientState_pure]
        refine ⟨by omega, fun j hj => ?_, fun addr haddr => ?_, hfr⟩
        · dsimp only
          rcases eq_or_ne j t with rfl | hne
          · rw [Function.update_self]; rfl
          · rw [Function.update_of_ne (by omega)]; exact hdone j (by omega)
        · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
      (n := m) (a := 0) (s := s)
      ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
    exact ⟨fun t ht => hinv.2.1 t (by have := hinv.1; omega), hinv.2.2.1, hinv.2.2.2⟩
  have hs1_S : ∀ i < a.n, s1.mem (a.sBase + i) = s.mem (a.sBase + i) := fun i hi =>
    hs1.2.1 _ (by rcases hv.s_a_disj with h | h <;> omega)
  let cs2 : CSortArgs := ⟨m, a.curK, a.sBase, a.n, 2, a.bufA, a.cntBase, a.bufB⟩
  have hv2 : CSortValid cs2 s1.mem := dc3Down_csortValid_ab hv hs1_S
  have hvc2 := validHistory_countingSortOffsetProg hwf1 hv2
    (by rw [hs1.2.2]; exact ha) (by rw [hs1.2.2]; exact hb)
    (by rw [hs1.2.2]; exact hc) (by rw [hs1.2.2]; exact hs)
  refine validHistory_bind_step hvc2 ?_
  set s2 := (Memory.spec 0).clientState s1 (countingSortOffsetProg cs2)
  have hwf2 : Memory.WellFormed w s2 := wellFormed_clientState hwf1 hvc2
  have hs2 := countingSortOffsetProg_spec hv2
  have hfr2 : s2.frontier = s.frontier := hs2.2.2.trans hs1.2.2
  have hs2_S : ∀ i < a.n, s2.mem (a.sBase + i) = s.mem (a.sBase + i) := fun i hi =>
    (hs2.2.1 _ (by dsimp only [cs2]; rcases hv.s_c_disj with h | h <;> omega)
      (by dsimp only [cs2]; rcases hv.s_b_disj with h | h <;> omega)).trans (hs1_S i hi)
  let cs1 : CSortArgs := ⟨m, a.curK, a.sBase, a.n, 1, a.bufB, a.cntBase, a.bufA⟩
  have hv1 : CSortValid cs1 s2.mem := dc3Down_csortValid_ba hv hs2_S
  have hvc1 := validHistory_countingSortOffsetProg hwf2 hv1
    (by rw [hfr2]; exact hb) (by rw [hfr2]; exact ha)
    (by rw [hfr2]; exact hc) (by rw [hfr2]; exact hs)
  refine validHistory_bind_step hvc1 ?_
  set s3 := (Memory.spec 0).clientState s2 (countingSortOffsetProg cs1)
  have hwf3 : Memory.WellFormed w s3 := wellFormed_clientState hwf2 hvc1
  have hs3 := countingSortOffsetProg_spec hv1
  have hfr3 : s3.frontier = s.frontier := hs3.2.2.trans hfr2
  have hs3_S : ∀ i < a.n, s3.mem (a.sBase + i) = s.mem (a.sBase + i) := fun i hi =>
    (hs3.2.1 _ (by dsimp only [cs1]; rcases hv.s_c_disj with h | h <;> omega)
      (by dsimp only [cs1]; rcases hv.s_a_disj with h | h <;> omega)).trans (hs2_S i hi)
  let cs0 : CSortArgs := ⟨m, a.curK, a.sBase, a.n, 0, a.bufA, a.cntBase, a.bufB⟩
  have hv0 : CSortValid cs0 s3.mem := dc3Down_csortValid_ab hv hs3_S
  have hvc0 := validHistory_countingSortOffsetProg hwf3 hv0
    (by rw [hfr3]; exact ha) (by rw [hfr3]; exact hb)
    (by rw [hfr3]; exact hc) (by rw [hfr3]; exact hs)
  refine validHistory_bind_step hvc0 ?_
  set s4 := (Memory.spec 0).clientState s3 (countingSortOffsetProg cs0)
  have hs4 := countingSortOffsetProg_spec hv0
  have hfr4 : s4.frontier = s.frontier := hs4.2.2.trans hfr3
  have hs4_le : ∀ i < m, s4.mem (a.bufB + i) ≤ a.n ∧ s4.mem (a.bufB + i) % 3 ≠ 0 ∧
      (s4.mem (a.bufB + i) = a.n → a.n % 3 = 1) := fun i hi => by
    obtain ⟨j, hj⟩ := (position_bijective (csortKey cs0 s3.mem) m).surjective ⟨i, hi⟩
    have hpe : position (csortKey cs0 s3.mem) m j.1 = i := congrArg Fin.val hj
    rw [← hpe, hs4.1 j.1 j.2]
    obtain ⟨k, hk⟩ := (position_bijective (csortKey cs1 s2.mem) m).surjective j
    have hpk : position (csortKey cs1 s2.mem) m k.1 = j.1 := congrArg Fin.val hk
    rw [← hpk, hs3.1 k.1 k.2]
    obtain ⟨l, hl⟩ := (position_bijective (csortKey cs2 s1.mem) m).surjective k
    have hpl : position (csortKey cs2 s1.mem) m l.1 = k.1 := congrArg Fin.val hl
    rw [← hpl, hs2.1 l.1 l.2, hs1.1 l.1 l.2]
    exact ⟨dc3Pos_le_n l.2, dc3Pos_mod_ne_zero, fun heq => ((dc3Pos_eq_n_iff l.2).mp heq).1⟩
  refine validHistory_read_bind (by rw [hfr4]; omega) ?_
  refine validHistory_bind_step (validHistory_dc3ReadChar (by rw [hfr4]; omega)) ?_
  rw [(dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1]
  refine validHistory_bind_step (validHistory_dc3ReadChar (by rw [hfr4]; omega)) ?_
  rw [(dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1]
  refine validHistory_bind_step (validHistory_dc3ReadChar (by rw [hfr4]; omega)) ?_
  rw [(dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1]
  have ⟨hp0_le, hp0_mod, hp0_eq⟩ := hs4_le 0 (by omega)
  simp only [Nat.add_zero] at hp0_le hp0_mod hp0_eq
  have hidx0_lt : (if s4.mem a.bufB % 3 = 1 then s4.mem a.bufB / 3
      else n0 + s4.mem a.bufB / 3) < m := dc3Idx_ite_lt hp0_le hp0_mod hp0_eq
  rw [show (a.n + 2) / 3 = n0 from rfl]
  refine validHistory_write_bind (by rw [hfr4]; omega) (hwf.frontier_fits.of_le (by omega)) ?_
  set s5 : Memory.State := ⟨Function.update s4.mem
    (a.rBase + if s4.mem a.bufB % 3 = 1 then s4.mem a.bufB / 3 else n0 + s4.mem a.bufB / 3) 1,
    s4.frontier⟩
  have haux_nm : ∀ rem (st : ℕ × ℕ × ℕ × ℕ × ℕ) (u : Memory.State),
      st.1 + rem = m → st.2.1 ≤ st.1 →
      (∀ r < m, u.mem (a.bufB + r) ≤ a.n ∧ u.mem (a.bufB + r) % 3 ≠ 0 ∧
        (u.mem (a.bufB + r) = a.n → a.n % 3 = 1)) →
      u.frontier = s.frontier →
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (iterate dc3NameStep (a, n0) rem st)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro st u hsum hcn hbu hfru
      have ⟨hp_le, hp_mod, hp_eq⟩ := hbu st.1 (by omega)
      have hidx_lt : (if u.mem (a.bufB + st.1) % 3 = 1 then u.mem (a.bufB + st.1) / 3
          else n0 + u.mem (a.bufB + st.1) / 3) < m := (dc3Pos_dc3Idx hp_le hp_mod hp_eq).1
      have hv_step : (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (dc3NameStep ((a, n0), st))) := by
        unfold dc3NameStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_bind_step (validHistory_dc3ReadChar (by omega)) ?_
        rw [(dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1]
        refine validHistory_bind_step (validHistory_dc3ReadChar (by omega)) ?_
        rw [(dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1]
        refine validHistory_bind_step (validHistory_dc3ReadChar (by omega)) ?_
        rw [(dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1]
        exact validHistory_write_bind (by omega)
          (hwf.frontier_fits.of_le (by split_ifs <;> omega)) (validHistory_pure _ _ _)
      refine validHistory_bind_step hv_step ?_
      unfold dc3NameStep; dsimp only
      rw [clientResult_bind_read,
        clientResult_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
        clientResult_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
        clientResult_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
        clientResult_bind_write, clientResult_pure,
        clientState_bind_read,
        clientState_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
        clientState_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
        clientState_bind, (dc3ReadChar_spec _ _ _ _).1, (dc3ReadChar_spec _ _ _ _).2.1,
        clientState_bind_write, clientState_pure]
      refine ih _ _ (by omega) (by dsimp only; split_ifs <;> omega) (fun r hr' => ?_) hfru
      dsimp only
      rw [Function.update_of_ne (by rcases hv.r_b_disj with h | h <;> omega)]
      exact hbu r hr'
  exact validHistory_bind_step
    (haux_nm (m - 1) _ s5 (by omega) le_rfl (fun r hr' => by
      dsimp only [s5]
      rw [Function.update_of_ne (by rcases hv.r_b_disj with h | h <;> omega)]
      exact hs4_le r hr') hfr4)
    (validHistory_pure _ _ _)

end Papers.arxiv_1810_02099
