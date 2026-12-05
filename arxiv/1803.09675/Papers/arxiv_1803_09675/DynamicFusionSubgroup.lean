module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Kammer, Andrej Sajenko, "Extra Space
   during Initialization of Succinct Data Structures and Dynamical Initializable Arrays",
   arXiv:1803.09675v1, https://arxiv.org/abs/1803.09675v1. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_09675.FusionMaxNodeOps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic `O(1)`-Time Subgroup Index for `w` Chains

This module builds the dynamic `w`-element subgroup dictionary used in Section 5.3 of Kammer and
Sajenko (`arXiv:1803.09675`, Figure 4 / `fig:subgroup`) on top of the Word-RAM `FusionMaxNode`
engine (`FusionMaxNodeOps.lean`).

For word lengths `w ≥ 262144`, we choose fanout `B = 2 ^ (⌊log₂(w / 4096)⌋ / 6) ≥ 2` and assemble
a height-24 `B`-ary max-heap of `FusionMaxNode B w` nodes storing unique composite keys
`blk * w + slot < 2 ^ (2 * w)`. Every `insert`, `delete`, `findMax`, and `findInvalid` operation
touches at most `24` fusion nodes (strict worst-case `O(1)` Word-RAM time) in `O(w)` words.
For `w < 262144`, a direct scan of the bounded `Fin w` table runs in constant time `≤ 262144`.

## Main definitions

* `subgroupBranch`: computable power-of-two fanout `B = 2 ^ (⌊log₂(w / 4096)⌋ / 6)`.
* `FusionMaxHeap`: height-24 `B`-ary max-heap of `FusionMaxNode B w` nodes.
* `DynamicSubgroup`: unified `O(1)`-time dynamic `w`-slot subgroup supporting `setSlot`,
  `findMax`, and `findInvalid` for all `w > 0`.

## Main results

* `FusionMaxHeap.inv_empty`, `FusionMaxHeap.setSlot_inv`, `FusionMaxHeap.findMax_spec`:
  complete correctness and invariant preservation for the height-24 fusion max-heap.
* `DynamicSubgroup.setSlot_inv`, `DynamicSubgroup.findMax_spec`,
  `DynamicSubgroup.findInvalid_spec`, `subgroupOpCost_le`, `subgroupWordSpace_le`:
  strict `O(1)` worst-case time and `O(w)` word space bounds for subgroup operations.
* `dynamicSubgroup_nonvacuity_witness`: concrete non-degenerate witness on `w = 262144`.
-/

public section

namespace Papers.arxiv_1803_09675

open scoped BigOperators

/-! ## Section 1: Power-of-Two Branching Factor `B` -/

/-- Branching factor `B = 2 ^ (⌊log₂(w / 4096)⌋ / 6)` for the height-24 fusion max-heap. -/
def subgroupBranch (w : ℕ) : ℕ :=
  2 ^ (Nat.log 2 (w / 4096) / 6)

theorem subgroupBranch_ge_two {w : ℕ} (hw : 262144 ≤ w) : 2 ≤ subgroupBranch w := by
  unfold subgroupBranch
  have hq : 64 ≤ w / 4096 := by omega
  have hlog : 6 ≤ Nat.log 2 (w / 4096) := by
    calc 6 = Nat.log 2 (2 ^ 6) := (Nat.log_pow (by decide) 6).symm
      _ ≤ Nat.log 2 (w / 4096) := Nat.log_mono_right hq
  have hk : 1 ≤ Nat.log 2 (w / 4096) / 6 := by omega
  calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
    _ ≤ 2 ^ (Nat.log 2 (w / 4096) / 6) := Nat.pow_le_pow_right (by decide) hk

theorem subgroupBranch_pow_six_le {w : ℕ} (hw : 262144 ≤ w) :
    4096 * (subgroupBranch w) ^ 6 ≤ w := by
  unfold subgroupBranch
  rw [← Nat.pow_mul]
  have hmul : Nat.log 2 (w / 4096) / 6 * 6 ≤ Nat.log 2 (w / 4096) := Nat.div_mul_le_self _ 6
  have hpow : 2 ^ (Nat.log 2 (w / 4096) / 6 * 6) ≤ w / 4096 :=
    le_trans (Nat.pow_le_pow_right (by decide) hmul) (Nat.pow_log_le_self 2 (by omega))
  omega

theorem subgroupBranch_height24 {w : ℕ} (hw : 262144 ≤ w) : w < (subgroupBranch w) ^ 24 := by
  unfold subgroupBranch
  rw [← Nat.pow_mul]
  set L := Nat.log 2 (w / 4096)
  have hq : 64 ≤ w / 4096 := by omega
  have hlog : 6 ≤ L := by
    calc 6 = Nat.log 2 (2 ^ 6) := (Nat.log_pow (by decide) 6).symm
      _ ≤ L := Nat.log_mono_right hq
  have hltq : w / 4096 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) (w / 4096)
  have hwlt : w < 2 ^ (L + 13) := by
    have h4096 : 2 ^ (L + 13) = 4096 * 2 ^ (L + 1) := by
      rw [show L + 13 = 12 + (L + 1) by omega, Nat.pow_add]
    rw [h4096]; omega
  have hexp : L + 13 ≤ L / 6 * 24 := by omega
  exact lt_of_lt_of_le hwlt (Nat.pow_le_pow_right (by decide) hexp)

theorem subgroupBranch_sidonMod_gt {w : ℕ} (hw : 262144 ≤ w) :
    2 * w < 2 ^ sidonMod (subgroupBranch w) := by
  set B := subgroupBranch w
  have hB : 2 ≤ B := subgroupBranch_ge_two hw
  have hlt24 : w < B ^ 24 := subgroupBranch_height24 hw
  set k := Nat.log 2 (w / 4096) / 6
  have hB_def : B = 2 ^ k := rfl
  have hq : 64 ≤ w / 4096 := by omega
  have hlog : 6 ≤ Nat.log 2 (w / 4096) := by
    calc 6 = Nat.log 2 (2 ^ 6) := (Nat.log_pow (by decide) 6).symm
      _ ≤ Nat.log 2 (w / 4096) := Nat.log_mono_right hq
  have hk : 1 ≤ k := by omega
  have hw2 : 2 * w < 2 ^ (k * 24 + 1) := by
    have h1 : B ^ 24 = 2 ^ (k * 24) := by rw [hB_def, ← Nat.pow_mul]
    rw [Nat.pow_succ, Nat.mul_comm _ 2, ← h1]
    exact Nat.mul_lt_mul_of_pos_left hlt24 (by decide)
  have hk_lt_B : k < B := by rw [hB_def]; exact Nat.lt_two_pow_self
  have hB_le_B4 : B ≤ B ^ 4 := by
    calc B = B ^ 1 := (Nat.pow_one B).symm
      _ ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hexp : k * 24 + 1 ≤ sidonMod B := by
    rw [sidonMod_eq]; omega
  exact lt_of_lt_of_le hw2 (Nat.pow_le_pow_right (by decide) hexp)

/-! ## Section 2: Height-24 `B`-ary Fusion Max-Heap -/

/-- Height-24 `B`-ary max-heap of `FusionMaxNode B w` nodes (levels `0..23`, root at `(23, 0)`). -/
structure FusionMaxHeap (B w : ℕ) where
  /-- Level-indexed array of `FusionMaxNode B w` heap nodes (`level ∈ Fin 24`, index `idx`). -/
  nodes : Fin 24 → ℕ → FusionMaxNode B w

/-- All-empty height-24 fusion max-heap. -/
def FusionMaxHeap.empty (B w : ℕ) : FusionMaxHeap B w :=
  ⟨fun _ _ => FusionMaxNode.empty B w⟩

/-- Replace slot `c` of a single `FusionMaxNode B w` with optional key `v`. -/
def FusionMaxHeap.updateNode {B w : ℕ} (nd : FusionMaxNode B w) (c : Fin B) (v : Option ℕ) :
    FusionMaxNode B w :=
  let nd1 := nd.delete c
  match v with
  | none => nd1
  | some k => nd1.insert c k

/-- Maximum stored key inside a `FusionMaxNode B w`, or `none` if empty. -/
def FusionMaxHeap.nodeMaxKey {B w : ℕ} (nd : FusionMaxNode B w) : Option ℕ :=
  nd.findMax.map nd.keys

/-- Bottom-up path update over `rem` remaining levels starting at `(ℓ, idx, c)`. -/
def FusionMaxHeap.climb {B w : ℕ} (hB : 0 < B) :
    (rem ℓ : ℕ) → (hℓ : ℓ + rem = 24) → ℕ → Fin B → Option ℕ →
    FusionMaxHeap B w → FusionMaxHeap B w
  | 0, _, _, _, _, _, h => h
  | rem + 1, ℓ, hℓ, idx, c, v, h =>
    let lev : Fin 24 := ⟨ℓ, by omega⟩
    let nd' := FusionMaxHeap.updateNode (h.nodes lev idx) c v
    let h' : FusionMaxHeap B w :=
      ⟨fun lev' idx' => if lev' = lev ∧ idx' = idx then nd' else h.nodes lev' idx'⟩
    let parentVal := FusionMaxHeap.nodeMaxKey nd'
    FusionMaxHeap.climb hB rem (ℓ + 1) (by omega)
      (idx / B) ⟨idx % B, Nat.mod_lt idx hB⟩ parentVal h'

/-- Update leaf slot `s : Fin w` to `val : Option ℕ` (key `blk * w + s.val`) in `24` steps. -/
def FusionMaxHeap.setSlot {B w : ℕ} (hB : 0 < B) (h : FusionMaxHeap B w) (s : Fin w)
    (val : Option ℕ) : FusionMaxHeap B w :=
  FusionMaxHeap.climb hB 24 0 rfl (s.val / B) ⟨s.val % B, Nat.mod_lt s.val hB⟩
    (val.map (fun blk => blk * w + s.val)) h

/-- Maximum composite key stored in the root node `(23, 0)`. -/
def FusionMaxHeap.findMax {B w : ℕ} (h : FusionMaxHeap B w) : Option ℕ :=
  FusionMaxHeap.nodeMaxKey (h.nodes ⟨23, by decide⟩ 0)

/-! ### Section 2.1: Structural Invariants and `updateNode` Lemmas -/

/-- Every node in the height-24 heap satisfies `FusionMaxNode.Inv`. -/
def FusionMaxHeap.AllNodesInv {B w : ℕ} (h : FusionMaxHeap B w) : Prop :=
  ∀ (ℓ : Fin 24) (idx : ℕ), (h.nodes ℓ idx).Inv

/-- Every active slot `(ℓ, idx, c)` stores a composite key `< 2^(2*w)` whose residue mod `w` lies
in the subtree `[ (idx * B + c) * B^ℓ, (idx * B + c + 1) * B^ℓ )`. -/
def FusionMaxHeap.SlotRangeOk {B w : ℕ} (h : FusionMaxHeap B w) : Prop :=
  ∀ (ℓ : Fin 24) (idx : ℕ) (c : Fin B),
    (h.nodes ℓ idx).active c = true →
      (h.nodes ℓ idx).keys c < 2 ^ (2 * w) ∧
      (h.nodes ℓ idx).keys c % w < w ∧
      ((h.nodes ℓ idx).keys c % w) / B ^ ℓ.val = idx * B + c.val

/-- Exact leaf/internal agreement at level `ℓ` and node `(idx, c)`. -/
def FusionMaxHeap.LevelMatch {B w : ℕ} (h : FusionMaxHeap B w) (vals : Fin w → Option ℕ)
    (ℓ : ℕ) (hℓ : ℓ < 24) (idx : ℕ) (c : Fin B) : Prop :=
  let nd := h.nodes ⟨ℓ, hℓ⟩ idx
  match ℓ with
  | 0 =>
    if hlt : idx * B + c.val < w then
      nd.active c = (vals ⟨idx * B + c.val, hlt⟩).isSome ∧
      ∀ blk, vals ⟨idx * B + c.val, hlt⟩ = some blk →
        nd.keys c = blk * w + (idx * B + c.val)
    else
      nd.active c = false
  | ℓ₀ + 1 =>
    let child := h.nodes ⟨ℓ₀, by omega⟩ (idx * B + c.val)
    nd.active c = (FusionMaxHeap.nodeMaxKey child).isSome ∧
    ∀ k, FusionMaxHeap.nodeMaxKey child = some k → nd.keys c = k

/-- Full heap invariant with respect to slot table `vals : Fin w → Option ℕ`. -/
def FusionMaxHeap.Inv {B w : ℕ} (h : FusionMaxHeap B w) (vals : Fin w → Option ℕ) : Prop :=
  (∀ s : Fin w, ∀ blk, vals s = some blk → blk < 2 ^ w) ∧
  h.AllNodesInv ∧
  h.SlotRangeOk ∧
  ∀ (ℓ : ℕ) (hℓ : ℓ < 24) (idx : ℕ) (c : Fin B), h.LevelMatch vals ℓ hℓ idx c

private theorem mul_add_div_right {a b c : ℕ} (hb : 0 < b) (hc : c < b) :
    (a * b + c) / b = a := by
  rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hc, Nat.add_zero]

private theorem div_pow_succ_left (x B n : ℕ) : (x / B) / B ^ n = x / B ^ (n + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

private theorem compKey_lt {w blk s : ℕ} (hblk : blk < 2 ^ w) (hs : s < w) :
    blk * w + s < 2 ^ (2 * w) := by
  have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
  have h1 : blk * w + s < (blk + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (blk + 1) * w ≤ 2 ^ w * 2 ^ w :=
    Nat.mul_le_mul hblk (le_of_lt hw_lt)
  rw [show 2 * w = w + w by omega, Nat.pow_add]
  exact lt_of_lt_of_le h1 h2

theorem FusionMaxHeap.inv_empty (B w : ℕ) :
    (FusionMaxHeap.empty B w).Inv (fun _ => none) := by
  refine ⟨fun _ _ h => by simp at h, fun _ _ => FusionMaxNode.inv_empty B w,
    fun _ _ _ h => by simp [FusionMaxHeap.empty] at h,
    fun ℓ hℓ idx c => ?_⟩
  unfold LevelMatch
  cases ℓ with
  | zero =>
    split_ifs
    · exact ⟨rfl, fun _ h => by simp at h⟩
    · rfl
  | succ ℓ₀ =>
    have hnone : FusionMaxHeap.nodeMaxKey (FusionMaxNode.empty B w) = none := by
      unfold FusionMaxHeap.nodeMaxKey
      simp
    dsimp only [FusionMaxHeap.empty]
    rw [hnone]
    exact ⟨rfl, fun _ h => by simp at h⟩

private theorem updateNode_spec {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w)
    (hbw : 2 * w < 2 ^ sidonMod B) {nd : FusionMaxNode B w} (hinv : nd.Inv)
    {ℓ idx : ℕ} (hrange : ∀ c' : Fin B, nd.active c' = true →
      nd.keys c' < 2 ^ (2 * w) ∧ nd.keys c' % w < w ∧
      (nd.keys c' % w) / B ^ ℓ = idx * B + c'.val)
    (c : Fin B) (v : Option ℕ)
    (hv : ∀ k, v = some k → k < 2 ^ (2 * w) ∧ k % w < w ∧ (k % w) / B ^ ℓ = idx * B + c.val) :
    let nd' := FusionMaxHeap.updateNode nd c v
    nd'.Inv ∧
    (∀ c' : Fin B, nd'.active c' = if c' = c then v.isSome else nd.active c') ∧
    (∀ k, v = some k → nd'.keys c = k) ∧
    (∀ c' : Fin B, c' ≠ c → nd.active c' = true → nd'.keys c' = nd.keys c') ∧
    (∀ c' : Fin B, nd'.active c' = true →
      nd'.keys c' < 2 ^ (2 * w) ∧ nd'.keys c' % w < w ∧
      (nd'.keys c' % w) / B ^ ℓ = idx * B + c'.val) := by
  have hdel_inv : (nd.delete c).Inv := FusionMaxNode.delete_inv hB hw hbw hinv c
  have hdel_act : ∀ c' : Fin B, (nd.delete c).active c' = if c' = c then false else nd.active c' :=
    FusionMaxNode.delete_active hinv c
  have hdel_keys : ∀ c' : Fin B, c' ≠ c → nd.active c' = true →
      (nd.delete c).keys c' = nd.keys c' := fun c' hne ha =>
    FusionMaxNode.delete_keys hinv c (by rw [hdel_act]; simp [hne, ha])
  cases v with
  | none =>
    dsimp only [FusionMaxHeap.updateNode]
    refine ⟨hdel_inv, hdel_act, fun _ h => by simp at h, hdel_keys, fun c' ha' => ?_⟩
    rw [hdel_act] at ha'
    have hne : c' ≠ c := fun h => by subst h; simp at ha'
    have ha : nd.active c' = true := by simpa [hne] using ha'
    rw [hdel_keys c' hne ha]; exact hrange c' ha
  | some k =>
    dsimp only [FusionMaxHeap.updateNode]
    obtain ⟨hk_lt, hk_mod, hk_div⟩ := hv k rfl
    have hslot : (nd.delete c).active c = false := by rw [hdel_act]; simp
    have hfresh : ∀ c' : Fin B, (nd.delete c).active c' = true → (nd.delete c).keys c' ≠ k := by
      intro c' ha' heq
      rw [hdel_act] at ha'
      have hne : c' ≠ c := fun h => by subst h; simp at ha'
      have ha : nd.active c' = true := by simpa [hne] using ha'
      rw [hdel_keys c' hne ha] at heq
      have hr := (hrange c' ha).2.2
      rw [heq, hk_div] at hr
      have hcval : c'.val = c.val := by omega
      exact hne (Fin.ext hcval)
    have hins_inv : ((nd.delete c).insert c k).Inv :=
      FusionMaxNode.insert_inv hB hw hbw hdel_inv hslot hk_lt hfresh
    have hins_act : ∀ c' : Fin B, ((nd.delete c).insert c k).active c' =
        if c' = c then true else nd.active c' := fun c' => by
      rw [FusionMaxNode.insert_active]
      by_cases hcc : c' = c
      · subst hcc; simp
      · rw [Function.update_of_ne hcc, hdel_act]; simp [hcc]
    have hins_kc : ((nd.delete c).insert c k).keys c = k := by
      rw [FusionMaxNode.insert_keys, Function.update_self]
    have hins_kold : ∀ c' : Fin B, c' ≠ c → nd.active c' = true →
        ((nd.delete c).insert c k).keys c' = nd.keys c' := fun c' hne ha => by
      rw [FusionMaxNode.insert_keys, Function.update_of_ne hne]
      exact hdel_keys c' hne ha
    refine ⟨hins_inv, hins_act, fun _ h => by cases h; exact hins_kc, hins_kold, fun c' ha' => ?_⟩
    by_cases hcc : c' = c
    · subst hcc; rw [hins_kc]; exact ⟨hk_lt, hk_mod, hk_div⟩
    · rw [hins_act] at ha'
      have ha : nd.active c' = true := by simpa [hcc] using ha'
      rw [hins_kold c' hcc ha]; exact hrange c' ha

private theorem nodeMaxKey_spec {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w)
    {nd : FusionMaxNode B w} (hinv : nd.Inv) :
    (FusionMaxHeap.nodeMaxKey nd = none ↔ ∀ c : Fin B, nd.active c = false) ∧
    (∀ k, FusionMaxHeap.nodeMaxKey nd = some k →
      ∃ c : Fin B, nd.active c = true ∧ nd.keys c = k ∧
        ∀ c' : Fin B, nd.active c' = true → nd.keys c' ≤ k) := by
  have hf := FusionMaxNode.findMax_spec hB hw hinv
  unfold FusionMaxHeap.nodeMaxKey
  cases hfm : nd.findMax with
  | none =>
    rw [hfm] at hf
    exact ⟨⟨fun _ => hf, fun _ => rfl⟩, fun _ h => by simp at h⟩
  | some m =>
    rw [hfm] at hf
    refine ⟨⟨fun h => by simp at h, fun hall => ?_⟩, fun k hk => ?_⟩
    · have h1 := hf.1; rw [hall m] at h1; exact Bool.noConfusion h1
    · simp only [Option.map_some, Option.some.injEq] at hk
      exact ⟨m, hf.1, hk, fun c' hc' => hk ▸ hf.2 c' hc'⟩

/-! ### Section 2.2: `climb` Invariant Preservation and `setSlot_inv` -/

private theorem climb_inv {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w)
    (hbw : 2 * w < 2 ^ sidonMod B) (vals : Fin w → Option ℕ)
    (hvals : ∀ s : Fin w, ∀ blk, vals s = some blk → blk < 2 ^ w) :
    ∀ (rem ℓ : ℕ) (hℓ : ℓ + rem = 24) (idx : ℕ) (c : Fin B) (v : Option ℕ)
      (h : FusionMaxHeap B w),
      h.AllNodesInv →
      h.SlotRangeOk →
      (∀ ℓ' (hℓ' : ℓ' < 24), ℓ' < ℓ → ∀ idx' c', h.LevelMatch vals ℓ' hℓ' idx' c') →
      (∀ (hℓlt : ℓ < 24) idx' c', ¬(idx' = idx ∧ c' = c) →
        h.LevelMatch vals ℓ hℓlt idx' c') →
      (∀ ℓ' (hℓ' : ℓ' < 24), ℓ < ℓ' → ∀ idx' c',
        ¬(idx' = idx / B ^ (ℓ' - ℓ) ∧ c'.val = (idx / B ^ (ℓ' - ℓ - 1)) % B) →
        h.LevelMatch vals ℓ' hℓ' idx' c') →
      (∀ (hℓlt : ℓ < 24), match ℓ with
        | 0 =>
          if hlt : idx * B + c.val < w then
            v = (vals ⟨idx * B + c.val, hlt⟩).map (fun blk => blk * w + (idx * B + c.val))
          else v = none
        | ℓ₀ + 1 => v = FusionMaxHeap.nodeMaxKey (h.nodes ⟨ℓ₀, by omega⟩ (idx * B + c.val))) →
      (∀ k, v = some k → k < 2 ^ (2 * w) ∧ k % w < w ∧ (k % w) / B ^ ℓ = idx * B + c.val) →
      (FusionMaxHeap.climb (by omega : 0 < B) rem ℓ hℓ idx c v h).Inv vals := by
  intro rem
  induction rem with
  | zero =>
    intro ℓ hℓ idx c v h hAll hRng hBelow _ _ _ _
    have h24 : ℓ = 24 := by omega
    subst h24
    exact ⟨hvals, hAll, hRng, fun ℓ' hℓ' idx' c' => hBelow ℓ' hℓ' hℓ' idx' c'⟩
  | succ rem ih =>
    intro ℓ hℓ idx c v h hAll hRng hBelow hCur hAbove hvMatch hvRng
    unfold FusionMaxHeap.climb
    set lev : Fin 24 := ⟨ℓ, by omega⟩
    have hupd := updateNode_spec hB hw hbw (hAll lev idx) (hRng lev idx) c v hvRng
    set nd' := FusionMaxHeap.updateNode (h.nodes lev idx) c v
    set h' : FusionMaxHeap B w :=
      ⟨fun lev' idx' => if lev' = lev ∧ idx' = idx then nd' else h.nodes lev' idx'⟩
    have hAll' : h'.AllNodesInv := fun lev' idx' => by
      dsimp only [h']; split_ifs
      · exact hupd.1
      · exact hAll lev' idx'
    have hRng' : h'.SlotRangeOk := fun lev' idx' c' ha' => by
      dsimp only [h'] at ha' ⊢
      split_ifs at ha' ⊢ with heq
      · rcases heq with ⟨rfl, rfl⟩
        exact hupd.2.2.2.2 c' ha'
      · exact hRng lev' idx' c' ha'
    have hNodeEq : ∀ (lev' : Fin 24) (idx' : ℕ), ¬(lev' = lev ∧ idx' = idx) →
        h'.nodes lev' idx' = h.nodes lev' idx' := fun lev' idx' hne => by
      dsimp only [h']; rw [ite_eq_right_iff.mpr (fun heq => absurd heq hne)]
    have hMatch_lev : ∀ idx' c', h'.LevelMatch vals ℓ (by omega) idx' c' := by
      intro idx' c'
      by_cases hsame : idx' = idx ∧ c' = c
      · obtain ⟨hidx, hc⟩ := hsame
        subst idx'; subst c'
        have hvM := hvMatch (by omega)
        unfold FusionMaxHeap.LevelMatch
        have hnd_eq : h'.nodes ⟨ℓ, by omega⟩ idx = nd' := by
          dsimp only [h', lev]; simp
        cases ℓ with
        | zero =>
          dsimp only at hnd_eq hvM ⊢
          rw [hnd_eq]
          split_ifs at hvM ⊢ with hlt
          · rw [hupd.2.1 c]; simp only [↓reduceIte, hvM]
            cases hval : vals ⟨idx * B + c.val, hlt⟩ with
            | none => exact ⟨rfl, fun _ h => by simp at h⟩
            | some blk =>
              exact ⟨rfl, fun blk' hb => by
                cases hb; exact hupd.2.2.1 _ (by simp [hvM, hval])⟩
          · rw [hupd.2.1 c]; simp [hvM]
        | succ ℓ₀ =>
          dsimp only at hnd_eq hvM ⊢
          have hchild_eq : h'.nodes ⟨ℓ₀, by omega⟩ (idx * B + c.val) =
              h.nodes ⟨ℓ₀, by omega⟩ (idx * B + c.val) :=
            hNodeEq ⟨ℓ₀, by omega⟩ _ (fun h1 => by
              have : ℓ₀ = ℓ₀ + 1 := congrArg Fin.val h1.1; omega)
          rw [hnd_eq, hchild_eq, hupd.2.1 c, ite_eq_left_iff.mpr (fun hne => absurd rfl hne), hvM]
          exact ⟨rfl, fun k hk => hupd.2.2.1 k (hvM.trans hk)⟩
      · have hold := hCur (by omega) idx' c' hsame
        unfold FusionMaxHeap.LevelMatch at hold ⊢
        by_cases hi : idx' = idx
        · subst hi
          have hcne : c' ≠ c := fun h1 => hsame ⟨rfl, h1⟩
          have hnd_eq : h'.nodes ⟨ℓ, by omega⟩ idx' = nd' := by
            dsimp only [h', lev]; simp
          cases ℓ with
          | zero =>
            dsimp only at hnd_eq hold ⊢
            rw [hnd_eq, hupd.2.1 c', ite_eq_right_iff.mpr (fun h1 => absurd h1 hcne)]
            split_ifs at hold ⊢ with hlt
            · refine ⟨hold.1, fun blk hb => ?_⟩
              have ha : (h.nodes ⟨0, by omega⟩ idx').active c' = true := by
                rw [hold.1, hb]; rfl
              rw [hupd.2.2.2.1 c' hcne ha]; exact hold.2 blk hb
            · exact hold
          | succ ℓ₀ =>
            dsimp only at hnd_eq hold ⊢
            have hchild_eq : h'.nodes ⟨ℓ₀, by omega⟩ (idx' * B + c'.val) =
                h.nodes ⟨ℓ₀, by omega⟩ (idx' * B + c'.val) :=
              hNodeEq ⟨ℓ₀, by omega⟩ _ (fun h1 => by
                have : ℓ₀ = ℓ₀ + 1 := congrArg Fin.val h1.1; omega)
            rw [hnd_eq, hchild_eq, hupd.2.1 c', ite_eq_right_iff.mpr (fun h1 => absurd h1 hcne)]
            refine ⟨hold.1, fun k hk => ?_⟩
            have ha : (h.nodes ⟨ℓ₀ + 1, by omega⟩ idx').active c' = true := by
              rw [hold.1, hk]; rfl
            rw [hupd.2.2.2.1 c' hcne ha]; exact hold.2 k hk
        · have hnd_eq : h'.nodes ⟨ℓ, by omega⟩ idx' = h.nodes ⟨ℓ, by omega⟩ idx' :=
            hNodeEq ⟨ℓ, by omega⟩ idx' (fun h1 => hi h1.2)
          cases ℓ with
          | zero => dsimp only at hnd_eq hold ⊢; rw [hnd_eq]; exact hold
          | succ ℓ₀ =>
            dsimp only at hnd_eq hold ⊢
            have hchild_eq : h'.nodes ⟨ℓ₀, by omega⟩ (idx' * B + c'.val) =
                h.nodes ⟨ℓ₀, by omega⟩ (idx' * B + c'.val) :=
              hNodeEq ⟨ℓ₀, by omega⟩ _ (fun h1 => by
                have : ℓ₀ = ℓ₀ + 1 := congrArg Fin.val h1.1; omega)
            rw [hnd_eq, hchild_eq]; exact hold
    have hBelow' : ∀ ℓ' (hℓ' : ℓ' < 24), ℓ' < ℓ + 1 → ∀ idx' c',
        h'.LevelMatch vals ℓ' hℓ' idx' c' := by
      intro ℓ' hℓ' hlt idx' c'
      by_cases heq : ℓ' = ℓ
      · subst heq; exact hMatch_lev idx' c'
      · have hlt' : ℓ' < ℓ := by omega
        have hold := hBelow ℓ' hℓ' hlt' idx' c'
        unfold FusionMaxHeap.LevelMatch at hold ⊢
        have hnd_eq : h'.nodes ⟨ℓ', hℓ'⟩ idx' = h.nodes ⟨ℓ', hℓ'⟩ idx' :=
          hNodeEq ⟨ℓ', hℓ'⟩ idx' (fun h1 => by
            have : ℓ' = ℓ := congrArg Fin.val h1.1; omega)
        cases ℓ' with
        | zero => dsimp only at hnd_eq hold ⊢; rw [hnd_eq]; exact hold
        | succ ℓ₀ =>
          dsimp only at hnd_eq hold ⊢
          have hchild_eq : h'.nodes ⟨ℓ₀, by omega⟩ (idx' * B + c'.val) =
              h.nodes ⟨ℓ₀, by omega⟩ (idx' * B + c'.val) :=
            hNodeEq ⟨ℓ₀, by omega⟩ _ (fun h1 => by
              have : ℓ₀ = ℓ := congrArg Fin.val h1.1; omega)
          rw [hnd_eq, hchild_eq]; exact hold
    have hCur' : ∀ (hℓ1 : ℓ + 1 < 24) idx' c',
        ¬(idx' = idx / B ∧ c' = ⟨idx % B, Nat.mod_lt idx (by omega)⟩) →
        h'.LevelMatch vals (ℓ + 1) hℓ1 idx' c' := by
      intro hℓ1 idx' c' hne
      have hne_val : ¬(idx' = idx / B ^ (ℓ + 1 - ℓ) ∧
          c'.val = (idx / B ^ (ℓ + 1 - ℓ - 1)) % B) := by
        simp only [show ℓ + 1 - ℓ = 1 by omega, Nat.pow_one, Nat.sub_self,
          Nat.pow_zero, Nat.div_one]
        intro ⟨h1, h2⟩; exact hne ⟨h1, Fin.ext h2⟩
      have hold := hAbove (ℓ + 1) hℓ1 (by omega) idx' c' hne_val
      unfold FusionMaxHeap.LevelMatch at hold ⊢
      have hnd_eq : h'.nodes ⟨ℓ + 1, hℓ1⟩ idx' = h.nodes ⟨ℓ + 1, hℓ1⟩ idx' :=
        hNodeEq ⟨ℓ + 1, hℓ1⟩ idx' (fun h1 => by
          have : ℓ + 1 = ℓ := congrArg Fin.val h1.1; omega)
      have hchild_ne : idx' * B + c'.val ≠ idx := by
        intro heq
        have h1 : idx' = idx / B := by
          rw [← heq, mul_add_div_right (by omega) c'.isLt]
        have h2 : c'.val = idx % B := by
          rw [← heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c'.isLt]
        exact hne ⟨h1, Fin.ext h2⟩
      have hchild_eq : h'.nodes ⟨ℓ, by omega⟩ (idx' * B + c'.val) =
          h.nodes ⟨ℓ, by omega⟩ (idx' * B + c'.val) :=
        hNodeEq ⟨ℓ, by omega⟩ _ (fun h1 => hchild_ne h1.2)
      dsimp only at hnd_eq hchild_eq hold ⊢
      rw [hnd_eq, hchild_eq]; exact hold
    have hAbove' : ∀ ℓ' (hℓ' : ℓ' < 24), ℓ + 1 < ℓ' → ∀ idx' c',
        ¬(idx' = (idx / B) / B ^ (ℓ' - (ℓ + 1)) ∧
          c'.val = ((idx / B) / B ^ (ℓ' - (ℓ + 1) - 1)) % B) →
        h'.LevelMatch vals ℓ' hℓ' idx' c' := by
      intro ℓ' hℓ' hgt idx' c' hne
      have hdiv1 : (idx / B) / B ^ (ℓ' - (ℓ + 1)) = idx / B ^ (ℓ' - ℓ) := by
        rw [div_pow_succ_left, show ℓ' - (ℓ + 1) + 1 = ℓ' - ℓ by omega]
      have hdiv2 : (idx / B) / B ^ (ℓ' - (ℓ + 1) - 1) = idx / B ^ (ℓ' - ℓ - 1) := by
        rw [div_pow_succ_left, show ℓ' - (ℓ + 1) - 1 + 1 = ℓ' - ℓ - 1 by omega]
      rw [hdiv1, hdiv2] at hne
      have hold := hAbove ℓ' hℓ' (by omega) idx' c' hne
      unfold FusionMaxHeap.LevelMatch at hold ⊢
      cases ℓ' with
      | zero => omega
      | succ ℓ₀ =>
        have hnd_eq : h'.nodes ⟨ℓ₀ + 1, hℓ'⟩ idx' = h.nodes ⟨ℓ₀ + 1, hℓ'⟩ idx' :=
          hNodeEq ⟨ℓ₀ + 1, hℓ'⟩ idx' (fun h1 => by
            have : ℓ₀ + 1 = ℓ := congrArg Fin.val h1.1; omega)
        have hchild_eq : h'.nodes ⟨ℓ₀, by omega⟩ (idx' * B + c'.val) =
            h.nodes ⟨ℓ₀, by omega⟩ (idx' * B + c'.val) :=
          hNodeEq ⟨ℓ₀, by omega⟩ _ (fun h1 => by
            have : ℓ₀ = ℓ := congrArg Fin.val h1.1; omega)
        dsimp only at hnd_eq hchild_eq hold ⊢
        rw [hnd_eq, hchild_eq]; exact hold
    have hvMatch' : ∀ (hℓ1 : ℓ + 1 < 24),
        FusionMaxHeap.nodeMaxKey nd' =
          FusionMaxHeap.nodeMaxKey (h'.nodes ⟨ℓ, by omega⟩ (idx / B * B + idx % B)) := fun _ => by
      have hmul : idx / B * B + idx % B = idx := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod idx B
      rw [hmul]; dsimp only [h', lev]; simp
    have hvRng' : ∀ k, FusionMaxHeap.nodeMaxKey nd' = some k →
        k < 2 ^ (2 * w) ∧ k % w < w ∧
        (k % w) / B ^ (ℓ + 1) = idx / B * B + idx % B := by
      intro k hk
      obtain ⟨m, hm_act, hm_k, _⟩ := (nodeMaxKey_spec hB hw hupd.1).2 k hk
      obtain ⟨hk1, hk2, hk3⟩ := hupd.2.2.2.2 m hm_act
      rw [hm_k] at hk1 hk2 hk3
      refine ⟨hk1, hk2, ?_⟩
      have hmul : idx / B * B + idx % B = idx := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod idx B
      rw [hmul, Nat.pow_succ, ← Nat.div_div_eq_div_mul, hk3,
        mul_add_div_right (by omega) m.isLt]
    exact ih (ℓ + 1) (by omega) (idx / B) ⟨idx % B, Nat.mod_lt idx (by omega)⟩
      (FusionMaxHeap.nodeMaxKey nd') h' hAll' hRng' hBelow' hCur' hAbove' hvMatch' hvRng'

/-- Updating a single slot `s : Fin w` in `FusionMaxHeap` preserves the full heap invariant. -/
theorem FusionMaxHeap.setSlot_inv {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w)
    (hbw : 2 * w < 2 ^ sidonMod B) {h : FusionMaxHeap B w} {vals : Fin w → Option ℕ}
    (hinv : h.Inv vals) (s : Fin w) (val : Option ℕ)
    (hval : ∀ blk, val = some blk → blk < 2 ^ w) :
    (h.setSlot (by omega) s val).Inv (Function.update vals s val) := by
  obtain ⟨hvals, hAll, hRng, hMatch⟩ := hinv
  have hvals' : ∀ s' : Fin w, ∀ blk, Function.update vals s val s' = some blk → blk < 2 ^ w := by
    intro s' blk hb
    by_cases hs : s' = s
    · subst hs; simp only [Function.update_self] at hb; exact hval blk hb
    · rw [Function.update_of_ne hs] at hb; exact hvals s' blk hb
  unfold FusionMaxHeap.setSlot
  refine climb_inv hB hw hbw (Function.update vals s val) hvals' 24 0 rfl (s.val / B)
    ⟨s.val % B, Nat.mod_lt s.val (by omega)⟩ (val.map (fun blk => blk * w + s.val)) h
    hAll hRng (fun _ _ hlt => by omega) ?_ ?_ ?_ ?_
  · intro _ idx' c' hne
    have hne_s : idx' * B + c'.val ≠ s.val := by
      intro heq
      have h1 : idx' = s.val / B := by
        rw [← heq, mul_add_div_right (by omega) c'.isLt]
      have h2 : c'.val = s.val % B := by
        rw [← heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c'.isLt]
      exact hne ⟨h1, Fin.ext h2⟩
    have hold := hMatch 0 (by decide) idx' c'
    unfold FusionMaxHeap.LevelMatch at hold ⊢
    split_ifs at hold ⊢ with hlt
    · have hfin_ne : (⟨idx' * B + c'.val, hlt⟩ : Fin w) ≠ s := fun e => hne_s (congrArg Fin.val e)
      rw [Function.update_of_ne hfin_ne]; exact hold
    · exact hold
  · intro ℓ' hℓ' hgt idx' c' _
    have hold := hMatch ℓ' hℓ' idx' c'
    unfold FusionMaxHeap.LevelMatch at hold ⊢
    cases ℓ' with
    | zero => omega
    | succ ℓ₀ => exact hold
  · intro _
    have hmul : s.val / B * B + s.val % B = s.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod s.val B
    dsimp only
    simp only [hmul, s.isLt, ↓reduceDIte, Function.update_self]
  · intro k hk
    cases val with
    | none => simp at hk
    | some blk =>
      simp only [Option.map_some, Option.some.injEq] at hk
      subst hk
      have hmul : s.val / B * B + s.val % B = s.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod s.val B
      refine ⟨compKey_lt (hval blk rfl) s.isLt, ?_, ?_⟩
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s.isLt]; exact s.isLt
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s.isLt, Nat.pow_zero, Nat.div_one, hmul]

/-! ### Section 2.3: Subtree Maximum Theorem and Root `findMax_spec` -/

private theorem subtree_max_spec {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w)
    {h : FusionMaxHeap B w} {vals : Fin w → Option ℕ} (hinv : h.Inv vals) :
    ∀ (ℓ : ℕ) (hℓ : ℓ < 24) (idx : ℕ),
      (FusionMaxHeap.nodeMaxKey (h.nodes ⟨ℓ, hℓ⟩ idx) = none ↔
        ∀ s : Fin w, s.val / B ^ (ℓ + 1) = idx → vals s = none) ∧
      (∀ k, FusionMaxHeap.nodeMaxKey (h.nodes ⟨ℓ, hℓ⟩ idx) = some k →
        ∃ s : Fin w, ∃ blk, s.val / B ^ (ℓ + 1) = idx ∧ vals s = some blk ∧
          k = blk * w + s.val ∧
          ∀ s' : Fin w, ∀ blk', s'.val / B ^ (ℓ + 1) = idx → vals s' = some blk' →
            blk' * w + s'.val ≤ k) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro hℓ idx
    have hnm := nodeMaxKey_spec hB hw (hinv.2.1 ⟨0, hℓ⟩ idx)
    constructor
    · rw [hnm.1]
      constructor
      · intro hall s hs
        have hdiv : idx * B + s.val % B = s.val := by
          rw [← hs, Nat.pow_one, Nat.mul_comm]; exact Nat.div_add_mod s.val B
        have hm := hinv.2.2.2 0 hℓ idx ⟨s.val % B, Nat.mod_lt s.val (by omega)⟩
        unfold FusionMaxHeap.LevelMatch at hm
        simp only [hdiv, s.isLt, ↓reduceDIte] at hm
        have hf := hall ⟨s.val % B, Nat.mod_lt s.val (by omega)⟩
        rw [hf] at hm
        cases hv : vals s with
        | none => rfl
        | some blk => rw [hv] at hm; simp at hm
      · intro hall c
        have hm := hinv.2.2.2 0 hℓ idx c
        unfold FusionMaxHeap.LevelMatch at hm
        split_ifs at hm with hlt
        · have hdiv : (idx * B + c.val) / B ^ 1 = idx := by
            rw [Nat.pow_one, mul_add_div_right (by omega) c.isLt]
          rw [hm.1, hall ⟨idx * B + c.val, hlt⟩ hdiv]; rfl
        · exact hm
    · intro k hk
      obtain ⟨c, hc_act, hc_k, hc_max⟩ := hnm.2 k hk
      have hm := hinv.2.2.2 0 hℓ idx c
      unfold FusionMaxHeap.LevelMatch at hm
      split_ifs at hm with hlt
      · cases hv : vals ⟨idx * B + c.val, hlt⟩ with
        | none => rw [hv] at hm; rw [hm.1] at hc_act; simp at hc_act
        | some blk =>
          have hdiv : (idx * B + c.val) / B ^ 1 = idx := by
            rw [Nat.pow_one, mul_add_div_right (by omega) c.isLt]
          refine ⟨⟨idx * B + c.val, hlt⟩, blk, hdiv, hv, (hc_k.symm.trans (hm.2 blk hv)), ?_⟩
          intro s' blk' hs' hv'
          let c' : Fin B := ⟨s'.val % B, Nat.mod_lt s'.val (by omega)⟩
          have hdiv' : idx * B + c'.val = s'.val := by
            rw [← hs', Nat.pow_one, Nat.mul_comm]; exact Nat.div_add_mod s'.val B
          have hm' := hinv.2.2.2 0 hℓ idx c'
          unfold FusionMaxHeap.LevelMatch at hm'
          simp only [hdiv', s'.isLt, ↓reduceDIte] at hm'
          have ha' : (h.nodes ⟨0, hℓ⟩ idx).active c' = true := by rw [hm'.1, hv']; rfl
          have hk' : (h.nodes ⟨0, hℓ⟩ idx).keys c' = blk' * w + s'.val := hm'.2 blk' hv'
          exact hk' ▸ hc_max c' ha'
      · rw [hm] at hc_act; exact Bool.noConfusion hc_act
  | succ ℓ₀ ih =>
    intro hℓ idx
    have hnm := nodeMaxKey_spec hB hw (hinv.2.1 ⟨ℓ₀ + 1, hℓ⟩ idx)
    constructor
    · rw [hnm.1]
      constructor
      · intro hall s hs
        let c : Fin B := ⟨(s.val / B ^ (ℓ₀ + 1)) % B, Nat.mod_lt _ (by omega)⟩
        have hchild_idx : s.val / B ^ (ℓ₀ + 1) = idx * B + c.val := by
          have h1 : (s.val / B ^ (ℓ₀ + 1)) / B = idx := by
            rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; exact hs
          rw [← h1, Nat.mul_comm]; exact (Nat.div_add_mod _ B).symm
        have hm := hinv.2.2.2 (ℓ₀ + 1) hℓ idx c
        unfold FusionMaxHeap.LevelMatch at hm
        dsimp only at hm
        have hf := hall c
        rw [hf] at hm
        have hnone :
            FusionMaxHeap.nodeMaxKey (h.nodes ⟨ℓ₀, by omega⟩ (idx * B + c.val)) = none := by
          cases hck : FusionMaxHeap.nodeMaxKey (h.nodes ⟨ℓ₀, by omega⟩ (idx * B + c.val)) with
          | none => rfl
          | some _ => rw [hck] at hm; simp at hm
        exact (ih (by omega) (idx * B + c.val)).1.mp hnone s hchild_idx
      · intro hall c
        have hm := hinv.2.2.2 (ℓ₀ + 1) hℓ idx c
        unfold FusionMaxHeap.LevelMatch at hm
        dsimp only at hm
        have hnone : FusionMaxHeap.nodeMaxKey (h.nodes ⟨ℓ₀, by omega⟩ (idx * B + c.val)) = none :=
          (ih (by omega) (idx * B + c.val)).1.mpr fun s hs => hall s (by
            rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hs,
              mul_add_div_right (by omega) c.isLt])
        rw [hm.1, hnone]; rfl
    · intro k hk
      obtain ⟨c, hc_act, hc_k, hc_max⟩ := hnm.2 k hk
      have hm := hinv.2.2.2 (ℓ₀ + 1) hℓ idx c
      unfold FusionMaxHeap.LevelMatch at hm
      dsimp only at hm
      cases hck : FusionMaxHeap.nodeMaxKey (h.nodes ⟨ℓ₀, by omega⟩ (idx * B + c.val)) with
      | none => rw [hck] at hm; rw [hm.1] at hc_act; simp at hc_act
      | some kc =>
        have hkc_eq : kc = k := (hm.2 kc hck).symm.trans hc_k
        subst hkc_eq
        obtain ⟨s, blk, hs_div, hs_val, hs_k, _⟩ := (ih (by omega) (idx * B + c.val)).2 kc hck
        have hs_idx : s.val / B ^ (ℓ₀ + 2) = idx := by
          rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hs_div,
            mul_add_div_right (by omega) c.isLt]
        refine ⟨s, blk, hs_idx, hs_val, hs_k, ?_⟩
        intro s' blk' hs' hv'
        let c' : Fin B := ⟨(s'.val / B ^ (ℓ₀ + 1)) % B, Nat.mod_lt _ (by omega)⟩
        have hchild_idx : s'.val / B ^ (ℓ₀ + 1) = idx * B + c'.val := by
          have h1 : (s'.val / B ^ (ℓ₀ + 1)) / B = idx := by
            rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; exact hs'
          rw [← h1, Nat.mul_comm]; exact (Nat.div_add_mod _ B).symm
        cases hck' : FusionMaxHeap.nodeMaxKey (h.nodes ⟨ℓ₀, by omega⟩ (idx * B + c'.val)) with
        | none =>
          have h0 := (ih (by omega) (idx * B + c'.val)).1.mp hck' s' hchild_idx
          rw [hv'] at h0; simp at h0
        | some kc' =>
          obtain ⟨_, _, _, _, _, hle'⟩ := (ih (by omega) (idx * B + c'.val)).2 kc' hck'
          have hm' := hinv.2.2.2 (ℓ₀ + 1) hℓ idx c'
          unfold FusionMaxHeap.LevelMatch at hm'
          have ha' : (h.nodes ⟨ℓ₀ + 1, hℓ⟩ idx).active c' = true := by rw [hm'.1, hck']; rfl
          have hk' : (h.nodes ⟨ℓ₀ + 1, hℓ⟩ idx).keys c' = kc' := hm'.2 kc' hck'
          exact le_trans (hle' s' blk' hchild_idx hv') (hk' ▸ hc_max c' ha')

/-- Root `findMax` returns the global maximum composite key `blk * w + s` across all `s : Fin w`. -/
theorem FusionMaxHeap.findMax_spec {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w)
    (h24 : w < B ^ 24) {h : FusionMaxHeap B w} {vals : Fin w → Option ℕ} (hinv : h.Inv vals) :
    (h.findMax = none ↔ ∀ s : Fin w, vals s = none) ∧
    (∀ k, h.findMax = some k →
      ∃ s : Fin w, ∃ blk, vals s = some blk ∧ k = blk * w + s.val ∧
        ∀ s' : Fin w, ∀ blk', vals s' = some blk' → blk' * w + s'.val ≤ k) := by
  have hsub := subtree_max_spec hB hw hinv 23 (by decide) 0
  have hdiv0 : ∀ s : Fin w, s.val / B ^ 24 = 0 := fun s =>
    Nat.div_eq_of_lt (lt_trans s.isLt h24)
  unfold FusionMaxHeap.findMax
  constructor
  · rw [hsub.1]
    exact ⟨fun hall s => hall s (hdiv0 s), fun hall s _ => hall s⟩
  · intro k hk
    obtain ⟨s, blk, _, hv, hkeq, hmax⟩ := hsub.2 k hk
    exact ⟨s, blk, hv, hkeq, fun s' blk' hv' => hmax s' blk' (hdiv0 s') hv'⟩

/-! ## Section 3: Unified `DynamicSubgroup w` (`O(1)` Worst-Case for All `w > 0`) -/

/-- Bounded-width fallback scan for `w < 262144` (takes `≤ 262144 = O(1)` steps). -/
def smallScanMax (w : ℕ) (vals : Fin w → Option ℕ) : ℕ → Option (Fin w × ℕ)
  | 0 => none
  | k + 1 =>
    let best := smallScanMax w vals k
    if hk : k < w then
      match vals ⟨k, hk⟩ with
      | none => best
      | some blk =>
        match best with
        | none => some (⟨k, hk⟩, blk)
        | some (sb, blkb) =>
          if blkb * w + sb.val < blk * w + k then some (⟨k, hk⟩, blk) else some (sb, blkb)
    else best

private theorem smallScanMax_spec (w : ℕ) (vals : Fin w → Option ℕ) :
    ∀ k ≤ w,
      (smallScanMax w vals k = none ↔ ∀ s : Fin w, s.val < k → vals s = none) ∧
      (∀ s blk, smallScanMax w vals k = some (s, blk) →
        s.val < k ∧ vals s = some blk ∧
        ∀ s' : Fin w, ∀ blk', s'.val < k → vals s' = some blk' →
          blk' * w + s'.val ≤ blk * w + s.val) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨⟨fun _ s hs => by omega, fun _ => rfl⟩, fun _ _ h => by simp [smallScanMax] at h⟩
  | succ k ih =>
    intro hkw
    have hlt : k < w := by omega
    obtain ⟨hnone, hsome⟩ := ih (by omega)
    unfold smallScanMax
    simp only [hlt, ↓reduceDIte]
    cases hv : vals ⟨k, hlt⟩ with
    | none =>
      refine ⟨⟨fun h s hs => ?_, fun hall => hnone.mpr fun s hs => hall s (by omega)⟩,
        fun s blk h => ?_⟩
      · by_cases hsk : s.val = k
        · have heq : s = ⟨k, hlt⟩ := Fin.ext hsk; rw [heq]; exact hv
        · exact hnone.mp h s (by omega)
      · obtain ⟨hs, hvs, hmax⟩ := hsome s blk h
        refine ⟨by omega, hvs, fun s' blk' hs' hv' => ?_⟩
        by_cases hsk : s'.val = k
        · have heq : s' = ⟨k, hlt⟩ := Fin.ext hsk; rw [heq, hv] at hv'; simp at hv'
        · exact hmax s' blk' (by omega) hv'
    | some blk =>
      dsimp only
      cases hprev : smallScanMax w vals k with
      | none =>
        refine ⟨⟨fun h => by simp at h, fun hall => ?_⟩, fun s b h => ?_⟩
        · have h0 := hall ⟨k, hlt⟩ (Nat.lt_succ_self k); rw [hv] at h0; simp at h0
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨Nat.lt_succ_self k, hv, fun s' blk' hs' hv' => ?_⟩
          by_cases hsk : s'.val = k
          · have heq : s' = ⟨k, hlt⟩ := Fin.ext hsk; rw [heq, hv] at hv'
            cases hv'; rw [hsk]
          · have h0 := hnone.mp hprev s' (by omega); rw [hv'] at h0; simp at h0
      | some p =>
        rcases p with ⟨sb, blkb⟩
        obtain ⟨hsb, hvsb, hmaxb⟩ := hsome sb blkb hprev
        dsimp only
        split_ifs with hcmp
        · refine ⟨⟨fun h => by simp at h, fun hall => ?_⟩, fun s b h => ?_⟩
          · have h0 := hall ⟨k, hlt⟩ (Nat.lt_succ_self k); rw [hv] at h0; simp at h0
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            refine ⟨Nat.lt_succ_self k, hv, fun s' blk' hs' hv' => ?_⟩
            by_cases hsk : s'.val = k
            · have heq : s' = ⟨k, hlt⟩ := Fin.ext hsk; rw [heq, hv] at hv'
              cases hv'; rw [hsk]
            · exact le_trans (hmaxb s' blk' (by omega) hv') (le_of_lt hcmp)
        · refine ⟨⟨fun h => by simp at h, fun hall => ?_⟩, fun s b h => ?_⟩
          · have h0 := hall ⟨k, hlt⟩ (Nat.lt_succ_self k); rw [hv] at h0; simp at h0
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            refine ⟨by omega, hvsb, fun s' blk' hs' hv' => ?_⟩
            by_cases hsk : s'.val = k
            · have heq : s' = ⟨k, hlt⟩ := Fin.ext hsk; rw [heq, hv] at hv'
              cases hv'; omega
            · exact hmaxb s' blk' (by omega) hv'

/-- Dynamic `w`-slot subgroup index for Section 5.3 (`fig:subgroup`): stores `Fin w → Option ℕ`
and (for `w ≥ 262144`) a synchronized height-24 `FusionMaxHeap (subgroupBranch w) w`. -/
structure DynamicSubgroup (w : ℕ) where
  /-- Optional unwritten block position stored at slot `s : Fin w`. -/
  vals : Fin w → Option ℕ
  /-- Synchronized height-24 fusion max-heap indexing active slots (for `w ≥ 262144`). -/
  heap : FusionMaxHeap (subgroupBranch w) w
  /-- Current number of occupied slots in the subgroup. -/
  size : ℕ

/-- Empty dynamic subgroup. -/
def DynamicSubgroup.empty (w : ℕ) : DynamicSubgroup w :=
  ⟨fun _ => none, FusionMaxHeap.empty (subgroupBranch w) w, 0⟩

/-- Invariant of `DynamicSubgroup w`. -/
def DynamicSubgroup.Inv {w : ℕ} (sg : DynamicSubgroup w) : Prop :=
  (∀ s : Fin w, ∀ blk, sg.vals s = some blk → blk < 2 ^ w) ∧
  sg.size = (Finset.univ.filter fun s : Fin w => (sg.vals s).isSome).card ∧
  (262144 ≤ w → sg.heap.Inv sg.vals)

theorem DynamicSubgroup.inv_empty (w : ℕ) : (DynamicSubgroup.empty w).Inv := by
  refine ⟨fun _ _ h => by simp [DynamicSubgroup.empty] at h, ?_, fun _ =>
    FusionMaxHeap.inv_empty (subgroupBranch w) w⟩
  simp [DynamicSubgroup.empty]

theorem DynamicSubgroup.empty_vals (w : ℕ) (s : Fin w) :
    (DynamicSubgroup.empty w).vals s = none := by rfl

theorem DynamicSubgroup.empty_size (w : ℕ) :
    (DynamicSubgroup.empty w).size = 0 := by rfl

theorem DynamicSubgroup.size_eq_card {w : ℕ} {sg : DynamicSubgroup w} (hinv : sg.Inv) :
    sg.size = (Finset.univ.filter fun s : Fin w => (sg.vals s).isSome).card := by
  exact hinv.2.1

/-- Update slot `s : Fin w` to `val : Option ℕ` (insert, delete, or overwrite) in `O(1)` time. -/
def DynamicSubgroup.setSlot {w : ℕ} (sg : DynamicSubgroup w) (s : Fin w) (val : Option ℕ) :
    DynamicSubgroup w :=
  let size' :=
    match sg.vals s, val with
    | none, some _ => sg.size + 1
    | some _, none => sg.size - 1
    | _, _ => sg.size
  let heap' :=
    if hw : 262144 ≤ w then
      sg.heap.setSlot (lt_of_lt_of_le (by decide) (subgroupBranch_ge_two hw)) s val
    else
      sg.heap
  ⟨Function.update sg.vals s val, heap', size'⟩

theorem DynamicSubgroup.setSlot_vals {w : ℕ} (sg : DynamicSubgroup w) (s : Fin w)
    (val : Option ℕ) :
    (sg.setSlot s val).vals = Function.update sg.vals s val := by rfl

theorem DynamicSubgroup.setSlot_size {w : ℕ} (sg : DynamicSubgroup w) (s : Fin w)
    (val : Option ℕ) :
    (sg.setSlot s val).size =
      match sg.vals s, val with
      | none, some _ => sg.size + 1
      | some _, none => sg.size - 1
      | _, _ => sg.size := by rfl

/-- Find a slot `(s, blk)` attaining the maximum block position `blk` in `O(1)` time. -/
def DynamicSubgroup.findMax {w : ℕ} (sg : DynamicSubgroup w) : Option (Fin w × ℕ) :=
  if 262144 ≤ w then
    match sg.heap.findMax with
    | none => none
    | some K =>
      if hs : K % w < w then some (⟨K % w, hs⟩, K / w) else none
  else
    smallScanMax w sg.vals w

/-- Find an active chain `(s, blk)` behind boundary `bound` (`bound < blk`) in `O(1)` time,
or return `none` iff all active chains in the subgroup satisfy `blk ≤ bound`. -/
def DynamicSubgroup.findInvalid {w : ℕ} (sg : DynamicSubgroup w) (bound : ℕ) :
    Option (Fin w × ℕ) :=
  match sg.findMax with
  | none => none
  | some (s, blk) => if bound < blk then some (s, blk) else none

private theorem card_filter_update {w : ℕ} (vals : Fin w → Option ℕ) (s : Fin w) (val : Option ℕ) :
    (Finset.univ.filter fun t : Fin w => (Function.update vals s val t).isSome).card =
      match vals s, val with
      | none, some _ => (Finset.univ.filter fun t : Fin w => (vals t).isSome).card + 1
      | some _, none => (Finset.univ.filter fun t : Fin w => (vals t).isSome).card - 1
      | _, _ => (Finset.univ.filter fun t : Fin w => (vals t).isSome).card := by
  set S := Finset.univ.filter fun t : Fin w => (vals t).isSome
  set S' := Finset.univ.filter fun t : Fin w => (Function.update vals s val t).isSome
  cases h1 : vals s with
  | none =>
    cases h2 : val with
    | none =>
      have heq : S' = S := by
        ext t; simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ht : t = s
        · subst ht; simp [h1, h2]
        · rw [Function.update_of_ne ht]
      rw [heq]
    | some blk =>
      have hnot : s ∉ S := by simp [S, h1]
      have heq : S' = insert s S := by
        ext t; simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ht : t = s
        · subst ht; simp [h2]
        · simp only [ht, Function.update_of_ne ht, false_or]
      rw [heq, Finset.card_insert_of_notMem hnot]
  | some blk0 =>
    cases h2 : val with
    | none =>
      have hmem : s ∈ S := by simp [S, h1]
      have heq : S' = S.erase s := by
        ext t; simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ht : t = s
        · subst ht; simp [h2]
        · rw [Function.update_of_ne ht]; exact ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩
      rw [heq, Finset.card_erase_of_mem hmem]
    | some blk =>
      have heq : S' = S := by
        ext t; simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ht : t = s
        · subst ht; simp [h1, h2]
        · rw [Function.update_of_ne ht]
      rw [heq]

theorem DynamicSubgroup.setSlot_inv {w : ℕ} {sg : DynamicSubgroup w} (hinv : sg.Inv)
    (s : Fin w) (val : Option ℕ) (hval : ∀ blk, val = some blk → blk < 2 ^ w) :
    (sg.setSlot s val).Inv := by
  obtain ⟨hbd, hsize, hheap⟩ := hinv
  refine ⟨?_, ?_, ?_⟩
  · intro t blk hb
    by_cases hts : t = s
    · subst hts; simp only [DynamicSubgroup.setSlot, Function.update_self] at hb
      exact hval blk hb
    · simp only [DynamicSubgroup.setSlot, Function.update_of_ne hts] at hb
      exact hbd t blk hb
  · unfold DynamicSubgroup.setSlot; dsimp only
    rw [hsize, ← card_filter_update]
  · intro hw
    dsimp only [DynamicSubgroup.setSlot]
    simp only [hw, ↓reduceDIte]
    exact FusionMaxHeap.setSlot_inv (subgroupBranch_ge_two hw) (subgroupBranch_pow_six_le hw)
      (subgroupBranch_sidonMod_gt hw) (hheap hw) s val hval

theorem DynamicSubgroup.findMax_spec {w : ℕ} {sg : DynamicSubgroup w} (hinv : sg.Inv) :
    (sg.findMax = none ↔ ∀ s : Fin w, sg.vals s = none) ∧
    (∀ s blk, sg.findMax = some (s, blk) →
      sg.vals s = some blk ∧
      ∀ s' : Fin w, ∀ blk', sg.vals s' = some blk' → blk' ≤ blk) := by
  unfold DynamicSubgroup.findMax
  by_cases hw : 262144 ≤ w
  · simp only [hw, ↓reduceIte]
    have hf := FusionMaxHeap.findMax_spec (subgroupBranch_ge_two hw)
      (subgroupBranch_pow_six_le hw) (subgroupBranch_height24 hw) (hinv.2.2 hw)
    cases hfm : sg.heap.findMax with
    | none =>
      exact ⟨⟨fun _ => hf.1.mp hfm, fun _ => rfl⟩, fun _ _ h => by simp at h⟩
    | some K =>
      obtain ⟨s, blk, hvs, hK, hmax⟩ := hf.2 K hfm
      have hmod : K % w = s.val := by
        rw [hK, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s.isLt]
      have hdiv : K / w = blk := by
        rw [hK, mul_add_div_right (by omega) s.isLt]
      have hs_lt : K % w < w := hmod ▸ s.isLt
      simp only [hs_lt, ↓reduceDIte]
      refine ⟨⟨fun h => by simp at h, fun hall => ?_⟩, fun s1 b1 heq => ?_⟩
      · have h0 := hall s; rw [hvs] at h0; simp at h0
      · simp only [Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hfin : (⟨K % w, hs_lt⟩ : Fin w) = s := Fin.ext hmod
        rw [hfin, hdiv]
        refine ⟨hvs, fun s' blk' hv' => ?_⟩
        have hle := hmax s' blk' hv'
        rw [hK] at hle
        have h1 : blk' * w ≤ blk * w + s.val := le_trans (Nat.le_add_right _ _) hle
        have h2 : blk' * w < (blk + 1) * w := by
          rw [Nat.add_mul, Nat.one_mul]; have := s.isLt; omega
        exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right (by omega)).mp h2)
  · simp only [hw, ↓reduceIte]
    obtain ⟨hnone, hsome⟩ := smallScanMax_spec w sg.vals w le_rfl
    constructor
    · rw [hnone]
      exact ⟨fun hall s => hall s s.isLt, fun hall s _ => hall s⟩
    · intro s blk h
      obtain ⟨_, hvs, hmax⟩ := hsome s blk h
      refine ⟨hvs, fun s' blk' hv' => ?_⟩
      have hle := hmax s' blk' s'.isLt hv'
      have hwpos : 0 < w := lt_of_le_of_lt (Nat.zero_le _) s.isLt
      have h2 : blk' * w < (blk + 1) * w := by
        rw [Nat.add_mul, Nat.one_mul]; have := s.isLt; omega
      exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right hwpos).mp h2)

theorem DynamicSubgroup.findMax_none_iff_size_zero {w : ℕ} {sg : DynamicSubgroup w}
    (hinv : sg.Inv) :
    sg.findMax = none ↔ sg.size = 0 := by
  rw [(DynamicSubgroup.findMax_spec hinv).1, hinv.2.1, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  constructor
  · intro hall s _; rw [hall s]; simp
  · intro hall s
    have h := hall (Finset.mem_univ s)
    cases hv : sg.vals s with
    | none => rfl
    | some _ => rw [hv] at h; simp at h

theorem DynamicSubgroup.findInvalid_spec {w : ℕ} {sg : DynamicSubgroup w} (hinv : sg.Inv)
    (bound : ℕ) :
    (sg.findInvalid bound = none ↔ ∀ s : Fin w, ∀ blk, sg.vals s = some blk → blk ≤ bound) ∧
    (∀ s blk, sg.findInvalid bound = some (s, blk) → sg.vals s = some blk ∧ bound < blk) := by
  have hf := DynamicSubgroup.findMax_spec hinv
  unfold DynamicSubgroup.findInvalid
  cases hfm : sg.findMax with
  | none =>
    have hall := hf.1.mp hfm
    exact ⟨⟨fun _ s blk hv => by rw [hall s] at hv; simp at hv, fun _ => rfl⟩,
      fun _ _ h => by simp at h⟩
  | some p =>
    rcases p with ⟨s, blk⟩
    obtain ⟨hvs, hmax⟩ := hf.2 s blk hfm
    dsimp only
    split_ifs with hgt
    · refine ⟨⟨fun h => by simp at h, fun hall => ?_⟩, fun s' blk' h => ?_⟩
      · have hle := hall s blk hvs; omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact ⟨hvs, hgt⟩
    · refine ⟨⟨fun _ s' blk' hv' => le_trans (hmax s' blk' hv') (by omega), fun _ => rfl⟩,
        fun _ _ h => by simp at h⟩

/-! ## Section 4: Worst-Case `O(1)` Step Bound and `O(w)` Word Space Bound -/

/-- Worst-case Word-RAM step count of any `DynamicSubgroup w` operation (`≤ 262144 = O(1)`). -/
def subgroupOpCost (w : ℕ) : ℕ :=
  if 262144 ≤ w then 24 * 64 else w + 1

/-- Worst-case Word-RAM step count is uniformly bounded by the constant `262144`. -/
theorem subgroupOpCost_le (w : ℕ) : subgroupOpCost w ≤ 262144 := by
  unfold subgroupOpCost; split_ifs <;> omega

/-- Word footprint of a `DynamicSubgroup w` (explicit `O(B)`-word nodes across all `24` levels
plus the `2 * w`-word chain slot table). -/
def subgroupWordSpace (w : ℕ) : ℕ :=
  if 262144 ≤ w then
    let B := subgroupBranch w
    (∑ ℓ : Fin 24, ((w + B ^ (ℓ.val + 1) - 1) / B ^ (ℓ.val + 1)) * (10 * B + 20)) + 2 * w
  else
    2 * w

/-- `DynamicSubgroup w` occupies at most `1000 * w` words (`O(w)` words). -/
theorem subgroupWordSpace_le (w : ℕ) : subgroupWordSpace w ≤ 1000 * w := by
  unfold subgroupWordSpace
  split_ifs with hw
  · set B := subgroupBranch w
    have hB : 2 ≤ B := subgroupBranch_ge_two hw
    have hB6 : 4096 * B ^ 6 ≤ w := subgroupBranch_pow_six_le hw
    have hBw : B ≤ w := by
      have h1 : B ≤ B ^ 6 := by
        calc B = B ^ 1 := (Nat.pow_one B).symm
          _ ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hterm : ∀ ℓ : Fin 24,
        ((w + B ^ (ℓ.val + 1) - 1) / B ^ (ℓ.val + 1)) * (10 * B + 20) ≤ 40 * w := by
      intro ℓ
      have hBp : 0 < B ^ (ℓ.val + 1) := Nat.pow_pos (by omega)
      have hq : (w + B ^ (ℓ.val + 1) - 1) / B ^ (ℓ.val + 1) ≤ w / B ^ (ℓ.val + 1) + 1 := by
        have h1 : w + B ^ (ℓ.val + 1) - 1 ≤ w + B ^ (ℓ.val + 1) := Nat.sub_le _ _
        calc (w + B ^ (ℓ.val + 1) - 1) / B ^ (ℓ.val + 1)
            ≤ (w + B ^ (ℓ.val + 1)) / B ^ (ℓ.val + 1) := Nat.div_le_div_right h1
          _ = w / B ^ (ℓ.val + 1) + 1 := Nat.add_div_right w hBp
      have h10 : 10 * B + 20 ≤ 20 * B := by omega
      have hmulB : (w / B ^ (ℓ.val + 1)) * B ≤ w := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        calc (w / B ^ ℓ.val / B) * B ≤ w / B ^ ℓ.val := Nat.div_mul_le_self _ B
          _ ≤ w := Nat.div_le_self w _
      calc ((w + B ^ (ℓ.val + 1) - 1) / B ^ (ℓ.val + 1)) * (10 * B + 20)
          ≤ (w / B ^ (ℓ.val + 1) + 1) * (20 * B) := Nat.mul_le_mul hq h10
        _ = 20 * ((w / B ^ (ℓ.val + 1)) * B) + 20 * B := by ring
        _ ≤ 20 * w + 20 * w := by omega
        _ = 40 * w := by ring
    have hsum : (∑ ℓ : Fin 24,
        ((w + B ^ (ℓ.val + 1) - 1) / B ^ (ℓ.val + 1)) * (10 * B + 20)) ≤ 24 * (40 * w) := by
      calc (∑ ℓ : Fin 24, ((w + B ^ (ℓ.val + 1) - 1) / B ^ (ℓ.val + 1)) * (10 * B + 20))
          ≤ ∑ _ℓ : Fin 24, 40 * w := Finset.sum_le_sum fun ℓ _ => hterm ℓ
        _ = 24 * (40 * w) := by simp
    dsimp only; omega
  · omega

/-! ## Section 5: Concrete Non-Degenerate Witness -/

private theorem dynamicSubgroup_witness_aux (w : ℕ) (hw : 262144 ≤ w)
    (s0 s1 : Fin w) (hne : s0 ≠ s1) :
    let sg0 := DynamicSubgroup.empty w
    let sg1 := sg0.setSlot s0 (some 100)
    let sg2 := sg1.setSlot s1 (some 500)
    let sg3 := sg2.setSlot s1 none
    sg2.Inv ∧ sg2.size = 2 ∧
    sg2.findInvalid 300 = some (s1, 500) ∧
    sg3.Inv ∧ sg3.size = 1 ∧
    sg3.findInvalid 300 = none := by
  have h100 : 100 < 2 ^ w := by
    calc 100 < 2 ^ 10 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have h500 : 500 < 2 ^ w := by
    calc 500 < 2 ^ 10 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have h0 : (DynamicSubgroup.empty w).Inv := DynamicSubgroup.inv_empty w
  have h1 : ((DynamicSubgroup.empty w).setSlot s0 (some 100)).Inv :=
    DynamicSubgroup.setSlot_inv h0 s0 (some 100) (fun _ h => by cases h; exact h100)
  set sg1 := (DynamicSubgroup.empty w).setSlot s0 (some 100)
  have h2 : (sg1.setSlot s1 (some 500)).Inv :=
    DynamicSubgroup.setSlot_inv h1 s1 (some 500) (fun _ h => by cases h; exact h500)
  set sg2 := sg1.setSlot s1 (some 500)
  have h3 : (sg2.setSlot s1 none).Inv :=
    DynamicSubgroup.setSlot_inv h2 s1 none (fun _ h => by simp at h)
  set sg3 := sg2.setSlot s1 none
  have hval1 : sg1.vals s1 = none := by
    dsimp only [sg1, DynamicSubgroup.setSlot]; rw [Function.update_of_ne hne.symm]; rfl
  have hsz1 : sg1.size = 1 := rfl
  have hsz2 : sg2.size = 2 := by
    dsimp only [sg2, DynamicSubgroup.setSlot]; rw [hval1, hsz1]
  have hval2_s1 : sg2.vals s1 = some 500 := by
    dsimp only [sg2, DynamicSubgroup.setSlot]; simp
  have hval2_s0 : sg2.vals s0 = some 100 := by
    dsimp only [sg2, sg1, DynamicSubgroup.setSlot]
    rw [Function.update_of_ne hne, Function.update_self]
  have hval2_other : ∀ t : Fin w, t ≠ s0 → t ≠ s1 → sg2.vals t = none := fun t h0' h1' => by
    dsimp only [sg2, sg1, DynamicSubgroup.setSlot]
    rw [Function.update_of_ne h1', Function.update_of_ne h0']; rfl
  have hsz3 : sg3.size = 1 := by
    dsimp only [sg3, DynamicSubgroup.setSlot]; rw [hval2_s1, hsz2]
  have hfi2 : sg2.findInvalid 300 = some (s1, 500) := by
    have hsp := DynamicSubgroup.findInvalid_spec h2 300
    cases hres : sg2.findInvalid 300 with
    | none =>
      have hle := hsp.1.mp hres s1 500 hval2_s1; omega
    | some p =>
      rcases p with ⟨s, blk⟩
      obtain ⟨hvs, hgt⟩ := hsp.2 s blk hres
      by_cases hs1 : s = s1
      · subst hs1; rw [hval2_s1] at hvs; cases hvs; rfl
      · by_cases hs0 : s = s0
        · subst hs0; rw [hval2_s0] at hvs; cases hvs; omega
        · rw [hval2_other s hs0 hs1] at hvs; simp at hvs
  have hfi3 : sg3.findInvalid 300 = none := by
    refine (DynamicSubgroup.findInvalid_spec h3 300).1.mpr fun t blk ht => ?_
    dsimp only [sg3, DynamicSubgroup.setSlot] at ht
    by_cases ht1 : t = s1
    · subst ht1; simp at ht
    · rw [Function.update_of_ne ht1] at ht
      by_cases ht0 : t = s0
      · subst ht0; rw [hval2_s0] at ht; cases ht; decide
      · rw [hval2_other t ht0 ht1] at ht; simp at ht
  exact ⟨h2, hsz2, hfi2, h3, hsz3, hfi3⟩

/-- Concrete non-vacuity witness for `DynamicSubgroup 262144` (exercising the height-24
`FusionMaxHeap` with `B = 2`). -/
theorem dynamicSubgroup_nonvacuity_witness :
    let sg0 := DynamicSubgroup.empty 262144
    let sg1 := sg0.setSlot ⟨0, by decide⟩ (some 100)
    let sg2 := sg1.setSlot ⟨1, by decide⟩ (some 500)
    let sg3 := sg2.setSlot ⟨1, by decide⟩ none
    sg2.Inv ∧ sg2.size = 2 ∧
    sg2.findInvalid 300 = some (⟨1, by decide⟩, 500) ∧
    sg3.Inv ∧ sg3.size = 1 ∧
    sg3.findInvalid 300 = none :=
  dynamicSubgroup_witness_aux 262144 le_rfl ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)

end Papers.arxiv_1803_09675
