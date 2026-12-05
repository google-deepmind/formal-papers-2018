module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Supantha Pandit, "Covering
   and Packing of Rectilinear Subdivision", arXiv:1809.07214, https://arxiv.org/abs/1809.07214.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_07214.StabbingHardnessComplete

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# NP-Hardness of `Stabbing-Subdivision` (Section 2.1)

Formalizes Section 2.1 of arXiv:1809.07214: soundness on rectangular faces (`stab_sound_rect`),
Lemma 1 (`lemma_stab_np_hard`), the all-rectilinear-faces extension (`lemma_stab_all_faces`),
polynomial-time computability of `stabReduction`, Theorem 1 (`thm_stab_rect_npHard`), and the
all-faces NP-hardness theorem (`thm_stab_all_npHard`).

## Main results

* `lemma_stab_np_hard`: **Lemma 1** — `φ` is satisfiable iff `rectFaces (stabSubdivision φ)` can be
  stabbed by at most `n(4m + 2)` points.
* `lemma_stab_all_faces`: Section 2.1 extension to all bounded rectilinear faces.
* `thm_stab_rect_npHard`: **Theorem 1** — `StabbingSubdivisionRect` is NP-hard under standard
  Lean axioms.
* `thm_stab_all_npHard`: `StabbingSubdivision` (all bounded rectilinear faces) is NP-hard under
  standard Lean axioms.
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Cslib.Complexity Turing.MultiTapeTM

/-! ### 5. Soundness on Rectangular Bounded Faces (`rectFaces`) -/

/-- The `8m + 4` cycle rectangles of variable gadget `i` indexed clockwise starting at `R₁`. -/
private def stabCycleRect (φ : RP3SATInstance) (i : ℕ) (u : Fin (8 * φ.clauses.length + 4)) :
    Set (ℝ × ℝ) :=
  if u.1 = 0 then intRect (stabX0 φ.clauses.length i) (stabX0 φ.clauses.length i + 1) 0 3
  else if u.1 ≤ 4 * φ.clauses.length + 1 then
    intRect (stabX0 φ.clauses.length i + 1 + ((u.1 - 1 : ℕ) : ℤ))
      (stabX0 φ.clauses.length i + 2 + ((u.1 - 1 : ℕ) : ℤ)) 2 (stabTopHeight φ i (u.1 - 1))
  else if u.1 = 4 * φ.clauses.length + 2 then
    intRect (stabX0 φ.clauses.length i + 4 * (φ.clauses.length : ℤ) + 2)
      (stabX0 φ.clauses.length i + 4 * (φ.clauses.length : ℤ) + 3) 0 3
  else
    intRect (stabX0 φ.clauses.length i + 1 + ((8 * φ.clauses.length + 3 - u.1 : ℕ) : ℤ))
      (stabX0 φ.clauses.length i + 2 + ((8 * φ.clauses.length + 3 - u.1 : ℕ) : ℤ))
      (stabBotDepth φ i (8 * φ.clauses.length + 3 - u.1)) 1

private lemma stabCycleRect_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i : ℕ}
    (hi : i < φ.numVars) (u : Fin (8 * φ.clauses.length + 4)) :
    stabCycleRect φ i u ∈ rectFaces (stabSubdivision φ) := by
  unfold stabCycleRect
  split_ifs with h0 h1 h2
  · exact stabRect_of_open (by omega) (by omega) (stabR1_open_mem hval hi)
  · have := stabTopHeight_ge_three hval i (u.1 - 1)
    exact stabRect_of_open (by omega) (by omega) (stabTopRect_open_mem hval hi (by omega))
  · exact stabRect_of_open (by omega) (by omega) (stabR3_open_mem hval hi)
  · have := stabBotDepth_le_zero hval i (8 * φ.clauses.length + 3 - u.1)
    exact stabRect_of_open (by omega) (by omega) (stabBotRect_open_mem hval hi (by omega))

private lemma stabCycleRect_xBounds {φ : RP3SATInstance} {i : ℕ}
    {u : Fin (8 * φ.clauses.length + 4)} {p : ℝ × ℝ} (hp : p ∈ stabCycleRect φ i u) :
    (stabX0 φ.clauses.length i : ℝ) ≤ p.1 ∧
    p.1 ≤ ((stabX0 φ.clauses.length i + 4 * (φ.clauses.length : ℤ) + 3 : ℤ) : ℝ) := by
  have hu := u.isLt
  unfold stabCycleRect at hp
  split_ifs at hp with h0 h1 h2
  · exact ⟨hp.1.1, le_trans hp.1.2 (by exact_mod_cast (show _ ≤ _ by omega))⟩
  · exact ⟨le_trans (by exact_mod_cast (show _ ≤ _ by omega)) hp.1.1,
      le_trans hp.1.2 (by exact_mod_cast (show _ ≤ _ by omega))⟩
  · exact ⟨le_trans (by exact_mod_cast (show _ ≤ _ by omega)) hp.1.1, hp.1.2⟩
  · exact ⟨le_trans (by exact_mod_cast (show _ ≤ _ by omega)) hp.1.1,
      le_trans hp.1.2 (by exact_mod_cast (show _ ≤ _ by omega))⟩

private lemma stabCycleRect_disjoint_of_nonadj {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {i : ℕ} {u v : Fin (8 * φ.clauses.length + 4)}
    (h1 : u ≠ v)
    (h2 : (u.1 + 1) % (8 * φ.clauses.length + 4) ≠ v.1)
    (h3 : (v.1 + 1) % (8 * φ.clauses.length + 4) ≠ u.1) :
    Disjoint (stabCycleRect φ i u) (stabCycleRect φ i v) := by
  have hm := hval.2.1
  have hne : u.1 ≠ v.1 := fun h => h1 (Fin.ext h)
  have hu := u.isLt; have hv := v.isLt
  have h2a : u.1 + 1 < 8 * φ.clauses.length + 4 → u.1 + 1 ≠ v.1 := fun h => by
    rwa [Nat.mod_eq_of_lt h] at h2
  have h2b : u.1 + 1 = 8 * φ.clauses.length + 4 → v.1 ≠ 0 := fun h => by
    rw [h, Nat.mod_self] at h2; exact Ne.symm h2
  have h3a : v.1 + 1 < 8 * φ.clauses.length + 4 → v.1 + 1 ≠ u.1 := fun h => by
    rwa [Nat.mod_eq_of_lt h] at h3
  have h3b : v.1 + 1 = 8 * φ.clauses.length + 4 → u.1 ≠ 0 := fun h => by
    rw [h, Nat.mod_self] at h3; exact Ne.symm h3
  have htu := stabTopHeight_ge_three hval i (u.1 - 1)
  have hbu := stabBotDepth_le_zero hval i (8 * φ.clauses.length + 3 - u.1)
  have htv := stabTopHeight_ge_three hval i (v.1 - 1)
  have hbv := stabBotDepth_le_zero hval i (8 * φ.clauses.length + 3 - v.1)
  unfold stabCycleRect
  split_ifs <;>
    (rw [intRect_disjoint_iff (by omega) (by omega) (by omega) (by omega)]; omega)

private lemma stabCycle_card_hit_le_two {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    (i : ℕ) (p : ℝ × ℝ)
    [DecidablePred fun u : Fin (8 * φ.clauses.length + 4) => p ∈ stabCycleRect φ i u] :
    (Finset.univ.filter fun u : Fin (8 * φ.clauses.length + 4) => p ∈ stabCycleRect φ i u).card ≤
      2 := by
  set A := Finset.univ.filter fun u : Fin (8 * φ.clauses.length + 4) => p ∈ stabCycleRect φ i u
  by_contra hgt
  have h3 : 3 ≤ A.card := by omega
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp (by omega : 2 < A.card)
  have hpu : p ∈ stabCycleRect φ i u := (Finset.mem_filter.mp hu).2
  have hpv : p ∈ stabCycleRect φ i v := (Finset.mem_filter.mp hv).2
  have hpw : p ∈ stabCycleRect φ i w := (Finset.mem_filter.mp hw).2
  have hadj : ∀ a b : Fin (8 * φ.clauses.length + 4), a ≠ b →
      p ∈ stabCycleRect φ i a → p ∈ stabCycleRect φ i b →
      (a.1 + 1 = b.1 ∨ (a.1 = 8 * φ.clauses.length + 3 ∧ b.1 = 0)) ∨
      (b.1 + 1 = a.1 ∨ (b.1 = 8 * φ.clauses.length + 3 ∧ a.1 = 0)) := by
    intro a b hab hpa hpb
    have ha := a.isLt; have hb := b.isLt
    by_contra hna
    push Not at hna
    have hna1 : (a.1 + 1) % (8 * φ.clauses.length + 4) ≠ b.1 := by
      by_cases h : a.1 + 1 < 8 * φ.clauses.length + 4
      · rw [Nat.mod_eq_of_lt h]; exact hna.1.1
      · rw [show a.1 + 1 = 8 * φ.clauses.length + 4 by omega, Nat.mod_self]
        exact fun h0 => hna.1.2 (by omega) h0.symm
    have hna2 : (b.1 + 1) % (8 * φ.clauses.length + 4) ≠ a.1 := by
      by_cases h : b.1 + 1 < 8 * φ.clauses.length + 4
      · rw [Nat.mod_eq_of_lt h]; exact hna.2.1
      · rw [show b.1 + 1 = 8 * φ.clauses.length + 4 by omega, Nat.mod_self]
        exact fun h0 => hna.2.2 (by omega) h0.symm
    exact Set.disjoint_left.mp (stabCycleRect_disjoint_of_nonadj hval hab hna1 hna2) hpa hpb
  have h1 := hadj u v huv hpu hpv
  have h2 := hadj u w huw hpu hpw
  have h3' := hadj v w hvw hpv hpw
  have hm := hval.2.1
  have hu' := u.isLt; have hv' := v.isLt; have hw' := w.isLt
  have hne1 : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
  have hne2 : u.1 ≠ w.1 := fun h => huw (Fin.ext h)
  have hne3 : v.1 ≠ w.1 := fun h => hvw (Fin.ext h)
  omega

/-- Soundness on `rectFaces`: any stabbing set of size at most `n(4m + 2)` for
`rectFaces (stabSubdivision φ)` induces a satisfying assignment of `φ`. -/
private theorem stab_sound_rect {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {S : Finset (ℝ × ℝ)} (hcard : S.card ≤ stabTarget φ)
    (hstab : IsStabbingSet (rectFaces (stabSubdivision φ)) S) :
    IsSatisfiableRP3SAT φ := by
  classical
  let m := φ.clauses.length
  let n := φ.numVars
  let L := 8 * m + 4
  have hm : 1 ≤ m := hval.2.1
  -- Partition `S` by variable gadget horizontal strips
  let Si : ℕ → Finset (ℝ × ℝ) := fun i =>
    S.filter fun p => (stabX0 m i : ℝ) ≤ p.1 ∧ p.1 ≤ ((stabX0 m i + 4 * (m : ℤ) + 3 : ℤ) : ℝ)
  have hSi_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (Si i₁) (Si i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((stabX0 m i₁ + 4 * (m : ℤ) + 3 : ℤ) : ℝ) < (stabX0 m i₂ : ℝ) := by
        exact_mod_cast stabX0_lt_of_lt (m := m) hlt
      linarith
    · have : ((stabX0 m i₂ + 4 * (m : ℤ) + 3 : ℤ) : ℝ) < (stabX0 m i₁ : ℝ) := by
        exact_mod_cast stabX0_lt_of_lt (m := m) hgt
      linarith
  have hSi_ge : ∀ i < n, 4 * m + 2 ≤ (Si i).card := by
    intro i hi
    -- Double-count pairs `(u, p)` with `p ∈ Si i` and `p ∈ stabCycleRect φ i u`
    let hit (p : ℝ × ℝ) := Finset.univ.filter fun u : Fin L => p ∈ stabCycleRect φ i u
    have hcov : (Finset.univ : Finset (Fin L)) ⊆ (Si i).biUnion hit := by
      intro u _
      obtain ⟨p, hpS, hpu⟩ := hstab (stabCycleRect φ i u) (stabCycleRect_mem hval hi u)
      have hxb := stabCycleRect_xBounds hpu
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hxb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpu⟩⟩
    have hle : L ≤ 2 * (Si i).card := by
      calc L = (Finset.univ : Finset (Fin L)).card := by simp
        _ ≤ ((Si i).biUnion hit).card := Finset.card_le_card hcov
        _ ≤ ∑ p ∈ Si i, (hit p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ Si i, 2 := Finset.sum_le_sum fun p _ => stabCycle_card_hit_le_two hval i p
        _ = 2 * (Si i).card := by simp [mul_comm]
    omega
  have hsum_le : ∑ i ∈ Finset.range n, (Si i).card ≤ S.card := by
    rw [← Finset.card_biUnion (fun i₁ _ i₂ _ hne => hSi_disj i₁ i₂ hne)]
    exact Finset.card_le_card fun p hp => by
      obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hpi).1
  have hSi_eq : ∀ i < n, (Si i).card = 4 * m + 2 := by
    intro i hi
    by_contra hne
    have hgt : 4 * m + 3 ≤ (Si i).card := by have := hSi_ge i hi; omega
    have hge_sum : n * (4 * m + 2) + 1 ≤ ∑ j ∈ Finset.range n, (Si j).card := by
      have hsplit := Finset.add_sum_erase (Finset.range n) (fun j => (Si j).card)
        (Finset.mem_range.mpr hi)
      have hrest : ∑ j ∈ (Finset.range n).erase i, (4 * m + 2) ≤
          ∑ j ∈ (Finset.range n).erase i, (Si j).card :=
        Finset.sum_le_sum fun j hj => hSi_ge j (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
      have hcard_er : ((Finset.range n).erase i).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hi), Finset.card_range]
      simp only [Finset.sum_const, smul_eq_mul, hcard_er] at hrest
      have h1 : 1 ≤ n := hval.1
      have : (n - 1) * (4 * m + 2) + (4 * m + 2) = n * (4 * m + 2) := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      omega
    have hcard' : S.card ≤ n * (4 * m + 2) := hcard
    omega
  have hS_eq_biUnion : S = (Finset.range n).biUnion Si := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp; by_contra hnot
      have hsub : (Finset.range n).biUnion Si ⊆ S.erase p := fun q hq =>
        Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hq),
          let ⟨i, _, hqi⟩ := Finset.mem_biUnion.mp hq; (Finset.mem_filter.mp hqi).1⟩
      have hcard1 : ((Finset.range n).biUnion Si).card = n * (4 * m + 2) := by
        rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne => hSi_disj i₁ i₂ hne)]
        calc ∑ i ∈ Finset.range n, (Si i).card
            = ∑ _i ∈ Finset.range n, (4 * m + 2) :=
              Finset.sum_congr rfl fun i hi => hSi_eq i (Finset.mem_range.mp hi)
          _ = n * (4 * m + 2) := by simp
      have hcard2 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hp] at hcard2
      have : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hp⟩
      have hcard' : S.card ≤ n * (4 * m + 2) := hcard
      omega
    · rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne => hSi_disj i₁ i₂ hne)]
      exact hsum_le
  -- Exact matching characterization on each variable cycle `C_L`
  have hcycle_exact : ∀ i < n,
      (∀ p ∈ Si i, (Finset.univ.filter fun u : Fin L => p ∈ stabCycleRect φ i u).card = 2) ∧
      (∀ u : Fin L, ∀ p₁ ∈ Si i, ∀ p₂ ∈ Si i,
        p₁ ∈ stabCycleRect φ i u → p₂ ∈ stabCycleRect φ i u → p₁ = p₂) := by
    intro i hi
    let hit (p : ℝ × ℝ) := Finset.univ.filter fun u : Fin L => p ∈ stabCycleRect φ i u
    have hcov : (Finset.univ : Finset (Fin L)) = (Si i).biUnion hit :=
      Finset.Subset.antisymm (fun u _ => by
        obtain ⟨p, hpS, hpu⟩ := hstab (stabCycleRect φ i u) (stabCycleRect_mem hval hi u)
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, stabCycleRect_xBounds hpu⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpu⟩⟩) (Finset.subset_univ _)
    have hsum_eq : ∑ p ∈ Si i, (hit p).card = L := by
      have hle1 : L ≤ ∑ p ∈ Si i, (hit p).card := by
        calc L = (Finset.univ : Finset (Fin L)).card := by simp
          _ = ((Si i).biUnion hit).card := by rw [hcov]
          _ ≤ ∑ p ∈ Si i, (hit p).card := Finset.card_biUnion_le
      have hle2 : ∑ p ∈ Si i, (hit p).card ≤ L := by
        calc ∑ p ∈ Si i, (hit p).card ≤ ∑ _p ∈ Si i, 2 :=
              Finset.sum_le_sum fun p _ => stabCycle_card_hit_le_two hval i p
          _ = 2 * (Si i).card := by simp [mul_comm]
          _ = L := by rw [hSi_eq i hi]; omega
      omega
    have hcard2 : ∀ p ∈ Si i, (hit p).card = 2 := by
      intro p hp
      by_contra hne
      have hlt : (hit p).card ≤ 1 := by
        have hle : (hit p).card ≤ 2 := stabCycle_card_hit_le_two hval i p
        omega
      have hsum_lt : ∑ q ∈ Si i, (hit q).card < L := by
        rw [← Finset.add_sum_erase _ _ hp]
        have hrest : ∑ q ∈ (Si i).erase p, (hit q).card ≤ ∑ _q ∈ (Si i).erase p, 2 :=
          Finset.sum_le_sum fun q _ => stabCycle_card_hit_le_two hval i q
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hp, hSi_eq i hi] at hrest
        omega
      omega
    refine ⟨hcard2, ?_⟩
    intro u p₁ hp₁ p₂ hp₂ hu₁ hu₂
    by_contra hne
    have hcard_union : ((Si i).biUnion hit).card < ∑ p ∈ Si i, (hit p).card := by
      have hsub : (Si i).biUnion hit ⊆ hit p₁ ∪ ((Si i).erase p₁).biUnion hit := by
        intro x hx
        obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hx
        by_cases hqp : q = p₁
        · exact Finset.mem_union_left _ (hqp ▸ hxq)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, hq⟩,
          hxq⟩)
      have hinter : u ∈ hit p₁ ∩ ((Si i).erase p₁).biUnion hit :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁⟩,
          Finset.mem_biUnion.mpr ⟨p₂, Finset.mem_erase.mpr ⟨Ne.symm hne, hp₂⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂⟩⟩⟩
      have hpos : 0 < (hit p₁ ∩ ((Si i).erase p₁).biUnion hit).card :=
        Finset.card_pos.mpr ⟨u, hinter⟩
      calc ((Si i).biUnion hit).card
          ≤ (hit p₁ ∪ ((Si i).erase p₁).biUnion hit).card := Finset.card_le_card hsub
        _ < (hit p₁).card + (((Si i).erase p₁).biUnion hit).card := by
            have := Finset.card_union_add_card_inter (hit p₁) (((Si i).erase p₁).biUnion hit)
            omega
        _ ≤ (hit p₁).card + ∑ q ∈ (Si i).erase p₁, (hit q).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ = ∑ p ∈ Si i, (hit p).card := Finset.add_sum_erase (Si i) (fun q => (hit q).card) hp₁
    rw [← hcov, Finset.card_univ, Fintype.card_fin, hsum_eq] at hcard_union
    exact lt_irrefl _ hcard_union
  -- Define truth assignment `σ i`: whether `R₁(i)` (`u = 0`) is paired with `r[0]` (`u = 1`)
  let σ : ℕ → Bool := fun i =>
    decide (∃ p ∈ Si i, p ∈ stabCycleRect φ i ⟨0, by omega⟩ ∧
      p ∈ stabCycleRect φ i ⟨1, by omega⟩)
  -- Parity invariant: every point `p ∈ Si i` stabs a matched consecutive pair of the chosen parity
  have hparity : ∀ i < n, ∀ (k : ℕ) (hk : k < 4 * m + 2),
      (σ i = true → ∃ p ∈ Si i, p ∈ stabCycleRect φ i ⟨2 * k, by omega⟩ ∧
        p ∈ stabCycleRect φ i ⟨2 * k + 1, by omega⟩) ∧
      (σ i = false → ∃ p ∈ Si i, p ∈ stabCycleRect φ i ⟨2 * k + 1, by omega⟩ ∧
        p ∈ stabCycleRect φ i ⟨(2 * k + 2) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro i hi
    obtain ⟨hcard2, huniq⟩ := hcycle_exact i hi
    have hstep_pair : ∀ (u : Fin L) (p : ℝ × ℝ), p ∈ Si i → p ∈ stabCycleRect φ i u →
        (∃ h1 : p ∈ stabCycleRect φ i ⟨(u.1 + 1) % L, Nat.mod_lt _ (by omega)⟩, True) ∨
        (∃ h2 : p ∈ stabCycleRect φ i ⟨(u.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩, True) := by
      intro u p hp hpu
      have h2 := hcard2 p hp
      obtain ⟨v, hv, hvu⟩ := Finset.exists_mem_ne (by rw [h2]; decide) u
      have hpv : p ∈ stabCycleRect φ i v := (Finset.mem_filter.mp hv).2
      by_contra hboth
      push Not at hboth
      have hna1 : (u.1 + 1) % L ≠ v.1 := fun h =>
        hboth.1 (show p ∈ stabCycleRect φ i ⟨(u.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ from
          (Fin.ext h : (⟨(u.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = v).symm ▸ hpv)
      have hna2 : (v.1 + 1) % L ≠ u.1 := fun h => by
        have hv_eq : v.1 = (u.1 + L - 1) % L := by
          have hu' := u.isLt; have hv' := v.isLt
          by_cases hv1 : v.1 + 1 < L
          · rw [Nat.mod_eq_of_lt hv1] at h
            rw [show u.1 + L - 1 = v.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv']
          · rw [show v.1 + 1 = L by omega, Nat.mod_self] at h
            rw [← h, show 0 + L - 1 = v.1 by omega, Nat.mod_eq_of_lt hv']
        exact hboth.2 (show p ∈ stabCycleRect φ i ⟨(u.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩ from
          (Fin.ext hv_eq.symm :
            (⟨(u.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = v).symm ▸ hpv)
      exact Set.disjoint_left.mp (stabCycleRect_disjoint_of_nonadj hval hvu.symm hna1 hna2) hpu hpv
    have hbase : (σ i = true → ∃ p ∈ Si i, p ∈ stabCycleRect φ i ⟨0, by omega⟩ ∧
          p ∈ stabCycleRect φ i ⟨1, by omega⟩) ∧
        (σ i = false → ∃ p ∈ Si i, p ∈ stabCycleRect φ i ⟨L - 1, by omega⟩ ∧
          p ∈ stabCycleRect φ i ⟨0, by omega⟩) := by
      constructor
      · intro ht; exact of_decide_eq_true ht
      · intro hf
        have hnot : ¬∃ p ∈ Si i, p ∈ stabCycleRect φ i ⟨0, by omega⟩ ∧
            p ∈ stabCycleRect φ i ⟨1, by omega⟩ := of_decide_eq_false hf
        obtain ⟨p, hpS, hp0⟩ :=
          hstab (stabCycleRect φ i ⟨0, by omega⟩) (stabCycleRect_mem hval hi _)
        have hpSi : p ∈ Si i := Finset.mem_filter.mpr ⟨hpS, stabCycleRect_xBounds hp0⟩
        rcases hstep_pair ⟨0, by omega⟩ p hpSi hp0 with ⟨hp1, _⟩ | ⟨hpL, _⟩
        · exfalso; apply hnot; refine ⟨p, hpSi, hp0, ?_⟩
          convert hp1 using 2; ext; simp [L]
        · refine ⟨p, hpSi, ?_, hp0⟩
          convert hpL using 2; ext; simp [L]
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨hbase.1, fun hf => ?_⟩
      obtain ⟨p0, hp0S, hp0L, hp00⟩ := hbase.2 hf
      obtain ⟨p1, hp1S, hp11⟩ := hstab (stabCycleRect φ i ⟨1, by omega⟩)
        (stabCycleRect_mem hval hi _)
      have hp1Si : p1 ∈ Si i := Finset.mem_filter.mpr ⟨hp1S, stabCycleRect_xBounds hp11⟩
      rcases hstep_pair ⟨1, by omega⟩ p1 hp1Si hp11 with ⟨hp12, _⟩ | ⟨hp10, _⟩
      · refine ⟨p1, hp1Si, hp11, ?_⟩; convert hp12 using 2
      · exfalso
        have hp10' : p1 ∈ stabCycleRect φ i ⟨0, by omega⟩ := by
          convert hp10 using 2; ext; simp [L]
        have heq := huniq ⟨0, by omega⟩ p1 hp1Si p0 hp0S hp10' hp00
        subst heq
        have hnot : ¬∃ p ∈ Si i, p ∈ stabCycleRect φ i ⟨0, by omega⟩ ∧
            p ∈ stabCycleRect φ i ⟨1, by omega⟩ := of_decide_eq_false hf
        exact hnot ⟨p1, hp1Si, hp10', hp11⟩
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      constructor
      · intro ht
        obtain ⟨p0, hp0S, hp0a, hp0b⟩ := ih'.1 ht
        obtain ⟨p1, hp1S, hp1a⟩ := hstab (stabCycleRect φ i ⟨2 * (k + 1), by omega⟩)
          (stabCycleRect_mem hval hi _)
        have hp1Si : p1 ∈ Si i := Finset.mem_filter.mpr ⟨hp1S, stabCycleRect_xBounds hp1a⟩
        rcases hstep_pair ⟨2 * (k + 1), by omega⟩ p1 hp1Si hp1a with ⟨hp1b, _⟩ | ⟨hp1prev, _⟩
        · refine ⟨p1, hp1Si, hp1a, ?_⟩
          convert hp1b using 2; ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
        · exfalso
          have hp1prev' : p1 ∈ stabCycleRect φ i ⟨2 * k + 1, by omega⟩ := by
            convert hp1prev using 2; ext; dsimp only
            rw [show 2 * (k + 1) + L - 1 = (2 * k + 1) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          have heq := huniq ⟨2 * k + 1, by omega⟩ p1 hp1Si p0 hp0S hp1prev' hp0b
          subst heq
          have h3 : 3 ≤ (Finset.univ.filter fun u : Fin L => p1 ∈ stabCycleRect φ i u).card := by
            let A : Finset (Fin L) :=
              {⟨2 * k, by omega⟩, ⟨2 * k + 1, by omega⟩, ⟨2 * (k + 1), by omega⟩}
            have hsub : A ⊆ Finset.univ.filter fun u : Fin L => p1 ∈ stabCycleRect φ i u := by
              intro u hu
              simp only [A, Finset.mem_insert, Finset.mem_singleton] at hu
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hu with rfl | rfl | rfl
              · exact hp0a
              · exact hp0b
              · exact hp1a
            have hAcard : A.card = 3 := by
              simp only [A]
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [Fin.ext_iff]; omega
              · simp [Fin.ext_iff]
            exact hAcard ▸ Finset.card_le_card hsub
          have := hcard2 p1 hp1Si; omega
      · intro hf
        obtain ⟨p0, hp0S, hp0a, hp0b⟩ := ih'.2 hf
        obtain ⟨p1, hp1S, hp1a⟩ := hstab (stabCycleRect φ i ⟨2 * (k + 1) + 1, by omega⟩)
          (stabCycleRect_mem hval hi _)
        have hp1Si : p1 ∈ Si i := Finset.mem_filter.mpr ⟨hp1S, stabCycleRect_xBounds hp1a⟩
        rcases hstep_pair ⟨2 * (k + 1) + 1, by omega⟩ p1 hp1Si hp1a with ⟨hp1b, _⟩ | ⟨hp1prev, _⟩
        · refine ⟨p1, hp1Si, hp1a, ?_⟩
          convert hp1b using 2
        · exfalso
          have hmod_eq : (2 * k + 2) % L = 2 * k + 2 := Nat.mod_eq_of_lt (by omega)
          have hp1prev' : p1 ∈ stabCycleRect φ i ⟨(2 * k + 2) % L, Nat.mod_lt _ (by omega)⟩ := by
            convert hp1prev using 2; ext; dsimp only
            rw [hmod_eq, show 2 * (k + 1) + 1 + L - 1 = (2 * k + 2) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have heq := huniq ⟨(2 * k +
            2) % L, Nat.mod_lt _ (by omega)⟩ p1 hp1Si p0 hp0S hp1prev' hp0b
          subst heq
          have h3 : 3 ≤ (Finset.univ.filter fun u : Fin L => p1 ∈ stabCycleRect φ i u).card := by
            let A : Finset (Fin L) :=
              {⟨2 * k + 1, by omega⟩, ⟨(2 * k + 2) % L, Nat.mod_lt _ (by omega)⟩,
                ⟨2 * (k + 1) + 1, by omega⟩}
            have hsub : A ⊆ Finset.univ.filter fun u : Fin L => p1 ∈ stabCycleRect φ i u := by
              intro u hu
              simp only [A, Finset.mem_insert, Finset.mem_singleton] at hu
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hu with rfl | rfl | rfl
              · exact hp0a
              · exact hp0b
              · exact hp1a
            have hAcard : A.card = 3 := by
              simp only [A]
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [Fin.ext_iff, hmod_eq]; omega
              · simp [Fin.ext_iff, hmod_eq]
            exact hAcard ▸ Finset.card_le_card hsub
          have := hcard2 p1 hp1Si; omega
  -- Now verify that `σ` satisfies every clause `c ∈ φ.clauses`!
  refine ⟨σ, fun c hc => ?_⟩
  obtain ⟨p, hpS, hpc⟩ := hstab (stabClauseRect φ c) (stabClauseRect_mem hval hc)
  rw [hS_eq_biUnion] at hpS
  obtain ⟨i, hi_mem, hpSi⟩ := Finset.mem_biUnion.mp hpS
  have hi : i < n := Finset.mem_range.mp hi_mem
  obtain ⟨hcard2, huniq⟩ := hcycle_exact i hi
  -- Every `p ∈ Si i` hits two consecutive cycle rects of the matching parity of `σ i`
  have hp_matched : ∃ u : Fin L,
      p ∈ stabCycleRect φ i u ∧
      p ∈ stabCycleRect φ i ⟨(u.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∧
      (σ i = true → u.1 % 2 = 0) ∧
      (σ i = false → u.1 % 2 = 1) := by
    have hne_hit : (Finset.univ.filter fun u : Fin L => p ∈ stabCycleRect φ i u).Nonempty :=
      Finset.card_pos.mp (by rw [hcard2 p hpSi]; omega)
    obtain ⟨v, hv⟩ := hne_hit
    have hpv : p ∈ stabCycleRect φ i v := (Finset.mem_filter.mp hv).2
    cases hσi : σ i
    · by_cases hv0 : v.1 = 0
      · have hk := (hparity i hi (4 * m + 1) (by omega)).2 hσi
        obtain ⟨q, hqSi, hq1, hq2⟩ := hk
        have hq2' : q ∈ stabCycleRect φ i v := by
          convert hq2 using 2; ext; dsimp only; rw [hv0]
          rw [show 2 * (4 * m + 1) + 2 = L by omega, Nat.mod_self]
        have heq := huniq v p hpSi q hqSi hpv hq2'
        subst heq
        refine ⟨⟨8 * m + 3, by omega⟩, ?_, ?_, fun h => by simp at h, fun _ => by dsimp only; omega⟩
        · convert hq1 using 2; ext; dsimp only; omega
        · convert hq2 using 2; ext; dsimp only
          rw [show 8 * m + 3 + 1 = L by omega, show 2 * (4 * m + 1) + 2 = L by omega]
      · set k := (v.1 - 1) / 2
        have hk_lt : k < 4 * m + 2 := by have := v.isLt; omega
        obtain ⟨q, hqSi, hq1, hq2⟩ := (hparity i hi k hk_lt).2 hσi
        by_cases hodd : v.1 % 2 = 1
        · have hv_eq : v = ⟨2 * k + 1, by omega⟩ := by ext; dsimp only; omega
          have heq := huniq v p hpSi q hqSi hpv (hv_eq ▸ hq1)
          subst heq
          exact ⟨⟨2 * k + 1, by omega⟩, hq1, hq2, fun h => by simp at h,
            fun _ => by dsimp only; omega⟩
        · have hv_eq : v = ⟨(2 * k + 2) % L, Nat.mod_lt _ (by omega)⟩ := by
            ext; dsimp only; have := v.isLt
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have heq := huniq v p hpSi q hqSi hpv (hv_eq ▸ hq2)
          subst heq
          exact ⟨⟨2 * k + 1, by omega⟩, hq1, hq2, fun h => by simp at h,
            fun _ => by dsimp only; omega⟩
    · set k := v.1 / 2
      have hk_lt : k < 4 * m + 2 := by have := v.isLt; omega
      obtain ⟨q, hqSi, hq1, hq2⟩ := (hparity i hi k hk_lt).1 hσi
      by_cases heven : v.1 % 2 = 0
      · have hv_eq : v = ⟨2 * k, by omega⟩ := by ext; dsimp only; omega
        have heq := huniq v p hpSi q hqSi hpv (hv_eq ▸ hq1)
        subst heq
        refine ⟨⟨2 * k, by omega⟩, hq1, ?_, fun _ => by dsimp only; omega, fun h => by simp at h⟩
        convert hq2 using 2; ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
      · have hv_eq : v = ⟨2 * k + 1, by omega⟩ := by ext; dsimp only; omega
        have heq := huniq v p hpSi q hqSi hpv (hv_eq ▸ hq2)
        subst heq
        refine ⟨⟨2 * k, by omega⟩, hq1, ?_, fun _ => by dsimp only; omega, fun h => by simp at h⟩
        convert hq2 using 2; ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
  obtain ⟨u, hpu1, hpu2, hparT, hparF⟩ := hp_matched
  rcases hval.2.2.2.1 c hc with ⟨hv12, hv23, hv3n, hh_c⟩
  simp only [stabClauseRect_eq] at hpc
  cases hcs : c.side
  · -- Bottom clause: `p.2 ≤ -2 * c.height ≤ -2`, so both cycle rects are extended bottom rects!
    simp only [hcs, Bool.false_eq_true, ↓reduceIte, mem_intRect_iff] at hpc
    have hpy_neg : p.2 ≤ -2 := by
      have : ((-2 * (c.height : ℤ) : ℤ) : ℝ) ≤ -2 := by exact_mod_cast (show _ ≤ _ by omega)
      linarith [hpc.2.2]
    have hu_bot : 4 * m + 3 ≤ u.1 ∧ u.1 + 1 ≤ 8 * m + 3 := by
      unfold stabCycleRect at hpu1 hpu2
      by_contra hnot
      have hbad1 : u.1 = 0 ∨ u.1 ≤ 4 * m + 1 ∨ u.1 = 4 * m + 2 ∨ u.1 = 8 * m + 3 := by
        have := u.isLt; omega
      rcases hbad1 with h0 | h1 | h2 | h3
      · simp only [h0, ↓reduceIte, mem_intRect_iff] at hpu1
        have h0' : (0 : ℝ) ≤ p.2 := by exact_mod_cast hpu1.2.1
        linarith
      · split_ifs at hpu1
        · simp only [mem_intRect_iff] at hpu1
          have : (0 : ℝ) ≤ p.2 := by exact_mod_cast hpu1.2.1
          linarith
        · simp only [mem_intRect_iff] at hpu1
          have : (2 : ℝ) ≤ p.2 := by exact_mod_cast hpu1.2.1
          linarith
      · split_ifs at hpu1 <;> first | omega | (
          simp only [mem_intRect_iff] at hpu1
          have : (0 : ℝ) ≤ p.2 := by exact_mod_cast hpu1.2.1
          linarith)
      · have hmod0 : (u.1 + 1) % L = 0 := by
          rw [h3, show 8 * m + 3 + 1 = L by omega, Nat.mod_self]
        dsimp only at hpu2
        simp only [hmod0, ↓reduceIte, mem_intRect_iff] at hpu2
        have : (0 : ℝ) ≤ p.2 := by exact_mod_cast hpu2.2.1
        linarith
    set j₂ := 8 * m + 3 - u.1
    set j₁ := 8 * m + 3 - (u.1 + 1)
    have hj_eq : j₂ = j₁ + 1 := by omega
    have hu1_rect : p ∈ intRect (stabX0 φ.clauses.length i + 1 + (j₂ : ℤ))
        (stabX0 φ.clauses.length i + 2 + (j₂ : ℤ)) (stabBotDepth φ i j₂) 1 := by
      unfold stabCycleRect at hpu1
      dsimp only [m] at hu_bot j₂
      simp only [show u.1 ≠ 0 by omega, show ¬(u.1 ≤ 4 * φ.clauses.length + 1) by omega,
        show u.1 ≠ 4 * φ.clauses.length + 2 by omega, ↓reduceIte] at hpu1
      exact hpu1
    have hu2_rect : p ∈ intRect (stabX0 φ.clauses.length i + 1 + (j₁ : ℤ))
        (stabX0 φ.clauses.length i + 2 + (j₁ : ℤ)) (stabBotDepth φ i j₁) 1 := by
      unfold stabCycleRect at hpu2
      have hmod : (u.1 + 1) % L = u.1 + 1 := Nat.mod_eq_of_lt (by omega)
      dsimp only [m] at hu_bot j₁
      simp only [hmod, show u.1 + 1 ≠ 0 by omega,
        show ¬(u.1 + 1 ≤ 4 * φ.clauses.length + 1) by omega,
        show u.1 + 1 ≠ 4 * φ.clauses.length + 2 by omega, ↓reduceIte] at hpu2
      exact hpu2
    have hpx_eq : p.1 = ((stabX0 φ.clauses.length i + 2 + (j₁ : ℤ) : ℤ) : ℝ) := by
      have h1 : ((stabX0 φ.clauses.length i + 2 + (j₁ : ℤ) : ℤ) : ℝ) ≤ p.1 := by
        have : stabX0 φ.clauses.length i + 1 + (j₂ : ℤ) =
            stabX0 φ.clauses.length i + 2 + (j₁ : ℤ) := by omega
        rw [← this]; exact hu1_rect.1.1
      linarith [hu2_rect.1.2]
    have hD1_lt : stabBotDepth φ i j₁ < 0 := by
      have : (stabBotDepth φ i j₁ : ℝ) ≤ -2 := le_trans hu2_rect.2.1 hpy_neg
      exact_mod_cast (show (stabBotDepth φ i j₁ : ℝ) < 0 by linarith)
    have hD2_lt : stabBotDepth φ i j₂ < 0 := by
      have : (stabBotDepth φ i j₂ : ℝ) ≤ -2 := le_trans hu1_rect.2.1 hpy_neg
      exact_mod_cast (show (stabBotDepth φ i j₂ : ℝ) < 0 by linarith)
    rcases stabBotDepth_cases hval i j₁ with h0 | ⟨c', hc', hm1, hD1⟩
    · omega
    · rcases stabBotDepth_cases hval i j₂ with h0 | ⟨c'', hc'', hm2, hD2⟩
      · omega
      · obtain ⟨hs1, ht1, hj1, hpos1, hneg1⟩ := stabBotMatch_port_eq hm1
        obtain ⟨hs2, ht2, hj2, _, _⟩ := stabBotMatch_port_eq hm2
        have hcc : c' = c'' := by
          by_contra hne
          have := portRank_ne_of_ne hval hc' hc'' hne (hs1.trans hs2.symm) ht1 ht2
          omega
        subst c''
        -- Show `c' = c`
        have hch_ge : c.height ≤ c'.height := by
          have : ((-2 * (c'.height : ℤ) : ℤ) : ℝ) ≤ ((-2 * (c.height : ℤ) : ℤ) : ℝ) := by
            rw [← hD1]; exact le_trans hu2_rect.2.1 hpc.2.2
          have : -2 * (c'.height : ℤ) ≤ -2 * (c.height : ℤ) := by exact_mod_cast this
          omega
        have hc'_eq : c' = c := by
          by_contra hne
          rcases eq_or_lt_of_le hch_ge with hheq | hhlt
          · have hpr1 := portRank_lt_length hval hc c.v1
            have hpr3 := portRank_lt_length hval hc c.v3
            have hpr' := portRank_lt_length hval hc' i
            have htouch' : (c'.v1 = i ∨ c'.v2 = i) ∨ c'.v3 = i := by
              simpa [clauseTouches_eq] using ht1
            rcases hval.2.2.2.1 c' hc' with ⟨hv'12, hv'23, hv'3n, _⟩
            rcases rp3_clause_sameHeight_disjoint hval hc hc' (Ne.symm hne)
                (hcs.trans hs1.symm) hheq with hlt | hgt
            · have hi_gt : c.v3 < i := by rcases htouch' with (rfl | rfl) | rfl <;> omega
              have hsep := stabX0_lt_of_lt (m := φ.clauses.length) hi_gt
              have hle : p.1 ≤ (stabClauseXR φ c : ℝ) := hpc.1.2
              rw [hpx_eq] at hle
              have hle' : stabX0 φ.clauses.length i + 2 + (j₁ : ℤ) ≤ stabClauseXR φ c := by
                exact_mod_cast hle
              simp only [stabClauseXR_eq, stabLegRight_eq,
                stabLegLeft_eq] at hle'; split_ifs at hle' <;> omega
            · have hi_lt : i < c.v1 := by rcases htouch' with (rfl | rfl) | rfl <;> omega
              have hsep := stabX0_lt_of_lt (m := φ.clauses.length) hi_lt
              have hge : (stabClauseXL φ c : ℝ) ≤ p.1 := hpc.1.1
              rw [hpx_eq] at hge
              have hge' : stabClauseXL φ c ≤ stabX0 φ.clauses.length i + 2 + (j₁ : ℤ) := by
                exact_mod_cast hge
              simp only [stabClauseXL_eq, stabLegLeft_eq] at hge'; split_ifs at hge' <;> omega
          · have hpr1 := portRank_lt_length hval hc c.v1
            have hpr3 := portRank_lt_length hval hc c.v3
            have hpr' := portRank_lt_length hval hc' i
            have hpx_in : stabClauseXL φ c ≤ stabX0 φ.clauses.length i + 2 + (j₁ : ℤ) ∧
                stabX0 φ.clauses.length i + 2 + (j₁ : ℤ) ≤ stabClauseXR φ c := by
              rw [hpx_eq] at hpc
              exact ⟨by exact_mod_cast hpc.1.1, by exact_mod_cast hpc.1.2⟩
            rcases rp3_clause_nonCrossing_port hval hc hc' (hcs.trans hs1.symm) hhlt ht1 with
              h | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | h
            · have := stabX0_lt_of_lt (m := φ.clauses.length) h
              simp only [stabClauseXL_eq, stabLegLeft_eq] at hpx_in; split_ifs at hpx_in <;> omega
            · simp only [stabClauseXL_eq, stabLegLeft_eq] at hpx_in; split_ifs at hpx_in <;> omega
            · simp only [stabClauseXR_eq, stabLegRight_eq,
              stabLegLeft_eq] at hpx_in; split_ifs at hpx_in <;> omega
            · have := stabX0_lt_of_lt (m := φ.clauses.length) h
              simp only [stabClauseXR_eq, stabLegRight_eq,
                stabLegLeft_eq] at hpx_in; split_ifs at hpx_in <;> omega
        subst c'
        -- Deduce `σ i = clausePol c i` from the parity of `u`!
        have hpol_eq : σ i = clausePol c i := by
          cases hpol : clausePol c i
          · have h1 := hneg1 hpol
            have h2 := (stabBotMatch_port_eq hm2).2.2.2.2 hpol
            have hj1_eq : j₁ = 4 * portRank φ i c + 1 := by omega
            have hu_odd : u.1 % 2 = 1 := by omega
            cases hσi : σ i
            · rfl
            · have := hparT hσi; omega
          · have h1 := hpos1 hpol
            have h2 := (stabBotMatch_port_eq hm2).2.2.2.1 hpol
            have hj1_eq : j₁ = 4 * portRank φ i c + 2 := by omega
            have hu_even : u.1 % 2 = 0 := by omega
            cases hσi : σ i
            · have := hparF hσi; omega
            · rfl
        have htouch : (c.v1 = i ∨ c.v2 = i) ∨ c.v3 = i := by
          simpa [clauseTouches_eq] using ht1
        simp only [RP3SATClause.eval_eq]
        rcases htouch with (rfl | rfl) | rfl
        · rw [clausePol_v1] at hpol_eq; simp [hpol_eq]
        · rw [clausePol_v2 hv12] at hpol_eq; simp [hpol_eq]
        · rw [clausePol_v3 hv12 hv23] at hpol_eq; simp [hpol_eq]
  · -- Top clause: `p.2 ≥ 3 + 2 * c.height ≥ 5`, so both cycle rects are extended top rects!
    simp only [hcs, ↓reduceIte, mem_intRect_iff] at hpc
    have hpy_hi : (5 : ℝ) ≤ p.2 := by
      have : (5 : ℝ) ≤ ((3 + 2 * (c.height : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast (show (5 : ℤ) ≤ 3 + 2 * (c.height : ℤ) by omega)
      linarith [hpc.2.1]
    have hu_top : 1 ≤ u.1 ∧ u.1 + 1 ≤ 4 * m + 1 := by
      unfold stabCycleRect at hpu1 hpu2
      by_contra hnot
      have hbad1 : u.1 = 0 ∨ u.1 = 4 * m + 1 ∨ u.1 = 4 * m + 2 ∨ 4 * m + 3 ≤ u.1 := by omega
      rcases hbad1 with h0 | h1 | h2 | h3
      · simp only [h0, ↓reduceIte, mem_intRect_iff] at hpu1
        have : p.2 ≤ 3 := by exact_mod_cast hpu1.2.2
        linarith
      · have hmod : (u.1 + 1) % L = 4 * m + 2 := by rw [h1, Nat.mod_eq_of_lt (by omega)]
        dsimp only at hpu2
        simp only [hmod] at hpu2
        split_ifs at hpu2 <;> first | omega | (
          simp only [mem_intRect_iff] at hpu2
          have : p.2 ≤ 3 := by exact_mod_cast hpu2.2.2
          linarith)
      · split_ifs at hpu1 <;> first | omega | (
          simp only [mem_intRect_iff] at hpu1
          have : p.2 ≤ 3 := by exact_mod_cast hpu1.2.2
          linarith)
      · split_ifs at hpu1 <;> first | omega | (
          simp only [mem_intRect_iff] at hpu1
          have : p.2 ≤ 1 := by exact_mod_cast hpu1.2.2
          linarith)
    set j₁ := u.1 - 1
    set j₂ := u.1
    have hu1_rect : p ∈ intRect (stabX0 φ.clauses.length i + 1 + (j₁ : ℤ))
        (stabX0 φ.clauses.length i + 2 + (j₁ : ℤ)) 2 (stabTopHeight φ i j₁) := by
      unfold stabCycleRect at hpu1
      dsimp only [m] at hu_top
      simp only [show u.1 ≠ 0 by omega, show u.1 ≤ 4 * φ.clauses.length + 1 by omega,
        ↓reduceIte] at hpu1
      exact hpu1
    have hu2_rect : p ∈ intRect (stabX0 φ.clauses.length i + 1 + (j₂ : ℤ))
        (stabX0 φ.clauses.length i + 2 + (j₂ : ℤ)) 2 (stabTopHeight φ i j₂) := by
      unfold stabCycleRect at hpu2
      dsimp only [m] at hu_top
      have hmod : (j₂ + 1) % L = j₂ + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, show j₂ + 1 ≠ 0 by omega, show j₂ + 1 ≤ 4 * φ.clauses.length + 1 by omega,
        ↓reduceIte, Nat.add_sub_cancel] at hpu2
      exact hpu2
    have hpx_eq : p.1 = ((stabX0 φ.clauses.length i + 2 + (j₁ : ℤ) : ℤ) : ℝ) := by
      have h1 : ((stabX0 φ.clauses.length i + 2 + (j₁ : ℤ) : ℤ) : ℝ) ≤ p.1 := by
        have : stabX0 φ.clauses.length i + 1 + (j₂ : ℤ) =
            stabX0 φ.clauses.length i + 2 + (j₁ : ℤ) := by omega
        rw [← this]; exact hu2_rect.1.1
      linarith [hu1_rect.1.2]
    have hH1_gt : 3 < stabTopHeight φ i j₁ := by
      have : (5 : ℝ) ≤ (stabTopHeight φ i j₁ : ℝ) := le_trans hpy_hi hu1_rect.2.2
      exact_mod_cast (show (3 : ℝ) < (stabTopHeight φ i j₁ : ℝ) by linarith)
    have hH2_gt : 3 < stabTopHeight φ i j₂ := by
      have : (5 : ℝ) ≤ (stabTopHeight φ i j₂ : ℝ) := le_trans hpy_hi hu2_rect.2.2
      exact_mod_cast (show (3 : ℝ) < (stabTopHeight φ i j₂ : ℝ) by linarith)
    rcases stabTopHeight_cases hval i j₁ with h3 | ⟨c', hc', hm1, hH1⟩
    · omega
    · rcases stabTopHeight_cases hval i j₂ with h3 | ⟨c'', hc'', hm2, hH2⟩
      · omega
      · obtain ⟨hs1, ht1, hj1, hpos1, hneg1⟩ := stabTopMatch_port_eq hm1
        obtain ⟨hs2, ht2, hj2, _, _⟩ := stabTopMatch_port_eq hm2
        have hcc : c' = c'' := by
          by_contra hne
          have := portRank_ne_of_ne hval hc' hc'' hne (hs1.trans hs2.symm) ht1 ht2
          omega
        subst c''
        have hch_ge : c.height ≤ c'.height := by
          have : ((3 + 2 * (c.height : ℤ) : ℤ) : ℝ) ≤ ((3 + 2 * (c'.height : ℤ) : ℤ) : ℝ) := by
            rw [← hH1]; exact le_trans hpc.2.1 hu1_rect.2.2
          have : 3 + 2 * (c.height : ℤ) ≤ 3 + 2 * (c'.height : ℤ) := by exact_mod_cast this
          omega
        have hc'_eq : c' = c := by
          by_contra hne
          rcases eq_or_lt_of_le hch_ge with hheq | hhlt
          · have hpr1 := portRank_lt_length hval hc c.v1
            have hpr3 := portRank_lt_length hval hc c.v3
            have hpr' := portRank_lt_length hval hc' i
            have htouch' : (c'.v1 = i ∨ c'.v2 = i) ∨ c'.v3 = i := by
              simpa [clauseTouches_eq] using ht1
            rcases hval.2.2.2.1 c' hc' with ⟨hv'12, hv'23, hv'3n, _⟩
            rcases rp3_clause_sameHeight_disjoint hval hc hc' (Ne.symm hne)
                (hcs.trans hs1.symm) hheq with hlt | hgt
            · have hi_gt : c.v3 < i := by rcases htouch' with (rfl | rfl) | rfl <;> omega
              have hsep := stabX0_lt_of_lt (m := φ.clauses.length) hi_gt
              have hle : p.1 ≤ (stabClauseXR φ c : ℝ) := hpc.1.2
              rw [hpx_eq] at hle
              have hle' : stabX0 φ.clauses.length i + 2 + (j₁ : ℤ) ≤ stabClauseXR φ c := by
                exact_mod_cast hle
              simp only [stabClauseXR_eq, stabLegRight_eq,
                stabLegLeft_eq] at hle'; split_ifs at hle' <;> omega
            · have hi_lt : i < c.v1 := by rcases htouch' with (rfl | rfl) | rfl <;> omega
              have hsep := stabX0_lt_of_lt (m := φ.clauses.length) hi_lt
              have hge : (stabClauseXL φ c : ℝ) ≤ p.1 := hpc.1.1
              rw [hpx_eq] at hge
              have hge' : stabClauseXL φ c ≤ stabX0 φ.clauses.length i + 2 + (j₁ : ℤ) := by
                exact_mod_cast hge
              simp only [stabClauseXL_eq, stabLegLeft_eq] at hge'; split_ifs at hge' <;> omega
          · have hpr1 := portRank_lt_length hval hc c.v1
            have hpr3 := portRank_lt_length hval hc c.v3
            have hpr' := portRank_lt_length hval hc' i
            have hpx_in : stabClauseXL φ c ≤ stabX0 φ.clauses.length i + 2 + (j₁ : ℤ) ∧
                stabX0 φ.clauses.length i + 2 + (j₁ : ℤ) ≤ stabClauseXR φ c := by
              rw [hpx_eq] at hpc
              exact ⟨by exact_mod_cast hpc.1.1, by exact_mod_cast hpc.1.2⟩
            rcases rp3_clause_nonCrossing_port hval hc hc' (hcs.trans hs1.symm) hhlt ht1 with
              h | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | h
            · have := stabX0_lt_of_lt (m := φ.clauses.length) h
              simp only [stabClauseXL_eq, stabLegLeft_eq] at hpx_in; split_ifs at hpx_in <;> omega
            · simp only [stabClauseXL_eq, stabLegLeft_eq] at hpx_in; split_ifs at hpx_in <;> omega
            · simp only [stabClauseXR_eq, stabLegRight_eq,
              stabLegLeft_eq] at hpx_in; split_ifs at hpx_in <;> omega
            · have := stabX0_lt_of_lt (m := φ.clauses.length) h
              simp only [stabClauseXR_eq, stabLegRight_eq,
                stabLegLeft_eq] at hpx_in; split_ifs at hpx_in <;> omega
        subst c'
        have hpol_eq : σ i = clausePol c i := by
          cases hpol : clausePol c i
          · have h1 := hneg1 hpol
            have h2 := (stabTopMatch_port_eq hm2).2.2.2.2 hpol
            have hj1_eq : j₁ = 4 * portRank φ i c + 2 := by omega
            have hu_odd : u.1 % 2 = 1 := by omega
            cases hσi : σ i
            · rfl
            · have := hparT hσi; omega
          · have h1 := hpos1 hpol
            have h2 := (stabTopMatch_port_eq hm2).2.2.2.1 hpol
            have hj1_eq : j₁ = 4 * portRank φ i c + 1 := by omega
            have hu_even : u.1 % 2 = 0 := by omega
            cases hσi : σ i
            · have := hparF hσi; omega
            · rfl
        have htouch : (c.v1 = i ∨ c.v2 = i) ∨ c.v3 = i := by
          simpa [clauseTouches_eq] using ht1
        simp only [RP3SATClause.eval_eq]
        rcases htouch with (rfl | rfl) | rfl
        · rw [clausePol_v1] at hpol_eq; simp [hpol_eq]
        · rw [clausePol_v2 hv12] at hpol_eq; simp [hpol_eq]
        · rw [clausePol_v3 hv12 hv23] at hpol_eq; simp [hpol_eq]

/-! ### 6. Lemma 1, Polynomial-Time Reduction, and Theorem 1 -/

/-- **Lemma 1** (Section 2.1, `main.tex:233`): a valid `RP3SAT` instance `φ` is satisfiable if and
only if all rectangular bounded faces of `stabSubdivision φ` can be stabbed by at most
`n(4m + 2)` points. -/
theorem lemma_stab_np_hard {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) :
    IsSatisfiableRP3SAT φ ↔
      ∃ S : Finset (ℝ × ℝ), S.card ≤ φ.numVars * (4 * φ.clauses.length + 2) ∧
        IsStabbingSet (rectFaces (stabSubdivision φ)) S := by
  constructor
  · intro hsat
    obtain ⟨S, hcard, hall⟩ := stab_complete_all_faces hval hsat
    exact ⟨S, hcard, fun f hf => hall f hf.1⟩
  · rintro ⟨S, hcard, hrect⟩
    exact stab_sound_rect hval hcard hrect

/-- **Section 2.1 All-Rectilinear-Faces Extension** (`main.tex:248-269`): a valid `RP3SAT` instance
`φ` is satisfiable if and only if all bounded rectilinear faces of `stabSubdivision φ` can be
stabbed by at most `n(4m + 2)` points. -/
theorem lemma_stab_all_faces {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) :
    IsSatisfiableRP3SAT φ ↔
      ∃ S : Finset (ℝ × ℝ), S.card ≤ φ.numVars * (4 * φ.clauses.length + 2) ∧
        IsStabbingSet (boundedFaces (stabSubdivision φ)) S := by
  constructor
  · exact stab_complete_all_faces hval
  · rintro ⟨S, hcard, hall⟩
    exact stab_sound_rect hval hcard fun f hf => hall f hf.1

private lemma computableInPolyTime_clausePol :
    ComputableInPolyTime (fun p : RP3SATClause × ℕ => clausePol p.1 p.2)
      (encPair encRP3SATClause encUnary) encBool := by
  let E := encPair encRP3SATClause encUnary
  have hc : ComputableInPolyTime (fun p : RP3SATClause × ℕ => p.1) E encRP3SATClause :=
    ComputableInPolyTime.fst _ _
  have hv : ComputableInPolyTime (fun p : RP3SATClause × ℕ => p.2) E encUnary :=
    ComputableInPolyTime.snd _ _
  have h1 := hv.decide_eq' (computableInPolyTime_rp3Clause_v1.comp hc)
  have h2 := hv.decide_eq' (computableInPolyTime_rp3Clause_v2.comp hc)
  exact polyTime_of_fun_eq
    (ComputableInPolyTime.ite h1 (computableInPolyTime_rp3Clause_p1.comp hc)
      (ComputableInPolyTime.ite h2 (computableInPolyTime_rp3Clause_p2.comp hc)
        (computableInPolyTime_rp3Clause_p3.comp hc)))
    fun p => by
      simp only [clausePol_eq, Function.comp_apply]
      by_cases h1' : p.2 = p.1.v1
      · simp [h1']
      · by_cases h2' : p.2 = p.1.v2
        · simp [h2']
        · simp [h1', h2']

private lemma computableInPolyTime_stabTopHeight :
    ComputableInPolyTime (fun p : (RP3SATInstance × ℕ) × ℕ => stabTopHeight p.1.1 p.1.2 p.2)
      (encPair (encPair encRP3SAT encUnary) encUnary) encIntBin := by
  let E := encPair (encPair encRP3SAT encUnary) encUnary
  have hφ : ComputableInPolyTime (fun p : (RP3SATInstance × ℕ) × ℕ => p.1.1) E encRP3SAT :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime (fun p : (RP3SATInstance × ℕ) × ℕ => p.1.2) E encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime (fun p : (RP3SATInstance × ℕ) × ℕ => p.2) E encUnary :=
    ComputableInPolyTime.snd _ _
  have hcs : ComputableInPolyTime
      (fun p : (RP3SATInstance × ℕ) × ℕ => p.1.1.clauses.filter (stabTopMatch p.1.1 p.1.2 p.2))
      E (encList encRP3SATClause) := by
    apply ComputableInPolyTime.filterWithInput (computableInPolyTime_rp3_clauses.comp hφ)
    let E1 := encPair E encRP3SATClause
    have hp := ComputableInPolyTime.fst E encRP3SATClause
    have hc := ComputableInPolyTime.snd E encRP3SATClause
    have hφ1 := hφ.comp hp
    have hi1 := hi.comp hp
    have hj1 := hj.comp hp
    have hpr := computableInPolyTime_portRank.comp ((hφ1.prod hi1).prod hc)
    have h4p := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hpr
    have h1 := hj1.decide_eq' (ComputableInPolyTime.unary_add' h4p (ComputableInPolyTime.const 1))
    have h2 := hj1.decide_eq' (ComputableInPolyTime.unary_add' h4p (ComputableInPolyTime.const 2))
    have h3 := hj1.decide_eq' (ComputableInPolyTime.unary_add' h4p (ComputableInPolyTime.const 3))
    have hpol := computableInPolyTime_clausePol.comp (hc.prod hi1)
    have htch := computableInPolyTime_clauseTouches.comp (hc.prod hi1)
    have hs := computableInPolyTime_rp3Clause_side.comp hc
    exact polyTime_of_fun_eq
      ((hs.bool_and' htch).bool_and'
        (ComputableInPolyTime.ite hpol (h1.bool_or' h2) (h2.bool_or' h3)))
      fun _ => by simp only [stabTopMatch_eq, Function.comp_apply]
  have hemp := (ComputableInPolyTime.listIsEmpty' encRP3SATClause).comp hcs
  have hhd := ComputableInPolyTime.listGetDWithInput hcs (ComputableInPolyTime.const 0) default
  have hh := ComputableInPolyTime.intBin_natCast_unary.comp
    (computableInPolyTime_rp3Clause_height.comp hhd)
  have hval_int := ComputableInPolyTime.intBin_add' (ComputableInPolyTime.const 3)
    (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 2) hh)
  exact polyTime_of_fun_eq (ComputableInPolyTime.ite hemp (ComputableInPolyTime.const 3) hval_int)
    fun _ => by simp only [stabTopHeight_eq, Function.comp_apply]

private lemma computableInPolyTime_stabBotDepth :
    ComputableInPolyTime (fun p : (RP3SATInstance × ℕ) × ℕ => stabBotDepth p.1.1 p.1.2 p.2)
      (encPair (encPair encRP3SAT encUnary) encUnary) encIntBin := by
  let E := encPair (encPair encRP3SAT encUnary) encUnary
  have hφ : ComputableInPolyTime (fun p : (RP3SATInstance × ℕ) × ℕ => p.1.1) E encRP3SAT :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime (fun p : (RP3SATInstance × ℕ) × ℕ => p.1.2) E encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime (fun p : (RP3SATInstance × ℕ) × ℕ => p.2) E encUnary :=
    ComputableInPolyTime.snd _ _
  have hcs : ComputableInPolyTime
      (fun p : (RP3SATInstance × ℕ) × ℕ => p.1.1.clauses.filter (stabBotMatch p.1.1 p.1.2 p.2))
      E (encList encRP3SATClause) := by
    apply ComputableInPolyTime.filterWithInput (computableInPolyTime_rp3_clauses.comp hφ)
    let E1 := encPair E encRP3SATClause
    have hp := ComputableInPolyTime.fst E encRP3SATClause
    have hc := ComputableInPolyTime.snd E encRP3SATClause
    have hφ1 := hφ.comp hp
    have hi1 := hi.comp hp
    have hj1 := hj.comp hp
    have hpr := computableInPolyTime_portRank.comp ((hφ1.prod hi1).prod hc)
    have h4p := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hpr
    have h1 := hj1.decide_eq' (ComputableInPolyTime.unary_add' h4p (ComputableInPolyTime.const 1))
    have h2 := hj1.decide_eq' (ComputableInPolyTime.unary_add' h4p (ComputableInPolyTime.const 2))
    have h3 := hj1.decide_eq' (ComputableInPolyTime.unary_add' h4p (ComputableInPolyTime.const 3))
    have hpol := computableInPolyTime_clausePol.comp (hc.prod hi1)
    have htch := computableInPolyTime_clauseTouches.comp (hc.prod hi1)
    have hs := ComputableInPolyTime.bool_not.comp (computableInPolyTime_rp3Clause_side.comp hc)
    exact polyTime_of_fun_eq
      ((hs.bool_and' htch).bool_and'
        (ComputableInPolyTime.ite hpol (h2.bool_or' h3) (h1.bool_or' h2)))
      fun _ => by simp only [stabBotMatch_eq, Function.comp_apply]
  have hemp := (ComputableInPolyTime.listIsEmpty' encRP3SATClause).comp hcs
  have hhd := ComputableInPolyTime.listGetDWithInput hcs (ComputableInPolyTime.const 0) default
  have hh := ComputableInPolyTime.intBin_natCast_unary.comp
    (computableInPolyTime_rp3Clause_height.comp hhd)
  have hval_int := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (-2)) hh
  exact polyTime_of_fun_eq (ComputableInPolyTime.ite hemp (ComputableInPolyTime.const 0) hval_int)
    fun _ => by simp only [stabBotDepth_eq, Function.comp_apply]

private lemma computableInPolyTime_int_max {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℤ}
    (hf : ComputableInPolyTime f encIn encIntBin)
    (hg : ComputableInPolyTime g encIn encIntBin) :
    ComputableInPolyTime (fun x => max (f x) (g x)) encIn encIntBin :=
  polyTime_of_fun_eq ((ComputableInPolyTime.intBin_le' hf hg).ite hg hf) fun x => by
    simp [max_def]

private lemma computableInPolyTime_int_min {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℤ}
    (hf : ComputableInPolyTime f encIn encIntBin)
    (hg : ComputableInPolyTime g encIn encIntBin) :
    ComputableInPolyTime (fun x => min (f x) (g x)) encIn encIntBin :=
  polyTime_of_fun_eq ((ComputableInPolyTime.intBin_le' hf hg).ite hf hg) fun x => by
    simp [min_def]

private lemma computableInPolyTime_stabVarSegs :
    ComputableInPolyTime (fun p : RP3SATInstance × ℕ => stabVarSegs p.1 p.2)
      (encPair encRP3SAT encUnary) (encList encSegmentInput) := by
  let E := encPair encRP3SAT encUnary
  have hφ : ComputableInPolyTime (fun p : RP3SATInstance × ℕ => p.1) E encRP3SAT :=
    ComputableInPolyTime.fst _ _
  have hi : ComputableInPolyTime (fun p : RP3SATInstance × ℕ => p.2) E encUnary :=
    ComputableInPolyTime.snd _ _
  have hm : ComputableInPolyTime (fun p : RP3SATInstance × ℕ => p.1.clauses.length) E encUnary :=
    (ComputableInPolyTime.length_list encRP3SATClause).comp
      (computableInPolyTime_rp3_clauses.comp hφ)
  have hmz := ComputableInPolyTime.intBin_natCast_unary.comp hm
  have hiz := ComputableInPolyTime.intBin_natCast_unary.comp hi
  have hx0 : ComputableInPolyTime (fun p : RP3SATInstance × ℕ => stabX0 p.1.clauses.length p.2)
      E encIntBin :=
    polyTime_of_fun_eq
      (ComputableInPolyTime.intBin_mul' hiz
        (ComputableInPolyTime.intBin_add'
          (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 4) hmz)
          (ComputableInPolyTime.const 10)))
      fun _ => by simp only [stabX0_eq, stabStride_eq, Function.comp_apply]
  have hx1 := ComputableInPolyTime.intBin_add' hx0 (ComputableInPolyTime.const 1)
  have h4m := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 4) hmz
  have hx42 := ComputableInPolyTime.intBin_add'
    (ComputableInPolyTime.intBin_add' hx0 h4m) (ComputableInPolyTime.const 2)
  have hx43 := ComputableInPolyTime.intBin_add'
    (ComputableInPolyTime.intBin_add' hx0 h4m) (ComputableInPolyTime.const 3)
  have c0 := ComputableInPolyTime.const (encIn := E) (encOut := encIntBin) (0 : ℤ)
  have c1 := ComputableInPolyTime.const (encIn := E) (encOut := encIntBin) (1 : ℤ)
  have c2 := ComputableInPolyTime.const (encIn := E) (encOut := encIntBin) (2 : ℤ)
  have c3 := ComputableInPolyTime.const (encIn := E) (encOut := encIntBin) (3 : ℤ)
  have hbase : ComputableInPolyTime (fun p : RP3SATInstance × ℕ =>
      let m := p.1.clauses.length; let x0 := stabX0 m p.2; let mz : ℤ := (m : ℤ)
      [vSeg x0 0 3, vSeg (x0 + 1) 0 3, vSeg (x0 + 4 * mz + 2) 0 3, vSeg (x0 + 4 * mz + 3) 0 3,
       hSeg (x0 + 1) (x0 + 4 * mz + 2) 2, hSeg (x0 + 1) (x0 + 4 * mz + 2) 1,
       hSeg x0 (x0 + 1) 3, hSeg (x0 + 4 * mz + 2) (x0 + 4 * mz + 3) 3,
       hSeg x0 (x0 + 1) 0, hSeg (x0 + 4 * mz + 2) (x0 + 4 * mz + 3) 0])
      E (encList encSegmentInput) :=
    polyTime_of_fun_eq
      ((computableInPolyTime_vSeg hx0 c0 c3).cons'
        ((computableInPolyTime_vSeg hx1 c0 c3).cons'
          ((computableInPolyTime_vSeg hx42 c0 c3).cons'
            ((computableInPolyTime_vSeg hx43 c0 c3).cons'
              ((computableInPolyTime_hSeg hx1 hx42 c2).cons'
                ((computableInPolyTime_hSeg hx1 hx42 c1).cons'
                  ((computableInPolyTime_hSeg hx0 hx1 c3).cons'
                    ((computableInPolyTime_hSeg hx42 hx43 c3).cons'
                      ((computableInPolyTime_hSeg hx0 hx1 c0).cons'
                        ((computableInPolyTime_hSeg hx42 hx43 c0).cons'
                          (ComputableInPolyTime.const [])))))))))))
      fun _ => by simp only [Function.comp_apply]
  have hcaps : ComputableInPolyTime (fun p : RP3SATInstance × ℕ =>
      let m := p.1.clauses.length; let x0 := stabX0 m p.2
      (List.range (4 * m + 1)).flatMap fun j : ℕ =>
        [hSeg (x0 + 1 + (j : ℤ)) (x0 + 2 + (j : ℤ)) (stabTopHeight p.1 p.2 j),
         hSeg (x0 + 1 + (j : ℤ)) (x0 + 2 + (j : ℤ)) (stabBotDepth p.1 p.2 j)])
      E (encList encSegmentInput) := by
    apply ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hm)
          (ComputableInPolyTime.const 1)))
    let E1 := encPair E encUnary
    have hp := ComputableInPolyTime.fst E encUnary
    have hj := ComputableInPolyTime.snd E encUnary
    have hx0' := hx0.comp hp
    have hjz := ComputableInPolyTime.intBin_natCast_unary.comp hj
    have hxa := ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_add' hx0' (ComputableInPolyTime.const 1)) hjz
    have hxb := ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_add' hx0' (ComputableInPolyTime.const 2)) hjz
    have htop := computableInPolyTime_stabTopHeight
    have hbot := computableInPolyTime_stabBotDepth
    exact polyTime_of_fun_eq
      ((computableInPolyTime_hSeg hxa hxb htop).cons'
        ((computableInPolyTime_hSeg hxa hxb hbot).cons' (ComputableInPolyTime.const [])))
      fun _ => by simp only [Function.comp_apply]
  have hdivs : ComputableInPolyTime (fun p : RP3SATInstance × ℕ =>
      let m := p.1.clauses.length; let x0 := stabX0 m p.2
      (List.range (4 * m)).flatMap fun t : ℕ =>
        [vSeg (x0 + 2 + (t : ℤ)) 2 (max (stabTopHeight p.1 p.2 t) (stabTopHeight p.1 p.2 (t + 1))),
         vSeg (x0 + 2 + (t : ℤ)) (min (stabBotDepth p.1 p.2 t) (stabBotDepth p.1 p.2 (t + 1))) 1])
      E (encList encSegmentInput) := by
    apply ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hm))
    let E1 := encPair E encUnary
    have hp := ComputableInPolyTime.fst E encUnary
    have ht := ComputableInPolyTime.snd E encUnary
    have ht1 := ComputableInPolyTime.unary_add' ht (ComputableInPolyTime.const 1)
    have hx0' := hx0.comp hp
    have htz := ComputableInPolyTime.intBin_natCast_unary.comp ht
    have hxt := ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_add' hx0' (ComputableInPolyTime.const 2)) htz
    have htop0 := computableInPolyTime_stabTopHeight
    have htop1 := computableInPolyTime_stabTopHeight.comp (hp.prod ht1)
    have hbot0 := computableInPolyTime_stabBotDepth
    have hbot1 := computableInPolyTime_stabBotDepth.comp (hp.prod ht1)
    exact polyTime_of_fun_eq
      ((computableInPolyTime_vSeg hxt (ComputableInPolyTime.const 2)
          (computableInPolyTime_int_max htop0 htop1)).cons'
        ((computableInPolyTime_vSeg hxt (computableInPolyTime_int_min hbot0 hbot1)
            (ComputableInPolyTime.const 1)).cons' (ComputableInPolyTime.const [])))
      fun _ => by simp only [Function.comp_apply]
  have happ := ComputableInPolyTime.listAppend encSegmentInput
  exact polyTime_of_fun_eq (happ.comp ((happ.comp (hbase.prod hcaps)).prod hdivs)) fun _ => by
    simp only [stabVarSegs_eq, Function.comp_apply]

private lemma computableInPolyTime_stabClauseSegs :
    ComputableInPolyTime (fun p : RP3SATInstance × RP3SATClause => stabClauseSegs p.1 p.2)
      (encPair encRP3SAT encRP3SATClause) (encList encSegmentInput) := by
  let E := encPair encRP3SAT encRP3SATClause
  have hφ : ComputableInPolyTime (fun p : RP3SATInstance × RP3SATClause => p.1) E encRP3SAT :=
    ComputableInPolyTime.fst _ _
  have hc : ComputableInPolyTime (fun p : RP3SATInstance × RP3SATClause => p.2) E encRP3SATClause :=
    ComputableInPolyTime.snd _ _
  have hm := (ComputableInPolyTime.length_list encRP3SATClause).comp
    (computableInPolyTime_rp3_clauses.comp hφ)
  have hmz := ComputableInPolyTime.intBin_natCast_unary.comp hm
  have hstr := ComputableInPolyTime.intBin_add'
    (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 4) hmz)
    (ComputableInPolyTime.const 10)
  have hside := computableInPolyTime_rp3Clause_side.comp hc
  have hv1 := computableInPolyTime_rp3Clause_v1.comp hc
  have hv3 := computableInPolyTime_rp3Clause_v3.comp hc
  have hp1 := computableInPolyTime_rp3Clause_p1.comp hc
  have hp3 := computableInPolyTime_rp3Clause_p3.comp hc
  have hh := ComputableInPolyTime.intBin_natCast_unary.comp
    (computableInPolyTime_rp3Clause_height.comp hc)
  have hpr1 := ComputableInPolyTime.intBin_natCast_unary.comp
    (computableInPolyTime_portRank.comp ((hφ.prod hv1).prod hc))
  have hpr3 := ComputableInPolyTime.intBin_natCast_unary.comp
    (computableInPolyTime_portRank.comp ((hφ.prod hv3).prod hc))
  have hxL : ComputableInPolyTime (fun p : RP3SATInstance × RP3SATClause => stabClauseXL p.1 p.2)
      E encIntBin :=
    polyTime_of_fun_eq
      (ComputableInPolyTime.intBin_add'
        (ComputableInPolyTime.intBin_add'
          (ComputableInPolyTime.intBin_mul'
            (ComputableInPolyTime.intBin_natCast_unary.comp hv1) hstr)
          (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 4) hpr1))
        (ComputableInPolyTime.ite (hside.decide_eq' hp1)
          (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 3)))
      fun p => by
        simp only [stabClauseXL_eq, stabLegLeft_eq, stabX0_eq, stabStride_eq, Function.comp_apply]
        simp [beq_iff_eq]
  have hxR : ComputableInPolyTime (fun p : RP3SATInstance × RP3SATClause => stabClauseXR p.1 p.2)
      E encIntBin :=
    polyTime_of_fun_eq
      (ComputableInPolyTime.intBin_add'
        (ComputableInPolyTime.intBin_add'
          (ComputableInPolyTime.intBin_add'
            (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.intBin_natCast_unary.comp hv3)
              hstr)
            (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 4) hpr3))
          (ComputableInPolyTime.ite (hside.decide_eq' hp3)
            (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 3)))
        (ComputableInPolyTime.const 2))
      fun p => by
        simp only [stabClauseXR_eq, stabLegRight_eq, stabLegLeft_eq, stabX0_eq, stabStride_eq,
          Function.comp_apply]
        simp [beq_iff_eq]
  have h2h := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 2) hh
  have hyT1 := ComputableInPolyTime.intBin_add' (ComputableInPolyTime.const 3) h2h
  have hyT2 := ComputableInPolyTime.intBin_add' (ComputableInPolyTime.const 4) h2h
  have hm2h := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (-2)) hh
  have hyB1 := ComputableInPolyTime.intBin_sub' hm2h (ComputableInPolyTime.const 1)
  exact polyTime_of_fun_eq
    (ComputableInPolyTime.ite hside
      (computableInPolyTime_rectSegs hxL hxR hyT1 hyT2)
      (computableInPolyTime_rectSegs hxL hxR hyB1 hm2h))
    fun _ => by simp only [stabClauseSegs_eq, Function.comp_apply]

/-- `stabReduction` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_stabReduction :
    ComputableInPolyTime stabReduction encRP3SAT encSubdivisionTarget := by
  have hvars : ComputableInPolyTime
      (fun φ : RP3SATInstance => (List.range φ.numVars).flatMap (stabVarSegs φ))
      encRP3SAT (encList encSegmentInput) :=
    ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp computableInPolyTime_rp3_numVars)
      computableInPolyTime_stabVarSegs
  have hcls : ComputableInPolyTime
      (fun φ : RP3SATInstance => φ.clauses.flatMap (stabClauseSegs φ))
      encRP3SAT (encList encSegmentInput) :=
    ComputableInPolyTime.flatMapWithInput computableInPolyTime_rp3_clauses
      computableInPolyTime_stabClauseSegs
  have hsegs : ComputableInPolyTime stabSubdivision encRP3SAT encSubdivision :=
    computableInPolyTime_subdivision_of_list
      (polyTime_of_fun_eq
        ((ComputableInPolyTime.listAppend encSegmentInput).comp (hvars.prod hcls))
        fun _ => by simp only [stabSubdivision_eq, Function.comp_apply])
  have hk : ComputableInPolyTime stabTarget encRP3SAT encUnary :=
    polyTime_of_fun_eq
      (ComputableInPolyTime.unary_mul' computableInPolyTime_rp3_numVars
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
            ((ComputableInPolyTime.length_list encRP3SATClause).comp
              computableInPolyTime_rp3_clauses))
          (ComputableInPolyTime.const 2)))
      fun _ => by simp only [stabTarget_eq, Function.comp_apply]
  exact polyTime_of_fun_eq
    (ComputableInPolyTime.ite computableInPolyTime_isValidRP3SATBool
      (computableInPolyTime_mkSubdivisionTarget hsegs hk)
      (ComputableInPolyTime.const ⟨unitSquareSegs, 0⟩))
    fun _ => by simp only [stabReduction_eq]

/-- **Theorem 1** (Section 2.1, `main.tex:245`): `Stabbing-Subdivision` for stabbing only
rectangular bounded faces (`StabbingSubdivisionRect`) is unconditionally NP-hard under standard
Lean axioms. -/
theorem thm_stab_rect_npHard : NPHard encSubdivisionTarget StabbingSubdivisionRect := by
  apply RP3SAT_npHard.trans
  refine ⟨stabReduction, computableInPolyTime_stabReduction, fun φ => ?_⟩
  simp only [mem_RP3SAT_iff, mem_stabbingSubdivisionRect_iff, stabReduction_eq]
  by_cases hv : isValidRP3SATBool φ = true
  · have hval : IsValidRP3SAT φ := (isValidRP3SATBool_eq_true_iff φ).mp hv
    simp only [hv, ↓reduceIte, stabTarget_eq]
    constructor
    · rintro ⟨_, hsat⟩
      exact ⟨stabSubdivision_valid hval, (lemma_stab_np_hard hval).mp hsat⟩
    · rintro ⟨_, hex⟩
      exact ⟨hval, (lemma_stab_np_hard hval).mpr hex⟩
  · have hnot : ¬IsValidRP3SAT φ := fun h => hv ((isValidRP3SATBool_eq_true_iff φ).mpr h)
    simp only [hv]
    constructor
    · rintro ⟨hval, _⟩; exact (hnot hval).elim
    · rintro ⟨_, S, hcard, hstab⟩
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      obtain ⟨p, hp, _⟩ := hstab _ unitSquare_mem_rectFaces
      rw [hS0] at hp; simp at hp

/-- **Section 2.1 All-Rectilinear-Faces Theorem** (`main.tex:248-269`): `Stabbing-Subdivision` for
stabbing all bounded rectilinear faces (`StabbingSubdivision`) is unconditionally NP-hard under
standard Lean axioms. -/
theorem thm_stab_all_npHard : NPHard encSubdivisionTarget StabbingSubdivision := by
  apply RP3SAT_npHard.trans
  refine ⟨stabReduction, computableInPolyTime_stabReduction, fun φ => ?_⟩
  simp only [mem_RP3SAT_iff, mem_stabbingSubdivision_iff, stabReduction_eq]
  by_cases hv : isValidRP3SATBool φ = true
  · have hval : IsValidRP3SAT φ := (isValidRP3SATBool_eq_true_iff φ).mp hv
    simp only [hv, ↓reduceIte, stabTarget_eq]
    constructor
    · rintro ⟨_, hsat⟩
      exact ⟨stabSubdivision_valid hval, (lemma_stab_all_faces hval).mp hsat⟩
    · rintro ⟨_, hex⟩
      exact ⟨hval, (lemma_stab_all_faces hval).mpr hex⟩
  · have hnot : ¬IsValidRP3SAT φ := fun h => hv ((isValidRP3SATBool_eq_true_iff φ).mpr h)
    simp only [hv]
    constructor
    · rintro ⟨hval, _⟩; exact (hnot hval).elim
    · rintro ⟨_, S, hcard, hstab⟩
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      obtain ⟨p, hp, _⟩ := hstab _ unitSquare_mem_rectFaces.1
      rw [hS0] at hp; simp at hp

end Papers.arxiv_1809_07214
