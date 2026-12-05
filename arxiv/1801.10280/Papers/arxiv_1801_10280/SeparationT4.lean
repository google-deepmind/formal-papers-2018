module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Kenny, "Dugundji systems and a
   retract characterization of effective zero-dimensionality", arXiv:1801.10280 (v5),
   https://arxiv.org/abs/1801.10280. Original paper copyright (c) 2018-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1801_10280.MetricSubspace

import PaperLib.Computability.Primrec.NormalForm
import Papers.arxiv_1801_10280.CompTools

/-!
# Closed-Set Separation `t_4` and Metric Hyperspace Operations

This module formalizes Section 2 metric hyperspace computability operations and the disjoint
closed-set separation problem `t_4` from Robert Kenny, *"Dugundji systems and a retract
characterization of effective zero-dimensionality"* (`arXiv:1801.10280v5`):

- Binary open-set intersection (`isComputableMap_openSet_inter`) and closed-set union
  (`isComputableMap_closedSet_union`).
- Computability of closed balls `c ↦ stdClosedBallNum c` as `ClosedSets X`
  (`isComputableMap_stdClosedBall_closedSet`).
- Separation problem `t4Problem` (`t_4`), its domain characterization `t4Problem_dom`, and its
  computability `isComputableProblem_t4Problem`.

## Source correspondence

- `short5crev2.tex`, Section 2:
  - L667–671: `t4Problem`, `t4Problem_def`, `t4Problem_dom`, `isComputableProblem_t4Problem`,
    `isComputableMap_openSet_inter`, `isComputableMap_closedSet_union`,
    `isComputableMap_stdClosedBall_closedSet`.
-/

public section

open scoped Topology
open Weihrauch Computability

namespace Papers.arxiv_1801_10280

/-! ### Metric ball distance approximations and binary open/closed operations -/

section MetricSeparation

private theorem exists_dist_rat_approx {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    ∃ μ : ℕ → ℕ → ℚ, Computable₂ μ ∧
      ∀ i j ℓ : ℕ, |dist (M.denseSeq i) (M.denseSeq j) - (μ (Nat.pair i j) ℓ : ℝ)| ≤
        (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  have h1 : IsComputableMap Representation.natRep Representation.natRep
      (PFun.lift fun n : ℕ ↦ n.unpair.1) := isComputableMap_natRep_iff.mpr
    ⟨fun n _ ↦ n.unpair.1, (computable_unpair1.comp Computable.fst).to₂,
      fun _ ↦ Representation.mem_natRep_iff.mpr rfl⟩
  have h2 : IsComputableMap Representation.natRep Representation.natRep
      (PFun.lift fun n : ℕ ↦ n.unpair.2) := isComputableMap_natRep_iff.mpr
    ⟨fun n _ ↦ n.unpair.2, (computable_unpair2.comp Computable.fst).to₂,
      fun _ ↦ Representation.mem_natRep_iff.mpr rfl⟩
  have hdist : IsComputableMap Representation.natRep cauchyRepReal
      (PFun.lift fun n : ℕ ↦ dist (M.denseSeq n.unpair.1) (M.denseSeq n.unpair.2)) := by
    convert M.computable_dist.comp (h1.prodMk_total h2) using 1
    ext n x; simp [PFun.comp, PFun.lift]
  obtain ⟨μ, hμ_comp, hμ_approx⟩ := isComputableMap_nat_cauchyRepReal_iff.mp hdist
  exact ⟨μ, hμ_comp, fun i j ℓ ↦ by simpa using hμ_approx (Nat.pair i j) ℓ⟩

private def ballInclCheck (μ : ℕ → ℕ → ℚ) (c d ℓ : ℕ) : Bool :=
  decide (μ (Nat.pair c.unpair.1 d.unpair.1) ℓ + (2 : ℚ)⁻¹ ^ ℓ + posRatNum c.unpair.2 <
    posRatNum d.unpair.2)

private def ballDisjCheck (μ : ℕ → ℕ → ℚ) (c d ℓ : ℕ) : Bool :=
  decide (posRatNum c.unpair.2 + posRatNum d.unpair.2 + (2 : ℚ)⁻¹ ^ ℓ <
    μ (Nat.pair c.unpair.1 d.unpair.1) ℓ)

private theorem computable_ballInclCheck {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable fun p : ℕ × (ℕ × ℕ) ↦ ballInclCheck μ p.1 p.2.1 p.2.2 :=
  let hc1 := computable_unpair1.comp (Computable.fst : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.1)
  let hc2 := computable_unpair2.comp (Computable.fst : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.1)
  let hd1 := computable_unpair1.comp
    (Computable.fst.comp (Computable.snd : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.2))
  let hd2 := computable_unpair2.comp
    (Computable.fst.comp (Computable.snd : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.2))
  let hℓ : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.2.2 := Computable.snd.comp Computable.snd
  let hlhs := computable_rat_add.comp (computable_rat_add.comp
    (hμ.comp (computable_natPair.comp hc1 hd1) hℓ)
    (computable_rat_pow.comp (Computable.const ((2 : ℚ)⁻¹)) hℓ)) (computable_posRatNum.comp hc2)
  (computable_rat_lt_decide.comp (hlhs.pair (computable_posRatNum.comp hd2))).of_eq fun _ ↦ rfl

private theorem computable_ballDisjCheck {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable fun p : ℕ × (ℕ × ℕ) ↦ ballDisjCheck μ p.1 p.2.1 p.2.2 :=
  let hc1 := computable_unpair1.comp (Computable.fst : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.1)
  let hc2 := computable_unpair2.comp (Computable.fst : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.1)
  let hd1 := computable_unpair1.comp
    (Computable.fst.comp (Computable.snd : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.2))
  let hd2 := computable_unpair2.comp
    (Computable.fst.comp (Computable.snd : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.2))
  let hℓ : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.2.2 := Computable.snd.comp Computable.snd
  let hlhs := computable_rat_add.comp
    (computable_rat_add.comp (computable_posRatNum.comp hc2) (computable_posRatNum.comp hd2))
    (computable_rat_pow.comp (Computable.const ((2 : ℚ)⁻¹)) hℓ)
  (computable_rat_lt_decide.comp (hlhs.pair (hμ.comp (computable_natPair.comp hc1 hd1) hℓ))).of_eq
    fun _ ↦ rfl

private theorem stdBallFormalIncl_of_ballInclCheck {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {μ : ℕ → ℕ → ℚ}
    (hμ : ∀ i j ℓ : ℕ, |dist (M.denseSeq i) (M.denseSeq j) - (μ (Nat.pair i j) ℓ : ℝ)| ≤
      (2 : ℝ) ^ (-(ℓ : ℤ)))
    {c d ℓ : ℕ} (h : ballInclCheck μ c d ℓ = true) : M.stdBallFormalIncl c d := by
  rw [ballInclCheck, decide_eq_true_iff] at h
  have hr : (μ (Nat.pair c.unpair.1 d.unpair.1) ℓ : ℝ) + (2 : ℝ) ^ (-(ℓ : ℤ)) +
      (posRatNum c.unpair.2 : ℝ) < (posRatNum d.unpair.2 : ℝ) := by
    have hq : ((μ (Nat.pair c.unpair.1 d.unpair.1) ℓ + (2 : ℚ)⁻¹ ^ ℓ + posRatNum c.unpair.2 : ℚ) :
        ℝ) < (posRatNum d.unpair.2 : ℝ) := by exact_mod_cast h
    push_cast at hq; simpa [zpow_neg, zpow_natCast] using hq
  have hd := sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hμ c.unpair.1 d.unpair.1 ℓ)).1
  rw [M.stdBallFormalIncl_def]; linarith

private theorem disjoint_stdClosedBall_of_ballDisjCheck {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {μ : ℕ → ℕ → ℚ}
    (hμ : ∀ i j ℓ : ℕ, |dist (M.denseSeq i) (M.denseSeq j) - (μ (Nat.pair i j) ℓ : ℝ)| ≤
      (2 : ℝ) ^ (-(ℓ : ℤ)))
    {c d ℓ : ℕ} (h : ballDisjCheck μ c d ℓ = true) :
    Disjoint (M.stdClosedBallNum c) (M.stdClosedBallNum d) := by
  rw [ballDisjCheck, decide_eq_true_iff] at h
  have hr : (posRatNum c.unpair.2 : ℝ) + (posRatNum d.unpair.2 : ℝ) + (2 : ℝ) ^ (-(ℓ : ℤ)) <
      (μ (Nat.pair c.unpair.1 d.unpair.1) ℓ : ℝ) := by
    have hq : ((posRatNum c.unpair.2 + posRatNum d.unpair.2 + (2 : ℚ)⁻¹ ^ ℓ : ℚ) : ℝ) <
        (μ (Nat.pair c.unpair.1 d.unpair.1) ℓ : ℝ) := by exact_mod_cast h
    push_cast at hq; simpa [zpow_neg, zpow_natCast] using hq
  have hd := sub_le_comm.mp (abs_sub_le_iff.mp (hμ c.unpair.1 d.unpair.1 ℓ)).2
  refine Set.disjoint_left.mpr fun x hxc hxd ↦ ?_
  rw [M.stdClosedBallNum_def, Metric.mem_closedBall] at hxc hxd
  have htri := dist_triangle (M.denseSeq c.unpair.1) x (M.denseSeq d.unpair.1)
  rw [dist_comm (M.denseSeq c.unpair.1) x] at htri; linarith

private theorem exists_ballInclCheck_of_formalIncl {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {μ : ℕ → ℕ → ℚ}
    (hμ : ∀ i j ℓ : ℕ, |dist (M.denseSeq i) (M.denseSeq j) - (μ (Nat.pair i j) ℓ : ℝ)| ≤
      (2 : ℝ) ^ (-(ℓ : ℤ)))
    {c d : ℕ} (h : M.stdBallFormalIncl c d) : ∃ ℓ : ℕ, ballInclCheck μ c d ℓ = true := by
  let δ : ℝ := (posRatNum d.unpair.2 : ℝ) -
    dist (M.denseSeq c.unpair.1) (M.denseSeq d.unpair.1) - (posRatNum c.unpair.2 : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; rw [M.stdBallFormalIncl_def] at h; linarith
  obtain ⟨ℓ, hℓ⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have h2ℓ : (2 : ℝ) ^ (-(ℓ : ℤ)) < δ / 2 := by rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hℓ
  have hμc := (abs_sub_le_iff.mp (hμ c.unpair.1 d.unpair.1 ℓ)).2
  have hq : ((μ (Nat.pair c.unpair.1 d.unpair.1) ℓ + (2 : ℚ)⁻¹ ^ ℓ + posRatNum c.unpair.2 : ℚ) :
      ℝ) < (posRatNum d.unpair.2 : ℝ) := by
    push_cast; rw [inv_pow, ← zpow_natCast, ← zpow_neg]; dsimp [δ] at h2ℓ; linarith
  exact ⟨ℓ, by rw [ballInclCheck, decide_eq_true_iff]; exact_mod_cast hq⟩

private theorem finset_exists_pos_le {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ S, 0 < f a) : ∃ δ > (0 : ℝ), ∀ a ∈ S, δ ≤ f a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert a s _ ih =>
    obtain ⟨δ, hδ, hs⟩ := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    exact ⟨min δ (f a), lt_min hδ (hf a (Finset.mem_insert_self a s)), fun x hx ↦
      (Finset.mem_insert.mp hx).elim (· ▸ min_le_right _ _) fun hxs ↦
        (min_le_left _ _).trans (hs x hxs)⟩

private theorem exists_ball_incl_and_disj {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {μ : ℕ → ℕ → ℚ}
    (hμ : ∀ i j ℓ : ℕ, |dist (M.denseSeq i) (M.denseSeq j) - (μ (Nat.pair i j) ℓ : ℝ)| ≤
      (2 : ℝ) ^ (-(ℓ : ℤ)))
    (S_in S_out : Finset ℕ) {x : X}
    (hin : ∀ c ∈ S_in, x ∈ M.stdBallNum c) (hout : ∀ d ∈ S_out, x ∉ M.stdClosedBallNum d) :
    ∃ e ℓ : ℕ, x ∈ M.stdBallNum e ∧ (∀ c ∈ S_in, ballInclCheck μ e c ℓ = true) ∧
      (∀ d ∈ S_out, ballDisjCheck μ e d ℓ = true) := by
  obtain ⟨δ₁, hδ₁, hSin⟩ := finset_exists_pos_le S_in
    (fun c ↦ (posRatNum c.unpair.2 : ℝ) - dist x (M.denseSeq c.unpair.1)) fun c hc ↦
      sub_pos.mpr (by have h := hin c hc; rwa [M.stdBallNum_apply, Metric.mem_ball] at h)
  obtain ⟨δ₂, hδ₂, hSout⟩ := finset_exists_pos_le S_out
    (fun d ↦ dist x (M.denseSeq d.unpair.1) - (posRatNum d.unpair.2 : ℝ)) fun d hd ↦
      sub_pos.mpr (by
        have h := hout d hd; rwa [M.stdClosedBallNum_def, Metric.mem_closedBall, not_le] at h)
  set δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 4 by linarith)
  have hq_rat : (0 : ℚ) < q := by exact_mod_cast hq_pos
  obtain ⟨_, ⟨e₁, rfl⟩, hxe⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq x) (q : ℝ) hq_pos
  set e := Nat.pair e₁ (posRatCode q)
  obtain ⟨ℓ, hℓ⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / 4 by linarith)
    (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have h2ℓ : (2 : ℝ) ^ (-(ℓ : ℤ)) < δ / 4 := by rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hℓ
  refine ⟨e, ℓ, ?_, fun c hc ↦ ?_, fun d hd ↦ ?_⟩
  · rw [M.stdBallNum_apply, Metric.mem_ball]; simpa [e, posRatNum_posRatCode hq_rat] using hxe
  · rw [ballInclCheck, decide_eq_true_iff]
    have hSin_c := (min_le_left δ₁ δ₂).trans (hSin c hc)
    have htri := dist_triangle (M.denseSeq e₁) x (M.denseSeq c.unpair.1)
    rw [dist_comm (M.denseSeq e₁) x] at htri
    have hμc := (abs_sub_le_iff.mp (hμ e₁ c.unpair.1 ℓ)).2
    have hq' : ((μ (Nat.pair e.unpair.1 c.unpair.1) ℓ + (2 : ℚ)⁻¹ ^ ℓ + posRatNum e.unpair.2 : ℚ) :
        ℝ) < (posRatNum c.unpair.2 : ℝ) := by
      push_cast; rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      simp only [e, Nat.unpair_pair, posRatNum_posRatCode hq_rat]; linarith
    exact_mod_cast hq'
  · rw [ballDisjCheck, decide_eq_true_iff]
    have hSout_d := (min_le_right δ₁ δ₂).trans (hSout d hd)
    have htri := dist_triangle x (M.denseSeq e₁) (M.denseSeq d.unpair.1)
    have hμd := (abs_sub_le_iff.mp (hμ e₁ d.unpair.1 ℓ)).1
    have hq' : ((posRatNum e.unpair.2 + posRatNum d.unpair.2 + (2 : ℚ)⁻¹ ^ ℓ : ℚ) : ℝ) <
        (μ (Nat.pair e.unpair.1 d.unpair.1) ℓ : ℝ) := by
      push_cast; rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      simp only [e, Nat.unpair_pair, posRatNum_posRatCode hq_rat]; linarith
    exact_mod_cast hq'

private theorem exists_realizer_openInter {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧
      ∀ ⦃w : ℕ → ℕ⦄, ∃ q ∈ F w,
        openSetOfName M.stdBallNum q =
          openSetOfName M.stdBallNum (evenSubseq w) ∩
            openSetOfName M.stdBallNum (oddSubseq w) := by
  obtain ⟨μ, hμ_comp, hμ_approx⟩ := exists_dist_rat_approx M
  let bound : ℕ → ℕ := fun m ↦ 2 * max m.unpair.1.unpair.1 m.unpair.1.unpair.2 + 2
  let out : List ℕ → ℕ → ℕ := fun u m ↦
    let a := listGetNat u (2 * m.unpair.1.unpair.1)
    let b := listGetNat u (2 * m.unpair.1.unpair.2 + 1)
    let e := m.unpair.2.unpair.1; let ℓ := m.unpair.2.unpair.2
    if 1 ≤ a ∧ 1 ≤ b ∧ ballInclCheck μ e (a - 1) ℓ ∧ ballInclCheck μ e (b - 1) ℓ
    then e + 1 else 0
  let F : (ℕ → ℕ) → ℕ → ℕ := fun w m ↦ out (prefixWord w (bound m)) m
  have hbound : Computable bound :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_max.comp
      ((Primrec.fst.comp Primrec.unpair).comp (Primrec.fst.comp Primrec.unpair))
      ((Primrec.snd.comp Primrec.unpair).comp (Primrec.fst.comp Primrec.unpair))))
      (Primrec.const 2)).to_comp
  have hout : Computable₂ out := by
    have hsnd : Computable fun p : List ℕ × ℕ ↦ p.2 := Computable.snd
    have hi := computable_unpair1.comp (computable_unpair1.comp hsnd)
    have hj := computable_unpair2.comp (computable_unpair1.comp hsnd)
    have he := computable_unpair21.comp hsnd
    have hℓ := computable_unpair22.comp hsnd
    have ha := primrec_listGetNat.to_comp.comp Computable.fst
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hi)
    have hb := primrec_listGetNat.to_comp.comp Computable.fst
      (Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) hj))
    have hcond := Computable.cond (comp_le (Computable.const 1) ha)
      (Computable.cond (comp_le (Computable.const 1) hb)
        (Computable.cond ((computable_ballInclCheck hμ_comp).comp
          (he.pair ((Primrec.pred.to_comp.comp ha).pair hℓ)))
          ((computable_ballInclCheck hμ_comp).comp
            (he.pair ((Primrec.pred.to_comp.comp hb).pair hℓ)))
          (Computable.const false)) (Computable.const false)) (Computable.const false)
    exact Computable₂.mk <| (Computable.cond hcond (Primrec.succ.to_comp.comp he)
      (Computable.const 0)).of_eq fun p ↦ by
        dsimp only [out]; by_cases h1 : 1 ≤ listGetNat p.1 (2 * p.2.unpair.1.unpair.1) <;>
          by_cases h2 : 1 ≤ listGetNat p.1 (2 * p.2.unpair.1.unpair.2 + 1) <;>
          by_cases h3 : ballInclCheck μ p.2.unpair.2.unpair.1
            (listGetNat p.1 (2 * p.2.unpair.1.unpair.1) - 1) p.2.unpair.2.unpair.2 = true <;>
          by_cases h4 : ballInclCheck μ p.2.unpair.2.unpair.1
            (listGetNat p.1 (2 * p.2.unpair.1.unpair.2 + 1) - 1) p.2.unpair.2.unpair.2 = true <;>
          simp [h1, h2, h3, h4]
  refine ⟨fun w ↦ Part.some (F w), isType2Computable_of_bounded hbound hout,
    fun w ↦ ⟨F w, Part.mem_some _, ?_⟩⟩
  ext x; simp only [mem_openSetOfName_iff, Set.mem_inter_iff, evenSubseq_apply, oddSubseq_apply]
  constructor
  · rintro ⟨m, hge, hxm⟩; dsimp only [F, out] at hge hxm
    have hi : 2 * m.unpair.1.unpair.1 < bound m := by dsimp [bound]; omega
    have hj : 2 * m.unpair.1.unpair.2 + 1 < bound m := by dsimp [bound]; omega
    rw [listGetNat_prefixWord hi, listGetNat_prefixWord hj] at hge hxm
    split_ifs at hge hxm with hok
    · rw [show m.unpair.2.unpair.1 + 1 - 1 = m.unpair.2.unpair.1 by omega] at hxm
      exact ⟨⟨_, hok.1, isFormalInclusion_iff.mp M.isFormalInclusion_stdBall
        (stdBallFormalIncl_of_ballInclCheck hμ_approx hok.2.2.1) hxm⟩,
        ⟨_, hok.2.1, isFormalInclusion_iff.mp M.isFormalInclusion_stdBall
        (stdBallFormalIncl_of_ballInclCheck hμ_approx hok.2.2.2) hxm⟩⟩
    · omega
  · rintro ⟨⟨i, hi, hxi⟩, ⟨j, hj, hxj⟩⟩
    obtain ⟨e, ℓ, hxe, hin, _⟩ := exists_ball_incl_and_disj hμ_approx
      {w (2 * i) - 1, w (2 * j + 1) - 1} ∅
      (fun c hc ↦ (Finset.mem_insert.mp hc).elim (· ▸ hxi)
        fun hc' ↦ (Finset.mem_singleton.mp hc') ▸ hxj)
      (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    set m := Nat.pair (Nat.pair i j) (Nat.pair e ℓ)
    have hi' : 2 * i < bound m := by dsimp [bound, m]; rw [Nat.unpair_pair, Nat.unpair_pair]; omega
    have hj' : 2 * j + 1 < bound m := by
      dsimp [bound, m]; rw [Nat.unpair_pair, Nat.unpair_pair]; omega
    have hm_val : F w m = e + 1 := by
      dsimp only [F, out]
      simp only [m, Nat.unpair_pair, listGetNat_prefixWord hi', listGetNat_prefixWord hj']
      exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hi, hj, hin _ (Finset.mem_insert_self _ _),
        hin _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩).elim
    exact ⟨m, by rw [hm_val]; omega, by rw [hm_val]; simpa using hxe⟩

/-- Binary intersection on `OpenSets X` is computable with respect to
`openSetRep M.stdBallNum`. -/
theorem isComputableMap_openSet_inter {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    IsComputableMap ((openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum))
      (openSetRep M.stdBallNum)
      ((fun UV : OpenSets X × OpenSets X ↦
          (⟨UV.1.1 ∩ UV.2.1, UV.1.2.inter UV.2.2⟩ : OpenSets X)) :
        OpenSets X × OpenSets X →. OpenSets X) := by
  obtain ⟨F, hF, hFeq⟩ := exists_realizer_openInter M
  refine isComputableMap_iff.mpr ⟨F, hF, isRealizer_lift_iff.mpr fun w UV hUV ↦ ?_⟩
  obtain ⟨hU, hV⟩ := Representation.mem_prod_iff.mp hUV; rw [mem_openSetRep_iff] at hU hV
  obtain ⟨q, hqw, hq⟩ := hFeq (w := w)
  exact ⟨q, hqw, mem_openSetRep_iff.mpr (by change UV.1.1 ∩ UV.2.1 = _; rw [hq, ← hU, ← hV])⟩

/-- Binary union on `ClosedSets X` is computable with respect to
`closedSetRep M.stdBallNum`. -/
theorem isComputableMap_closedSet_union {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    IsComputableMap ((closedSetRep M.stdBallNum).prod (closedSetRep M.stdBallNum))
      (closedSetRep M.stdBallNum)
      ((fun AB : ClosedSets X × ClosedSets X ↦
          (⟨AB.1.1 ∪ AB.2.1, AB.1.2.union AB.2.2⟩ : ClosedSets X)) :
        ClosedSets X × ClosedSets X →. ClosedSets X) := by
  obtain ⟨F, hF, hFeq⟩ := exists_realizer_openInter M
  refine isComputableMap_iff.mpr ⟨F, hF, isRealizer_lift_iff.mpr fun w AB hAB ↦ ?_⟩
  rw [Representation.mem_prod_iff, mem_closedSetRep_iff, mem_closedSetRep_iff] at hAB
  obtain ⟨q, hqw, hq⟩ := hFeq (w := w)
  exact ⟨q, hqw, mem_closedSetRep_iff.mpr
    (by change AB.1.1 ∪ AB.2.1 = _; rw [hq, Set.compl_inter, ← hAB.1, ← hAB.2])⟩

/-- Every standard closed ball `M.stdClosedBallNum c` is computable as a closed set uniformly from
`c : ℕ`. -/
theorem isComputableMap_stdClosedBall_closedSet {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    IsComputableMap Representation.natRep (closedSetRep M.stdBallNum)
      ((fun c : ℕ ↦
        (⟨M.stdClosedBallNum c, by rw [M.stdClosedBallNum_def]; exact Metric.isClosed_closedBall⟩ :
          ClosedSets X)) : ℕ →. ClosedSets X) := by
  obtain ⟨μ, hμ_comp, hμ_approx⟩ := exists_dist_rat_approx M
  let ψ : ℕ → ℕ → ℕ := fun c n ↦
    if ballDisjCheck μ n.unpair.1 c n.unpair.2 then n.unpair.1 + 1 else 0
  have hψ : Computable₂ ψ := by
    have hdisj := (computable_ballDisjCheck hμ_comp).comp
      ((computable_unpair1.comp Computable.snd).pair
        (Computable.fst.pair (computable_unpair2.comp Computable.snd)))
    exact Computable₂.mk <| (Computable.cond hdisj
      (Primrec.succ.to_comp.comp (computable_unpair1.comp Computable.snd))
      (Computable.const 0)).of_eq fun p ↦ by
        dsimp only [ψ]; cases h : ballDisjCheck μ p.2.unpair.1 p.1 p.2.unpair.2 <;> simp
  refine isComputableMap_natRep_iff.mpr ⟨ψ, hψ, fun c ↦ ?_⟩
  rw [mem_closedSetRep_iff]; ext x; simp only [Set.mem_compl_iff, mem_openSetOfName_iff]
  refine ⟨fun hxc ⟨n, hge, hxn⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · dsimp only [ψ] at hge hxn; split_ifs at hge hxn with hdisj
    · rw [show n.unpair.1 + 1 - 1 = n.unpair.1 by omega, M.stdBallNum_apply] at hxn
      exact Set.disjoint_left.mp (disjoint_stdClosedBall_of_ballDisjCheck hμ_approx hdisj)
        (by rw [M.stdClosedBallNum_def]; exact Metric.ball_subset_closedBall hxn) hxc
    · omega
  · by_contra hxc
    obtain ⟨d, ℓ, hxd, _, hout⟩ := exists_ball_incl_and_disj hμ_approx ∅ {c}
      (fun _ h ↦ (Finset.notMem_empty _ h).elim) fun b hb ↦ (Finset.mem_singleton.mp hb) ▸ hxc
    have hdisj := hout c (Finset.mem_singleton_self c)
    exact hnot ⟨Nat.pair d ℓ, by simp [ψ, hdisj], by simpa [ψ, hdisj] using hxd⟩

end MetricSeparation

/-! ### Computability of closed-set separation `t_4` (L667–671) -/

section ClosedSeparationT4

/-- Multi-valued separation problem `t_4` on disjoint closed sets in a computable metric space
(Section 2, L667–671): given `(A, B)` with `Disjoint A B`, produce disjoint open sets
`(U, V)` with `A ⊆ U` and `B ⊆ V`. -/
def t4Problem {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    Problem (ClosedSets X × ClosedSets X) (OpenSets X × OpenSets X) where
  ρX := (closedSetRep M.stdBallNum).prod (closedSetRep M.stdBallNum)
  ρY := (openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum)
  toMultifunction := ⟨fun AB ↦
    {UV : OpenSets X × OpenSets X |
      AB.1.1 ⊆ UV.1.1 ∧ AB.2.1 ⊆ UV.2.1 ∧ Disjoint UV.1.1 UV.2.1}⟩

/-- Definitional equality for `t4Problem`. -/
theorem t4Problem_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    t4Problem M =
      ⟨(closedSetRep M.stdBallNum).prod (closedSetRep M.stdBallNum),
       (openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum),
       ⟨fun AB ↦ {UV : OpenSets X × OpenSets X |
         AB.1.1 ⊆ UV.1.1 ∧ AB.2.1 ⊆ UV.2.1 ∧ Disjoint UV.1.1 UV.2.1}⟩⟩ := by rfl

/-- Domain characterization for `t4Problem`: `dom t_4 = {(A, B) | Disjoint A B}`. -/
theorem t4Problem_dom {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {AB : ClosedSets X × ClosedSets X} :
    AB ∈ (t4Problem M).dom ↔ Disjoint AB.1.1 AB.2.1 := by
  rw [Problem.dom_eq, Multifunction.dom_def]
  change (∃ UV : OpenSets X × OpenSets X,
      AB.1.1 ⊆ UV.1.1 ∧ AB.2.1 ⊆ UV.2.1 ∧ Disjoint UV.1.1 UV.2.1) ↔ _
  exact ⟨fun ⟨_, hU, hV, hdisj⟩ ↦ hdisj.mono hU hV, fun hdisj ↦ by
    obtain ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ := normal_separation AB.1.2 AB.2.2 hdisj
    exact ⟨(⟨U, hUo⟩, ⟨V, hVo⟩), hAU, hBV, hUV⟩⟩

private def ballCand (μ : ℕ → ℕ → ℚ) (side : ℕ) (u : List ℕ) (k : ℕ) : ℕ :=
  let v := listGetNat u (2 * k.unpair.1 + side)
  if 1 ≤ v ∧ ballInclCheck μ k.unpair.2.unpair.1 (v - 1) k.unpair.2.unpair.2
  then k.unpair.2.unpair.1 + 1 else 0

private def t4SideOk (μ : ℕ → ℕ → ℚ) (s₀ s₁ : ℕ) (u : List ℕ) (k e ℓ lim : ℕ) : Bool :=
  let c := ballCand μ s₀ u k
  decide (1 ≤ c) && ballInclCheck μ e (c - 1) ℓ && allTrue (fun (q : List ℕ × (ℕ × ℕ)) r ↦
    let cr := ballCand μ s₁ q.1 r
    decide (cr = 0) || ballDisjCheck μ q.2.1 (cr - 1) q.2.2) (u, (e, ℓ)) lim

private theorem computable_ballCand {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) (side : ℕ) :
    Computable₂ (ballCand μ side) := by
  have hsnd : Computable fun p : List ℕ × ℕ ↦ p.2 := Computable.snd
  have hv := primrec_listGetNat.to_comp.comp Computable.fst
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.fst.comp Primrec.unpair)) (Primrec.const side)).to_comp.comp hsnd)
  have hc := computable_unpair21.comp hsnd
  have h1 := comp_le (Computable.const 1) hv
  have h2 := (computable_ballInclCheck hμ).comp
    (hc.pair ((Primrec.pred.to_comp.comp hv).pair (computable_unpair22.comp hsnd)))
  exact Computable₂.mk <| (Computable.cond (Computable.cond h1 h2 (Computable.const false))
    (Primrec.succ.to_comp.comp hc) (Computable.const 0)).of_eq fun p ↦ by
      dsimp only [ballCand]; by_cases ha : 1 ≤ listGetNat p.1 (2 * p.2.unpair.1 + side) <;>
        by_cases hb : ballInclCheck μ p.2.unpair.2.unpair.1
          (listGetNat p.1 (2 * p.2.unpair.1 + side) - 1) p.2.unpair.2.unpair.2 = true <;>
        simp [ha, hb]

private theorem computable_t4SideOk {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) (s₀ s₁ : ℕ)
    {uk eℓ lim : (List ℕ × ℕ) → ℕ}
    (huk : Computable fun p ↦ uk p) (heℓ : Computable fun p ↦ eℓ p) (hlim : Computable lim) :
    Computable fun p : List ℕ × ℕ ↦
      t4SideOk μ s₀ s₁ p.1 (uk p) (eℓ p).unpair.1 (eℓ p).unpair.2 (lim p) := by
  let disjOne : (List ℕ × (ℕ × ℕ)) → ℕ → Bool := fun q r ↦
    let cr := ballCand μ s₁ q.1 r
    decide (cr = 0) || ballDisjCheck μ q.2.1 (cr - 1) q.2.2
  have hdisjOne : Computable₂ disjOne := by
    have hq1 : Computable fun q : (List ℕ × (ℕ × ℕ)) × ℕ ↦ q.1 := Computable.fst
    have hcr := (computable_ballCand hμ s₁).comp (Computable.fst.comp hq1) Computable.snd
    have hd := (computable_ballDisjCheck hμ).comp ((Computable.fst.comp
      (Computable.snd.comp hq1)).pair ((Primrec.pred.to_comp.comp hcr).pair
        (Computable.snd.comp (Computable.snd.comp hq1))))
    exact Computable₂.mk <| (Computable.cond (comp_eq hcr (Computable.const 0))
      (Computable.const true) hd).of_eq fun p ↦ by
        dsimp only [disjOne]; cases decide (ballCand μ s₁ p.1.1 p.2 = 0) <;> simp
  have hc := (computable_ballCand hμ s₀).comp Computable.fst huk
  have he := computable_unpair1.comp heℓ; have hℓ := computable_unpair2.comp heℓ
  have h1 := comp_le (Computable.const 1) hc
  have h2 := (computable_ballInclCheck hμ).comp (he.pair ((Primrec.pred.to_comp.comp hc).pair hℓ))
  have h3 := (computable_allTrue hdisjOne).comp (Computable.fst.pair (he.pair hℓ)) hlim
  exact (Computable.cond (Computable.cond h1 h2 (Computable.const false)) h3
    (Computable.const false)).of_eq fun p ↦ by
      dsimp only [t4SideOk, disjOne]
      cases decide (1 ≤ ballCand μ s₀ p.1 (uk p)) <;>
        cases ballInclCheck μ (eℓ p).unpair.1 (ballCand μ s₀ p.1 (uk p) - 1)
          (eℓ p).unpair.2 <;>
        cases allTrue disjOne (p.1, ((eℓ p).unpair.1, (eℓ p).unpair.2)) (lim p) <;> simp

private theorem t4SideOk_eq_true_iff {μ : ℕ → ℕ → ℚ} {s₀ s₁ : ℕ} {u : List ℕ}
    {k e ℓ lim : ℕ} :
    t4SideOk μ s₀ s₁ u k e ℓ lim = true ↔
      1 ≤ ballCand μ s₀ u k ∧ ballInclCheck μ e (ballCand μ s₀ u k - 1) ℓ = true ∧
      ∀ r < lim, ballCand μ s₁ u r ≠ 0 → ballDisjCheck μ e (ballCand μ s₁ u r - 1) ℓ = true := by
  simp only [t4SideOk, Bool.and_eq_true, decide_eq_true_eq, allTrue_eq_true_iff]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun r hr hnz ↦ by simpa [hnz] using h3 r hr⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun r hr ↦ ?_⟩⟩
  by_cases h0 : ballCand μ s₁ u r = 0
  · simp only [h0, decide_true, Bool.true_or]
  · simp only [h0, decide_false, Bool.false_or]; exact h3 r hr h0

private theorem t4SideOk_exists {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ}
    (hμ : ∀ i j ℓ : ℕ, |dist (M.denseSeq i) (M.denseSeq j) - (μ (Nat.pair i j) ℓ : ℝ)| ≤
      (2 : ℝ) ^ (-(ℓ : ℤ)))
    {w : ℕ → ℕ} {S_mine S_other : Set X} {s₀ s₁ : ℕ} (hs₀ : s₀ < 2)
    (hSm : S_mineᶜ = openSetOfName M.stdBallNum (fun i ↦ w (2 * i + s₁)))
    (hSo : S_otherᶜ = openSetOfName M.stdBallNum (fun i ↦ w (2 * i + s₀)))
    (hdisj : Disjoint S_mine S_other) (limF : ℕ → ℕ) {x : X} (hx : x ∈ S_mine) :
    ∃ k e ℓ : ℕ, x ∈ M.stdBallNum e ∧
      t4SideOk μ s₀ s₁ (prefixWord w (2 * k + 2)) k e ℓ (limF k) = true := by
  have hxSo : x ∈ openSetOfName M.stdBallNum (fun i ↦ w (2 * i + s₀)) := by
    have : x ∈ S_otherᶜ := fun hxo ↦ Set.disjoint_left.mp hdisj hx hxo; rwa [← hSo]
  obtain ⟨i, hi, hxi⟩ := mem_openSetOfName_iff.mp hxSo
  obtain ⟨c, hxc, hcb⟩ := formalInclAx1_iff.mp M.formalInclAx3_stdBall.ax1
    (w (2 * i + s₀) - 1) x hxi
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_ballInclCheck_of_formalIncl hμ hcb
  set k := Nat.pair i (Nat.pair c ℓ₀); let u := prefixWord w (2 * k + 2)
  let S_out := ((Finset.range (limF k)).filter fun r ↦ ballCand μ s₁ u r ≠ 0).image
    fun r ↦ ballCand μ s₁ u r - 1
  have hout_S : ∀ d ∈ S_out, x ∉ M.stdClosedBallNum d := by
    rintro _ hd hxd; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨_, hnz⟩ := Finset.mem_filter.mp hr
    by_cases hri : 2 * r.unpair.1 + s₁ < 2 * k + 2
    · dsimp only [ballCand] at hnz; rw [listGetNat_prefixWord hri] at hnz
      split_ifs at hnz with hok
      · have hcand_eq : ballCand μ s₁ u r = r.unpair.2.unpair.1 + 1 := by
          dsimp only [ballCand]; rw [listGetNat_prefixWord hri]
          exact ite_eq_left_iff.mpr fun h ↦ (h hok).elim
        rw [hcand_eq, Nat.add_sub_cancel] at hxd
        have hsub := M.stdClosedBall_subset_of_formalIncl
          (stdBallFormalIncl_of_ballInclCheck hμ hok.2)
        exact (hSm ▸ mem_openSetOfName_iff.mpr ⟨r.unpair.1, hok.1, hsub hxd⟩) hx
      · exact hnz rfl
    · have : listGetNat u (2 * r.unpair.1 + s₁) = 0 := by
        rw [listGetNat_apply]
        rw [List.getElem?_eq_none (by rw [length_prefixWord]; exact Nat.not_lt.mp hri),
          Option.getD_none]
      dsimp only [ballCand] at hnz; simp [this] at hnz
  obtain ⟨e, ℓ, hxe, hin, hout'⟩ := exists_ball_incl_and_disj hμ {c} S_out
    (fun a ha ↦ (Finset.mem_singleton.mp ha) ▸ hxc) hout_S
  have hi_u : 2 * i + s₀ < 2 * k + 2 := by
    have := Nat.unpair_left_le k; simp only [k, Nat.unpair_pair] at this; omega
  have hcand_k : ballCand μ s₀ u k = c + 1 := by
    have hku : 2 * k.unpair.1 + s₀ = 2 * i + s₀ := by simp [k]
    have hkc : k.unpair.2.unpair.1 = c := by simp [k]
    have hkℓ : k.unpair.2.unpair.2 = ℓ₀ := by simp [k]
    dsimp only [ballCand, u]; rw [hku, listGetNat_prefixWord hi_u, hkc, hkℓ]
    exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hi, hℓ₀⟩).elim
  refine ⟨k, e, ℓ, hxe, t4SideOk_eq_true_iff.mpr ?_⟩
  rw [hcand_k, show c + 1 - 1 = c by omega]
  exact ⟨by omega, hin c (Finset.mem_singleton_self c), fun r hr hnz ↦ hout' _
    (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hnz⟩, rfl⟩)⟩

/-- **Computability of `t_4`** (Section 2, L667–671): disjoint closed sets can be computably
separated into disjoint open neighborhoods with respect to `closedSetRep` and `openSetRep`. -/
theorem isComputableProblem_t4Problem {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    IsComputableProblem (t4Problem M) := by
  rw [isComputableProblem_iff]; obtain ⟨μ, hμ_comp, hμ_approx⟩ := exists_dist_rat_approx M
  let bound : ℕ → ℕ := fun n ↦ 2 * n.div2.unpair.1 + 2
  let out : List ℕ → ℕ → ℕ := fun u n ↦
    let m := n.div2; let k := m.unpair.1; let e := m.unpair.2.unpair.1; let ℓ := m.unpair.2.unpair.2
    let ok := if n.bodd then t4SideOk μ 0 1 u k e ℓ (k + 1) else t4SideOk μ 1 0 u k e ℓ k
    if ok then e + 1 else 0
  let F : (ℕ → ℕ) → ℕ → ℕ := fun w n ↦ out (prefixWord w (bound n)) n
  have hbound : Computable bound := (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
    ((Primrec.fst.comp Primrec.unpair).comp Primrec.nat_div2)) (Primrec.const 2)).to_comp
  have hm := Primrec.nat_div2.to_comp.comp (Computable.snd : Computable fun p : List ℕ × ℕ ↦ p.2)
  have hk := computable_unpair1.comp hm; have heℓ := computable_unpair2.comp hm
  have hok := Computable.cond (Primrec.nat_bodd.to_comp.comp Computable.snd)
    (computable_t4SideOk hμ_comp 0 1 hk heℓ (Primrec.succ.to_comp.comp hk))
    (computable_t4SideOk hμ_comp 1 0 hk heℓ hk)
  have hout : Computable₂ out := Computable₂.mk <| (Computable.cond hok
    (Primrec.succ.to_comp.comp (computable_unpair1.comp heℓ))
    (Computable.const 0)).of_eq fun p ↦ by dsimp only [out]; cases p.2.bodd <;> simp
  refine ⟨fun w ↦ Part.some (F w), isType2Computable_of_bounded hbound hout,
    fun w ⟨A, B⟩ hw ⟨_, hU₀, hV₀, hdisj₀⟩ ↦ ?_⟩
  have hAB : Disjoint A.1 B.1 := hdisj₀.mono hU₀ hV₀
  dsimp only [t4Problem] at hw ⊢
  rw [Representation.mem_prod_iff, mem_closedSetRep_iff, mem_closedSetRep_iff] at hw
  let U : OpenSets X := ⟨openSetOfName M.stdBallNum (evenSubseq (F w)), isOpen_openSetOfName _ _⟩
  let V : OpenSets X := ⟨openSetOfName M.stdBallNum (oddSubseq (F w)), isOpen_openSetOfName _ _⟩
  have hA0 : A.1ᶜ = openSetOfName M.stdBallNum (fun i ↦ w (2 * i + 0)) := by
    rw [hw.1, compl_compl]; rfl
  have hB1 : B.1ᶜ = openSetOfName M.stdBallNum (fun i ↦ w (2 * i + 1)) := by
    rw [hw.2, compl_compl]; rfl
  have hb0 : ∀ m : ℕ, (2 * m).bodd = false := fun m ↦ by rw [Nat.bodd_mul]; rfl
  have hb1 : ∀ m : ℕ, (2 * m + 1).bodd = true := fun m ↦ by
    rw [Nat.bodd_succ, Nat.bodd_mul]; rfl
  have hd0 : ∀ m : ℕ, (2 * m).div2 = m := fun m ↦ by rw [Nat.div2_val]; omega
  have hd1 : ∀ m : ℕ, (2 * m + 1).div2 = m := fun m ↦ by rw [Nat.div2_val]; omega
  refine ⟨F w, Part.mem_some _, (U, V),
    Representation.mem_prod_iff.mpr ⟨mem_openSetRep_iff.mpr rfl, mem_openSetRep_iff.mpr rfl⟩,
    fun x hxA ↦ ?_, fun x hxB ↦ ?_, Set.disjoint_left.mpr fun x hxU hxV ↦ ?_⟩
  · obtain ⟨k, e, ℓ, hxe, hok'⟩ :=
      t4SideOk_exists hμ_approx (by omega) hA0 hB1 hAB id hxA
    set m := Nat.pair k (Nat.pair e ℓ)
    have hm1 : m.unpair.1 = k := by simp [m]
    have hm21 : m.unpair.2.unpair.1 = e := by simp [m]
    have hm22 : m.unpair.2.unpair.2 = ℓ := by simp [m]
    have hm_val : F w (2 * m) = e + 1 := by
      dsimp only [F, out, bound]; rw [hb0, hd0, hm1, hm21, hm22,
        ite_eq_right_iff.mpr fun h ↦ False.elim (Bool.false_ne_true h)]
      exact ite_eq_left_iff.mpr fun h ↦ (h hok').elim
    exact mem_openSetOfName_iff.mpr ⟨m, by simp only [evenSubseq_apply, hm_val]; omega,
      by simp only [evenSubseq_apply, hm_val, Nat.add_sub_cancel]; exact hxe⟩
  · obtain ⟨k, e, ℓ, hxe, hok'⟩ :=
      t4SideOk_exists hμ_approx (by omega) hB1 hA0 hAB.symm (· + 1) hxB
    set m := Nat.pair k (Nat.pair e ℓ)
    have hm1 : m.unpair.1 = k := by simp [m]
    have hm21 : m.unpair.2.unpair.1 = e := by simp [m]
    have hm22 : m.unpair.2.unpair.2 = ℓ := by simp [m]
    have hm_val : F w (2 * m + 1) = e + 1 := by
      dsimp only [F, out, bound]; rw [hb1, hd1, hm1, hm21, hm22,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      exact ite_eq_left_iff.mpr fun h ↦ (h hok').elim
    exact mem_openSetOfName_iff.mpr ⟨m, by simp only [oddSubseq_apply, hm_val]; omega,
      by simp only [oddSubseq_apply, hm_val, Nat.add_sub_cancel]; exact hxe⟩
  · obtain ⟨m₁, hm₁, hxm₁⟩ := mem_openSetOfName_iff.mp hxU
    obtain ⟨m₂, hm₂, hxm₂⟩ := mem_openSetOfName_iff.mp hxV
    simp only [evenSubseq_apply, oddSubseq_apply] at hm₁ hm₂ hxm₁ hxm₂
    set k₁ := m₁.unpair.1; set e₁ := m₁.unpair.2.unpair.1; set ℓ₁ := m₁.unpair.2.unpair.2
    set k₂ := m₂.unpair.1; set e₂ := m₂.unpair.2.unpair.1; set ℓ₂ := m₂.unpair.2.unpair.2
    have hm₁' : F w (2 * m₁) = e₁ + 1 ∧
        t4SideOk μ 1 0 (prefixWord w (2 * k₁ + 2)) k₁ e₁ ℓ₁ k₁ = true := by
      dsimp only [F, out, bound] at hm₁ ⊢
      rw [hb0, hd0, ite_eq_right_iff.mpr fun h ↦ False.elim (Bool.false_ne_true h)] at hm₁ ⊢
      split_ifs at hm₁ with hok'
      · exact ⟨ite_eq_left_iff.mpr fun h ↦ (h hok').elim, hok'⟩
      · omega
    have hm₂' : F w (2 * m₂ + 1) = e₂ + 1 ∧
        t4SideOk μ 0 1 (prefixWord w (2 * k₂ + 2)) k₂ e₂ ℓ₂ (k₂ + 1) = true := by
      dsimp only [F, out, bound] at hm₂ ⊢
      rw [hb1, hd1, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hm₂ ⊢
      split_ifs at hm₂ with hok'
      · exact ⟨ite_eq_left_iff.mpr fun h ↦ (h hok').elim, hok'⟩
      · omega
    have hxe₁ : x ∈ M.stdClosedBallNum e₁ := by
      rw [hm₁'.1] at hxm₁; simp only [Nat.add_sub_cancel, M.stdBallNum_apply] at hxm₁
      rw [M.stdClosedBallNum_def]; exact Metric.ball_subset_closedBall hxm₁
    have hxe₂ : x ∈ M.stdClosedBallNum e₂ := by
      rw [hm₂'.1] at hxm₂; simp only [Nat.add_sub_cancel, M.stdBallNum_apply] at hxm₂
      rw [M.stdClosedBallNum_def]; exact Metric.ball_subset_closedBall hxm₂
    have hkill : ∀ {s₀ s₁ kb eb ℓb limb ks es ℓs lims}, s₀ < 2 → s₁ < 2 →
        ks < limb → t4SideOk μ s₀ s₁ (prefixWord w (2 * kb + 2)) kb eb ℓb limb = true →
        t4SideOk μ s₁ s₀ (prefixWord w (2 * ks + 2)) ks es ℓs lims = true →
        ks ≤ kb → x ∈ M.stdClosedBallNum eb → x ∈ M.stdClosedBallNum es → False := by
      intro s₀ s₁ kb eb ℓb limb ks es ℓs lims hs₀ hs₁ hlt hbig hsm hle hxeb hxes
      obtain ⟨-, -, hdisj_b⟩ := t4SideOk_eq_true_iff.mp hbig
      obtain ⟨h1_s, hinc_s, -⟩ := t4SideOk_eq_true_iff.mp hsm
      have hceq : ballCand μ s₁ (prefixWord w (2 * kb + 2)) ks =
          ballCand μ s₁ (prefixWord w (2 * ks + 2)) ks := by
        have hks' : 2 * ks.unpair.1 + s₁ < 2 * ks + 2 := by have := Nat.unpair_left_le ks; omega
        dsimp only [ballCand]; rw [listGetNat_prefixWord (by omega), listGetNat_prefixWord hks']
      have hd := disjoint_stdClosedBall_of_ballDisjCheck hμ_approx
        (hdisj_b ks hlt (by rw [hceq]; omega))
      rw [hceq] at hd
      have hsub := M.stdClosedBall_subset_of_formalIncl
        (stdBallFormalIncl_of_ballInclCheck hμ_approx hinc_s)
      have hmem : x ∈ M.stdClosedBallNum (ballCand μ s₁ (prefixWord w (2 * ks + 2)) ks - 1) := by
        rw [M.stdClosedBallNum_def]; rw [M.stdBallNum_apply] at hsub
        exact Metric.ball_subset_closedBall (hsub hxes)
      exact Set.disjoint_left.mp hd hxeb hmem
    rcases lt_or_ge k₂ k₁ with hlt | hle
    · exact hkill (by omega) (by omega) hlt hm₁'.2 hm₂'.2 hlt.le hxe₁ hxe₂
    · exact hkill (by omega) (by omega) (Nat.lt_succ_of_le hle) hm₂'.2 hm₁'.2 hle hxe₂ hxe₁

end ClosedSeparationT4

end Papers.arxiv_1801_10280
