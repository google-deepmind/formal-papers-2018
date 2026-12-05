module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Communication Complexity
   with Small Advantage", lipics-ccc-2018-9, DOI: https://doi.org/10.4230/LIPIcs.CCC.2018.9.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2018_9.Defs
import all Papers.lipics_ccc_2018_9.Defs
import Papers.lipics_ccc_2018_9.InfoCostBasics
import CslibFrontier.Probability.Minimax

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Yao's Minimax Principle and Lemma 10 for $\mathrm{WHICH}_\ell$

This module proves:
1. `yao_minimax_randCC`: Yao's minimax principle for finite `PartialCommFun` via
   `Convexity.StdSimplex.exists_forall_sum_le_of_forall_exists_sum_le`.
2. `lemma_10` and `lemma_10_two`: the randomized communication complexity reduction from $F$ at
   success $1/2 + \varepsilon/4$ to $\mathrm{WHICH}_\ell \circ F^\ell$ at success
   $1/\ell + \varepsilon$ (§4.1–4.2, Lemma 10).
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open CommunicationComplexity

namespace Papers.lipics_ccc_2018_9

/-! ### Private helpers for Yao's minimax and Lemma 10 -/

private def pmfUnif (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ : α ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

@[simp]
private lemma pmfUnif_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    pmfUnif α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by simp [pmfUnif]

private lemma nonempty_of_pmf {α : Type*} (D : PMF α) : Nonempty α := by
  by_contra h; have : IsEmpty α := not_nonempty_iff.mp h
  exact zero_ne_one ((tsum_empty (f := D)) ▸ D.tsum_coe)

private lemma pmfPi_pair_toReal_sum {n : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (D : Fin n → PMF (X × Y)) :
    ∑ x : Fin n → X, ∑ y : Fin n → Y, (∏ j : Fin n, (D j (x j, y j)).toReal) = 1 := by
  classical
  let Dprod := (pmfPi D).map fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)
  have h1 := sum_pmf_toReal Dprod; rw [Fintype.sum_prod_type] at h1
  have heq : ∀ x y, (Dprod (x, y)).toReal = ∏ j : Fin n, (D j (x j, y j)).toReal := fun x y ↦ by
    have hD : Dprod (x, y) = ∏ j : Fin n, D j (x j, y j) := by
      dsimp only [Dprod]; rw [PMF.map_apply, tsum_eq_single (fun j ↦ (x j, y j))]
      · simp [pmfPi_apply]
      · intro f hf; have hne : (x, y) ≠ (fun j ↦ (f j).1, fun j ↦ (f j).2) := fun h ↦ by
          apply hf; ext j
          · exact (congrFun (congrArg Prod.fst h) j).symm
          · exact (congrFun (congrArg Prod.snd h) j).symm
        simp [hne]
    rw [hD, ENNReal.toReal_prod]
  simp_rw [heq] at h1; exact h1

private lemma prob_true_D0_D1 {X Y : Type*} [Fintype X] [Fintype Y]
    (F : PartialCommFun X Y Bool) {ℓ : ℕ} (hℓ : 0 < ℓ) {ε : ℝ} (D0 D1 : PMF (X × Y))
    (hD0 : ∀ xy, D0 xy ≠ 0 → xy ∈ F.dom ∧ F.eval xy = false)
    (hD1 : ∀ xy, D1 xy ≠ 0 → xy ∈ F.dom ∧ F.eval xy = true)
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ))
    (hP_corr : P.IsCorrect (1 / (ℓ : ℝ) + ε) (composeFun (whichFn ℓ hℓ) F))
    (P' : RandCommProtocol X Y Bool)
    (hprob : ∀ D' : PMF (X × Y),
      (∑ xy : X × Y, (D' xy).toReal * P'.outputProb xy.1 xy.2 true) =
        ∑ i : Fin ℓ, (ℓ : ℝ)⁻¹ * ∑ x : Fin ℓ → X, ∑ y : Fin ℓ → Y,
          (∏ j : Fin ℓ, ((if j = i then D' else D0) (x j, y j)).toReal) * P.outputProb x y i) :
    (∑ xy : X × Y, (D0 xy).toReal * P'.outputProb xy.1 xy.2 false = 1 - 1 / (ℓ : ℝ)) ∧
    (1 / (ℓ : ℝ) + ε ≤ ∑ xy : X × Y, (D1 xy).toReal * P'.outputProb xy.1 xy.2 true) := by
  classical
  let G := composeFun (whichFn ℓ hℓ) F
  constructor
  · have hfalse : ∀ xy : X × Y, P'.outputProb xy.1 xy.2 false =
        1 - P'.outputProb xy.1 xy.2 true := fun xy ↦ P'.outputProb_false_eq_one_sub xy.1 xy.2
    simp_rw [hfalse, mul_sub, mul_one, Finset.sum_sub_distrib, sum_pmf_toReal]
    have hD0_true : ∑ xy : X × Y, (D0 xy).toReal * P'.outputProb xy.1 xy.2 true = 1 / (ℓ : ℝ) := by
      rw [hprob D0]; simp only [ite_self]
      calc ∑ i : Fin ℓ, (ℓ : ℝ)⁻¹ * ∑ x : Fin ℓ → X, ∑ y : Fin ℓ → Y,
            (∏ j : Fin ℓ, (D0 (x j, y j)).toReal) * P.outputProb x y i
          = (ℓ : ℝ)⁻¹ * ∑ x : Fin ℓ → X, ∑ y : Fin ℓ → Y,
              (∏ j : Fin ℓ, (D0 (x j, y j)).toReal) * ∑ i : Fin ℓ, P.outputProb x y i := by
            rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [← Finset.mul_sum]
        _ = (ℓ : ℝ)⁻¹ * ∑ x : Fin ℓ → X, ∑ y : Fin ℓ → Y,
              ∏ j : Fin ℓ, (D0 (x j, y j)).toReal :=
            congrArg ((ℓ : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ ↦
              Finset.sum_congr rfl fun y _ ↦ by rw [P.sum_outputProb x y, mul_one])
        _ = (ℓ : ℝ)⁻¹ * 1 := congrArg ((ℓ : ℝ)⁻¹ * ·) (pmfPi_pair_toReal_sum (fun _ ↦ D0))
        _ = 1 / (ℓ : ℝ) := by rw [mul_one, one_div]
    linarith
  · rw [hprob D1]
    have hterm : ∀ i : Fin ℓ, (ℓ : ℝ)⁻¹ * (1 / (ℓ : ℝ) + ε) ≤
        (ℓ : ℝ)⁻¹ * ∑ x : Fin ℓ → X, ∑ y : Fin ℓ → Y,
          (∏ j : Fin ℓ, ((if j = i then D1 else D0) (x j, y j)).toReal) *
            P.outputProb x y i := fun i ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsum_eq := pmfPi_pair_toReal_sum (fun j : Fin ℓ ↦ if j = i then D1 else D0)
      calc 1 / (ℓ : ℝ) + ε
          = (∑ x : Fin ℓ → X, ∑ y : Fin ℓ → Y,
              ∏ j : Fin ℓ, ((if j = i then D1 else D0) (x j, y j)).toReal) *
              (1 / (ℓ : ℝ) + ε) := by rw [hsum_eq, one_mul]
        _ = ∑ x : Fin ℓ → X, ∑ y : Fin ℓ → Y,
              (∏ j : Fin ℓ, ((if j = i then D1 else D0) (x j, y j)).toReal) *
                (1 / (ℓ : ℝ) + ε) := by simp_rw [Finset.sum_mul]
        _ ≤ ∑ x : Fin ℓ → X, ∑ y : Fin ℓ → Y,
              (∏ j : Fin ℓ, ((if j = i then D1 else D0) (x j, y j)).toReal) *
                P.outputProb x y i := by
            refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
            by_cases hzero : ∏ j : Fin ℓ, ((if j = i then D1 else D0) (x j, y j)).toReal = 0
            · simp [hzero]
            · refine mul_le_mul_of_nonneg_left ?_
                (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
              have hnz : ∀ j : Fin ℓ, (if j = i then D1 else D0) (x j, y j) ≠ 0 := fun j hj ↦
                hzero (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]))
              have hdomG : (x, y) ∈ G.dom := ⟨fun j ↦ by
                by_cases hji : j = i
                · subst hji; exact (hD1 _ (by simpa using hnz j)).1
                · exact (hD0 _ (by simpa [hji] using hnz j)).1, by
                rw [mem_whichFn_dom_iff hℓ]
                refine ⟨i, (hD1 _ (by simpa using hnz i)).2, fun j hj ↦ ?_⟩
                by_contra hji; dsimp only at hj
                have hfalse := (hD0 _ (by simpa [hji] using hnz j)).2
                rw [hfalse] at hj; exact Bool.false_ne_true hj⟩
              have hevalG : G.eval (x, y) = i :=
                whichFn_eval_eq hℓ (hD1 _ (by simpa using hnz i)).2 fun j hj ↦ by
                  by_contra hji; dsimp only at hj
                  have hfalse := (hD0 _ (by simpa [hji] using hnz j)).2
                  rw [hfalse] at hj; exact Bool.false_ne_true hj
              simpa [hevalG] using (RandCommProtocol.isCorrect_iff P _ G).mp hP_corr (x, y) hdomG
    calc 1 / (ℓ : ℝ) + ε
        = ∑ i : Fin ℓ, (ℓ : ℝ)⁻¹ * (1 / (ℓ : ℝ) + ε) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hℓ.ne'), one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hterm i

/-! ### Bounded-depth communication trees and Yao's minimax principle (§4.1) -/

private inductive FinCommTree (X Y Z : Type*) : ℕ → Type _
  | leaf (d : ℕ) (label : Z) : FinCommTree X Y Z d
  | alice {d : ℕ} (decideBit : X → Bool) (zero one : FinCommTree X Y Z d) :
      FinCommTree X Y Z (d + 1)
  | bob {d : ℕ} (decideBit : Y → Bool) (zero one : FinCommTree X Y Z d) :
      FinCommTree X Y Z (d + 1)

private def FinCommTree.toCommTree {X Y Z : Type*} :
    ∀ {d : ℕ}, FinCommTree X Y Z d → CommTree X Y Z
  | _, .leaf _ l => .leaf l
  | _, .alice bit z o => .alice bit z.toCommTree o.toCommTree
  | _, .bob bit z o => .bob bit z.toCommTree o.toCommTree

private lemma FinCommTree.depth_toCommTree_le {X Y Z : Type*} :
    ∀ {d : ℕ} (T : FinCommTree X Y Z d), T.toCommTree.depth ≤ d
  | _, .leaf _ _ => by simp [FinCommTree.toCommTree]
  | _, .alice _ z o => by
    simp only [FinCommTree.toCommTree, CommTree.depth_alice]
    have hz := z.depth_toCommTree_le; have ho := o.depth_toCommTree_le; omega
  | _, .bob _ z o => by
    simp only [FinCommTree.toCommTree, CommTree.depth_bob]
    have hz := z.depth_toCommTree_le; have ho := o.depth_toCommTree_le; omega

private lemma exists_finCommTree_of_depth_le {X Y Z : Type*} (T : CommTree X Y Z) :
    ∀ {d : ℕ}, T.depth ≤ d → ∃ T' : FinCommTree X Y Z d, T'.toCommTree = T := by
  induction T with
  | leaf l => intro d _; exact ⟨.leaf d l, rfl⟩
  | alice bit z o ihz iho =>
    intro d hd; cases d with
    | zero => simp at hd
    | succ d =>
      simp only [CommTree.depth_alice] at hd
      obtain ⟨z', hz'⟩ := ihz (d := d) (by omega); obtain ⟨o', ho'⟩ := iho (d := d) (by omega)
      exact ⟨.alice bit z' o', by simp [FinCommTree.toCommTree, hz', ho']⟩
  | bob bit z o ihz iho =>
    intro d hd; cases d with
    | zero => simp at hd
    | succ d =>
      simp only [CommTree.depth_bob] at hd
      obtain ⟨z', hz'⟩ := ihz (d := d) (by omega); obtain ⟨o', ho'⟩ := iho (d := d) (by omega)
      exact ⟨.bob bit z' o', by simp [FinCommTree.toCommTree, hz', ho']⟩

@[instance_reducible]
private def fintypeFinCommTree {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] :
    ∀ d : ℕ, Fintype (FinCommTree X Y Z d)
  | 0 =>
    let e0 : FinCommTree X Y Z 0 ≃ Z :=
      { toFun := fun t ↦ match t with | .leaf 0 l => l
        invFun := .leaf 0
        left_inv := fun t ↦ match t with | .leaf 0 _ => rfl
        right_inv := fun _ ↦ rfl }
    Fintype.ofEquiv Z e0.symm
  | d + 1 =>
    let _ : DecidableEq X := Classical.decEq X
    let _ : DecidableEq Y := Classical.decEq Y
    let _ : Fintype (FinCommTree X Y Z d) := fintypeFinCommTree d
    let eS : FinCommTree X Y Z (d + 1) ≃
        Z ⊕ ((X → Bool) × FinCommTree X Y Z d × FinCommTree X Y Z d) ⊕
          ((Y → Bool) × FinCommTree X Y Z d × FinCommTree X Y Z d) :=
      { toFun := fun t ↦ match t with
          | .leaf _ l => Sum.inl l
          | .alice b z o => Sum.inr (Sum.inl (b, z, o))
          | .bob b z o => Sum.inr (Sum.inr (b, z, o))
        invFun := fun s ↦ match s with
          | Sum.inl l => .leaf (d + 1) l
          | Sum.inr (Sum.inl (b, z, o)) => .alice b z o
          | Sum.inr (Sum.inr (b, z, o)) => .bob b z o
        left_inv := fun t ↦ match t with
          | .leaf _ _ => rfl
          | .alice _ _ _ => rfl
          | .bob _ _ _ => rfl
        right_inv := fun s ↦ match s with
          | Sum.inl _ => rfl
          | Sum.inr (Sum.inl _) => rfl
          | Sum.inr (Sum.inr _) => rfl }
    Fintype.ofEquiv _ eS.symm

/-- Yao's minimax principle for randomized communication complexity of finite partial functions
(§4.1): $\mathrm{R}_p(F) \le c$ iff for every input distribution $D$ supported on $F.\mathrm{dom}$,
$\mathrm{R}_{p, D}(F) \le c$. -/
theorem yao_minimax_randCC {X Y Z : Type*} [Fintype X] [Fintype Y] [Nonempty Z]
    (F : PartialCommFun X Y Z) {p : ℝ} {c : ℕ}
    (h : ∀ D : PMF (X × Y), (∀ xy, D xy ≠ 0 → xy ∈ F.dom) → distRandCC p D F ≤ c) :
    randCC p F ≤ c := by
  classical
  by_cases hdom : (F.dom : Set (X × Y)).Nonempty
  · by_cases hp : p ≤ 1
    · let z₀ : Z := Classical.arbitrary Z
      let evalOpt : Option (X × Y) → Z := fun o ↦ match o with
        | none => z₀
        | some xy => F.eval xy
      let clamp : Z → Option (X × Y) := fun z ↦
        if h : ∃ xy ∈ F.dom, F.eval xy = z then some (Classical.choose h) else none
      let _ : Fintype (FinCommTree X Y (Option (X × Y)) c) := fintypeFinCommTree c
      let _ : Nonempty (FinCommTree X Y (Option (X × Y)) c) := ⟨.leaf c none⟩
      let G := {xy : X × Y // xy ∈ F.dom}
      obtain ⟨xy₀, hxy₀⟩ := hdom; let _ : Nonempty G := ⟨⟨xy₀, hxy₀⟩⟩
      let M : FinCommTree X Y (Option (X × Y)) c → G → ℝ := fun T xy ↦
        -(if evalOpt (T.toCommTree.reachLabel xy.1.1 xy.1.2) = F.eval xy.1 then (1 : ℝ) else 0)
      have hex_tree : ∀ q : Convexity.StdSimplex ℝ G,
          ∃ T : FinCommTree X Y (Option (X × Y)) c, ∑ xy : G, q.weights xy * M T xy ≤ -p := by
        intro q
        let D : PMF (X × Y) :=
          PMF.ofFintype (fun xy ↦ if hxy : xy ∈ F.dom then ENNReal.ofReal (q.weights ⟨xy, hxy⟩)
            else 0) (by
            have hsum : ∑ xy : X × Y,
                (if hxy : xy ∈ F.dom then ENNReal.ofReal (q.weights ⟨xy, hxy⟩) else 0) =
                ∑ xy : G, ENNReal.ofReal (q.weights xy) := by
              have h1 : (∑ xy : X × Y,
                  if hxy : xy ∈ F.dom then ENNReal.ofReal (q.weights ⟨xy, hxy⟩) else 0) =
                  ∑ xy ∈ Finset.univ.filter (· ∈ F.dom),
                    if hxy : xy ∈ F.dom then ENNReal.ofReal (q.weights ⟨xy, hxy⟩) else 0 := by
                rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun xy _ ↦ ?_
                by_cases hxy : xy ∈ F.dom <;> simp [hxy]
              rw [h1]
              exact (Finset.sum_bij (fun xy _ ↦ xy.1) (fun xy _ ↦ by simp [xy.2])
                (fun _ _ _ _ hab ↦ Subtype.ext hab)
                (fun xy hxy ↦ ⟨⟨xy, (Finset.mem_filter.mp hxy).2⟩, Finset.mem_univ _, rfl⟩)
                (fun xy _ ↦ by simp [xy.2])).symm
            rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun xy _ ↦ q.weights_nonneg xy),
              q.total_of_fintype, ENNReal.ofReal_one])
        have hD_supp : ∀ xy, D xy ≠ 0 → xy ∈ F.dom := fun xy hxy ↦ by
          by_contra hnot; exact hxy (by simp [D, hnot])
        have hdist_le : distRandCC p D F ≤ c := h D hD_supp
        have hne_D : {k : ℕ | ∃ P : RandCommProtocol X Y Z,
            P.IsDistCorrect p D F ∧ P.worstCaseCost ≤ k}.Nonempty := by
          let P₀ := RandCommProtocol.ofCommTree (CommTree.ofFiniteFun fun x y ↦ F.eval (x, y))
          have hP₀ : P₀.IsDistCorrect p D F := by
            rw [RandCommProtocol.isDistCorrect_iff]
            have h1 : ∀ xy : X × Y, P₀.outputProb xy.1 xy.2 (F.eval xy) = 1 := fun xy ↦ by
              simp [P₀, RandCommProtocol.ofCommTree_outputProb, CommTree.reachLabel_ofFiniteFun]
            simp only [h1, mul_one, sum_pmf_toReal]; exact hp
          exact ⟨P₀.worstCaseCost, P₀, hP₀, le_rfl⟩
        obtain ⟨P, hP_dist, hP_cost⟩ := Nat.sInf_mem hne_D
        have hP_cost_c : P.worstCaseCost ≤ c := hP_cost.trans hdist_le
        rw [RandCommProtocol.isDistCorrect_iff] at hP_dist
        have hD_sum : (∑ xy : X × Y, (D xy).toReal * P.outputProb xy.1 xy.2 (F.eval xy)) =
            ∑ r : Fin P.nPub, ∑ rA : Fin P.nAlice, ∑ rB : Fin P.nBob,
              ((P.pubDist r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal) *
                ∑ xy : G, q.weights xy *
                  (if (P.tree r).reachLabel (xy.1.1, rA) (xy.1.2, rB) = F.eval xy.1 then (1 : ℝ)
                    else 0) := by
          simp_rw [RandCommProtocol.outputProb_eq_sum, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rA _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rB _ ↦ ?_
          have hsub : (∑ xy : X × Y, (D xy).toReal *
              (if (P.tree r).reachLabel (xy.1, rA) (xy.2, rB) = F.eval xy then
                (P.pubDist r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal else 0)) =
              ∑ xy ∈ Finset.univ.filter (· ∈ F.dom), (D xy).toReal *
                (if (P.tree r).reachLabel (xy.1, rA) (xy.2, rB) = F.eval xy then
                  (P.pubDist r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal
                else 0) := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun xy _ ↦ ?_
            by_cases hxy : xy ∈ F.dom <;> simp [D, hxy]
          rw [hsub]
          refine (Finset.sum_bij (fun xy _ ↦ xy.1) (fun xy _ ↦ by simp [xy.2])
            (fun _ _ _ _ hab ↦ Subtype.ext hab)
            (fun xy hxy ↦ ⟨⟨xy, (Finset.mem_filter.mp hxy).2⟩, Finset.mem_univ _, rfl⟩) ?_).symm
          rintro ⟨xy, hxy⟩ _; dsimp only
          simp only [D, hxy, ↓reduceDIte, PMF.ofFintype_apply,
            ENNReal.toReal_ofReal (q.weights_nonneg ⟨xy, hxy⟩)]
          split_ifs <;> ring
        have hw_sum : ∑ r : Fin P.nPub, ∑ rA : Fin P.nAlice, ∑ rB : Fin P.nBob,
            (P.pubDist r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal = 1 := by
          simp_rw [← Finset.mul_sum, sum_pmf_toReal, mul_one]
          simp_rw [← Finset.mul_sum, sum_pmf_toReal, mul_one]
          exact sum_pmf_toReal P.pubDist
        have hex_coin : ∃ (r : Fin P.nPub) (rA : Fin P.nAlice) (rB : Fin P.nBob),
            p ≤ ∑ xy : G, q.weights xy *
              (if (P.tree r).reachLabel (xy.1.1, rA) (xy.1.2, rB) = F.eval xy.1 then (1 : ℝ)
                else 0) := by
          by_contra! hlt
          have hstrict : ∀ r rA rB,
              ((P.pubDist r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal) *
                (∑ xy : G, q.weights xy *
                  (if (P.tree r).reachLabel (xy.1.1, rA) (xy.1.2, rB) = F.eval xy.1 then (1 : ℝ)
                    else 0)) ≤
              ((P.pubDist r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal) * p :=
            fun r rA rB ↦ mul_le_mul_of_nonneg_left (hlt r rA rB).le (by positivity)
          have hnz : ∃ r rA rB, 0 < (P.pubDist r).toReal * (P.aliceDist rA).toReal *
              (P.bobDist rB).toReal := by
            by_contra h0; push Not at h0
            have hsum0 : ∑ r : Fin P.nPub, ∑ rA : Fin P.nAlice, ∑ rB : Fin P.nBob,
                (P.pubDist r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal = 0 :=
              Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun rA _ ↦ Finset.sum_eq_zero
                fun rB _ ↦ le_antisymm (h0 r rA rB) (by positivity)
            linarith
          obtain ⟨r₀, rA₀, rB₀, hwpos⟩ := hnz
          have hlt0 : ((P.pubDist r₀).toReal * (P.aliceDist rA₀).toReal *
                (P.bobDist rB₀).toReal) *
                (∑ xy : G, q.weights xy *
                  (if (P.tree r₀).reachLabel (xy.1.1, rA₀) (xy.1.2, rB₀) = F.eval xy.1
                    then (1 : ℝ) else 0)) <
              ((P.pubDist r₀).toReal * (P.aliceDist rA₀).toReal * (P.bobDist rB₀).toReal) * p :=
            mul_lt_mul_of_pos_left (hlt r₀ rA₀ rB₀) hwpos
          have hsum_lt :
              (∑ r : Fin P.nPub, ∑ rA : Fin P.nAlice, ∑ rB : Fin P.nBob,
                ((P.pubDist r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal) *
                  ∑ xy : G, q.weights xy *
                    (if (P.tree r).reachLabel (xy.1.1, rA) (xy.1.2, rB) = F.eval xy.1
                      then (1 : ℝ) else 0)) <
              ∑ r : Fin P.nPub, ∑ rA : Fin P.nAlice, ∑ rB : Fin P.nBob,
                ((P.pubDist r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal) * p :=
            Finset.sum_lt_sum (fun r _ ↦ Finset.sum_le_sum fun rA _ ↦ Finset.sum_le_sum
              fun rB _ ↦ hstrict r rA rB) ⟨r₀, Finset.mem_univ _, Finset.sum_lt_sum
                (fun rA _ ↦ Finset.sum_le_sum fun rB _ ↦ hstrict r₀ rA rB) ⟨rA₀, Finset.mem_univ _,
                  Finset.sum_lt_sum (fun rB _ ↦ hstrict r₀ rA₀ rB) ⟨rB₀, Finset.mem_univ _, hlt0⟩⟩⟩
          simp_rw [← Finset.sum_mul] at hsum_lt; rw [hw_sum, one_mul] at hsum_lt
          linarith [hP_dist, hD_sum]
        obtain ⟨r, rA, rB, hr⟩ := hex_coin
        let T₀ := ((P.tree r).restrict (fun x ↦ (x, rA)) (fun y ↦ (y, rB))).mapLeaves clamp
        have hT₀_depth : T₀.depth ≤ c := by
          rw [CommTree.depth_mapLeaves, CommTree.depth_restrict]
          exact (P.depth_le_worstCaseCost r).trans hP_cost_c
        obtain ⟨T, hT⟩ := exists_finCommTree_of_depth_le T₀ hT₀_depth
        refine ⟨T, ?_⟩
        have hmono : ∑ xy : G, q.weights xy *
              (if (P.tree r).reachLabel (xy.1.1, rA) (xy.1.2, rB) = F.eval xy.1 then (1 : ℝ)
                else 0) ≤
            ∑ xy : G, q.weights xy *
              (if evalOpt (T.toCommTree.reachLabel xy.1.1 xy.1.2) = F.eval xy.1 then (1 : ℝ)
                else 0) := by
          refine Finset.sum_le_sum fun xy _ ↦ mul_le_mul_of_nonneg_left ?_ (q.weights_nonneg xy)
          by_cases heq : (P.tree r).reachLabel (xy.1.1, rA) (xy.1.2, rB) = F.eval xy.1
          · have hclamp : evalOpt (T.toCommTree.reachLabel xy.1.1 xy.1.2) = F.eval xy.1 := by
              rw [hT]; dsimp only [T₀]
              rw [CommTree.reachLabel_mapLeaves, CommTree.reachLabel_restrict, heq]
              have hex : ∃ p ∈ F.dom, F.eval p = F.eval xy.1 := ⟨xy.1, xy.2, rfl⟩
              simp only [clamp, hex, ↓reduceDIte, evalOpt]
              exact (Classical.choose_spec hex).2
            simp [heq, hclamp]
          · split_ifs <;> norm_num
        have hM_eq : ∑ xy : G, q.weights xy * M T xy =
            -(∑ xy : G, q.weights xy *
              (if evalOpt (T.toCommTree.reachLabel xy.1.1 xy.1.2) = F.eval xy.1 then (1 : ℝ)
                else 0)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun xy _ ↦ by simp only [M]; ring
        linarith
      obtain ⟨w, hw⟩ :=
        Convexity.StdSimplex.exists_forall_sum_le_of_forall_exists_sum_le M hex_tree
      let eH := Fintype.equivFin (FinCommTree X Y (Option (X × Y)) c)
      let Pfin : RandCommProtocol X Y Z :=
        { nPub := Fintype.card (FinCommTree X Y (Option (X × Y)) c), nPub_pos := Fintype.card_pos,
          pubDist := PMF.ofFintype (fun r ↦ ENNReal.ofReal (w.weights (eH.symm r))) (by
            rw [Equiv.sum_comp eH.symm (fun T ↦ ENNReal.ofReal (w.weights T)),
              ← ENNReal.ofReal_sum_of_nonneg (fun T _ ↦ w.weights_nonneg T), w.total_of_fintype,
              ENNReal.ofReal_one]),
          nAlice := 1, nAlice_pos := Nat.one_pos, aliceDist := PMF.pure 0,
          nBob := 1, nBob_pos := Nat.one_pos, bobDist := PMF.pure 0,
          tree := fun r ↦ ((eH.symm r).toCommTree.mapLeaves evalOpt).restrict Prod.fst Prod.fst }
      have hcost : Pfin.worstCaseCost ≤ c := by
        rw [RandCommProtocol.worstCaseCost_le_iff]; intro r; dsimp only [Pfin]
        rw [CommTree.depth_restrict, CommTree.depth_mapLeaves]
        exact (eH.symm r).depth_toCommTree_le
      have hcorr : Pfin.IsCorrect p F := by
        rw [RandCommProtocol.isCorrect_iff]; intro xy hxy
        have hxy_w := hw ⟨xy, hxy⟩
        have hprob : Pfin.outputProb xy.1 xy.2 (F.eval xy) =
            ∑ T : FinCommTree X Y (Option (X × Y)) c, w.weights T *
              (if evalOpt (T.toCommTree.reachLabel xy.1 xy.2) = F.eval xy then (1 : ℝ) else 0) := by
          rw [RandCommProtocol.outputProb_eq_sum]
          simp only [Pfin, Fin.sum_univ_one, PMF.pure_apply_self, ENNReal.toReal_one, mul_one,
            PMF.ofFintype_apply, CommTree.reachLabel_restrict, CommTree.reachLabel_mapLeaves]
          rw [Equiv.sum_comp eH.symm (fun T : FinCommTree X Y (Option (X × Y)) c ↦
            if evalOpt (T.toCommTree.reachLabel xy.1 xy.2) = F.eval xy then
              (ENNReal.ofReal (w.weights T)).toReal
            else 0)]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [ENNReal.toReal_ofReal (w.weights_nonneg T)]; split_ifs <;> simp
        rw [hprob]
        have hneg : -(∑ T : FinCommTree X Y (Option (X × Y)) c, w.weights T *
            (if evalOpt (T.toCommTree.reachLabel xy.1 xy.2) = F.eval xy then (1 : ℝ) else 0)) ≤
            -p := by
          rw [← Finset.sum_neg_distrib]
          exact (Finset.sum_congr rfl fun T _ ↦ by simp only [M]; ring).le.trans hxy_w
        linarith
      exact (randCC_le_of_isCorrect Pfin hcorr).trans hcost
    · have hp_gt : 1 < p := lt_of_not_ge hp
      obtain ⟨xy₀, hxy₀⟩ := hdom
      have hzero : randCC p F = 0 := by
        have hempty : {k : ℕ | ∃ P : RandCommProtocol X Y Z,
            P.IsCorrect p F ∧ P.worstCaseCost ≤ k} = ∅ := by
          ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
            not_and]
          intro P hP _; have hle1 := (hP xy₀ hxy₀).trans (P.outputProb_le_one xy₀.1 xy₀.2 _)
          linarith [hp_gt]
        change sInf {k : ℕ | ∃ P : RandCommProtocol X Y Z,
          P.IsCorrect p F ∧ P.worstCaseCost ≤ k} = 0
        rw [hempty, Nat.sInf_empty]
      omega
  · let P₀ : RandCommProtocol X Y Z := RandCommProtocol.ofCommTree (.leaf (Classical.arbitrary Z))
    have hcorr : P₀.IsCorrect p F := fun xy hxy ↦ False.elim (hdom ⟨xy, hxy⟩)
    have hcost : P₀.worstCaseCost = 0 := by simp [P₀, RandCommProtocol.ofCommTree_worstCaseCost]
    exact (randCC_le_of_isCorrect P₀ hcorr).trans (by omega)

/-- Lemma 10 (§4.1–4.2): for any partial boolean communication problem $F$, $\ell > 0$, and
$\varepsilon \ge 0$ with $1/\ell + \varepsilon \le 1$,
$\mathrm{R}_{1/2 + \varepsilon/4}(F) \le
\mathrm{R}_{1/\ell + \varepsilon}(\mathrm{WHICH}_\ell \circ F^\ell)$. -/
theorem lemma_10 {X Y : Type*} [Finite X] [Finite Y] (F : PartialCommFun X Y Bool)
    (ℓ : ℕ) (hℓ : 0 < ℓ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε_le : 1 / (ℓ : ℝ) + ε ≤ 1) :
    randCC (1 / 2 + ε / 4) F ≤ randCC (1 / (ℓ : ℝ) + ε) (composeFun (whichFn ℓ hℓ) F) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  let G := composeFun (whichFn ℓ hℓ) F
  refine yao_minimax_randCC F fun D hD_supp ↦ ?_
  let p₁ : ℝ := ∑ xy : X × Y, if F.eval xy = true then (D xy).toReal else 0
  let p₀ : ℝ := ∑ xy : X × Y, if F.eval xy = false then (D xy).toReal else 0
  have hp₁_nonneg : 0 ≤ p₁ := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hp₀_nonneg : 0 ≤ p₀ := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hp_sum : p₀ + p₁ = 1 := by
    have hsum : ∑ xy : X × Y, ((if F.eval xy = false then (D xy).toReal else 0) +
        (if F.eval xy = true then (D xy).toReal else 0)) = ∑ xy : X × Y, (D xy).toReal :=
      Finset.sum_congr rfl fun xy _ ↦ by cases F.eval xy <;> simp
    rw [Finset.sum_add_distrib] at hsum; exact hsum.trans (sum_pmf_toReal D)
  by_cases h1 : 1 / 2 + ε / 4 ≤ p₁
  · let P₀ := RandCommProtocol.ofCommTree (CommTree.leaf true : CommTree X Y Bool)
    have hcorr : P₀.IsDistCorrect (1 / 2 + ε / 4) D F := by
      rw [RandCommProtocol.isDistCorrect_iff]
      simpa [P₀, RandCommProtocol.ofCommTree_outputProb, CommTree.reachLabel_leaf] using h1
    exact (distRandCC_le_of_isDistCorrect P₀ hcorr).trans (by
      simp [P₀, RandCommProtocol.ofCommTree_worstCaseCost])
  · by_cases h0 : 1 / 2 + ε / 4 ≤ p₀
    · let P₀ := RandCommProtocol.ofCommTree (CommTree.leaf false : CommTree X Y Bool)
      have hcorr : P₀.IsDistCorrect (1 / 2 + ε / 4) D F := by
        rw [RandCommProtocol.isDistCorrect_iff]
        have hterm : ∀ xy : X × Y, (D xy).toReal * P₀.outputProb xy.1 xy.2 (F.eval xy) =
            if F.eval xy = false then (D xy).toReal else 0 := fun xy ↦ by
          simp only [P₀, RandCommProtocol.ofCommTree_outputProb, CommTree.reachLabel_leaf]
          by_cases h : F.eval xy = false <;> simp [h, eq_comm]
        simp_rw [hterm]; exact h0
      exact (distRandCC_le_of_isDistCorrect P₀ hcorr).trans (by
        simp [P₀, RandCommProtocol.ofCommTree_worstCaseCost])
    · have hp₁_lt : p₁ < 1 / 2 + ε / 4 := lt_of_not_ge h1
      have hp₀_lt : p₀ < 1 / 2 + ε / 4 := lt_of_not_ge h0
      have hℓ2 : 2 ≤ ℓ := by
        by_contra hlt; have hℓ1 : ℓ = 1 := by omega
        subst hℓ1; norm_num at hε_le; linarith
      have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
      have hε_lt_1 : ε < 1 := by
        have hinv : (0 : ℝ) < 1 / (ℓ : ℝ) := by positivity
        linarith
      have hp₀_pos : 0 < p₀ := by linarith [hp₁_lt]
      have hp₁_pos : 0 < p₁ := by linarith [hp₀_lt]
      have hp_enn : ∀ (b : Bool) (pb : ℝ), 0 ≤ pb →
          pb = (∑ xy : X × Y, if F.eval xy = b then (D xy).toReal else 0) →
          ∑ xy : X × Y, (if F.eval xy = b then D xy else 0) = ENNReal.ofReal pb := by
        intro b pb hpb hpb_eq
        rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.mpr fun xy _ ↦ by
          split_ifs
          · exact PMF.apply_ne_top D xy
          · exact ENNReal.zero_ne_top) ENNReal.ofReal_ne_top,
          ENNReal.toReal_sum (fun xy _ ↦ by
          split_ifs
          · exact PMF.apply_ne_top D xy
          · exact ENNReal.zero_ne_top),
          ENNReal.toReal_ofReal hpb, hpb_eq]
        refine Finset.sum_congr rfl fun xy _ ↦ by split_ifs <;> simp
      let D0 : PMF (X × Y) := PMF.ofFintype
        (fun xy ↦ (if F.eval xy = false then D xy else 0) / ENNReal.ofReal p₀) (by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hp_enn false p₀ hp₀_nonneg rfl,
            ← div_eq_mul_inv]
          exact ENNReal.div_self (by simp [hp₀_pos]) ENNReal.ofReal_ne_top)
      let D1 : PMF (X × Y) := PMF.ofFintype
        (fun xy ↦ (if F.eval xy = true then D xy else 0) / ENNReal.ofReal p₁) (by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hp_enn true p₁ hp₁_nonneg rfl,
            ← div_eq_mul_inv]
          exact ENNReal.div_self (by simp [hp₁_pos]) ENNReal.ofReal_ne_top)
      have hD0_supp : ∀ xy, D0 xy ≠ 0 → xy ∈ F.dom ∧ F.eval xy = false := fun xy hxy ↦ by
        simp only [D0, PMF.ofFintype_apply, ne_eq, ENNReal.div_eq_zero_iff, ENNReal.ofReal_ne_top,
          or_false] at hxy
        by_cases hf : F.eval xy = false
        · exact ⟨hD_supp xy (by simpa [hf] using hxy), hf⟩
        · simp [hf] at hxy
      have hD1_supp : ∀ xy, D1 xy ≠ 0 → xy ∈ F.dom ∧ F.eval xy = true := fun xy hxy ↦ by
        simp only [D1, PMF.ofFintype_apply, ne_eq, ENNReal.div_eq_zero_iff, ENNReal.ofReal_ne_top,
          or_false] at hxy
        by_cases hf : F.eval xy = true
        · exact ⟨hD_supp xy (by simpa [hf] using hxy), hf⟩
        · simp [hf] at hxy
      have hD_decomp : ∀ xy : X × Y,
          (D xy).toReal = p₀ * (D0 xy).toReal + p₁ * (D1 xy).toReal := fun xy ↦ by
        simp only [D0, D1, PMF.ofFintype_apply, ENNReal.toReal_div,
          ENNReal.toReal_ofReal hp₀_nonneg, ENNReal.toReal_ofReal hp₁_nonneg]
        cases hf : F.eval xy
        · simp only [↓reduceIte, Bool.false_eq_true, ENNReal.toReal_zero, zero_div, mul_zero,
            add_zero]; rw [mul_div_cancel₀ _ hp₀_pos.ne']
        · simp only [Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, zero_div, mul_zero,
            zero_add]; rw [mul_div_cancel₀ _ hp₁_pos.ne']
      have hne_XY : Nonempty (X × Y) := nonempty_of_pmf D
      let _ : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
      have hne_set : {c : ℕ | ∃ P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ),
          P.IsCorrect (1 / (ℓ : ℝ) + ε) G ∧ P.worstCaseCost ≤ c}.Nonempty := by
        obtain ⟨P₀, hP₀⟩ := exists_correct_protocol_of_finite G hε_le
        exact ⟨P₀.worstCaseCost, P₀, hP₀, le_rfl⟩
      obtain ⟨P, hP_corr, hP_cost⟩ := Nat.sInf_mem hne_set
      change P.worstCaseCost ≤ randCC (1 / (ℓ : ℝ) + ε) G at hP_cost
      let Pub := Fin ℓ × (Fin ℓ → X × Y) × Fin P.nPub
      let _ : Nonempty Pub := ⟨(⟨0, hℓ⟩, fun _ ↦ Classical.arbitrary (X × Y), ⟨0, P.nPub_pos⟩)⟩
      let ePub : Pub ≃ Fin (Fintype.card Pub) := Fintype.equivFin Pub
      let pubPMF : PMF Pub := pmfProd (pmfUnif (Fin ℓ)) (pmfProd (pmfPi fun _ ↦ D0) P.pubDist)
      let P' : RandCommProtocol X Y Bool :=
        { nPub := Fintype.card Pub, nPub_pos := Fintype.card_pos, pubDist := pubPMF.map ePub,
          nAlice := P.nAlice, nAlice_pos := P.nAlice_pos, aliceDist := P.aliceDist,
          nBob := P.nBob, nBob_pos := P.nBob_pos, bobDist := P.bobDist,
          tree := fun r' ↦ let p := ePub.symm r'
            ((P.tree p.2.2).restrict
              (fun xr ↦ (Function.update (fun j ↦ (p.2.1 j).1) p.1 xr.1, xr.2))
              (fun yr ↦ (Function.update (fun j ↦ (p.2.1 j).2) p.1 yr.1, yr.2))).mapLeaves
              (fun o ↦ decide (o = p.1)) }
      have hcost : P'.worstCaseCost ≤ P.worstCaseCost := by
        rw [RandCommProtocol.worstCaseCost_le_iff]; intro r'
        dsimp only [P']; rw [CommTree.depth_mapLeaves, CommTree.depth_restrict]
        exact P.depth_le_worstCaseCost _
      have hprob_true : ∀ (D' : PMF (X × Y)),
          (∑ xy : X × Y, (D' xy).toReal * P'.outputProb xy.1 xy.2 true) =
            ∑ i : Fin ℓ, (ℓ : ℝ)⁻¹ * ∑ x : Fin ℓ → X, ∑ y : Fin ℓ → Y,
              (∏ j : Fin ℓ, ((if j = i then D' else D0) (x j, y j)).toReal) *
                P.outputProb x y i := fun D' ↦ by
        have hsum_P' : (∑ xy : X × Y, (D' xy).toReal * P'.outputProb xy.1 xy.2 true) =
            ∑ i : Fin ℓ, (ℓ : ℝ)⁻¹ * ∑ xyVec : Fin ℓ → X × Y, ∑ xy : X × Y,
              (D' xy).toReal * (∏ j : Fin ℓ, (D0 (xyVec j)).toReal) *
                P.outputProb (Function.update (fun j ↦ (xyVec j).1) i xy.1)
                  (Function.update (fun j ↦ (xyVec j).2) i xy.2) i := by
          simp_rw [RandCommProtocol.outputProb_eq_sum]
          have hterm1 : ∀ xy : X × Y,
              (D' xy).toReal * ∑ r' : Fin P'.nPub, ∑ rA : Fin P'.nAlice, ∑ rB : Fin P'.nBob,
                (if (P'.tree r').reachLabel (xy.1, rA) (xy.2, rB) = true then
                  (P'.pubDist r').toReal * (P'.aliceDist rA).toReal * (P'.bobDist rB).toReal
                else 0) =
              ∑ p : Pub, (D' xy).toReal * (pubPMF p).toReal *
                ∑ rA : Fin P.nAlice, ∑ rB : Fin P.nBob,
                  (if (P.tree p.2.2).reachLabel
                    (Function.update (fun j ↦ (p.2.1 j).1) p.1 xy.1, rA)
                    (Function.update (fun j ↦ (p.2.1 j).2) p.1 xy.2, rB) = p.1
                  then (P.aliceDist rA).toReal * (P.bobDist rB).toReal else 0) := by
            intro xy; rw [Finset.mul_sum]
            rw [← Equiv.sum_comp ePub (fun r' : Fin P'.nPub ↦ (D' xy).toReal *
              ∑ rA : Fin P'.nAlice, ∑ rB : Fin P'.nBob,
                (if (P'.tree r').reachLabel (xy.1, rA) (xy.2, rB) = true then
                  (P'.pubDist r').toReal * (P'.aliceDist rA).toReal * (P'.bobDist rB).toReal
                else 0))]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            have hp : P'.pubDist (ePub p) = pubPMF p := by
              dsimp only [P']; rw [PMF.map_apply, tsum_eq_single p]
              · simp
              · intro p' hp'; simp [ePub.injective.ne hp'.symm]
            dsimp only [P']
            simp only [Equiv.symm_apply_apply, CommTree.reachLabel_mapLeaves,
              CommTree.reachLabel_restrict, decide_eq_true_eq, Finset.mul_sum]
            rw [hp]
            refine Finset.sum_congr rfl fun rA _ ↦ Finset.sum_congr rfl fun rB _ ↦ ?_
            split_ifs <;> ring
          simp_rw [hterm1]
          rw [Finset.sum_comm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun xyVec _ ↦ ?_
          have hswap : (∑ rPub : Fin P.nPub, ∑ xy : X × Y,
              (D' xy).toReal * (pubPMF (i, xyVec, rPub)).toReal *
                ∑ rA : Fin P.nAlice, ∑ rB : Fin P.nBob,
                  (if (P.tree rPub).reachLabel
                    (Function.update (fun j ↦ (xyVec j).1) i xy.1, rA)
                    (Function.update (fun j ↦ (xyVec j).2) i xy.2, rB) = i
                  then (P.aliceDist rA).toReal * (P.bobDist rB).toReal else 0)) =
              (ℓ : ℝ)⁻¹ * ∑ xy : X × Y, ((D' xy).toReal * ∏ j : Fin ℓ, (D0 (xyVec j)).toReal) *
                ∑ rPub : Fin P.nPub, ∑ rA : Fin P.nAlice, ∑ rB : Fin P.nBob,
                  (if (P.tree rPub).reachLabel
                    (Function.update (fun j ↦ (xyVec j).1) i xy.1, rA)
                    (Function.update (fun j ↦ (xyVec j).2) i xy.2, rB) = i
                  then (P.pubDist rPub).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal
                  else 0) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun xy _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun rPub _ ↦ ?_
            dsimp only [pubPMF]
            rw [pmfProd_apply, pmfProd_apply, pmfUnif_apply, Fintype.card_fin, pmfPi_apply,
              ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
              ENNReal.toReal_prod]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun rA _ ↦ Finset.sum_congr rfl fun rB _ ↦ ?_
            split_ifs <;> ring
          rw [hswap]
        rw [hsum_P']
        refine Finset.sum_congr rfl fun i _ ↦ congrArg ((ℓ : ℝ)⁻¹ * ·) ?_
        let eU : (Fin ℓ → X × Y) × (X × Y) ≃ (Fin ℓ → X × Y) × (X × Y) :=
          { toFun := fun ⟨xyVec, xy⟩ ↦ (Function.update xyVec i xy, xyVec i),
            invFun := fun ⟨v, a⟩ ↦ (Function.update v i a, v i),
            left_inv := fun ⟨xyVec, xy⟩ ↦ Prod.ext (funext fun j ↦ by
              by_cases hji : j = i <;> simp [hji]) (by simp),
            right_inv := fun ⟨v, a⟩ ↦ Prod.ext (funext fun j ↦ by
              by_cases hji : j = i <;> simp [hji]) (by simp) }
        have hfib : (∑ xyVec : Fin ℓ → X × Y, ∑ xy : X × Y,
              (D' xy).toReal * (∏ j : Fin ℓ, (D0 (xyVec j)).toReal) *
                P.outputProb (Function.update (fun j ↦ (xyVec j).1) i xy.1)
                  (Function.update (fun j ↦ (xyVec j).2) i xy.2) i) =
            ∑ v : Fin ℓ → X × Y,
              (∏ j : Fin ℓ, ((if j = i then D' else D0) (v j)).toReal) *
                P.outputProb (fun j ↦ (v j).1) (fun j ↦ (v j).2) i := by
          rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eU.symm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hupd : ∀ a : X × Y,
              (Function.update (fun j ↦ ((Function.update v i a) j).1) i (v i).1 =
                fun j ↦ (v j).1) ∧
              (Function.update (fun j ↦ ((Function.update v i a) j).2) i (v i).2 =
                fun j ↦ (v j).2) := fun a ↦ ⟨funext fun j ↦ by
              by_cases hji : j = i <;> simp [hji], funext fun j ↦ by
              by_cases hji : j = i <;> simp [hji]⟩
          have hprod : ∀ a : X × Y,
              (D' (v i)).toReal * (∏ j : Fin ℓ, (D0 ((Function.update v i a) j)).toReal) =
                (D0 a).toReal * (∏ j : Fin ℓ, ((if j = i then D' else D0) (v j)).toReal) := by
            intro a
            have hD' : (D' (v i)).toReal =
                ∏ j : Fin ℓ, if j = i then (D' (v j)).toReal else 1 := by
              rw [Finset.prod_ite_eq']; simp
            have hD0a : (D0 a).toReal = ∏ j : Fin ℓ, if j = i then (D0 a).toReal else 1 := by
              rw [Finset.prod_ite_eq']; simp
            have hrhs : (∏ j : Fin ℓ, ((if j = i then D' else D0) (v j)).toReal) =
                (D' (v i)).toReal * (∏ j : Fin ℓ, if j = i then 1 else (D0 (v j)).toReal) := by
              rw [hD', ← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun j _ ↦ by by_cases hji : j = i <;> simp [hji]
            have hlhs : (∏ j : Fin ℓ, (D0 ((Function.update v i a) j)).toReal) =
                (D0 a).toReal * (∏ j : Fin ℓ, if j = i then 1 else (D0 (v j)).toReal) := by
              rw [hD0a, ← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun j _ ↦ by by_cases hji : j = i <;> simp [hji]
            rw [hrhs, hlhs]; ring
          have hterm : ∀ a : X × Y,
              (D' (v i)).toReal * (∏ j : Fin ℓ, (D0 ((Function.update v i a) j)).toReal) *
                P.outputProb (Function.update (fun j ↦ ((Function.update v i a) j).1) i (v i).1)
                  (Function.update (fun j ↦ ((Function.update v i a) j).2) i (v i).2) i =
              (D0 a).toReal * ((∏ j : Fin ℓ, ((if j = i then D' else D0) (v j)).toReal) *
                P.outputProb (fun j ↦ (v j).1) (fun j ↦ (v j).2) i) := fun a ↦ by
            rw [(hupd a).1, (hupd a).2, hprod a]; ring
          simp only [eU, Equiv.coe_fn_symm_mk]
          simp_rw [hterm, ← Finset.sum_mul, sum_pmf_toReal, one_mul]
        rw [hfib]
        let eV : (Fin ℓ → X × Y) ≃ (Fin ℓ → X) × (Fin ℓ → Y) :=
          { toFun := fun v ↦ (fun j ↦ (v j).1, fun j ↦ (v j).2),
            invFun := fun xy j ↦ (xy.1 j, xy.2 j),
            left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
        refine (Fintype.sum_equiv eV
          (fun v : Fin ℓ → X × Y ↦
            (∏ j : Fin ℓ, ((if j = i then D' else D0) (v j)).toReal) *
              P.outputProb (fun j ↦ (v j).1) (fun j ↦ (v j).2) i)
          (fun xy : (Fin ℓ → X) × (Fin ℓ → Y) ↦
            (∏ j : Fin ℓ, ((if j = i then D' else D0) (xy.1 j, xy.2 j)).toReal) *
              P.outputProb xy.1 xy.2 i)
          (fun _ ↦ rfl)).trans ?_
        rw [Fintype.sum_prod_type]
      have ⟨hD0_prob, hD1_prob⟩ := prob_true_D0_D1 F hℓ D0 D1 hD0_supp hD1_supp P hP_corr P'
        hprob_true
      have hP'_corr : P'.IsDistCorrect (1 / 2 + ε / 4) D F := by
        rw [RandCommProtocol.isDistCorrect_iff]
        have hsplit : (∑ xy : X × Y, (D xy).toReal * P'.outputProb xy.1 xy.2 (F.eval xy)) =
            p₀ * (∑ xy : X × Y, (D0 xy).toReal * P'.outputProb xy.1 xy.2 false) +
            p₁ * (∑ xy : X × Y, (D1 xy).toReal * P'.outputProb xy.1 xy.2 true) := by
          have hterm : ∀ xy : X × Y,
              (D xy).toReal * P'.outputProb xy.1 xy.2 (F.eval xy) =
                p₀ * ((D0 xy).toReal * P'.outputProb xy.1 xy.2 false) +
                p₁ * ((D1 xy).toReal * P'.outputProb xy.1 xy.2 true) := fun xy ↦ by
            rw [hD_decomp xy]
            by_cases h0' : D0 xy = 0 <;> by_cases h1' : D1 xy = 0
            · simp [h0', h1']
            · simp [h0', (hD1_supp xy h1').2]; ring
            · simp [h1', (hD0_supp xy h0').2]; ring
            · exfalso; exact Bool.false_ne_true ((hD0_supp xy h0').2.symm.trans (hD1_supp xy h1').2)
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hlin : 1 / 2 + ε / 4 ≤ p₀ * (1 - 1 / (ℓ : ℝ)) + p₁ * (1 / (ℓ : ℝ) + ε) := by
          have ht_nonneg : 0 ≤ 1 / (ℓ : ℝ) := by positivity
          have ht_le_half : 1 / (ℓ : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hℓpos (by norm_num : (0 : ℝ) < 2)]
            exact_mod_cast (by omega : 1 * 2 ≤ 1 * ℓ)
          have hval_low : 1 / 2 + ε / 4 ≤
              (1 - (1 / 2 - ε / 4)) * (1 - 1 / (ℓ : ℝ)) +
                (1 / 2 - ε / 4) * (1 / (ℓ : ℝ) + ε) := by
            have hdiff : (1 - (1 / 2 - ε / 4)) * (1 - 1 / (ℓ : ℝ)) +
                (1 / 2 - ε / 4) * (1 / (ℓ : ℝ) + ε) - (1 / 2 + ε / 4) =
                ε * (2 - 2 * (1 / (ℓ : ℝ)) - ε) / 4 := by ring
            have h2 : 0 ≤ 2 - 2 * (1 / (ℓ : ℝ)) - ε := by linarith [ht_le_half]
            have hfac : 0 ≤ ε * (2 - 2 * (1 / (ℓ : ℝ)) - ε) / 4 := by positivity
            linarith [hdiff, ht_nonneg]
          have hval_high : 1 / 2 + ε / 4 ≤
              (1 - (1 / 2 + ε / 4)) * (1 - 1 / (ℓ : ℝ)) +
                (1 / 2 + ε / 4) * (1 / (ℓ : ℝ) + ε) := by
            have hdiff : (1 - (1 / 2 + ε / 4)) * (1 - 1 / (ℓ : ℝ)) +
                (1 / 2 + ε / 4) * (1 / (ℓ : ℝ) + ε) - (1 / 2 + ε / 4) =
                ε * (2 * (1 / (ℓ : ℝ)) + ε) / 4 := by ring
            have hfac : 0 ≤ ε * (2 * (1 / (ℓ : ℝ)) + ε) / 4 := by positivity
            linarith [hdiff, ht_nonneg]
          rw [show p₀ = 1 - p₁ by linarith]
          by_cases hslope : 0 ≤ (1 / (ℓ : ℝ) + ε) - (1 - 1 / (ℓ : ℝ))
          · exact hval_low.trans (by nlinarith)
          · exact hval_high.trans (by nlinarith)
        have hcomb : p₀ * (1 - 1 / (ℓ : ℝ)) + p₁ * (1 / (ℓ : ℝ) + ε) ≤
            p₀ * (∑ xy : X × Y, (D0 xy).toReal * P'.outputProb xy.1 xy.2 false) +
            p₁ * (∑ xy : X × Y, (D1 xy).toReal * P'.outputProb xy.1 xy.2 true) := by
          nlinarith [hD0_prob, hD1_prob]
        linarith
      exact (distRandCC_le_of_isDistCorrect P' hP'_corr).trans (hcost.trans hP_cost)

/-- Corollary of Lemma 10 for $\ell = 2$ (§4.1):
$\mathrm{R}_{1/2 + \varepsilon/4}(F) \le \mathrm{R}_{1/2 +
  \varepsilon}(\mathrm{WHICH}_2 \circ F^2)$. -/
theorem lemma_10_two {X Y : Type*} [Finite X] [Finite Y] (F : PartialCommFun X Y Bool)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_le : ε ≤ 1 / 2) :
    randCC (1 / 2 + ε / 4) F ≤ randCC (1 / 2 + ε) (composeFun (whichFn 2 (by omega)) F) := by
  have h := lemma_10 F 2 (by omega) hε0 (by norm_num; linarith)
  norm_num at h
  exact h

end Papers.lipics_ccc_2018_9

end
end
