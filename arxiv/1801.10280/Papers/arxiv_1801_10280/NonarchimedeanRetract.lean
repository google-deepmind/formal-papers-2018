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

public import Mathlib.Topology.InductiveDimension.Classes
public import Papers.arxiv_1801_10280.DugundjiConstruction
public import Papers.arxiv_1801_10280.NonarchimedeanRetractBase

import PaperLib.Computability.Primrec.NormalForm
import Papers.arxiv_1801_10280.CompTools
import Papers.arxiv_1801_10280.PreimageOps

/-!
# Computability of the Nonarchimedean Generalized Retraction (Theorem 2)

Formalizes Theorem 2 (Section 5, L2675–2700 and proof L2723–2912) of Robert Kenny,
*"Dugundji systems and a retract characterization of effective zero-dimensionality"*
(`arXiv:1801.10280v5`):

- Effective reduction `repLe_minCoverRep_coverRep` (`δ_{min-cover} ≤ δ_cover`), closed-compact
  intersection `isComputableMap_closed_inter_compact`, and open `p`-adic ball computability
  `isComputableMap_padic_ball_two_zpow`.
- Input carrier `NonarchRetractInput`, representation `nonarchRetractInputRep`, retraction operator
  `nonarchimedeanRetractFun`, and problem `nonarchimedeanRetractOp`.
- Four-machine oracle setup (`sumEvalRel`, `FourMachinesOk`, `exists_four_machines`) preparing the
  final assembly of Theorem 2 in `NonarchimedeanRetractMain.lean`.
-/

public section

open scoped Topology NNReal ENNReal
open Weihrauch Computability

namespace Papers.arxiv_1801_10280

/-! ### Staged computability, compact intersection, and `p`-adic ball/sum helpers -/

section HelpersAndBuildingBlocks

private lemma cK {α β : Type*} [Primcodable α] [Primcodable β] (b : β) :
    Computable fun _ : α ↦ b := Computable.const b
private lemma c1 {α β : Type*} [Primcodable α] [Primcodable β] :
    Computable fun p : α × β ↦ p.1 := Computable.fst
private lemma c2 {α β : Type*} [Primcodable α] [Primcodable β] :
    Computable fun p : α × β ↦ p.2 := Computable.snd
private lemma comp_listGet {α : Type*} [Primcodable α] {l : α → List ℕ} {i : α → ℕ}
    (hl : Computable l) (hi : Computable i) : Computable fun a ↦ listGetNat (l a) (i a) :=
  primrec_listGetNat.to_comp.comp hl hi
private lemma t2_e {f : (ℕ → ℕ) → ℕ → ℕ} (hf : IsType2Computable (fun w ↦ Part.some (f w))) :
    IsType2Computable (fun w ↦ Part.some (evenSubseq (f w))) := by
  simpa only [Part.bind_some, ← fstStream_eq_evenSubseq] using isType2Computable_fstStream.comp hf
private lemma t2_o {f : (ℕ → ℕ) → ℕ → ℕ} (hf : IsType2Computable (fun w ↦ Part.some (f w))) :
    IsType2Computable (fun w ↦ Part.some (oddSubseq (f w))) := by
  simpa only [Part.bind_some, ← sndStream_eq_oddSubseq] using isType2Computable_sndStream.comp hf
private lemma t2_compFn {G : (ℕ → ℕ) →. (ℕ → ℕ)} {f : (ℕ → ℕ) → ℕ → ℕ}
    (hG : IsType2Computable G) (hf : IsType2Computable (fun p ↦ Part.some (f p))) :
    IsType2Computable (fun p ↦ G (f p)) :=
  (funext fun p ↦ (Part.bind_some (f p) G).symm) ▸ hG.comp hf
private lemma t2_bindPair {F₁ F₂ G : (ℕ → ℕ) →. (ℕ → ℕ)} (h₁ : IsType2Computable F₁)
    (h₂ : IsType2Computable F₂) (hG : IsType2Computable G) : IsType2Computable
      (fun p ↦ (F₁ p).bind fun q₁ ↦ (F₂ p).bind fun q₂ ↦ G (interleaveSeq q₁ q₂)) := by
  have hpair : IsType2Computable (fun p ↦ (F₁ p).bind fun q₁ ↦ (F₂ p).map fun q₂ ↦
      interleaveSeq q₁ q₂) := by simpa only [pairStream_eq_interleaveSeq] using h₁.pair h₂
  have heq : (fun p ↦ ((F₁ p).bind fun q₁ ↦ (F₂ p).map fun q₂ ↦
      interleaveSeq q₁ q₂).bind G) =
      fun p ↦ (F₁ p).bind fun q₁ ↦ (F₂ p).bind fun q₂ ↦ G (interleaveSeq q₁ q₂) :=
    funext fun p ↦ (Part.bind_assoc (F₁ p) (fun q₁ ↦ (F₂ p).map fun q₂ ↦ interleaveSeq q₁ q₂)
      (G : (ℕ → ℕ) → Part (ℕ → ℕ))).trans
      (congrArg ((F₁ p).bind ·) (funext fun q₁ ↦ Part.bind_map _ _ _))
  exact heq ▸ hG.comp hpair
private lemma t2_readMap {idx : ℕ → ℕ → ℕ} {post : ℕ → ℕ} (hi : Computable₂ idx)
    (hp : Computable post) :
    IsType2Computable (fun w ↦ Part.some fun m ↦ post (w (idx (w 1) m))) :=
  isType2Computable_of_twoStageRead (cK 1) (Computable.succ.comp hi).to₂
    (hp.comp (comp_getD 0 c1 (hi.comp (comp_getD 0 c1 (cK 1)) c2))).to₂ fun p m ↦ by
      dsimp only
      have h1 : (prefixWord p (max (1 + 1) (idx (p 1) m).succ)).getD 1 0 = p 1 :=
        getD_prefixWord p (lt_max_of_lt_left (by omega)) 0
      rw [h1, getD_prefixWord p (lt_max_of_lt_right (Nat.lt_succ_self _)) 0]
private lemma isComputableMap_of_eq {A B : Type*} {δA : Representation A} {δB : Representation B}
    {f g : A →. B} (hf : IsComputableMap δA δB f) (h : ∀ a, f a = g a) :
    IsComputableMap δA δB g := (funext h) ▸ hf
private lemma two_zpow_add (k : ℕ) :
    (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega, zpow_sub₀ (by norm_num), zpow_one]; ring
private lemma two_zpow_neg (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ)⁻¹) ^ k := by
  rw [zpow_neg, zpow_natCast, inv_pow]
private lemma two_div_two_pow (k : ℕ) :
    (2 : ℝ) / (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
private lemma exists_mul_two_zpow_lt (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, c * (2 : ℝ) ^ (-(k : ℤ)) < ε := by
  simpa only [two_zpow_neg] using (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
    (by positivity) (by norm_num)).const_mul c).eventually (by simpa using gt_mem_nhds hε)).exists
private lemma exists_dense_lt {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) (x : X)
    {ε : ℝ} (hε : 0 < ε) : ∃ c : ℕ, dist x (M.denseSeq c) < ε :=
  let ⟨_, ⟨c, rfl⟩, h⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq x) ε hε; ⟨c, h⟩
private lemma mem_cauchyRep_of_approx_succ {Y : Type*} [MetricSpace Y]
    {MY : ComputableMetricSpace Y} {q : ℕ → ℕ} {y : Y}
    (hb : ∀ i : ℕ, dist y (MY.denseSeq (q i)) < (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ))) :
    y ∈ MY.cauchyRep q := by
  rw [MY.mem_cauchyRep_iff, MY.isRapidCauchy_def, Metric.tendsto_atTop]
  refine ⟨fun i j ↦ ?_, fun ε hε ↦ ?_⟩
  · have hle k (hk : min i j ≤ k) := (hb k).trans_le (zpow_le_zpow_right₀ (by norm_num)
      (by omega : -((k + 1 : ℕ) : ℤ) ≤ -((min i j + 1 : ℕ) : ℤ)))
    rw [← Nat.cast_min, ← two_zpow_add (min i j)]; exact (dist_triangle _ y _).trans_lt
      (add_lt_add (by rw [dist_comm]; exact hle i (min_le_left i j)) (hle j (min_le_right i j)))
  · obtain ⟨N, hN⟩ := exists_mul_two_zpow_lt (2 : ℝ)⁻¹ hε
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_comm]; refine (hb n).trans (lt_of_le_of_lt ?_ hN)
    rw [two_zpow_neg, two_zpow_neg, ← pow_succ']
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hn 1)

private lemma isContinuousMap_of_continuous_cauchyRep {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] (M : ComputableMetricSpace X) (MY : ComputableMetricSpace Y) {g : X → Y}
    (hg : Continuous g) : IsContinuousMap M.cauchyRep MY.cauchyRep (g : X →. Y) := by
  classical
  refine (isContinuousMap_lift_iff_subspace_continuous M.cauchyRep MY.cauchyRep g).mpr ?_
  let P (p : ℕ → ℕ) (k n : ℕ) : Prop :=
    ∀ z : X, dist z (M.denseSeq (p n.unpair.1)) ≤ (2 : ℝ) ^ (-(n.unpair.1 : ℤ)) →
      dist (g z) (MY.denseSeq n.unpair.2) < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
  have hex (p : {p : ℕ → ℕ // (M.cauchyRep p).Dom}) (k : ℕ) : ∃ n, P p.1 k n := by
    let x := (M.cauchyRep p.1).get p.2
    obtain ⟨δ, hδp, hδ⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := x))
      ((2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ))) (zpow_pos (by norm_num) _)
    obtain ⟨m, _⟩ := exists_mul_two_zpow_lt (2 : ℝ) hδp
    obtain ⟨a, ha⟩ := exists_dense_lt MY (g x)
      (ε := (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ))) (zpow_pos (by norm_num) _)
    refine ⟨Nat.pair m a, fun z hz ↦ ?_⟩; rw [Nat.unpair_pair] at hz ⊢
    have hpx := M.dist_denseSeq_le_of_mem_cauchyRep (Part.get_mem p.2) m
    rw [← two_zpow_add (k + 1)]; exact (dist_triangle _ (g x) _).trans_lt
      (add_lt_add (hδ ((dist_triangle z (M.denseSeq (p.1 m)) x).trans_lt (by linarith))) ha)
  have hmem (p : {p : ℕ → ℕ // (M.cauchyRep p).Dom}) ⦃x : X⦄ (hx : x ∈ M.cauchyRep p.1) :
      g x ∈ MY.cauchyRep fun k ↦ (Nat.find (hex p k)).unpair.2 :=
    mem_cauchyRep_of_approx_succ fun k ↦ Nat.find_spec (hex p k) x
      (by rw [dist_comm]; exact M.dist_denseSeq_le_of_mem_cauchyRep hx _)
  refine ⟨fun p ↦ ⟨fun k ↦ (Nat.find (hex p k)).unpair.2, Part.dom_iff_mem.mpr
      ⟨_, hmem p (Part.get_mem p.2)⟩⟩, Continuous.subtype_mk (continuous_pi fun k ↦
      continuous_iff_continuousAt.mpr fun p ↦ ?_) _, fun p x hx ↦ hmem p hx⟩
  let n₀ := Nat.find (hex p k); refine tendsto_const_nhds.congr' ?_
  filter_upwards [((PiNat.isOpen_cylinder _ p.1 (n₀ + 1)).preimage
    continuous_subtype_val).mem_nhds (PiNat.self_mem_cylinder p.1 _)] with q hq
  have hagree j (hj : j ≤ n₀) : P q.1 k j ↔ P p.1 k j := by
    dsimp only [P]; rw [PiNat.mem_cylinder_iff.mp hq j.unpair.1
      (Nat.lt_succ_of_le ((Nat.unpair_left_le j).trans hj))]
  exact congrArg (·.unpair.2) (le_antisymm
    (Nat.find_min' (hex q k) ((hagree n₀ le_rfl).mpr (Nat.find_spec _)))
    (by by_contra! hlt; exact Nat.find_min (hex p k) hlt ((hagree _ hlt.le).mp (Nat.find_spec _))))
    |>.symm

private lemma exists_s_smn_of_prod {A X Y : Type*} {δA : Representation A}
    {δX : Representation X} {δY : Representation Y} {f : A × X →. Y}
    (hf : IsComputableMap (δA.prod δX) δY f) :
    ∃ S : (ℕ → ℕ) → ℕ → ℕ, IsType2Computable (S : (ℕ → ℕ) →. (ℕ → ℕ)) ∧
      ∀ ⦃w a⦄, a ∈ δA w → IsRealizer δX δY (fun x ↦ f (a, x)) (eta (S w)).1 := by
  obtain ⟨G, hG_c, hG_r⟩ := isComputableMap_iff.mp hf
  obtain ⟨S, hS_c, hS_eq⟩ :=
    exists_smn_eta ⟨G, isBaireContGDelta_iff_isType2Continuous.mpr hG_c.isType2Continuous⟩ hG_c
  refine ⟨S, hS_c, fun w a ha ↦ isRealizer_iff.mpr fun p x y hx hy ↦ ?_⟩; rw [hS_eq w p]
  exact isRealizer_iff.mp hG_r (Representation.mem_prod_iff.mpr ⟨by simpa, by simpa⟩) hy

private lemma isContinuousMap_slice_of_prod {A X Y : Type*} {δA : Representation A}
    {δX : Representation X} {δY : Representation Y} {f : A × X →. Y}
    (hf : IsComputableMap (δA.prod δX) δY f) (a : A) :
    IsContinuousMap δX δY (fun x ↦ f (a, x)) :=
  let ⟨S, _, hS⟩ := exists_s_smn_of_prod hf; let ⟨_, hw⟩ := δA.exists_mem a
  isContinuousMap_iff.mpr ⟨_, isBaireContGDelta_iff_isType2Continuous.mp (eta (S _)).2, hS hw⟩

private lemma isComputableMap_seqRep_apply {α : Type*} (δ : Representation α) :
    IsComputableMap (δ.seqRep.prod Representation.natRep) δ
      ((fun fk : (ℕ → α) × ℕ ↦ fk.1 fk.2) : (ℕ → α) × ℕ →. α) := by
  refine isComputableMap_iff.mpr ⟨_, t2_readMap (comp_mul (cK 2) (comp_npair c1 c2)).to₂ .id,
    isRealizer_lift_iff.mpr fun w ⟨f, k⟩ hw ↦ ?_⟩
  obtain ⟨hf, hk⟩ := Representation.mem_prod_iff.mp hw
  rw [Representation.mem_natRep_iff, oddSubseq_apply] at hk; refine ⟨_, Part.mem_some _, ?_⟩
  have hfun : (fun m ↦ w (2 * Nat.pair (w 1) m)) = unpairSeq (evenSubseq w) k := by
    ext m; simp [unpairSeq_apply, evenSubseq_apply, ← hk]
  exact hfun ▸ Representation.mem_seqRep_iff.mp hf k

private def icStrided (stride : ℕ) (u : List ℕ) (n a : ℕ) : List ℕ :=
  (List.range (2 * n)).map fun t ↦ bif t.bodd then a else u.getD (stride * t.div2) 0
private lemma computable_icStrided (stride : ℕ) :
    Computable fun p : (List ℕ × ℕ) × ℕ ↦ icStrided stride p.1.1 p.1.2 p.2 :=
  (Computable.list_map (Primrec.list_range.to_comp.comp (comp_mul (cK 2) (c2.comp c1)))
    (Computable.cond (Primrec.nat_bodd.to_comp.comp c2) (c2.comp c1)
      (comp_getD 0 (c1.comp (c1.comp c1)) (comp_mul (cK stride)
        (Primrec.nat_div2.to_comp.comp c2)))).to₂).of_eq fun _ ↦ rfl
private lemma icStrided_prefixWord (stride : ℕ) (w : ℕ → ℕ) {n M : ℕ}
    (hM : ∀ t < n, stride * t < M) (a : ℕ) : icStrided stride (prefixWord w M) n a =
      prefixWord (interleaveSeq (fun i ↦ w (stride * i)) (fun _ ↦ a)) (2 * n) := by
  refine List.ext_getElem (by simp [icStrided]) fun t ht _ ↦ ?_
  simp only [icStrided, List.length_map, List.length_range] at ht
  simp only [icStrided, List.getElem_map, List.getElem_range, getElem_prefixWord,
    ← pairStream_eq_interleaveSeq, pairStream_apply]
  cases t.bodd <;> [exact getD_prefixWord w (hM t.div2 (by have := Nat.bodd_add_div2 t; omega)) 0;
    simp]

private lemma list_getD_le_encode : ∀ (l : List ℕ) (r : ℕ), l.getD r 0 ≤ Encodable.encode l
  | [], _ => Nat.zero_le _ | a :: _, 0 => (Nat.left_le_pair a _).trans (Nat.le_succ _)
  | _ :: l, r + 1 => (list_getD_le_encode l r).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))
private lemma epField_le (r j : ℕ) : epField r j ≤ j := by
  rw [epField_apply, decList_apply, Denumerable.decode_eq_ofNat, Option.getD_some]
  simpa [Denumerable.encode_ofNat] using list_getD_le_encode (Denumerable.ofNat (List ℕ) j) r

private lemma listGetNat_eq_of_mem_evalWordMachine {φ : List ℕ → List ℕ} (hφ : IsPrefixMonotone φ)
    {st q : ℕ → ℕ} (hq : q ∈ evalWordMachine φ st) {n l : ℕ}
    (hl : l < (φ (prefixWord st n)).length) : listGetNat (φ (prefixWord st n)) l = q l := by
  obtain ⟨n', hn'⟩ := (hφ.mem_evalWordMachine_iff_exists_getElem?.mp hq) l
  rw [listGetNat_apply, List.getElem?_eq_getElem hl]
  exact Option.some.inj ((hφ.getElem?_eq_some
    (prefixWord_isPrefix_iff.mpr (le_max_left n n')) (List.getElem?_eq_getElem hl)).symm.trans
    (hφ.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_right n n')) hn'))

private def hitPred (pred : List ℕ → ℕ → ℕ → Bool) (wk : List ℕ × ℕ) (m : ℕ) : Bool :=
  pred (wk.1.take (m + 1)) wk.2 m
private def hitStep (pred : List ℕ → ℕ → ℕ → Bool) (ext : List ℕ → ℕ → ℕ → ℕ)
    (w : List ℕ) (n : ℕ) : Option ℕ :=
  (firstHit (hitPred pred) (w, n) w.length).map fun m ↦ ext (w.take (m + 1)) n m
private lemma evalWordMachine_hitStep_ok {pred : List ℕ → ℕ → ℕ → Bool}
    {ext : List ℕ → ℕ → ℕ → ℕ} (hpred : Computable fun p : (List ℕ × ℕ) × ℕ ↦ pred p.1.1 p.1.2 p.2)
    (hext : Computable fun p : (List ℕ × ℕ) × ℕ ↦ ext p.1.1 p.1.2 p.2) :
    IsType2Computable (evalWordMachine (wordMachineOfStep (hitStep pred ext))) ∧
      ∀ {w : ℕ → ℕ}, (∀ n : ℕ, ∃ m : ℕ, pred (prefixWord w (m + 1)) n m = true) →
        ∃ q ∈ evalWordMachine (wordMachineOfStep (hitStep pred ext)) w,
          ∀ n : ℕ, ∃ m : ℕ, pred (prefixWord w (m + 1)) n m = true ∧
            q n = ext (prefixWord w (m + 1)) n m := by
  have harg : Computable fun p : (List ℕ × ℕ) × ℕ ↦ ((p.1.1.take (p.2 + 1), p.1.2), p.2) :=
    ((Primrec.list_take.to_comp.comp (Computable.succ.comp c2) (c1.comp c1)).pair (c2.comp c1)).pair
      c2
  have hstep : Computable₂ (hitStep pred ext) := computable₂_mk (Computable.option_map
    (computable_firstHit (hpred.comp harg).to₂ (Computable.list_length.comp c1))
    (hext.comp harg).to₂) fun _ _ ↦ rfl
  have hcons : IsPrefixConsistent (hitStep pred ext) := isPrefixConsistent_iff.mpr <| by
    rintro u _ ⟨t, rfl⟩ n b hb; dsimp only [hitStep] at hb ⊢
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨hmlt, hmt, hmmin⟩ := ((firstHit_spec (hitPred pred) (u, n) u.length).2 m).mp hm
    have hag j (hj : j ≤ m) : hitPred pred (u ++ t, n) j = hitPred pred (u, n) j := by
      dsimp only [hitPred]; rw [List.take_append_of_le_length (by omega)]
    rw [((firstHit_spec (hitPred pred) (u ++ t, n) (u ++ t).length).2 m).mpr ⟨by simp; omega,
      (hag m le_rfl).trans hmt, fun j hj ↦ (hag j hj.le).trans (hmmin j hj)⟩, Option.map_some,
      List.take_append_of_le_length (by omega)]
  refine ⟨IsType2Computable.of_step hstep hcons
    fun _ _ ↦ hcons.mem_evalWordMachine_wordMachineOfStep_iff, fun {w} hex ↦ ?_⟩
  classical
  refine ⟨fun n ↦ ext (prefixWord w (Nat.find (hex n) + 1)) n (Nat.find (hex n)),
    hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun n ↦ ⟨Nat.find (hex n) + 1, ?_⟩,
    fun n ↦ ⟨Nat.find (hex n), Nat.find_spec (hex n), rfl⟩⟩
  let m₀ := Nat.find (hex n)
  have htpw j (hj : j ≤ m₀) : (prefixWord w (m₀ + 1)).take (j + 1) = prefixWord w (j + 1) :=
    List.ext_getElem (by simp; omega) fun _ _ _ ↦ by simp [getElem_prefixWord]
  have hhit : firstHit (hitPred pred) (prefixWord w (m₀ + 1), n)
      (prefixWord w (m₀ + 1)).length = some m₀ := by
    rw [length_prefixWord]; refine ((firstHit_spec _ _ _).2 m₀).mpr ⟨Nat.lt_succ_self _, ?_,
      fun j hj ↦ ?_⟩
    · dsimp only [hitPred]; rw [htpw m₀ le_rfl]; exact Nat.find_spec (hex n)
    · dsimp only [hitPred]; rw [htpw j hj.le]; exact Bool.eq_false_iff.mpr (Nat.find_min _ hj)
  dsimp only [hitStep]; rw [hhit, Option.map_some, htpw m₀ le_rfl]

private abbrev IsDistApprox {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (μ : ℕ → ℕ → ℚ) : Prop := ∀ a i : ℕ,
  |dist (M.denseSeq a.unpair.1) (M.denseSeq a.unpair.2) - (μ a i : ℝ)| ≤ (2 : ℝ) ^ (-(i : ℤ))
private lemma exists_dist_rat_approx {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    ∃ μ : ℕ → ℕ → ℚ, Computable₂ μ ∧ IsDistApprox M μ :=
  isComputableMap_nat_cauchyRepReal_iff.mp
    (M.computable_dist.comp_total isComputableMap_natRep_unpair)
private def ballCheck (μM : ℕ → ℕ → ℚ) (c₁ c₂ i : ℕ) (r₁ r₂ : ℚ) : Bool :=
  decide (μM (Nat.pair c₁ c₂) i + (2 : ℚ) / 2 ^ i + r₁ < r₂)
private lemma computable_ballCheck {α : Type*} [Primcodable α] {μM : ℕ → ℕ → ℚ}
    (hμM : Computable₂ μM) {c₁ c₂ i : α → ℕ} {r₁ r₂ : α → ℚ} (h1 : Computable c₁)
    (h2 : Computable c₂) (hi : Computable i) (hr1 : Computable r₁) (hr2 : Computable r₂) :
    Computable fun a ↦ ballCheck μM (c₁ a) (c₂ a) (i a) (r₁ a) (r₂ a) :=
  (computable_rat_lt_decide.comp ((computable_rat_add.comp (computable_rat_add.comp
    (hμM.comp (comp_npair h1 h2) hi) (computable_rat_div.comp (cK (2 : ℚ))
      (computable_rat_pow.comp (cK (2 : ℚ)) hi))) hr1).pair hr2)).of_eq fun _ ↦ rfl
private lemma ballCheck_sound {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μM : ℕ → ℕ → ℚ} (hμM : IsDistApprox M μM) {c₁ c₂ i : ℕ} {r₁ r₂ : ℚ} {z₁ z₂ : X}
    (hz : dist z₁ (M.denseSeq c₁) + dist z₂ (M.denseSeq c₂) ≤ (2 : ℝ) ^ (-(i : ℤ)))
    (hb : ballCheck μM c₁ c₂ i r₁ r₂ = true) : dist z₁ z₂ + (r₁ : ℝ) < (r₂ : ℝ) := by
  have hm := hμM (Nat.pair c₁ c₂) i; rw [Nat.unpair_pair] at hm
  have hq : ((μM (Nat.pair c₁ c₂) i + (2 : ℚ) / 2 ^ i + r₁ : ℚ) : ℝ) < (r₂ : ℝ) := by
    exact_mod_cast of_decide_eq_true hb
  push_cast at hq; rw [two_div_two_pow] at hq
  have := dist_triangle z₁ (M.denseSeq c₁) z₂
  have := dist_triangle (M.denseSeq c₁) (M.denseSeq c₂) z₂
  rw [dist_comm z₂ (M.denseSeq c₂)] at hz; linarith [(abs_le.mp hm).2]
private lemma ballCheck_complete {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μM : ℕ → ℕ → ℚ} (hμM : IsDistApprox M μM) {c₁ c₂ : ℕ → ℕ} {r₁ r₂ : ℚ} {z₁ z₂ : X}
    (hz : ∀ i, dist z₁ (M.denseSeq (c₁ i)) + dist z₂ (M.denseSeq (c₂ i)) ≤ (2 : ℝ) ^ (-(i : ℤ)))
    (hlt : dist z₁ z₂ + (r₁ : ℝ) < (r₂ : ℝ)) :
    ∃ i : ℕ, ballCheck μM (c₁ i) (c₂ i) i r₁ r₂ = true := by
  obtain ⟨i, _⟩ := exists_mul_two_zpow_lt (4 : ℝ) (sub_pos.mpr hlt)
  have hm := hμM (Nat.pair (c₁ i) (c₂ i)) i; rw [Nat.unpair_pair] at hm
  have := hz i; have := dist_triangle (M.denseSeq (c₁ i)) z₁ (M.denseSeq (c₂ i))
  have := dist_triangle z₁ z₂ (M.denseSeq (c₂ i))
  rw [dist_comm (M.denseSeq (c₁ i)) z₁, dist_comm z₂ (M.denseSeq (c₂ i))] at *
  have hq : ((μM (Nat.pair (c₁ i) (c₂ i)) i + (2 : ℚ) / 2 ^ i + r₁ : ℚ) : ℝ) < (r₂ : ℝ) := by
    push_cast; rw [two_div_two_pow]; linarith [(abs_le.mp hm).1]
  exact ⟨i, decide_eq_true (by exact_mod_cast hq)⟩

/-- Effective reduction `δ_{min-cover} ≤ δ_cover` on compact subsets (`K(X)`). -/
theorem repLe_minCoverRep_coverRep {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    RepLe M.minCoverRep M.coverRep := by
  classical
  let bitSub (a b : ℕ) := allLt (a + 1) fun j ↦
    !decide (j ∈ Finset.equivBitIndices a) || decide (j ∈ Finset.equivBitIndices b)
  have hbit_iff a b : bitSub a b = true ↔ Finset.equivBitIndices a ⊆ Finset.equivBitIndices b := by
    dsimp only [bitSub]; rw [allLt_eq_true_iff]
    refine ⟨fun h j hj ↦ ?_, fun h j _ ↦ ?_⟩
    · have h' := h j (mem_equivBitIndices_lt_succ hj)
      rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h'
      exact h'.elim (fun hn ↦ absurd hj hn) id
    · rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      exact (em (j ∈ Finset.equivBitIndices a)).elim (fun hj ↦ Or.inr (h hj)) Or.inl
  have hbit_c : Computable₂ bitSub := (computable_allLt (Computable.succ.comp c1) (comp_or
    (comp_not (Primrec.mem_equivBitIndices.decide.to_comp.comp (c1.comp c1) c2))
    (Primrec.mem_equivBitIndices.decide.to_comp.comp (c2.comp c1) c2)).to₂).to₂
  let step (w : List ℕ) (m : ℕ) :=
    if bitSub (w.getD m.unpair.1 0) m.unpair.2 then m.unpair.2 else w.getD 0 0
  let F (p : ℕ → ℕ) (m : ℕ) := if bitSub (p m.unpair.1) m.unpair.2 then m.unpair.2 else p 0
  have hF_c : IsType2Computable (fun p ↦ Part.some (F p)) :=
    isType2Computable_of_fixed_req (Primrec.nat_max.to_comp.comp (cK 1)
      (Computable.succ.comp computable_unpair1)) (computable₂_mk (computable_ite_bool
      (hbit_c.comp (comp_getD 0 c1 (computable_unpair1.comp c2)) (computable_unpair2.comp c2))
      (computable_unpair2.comp c2) (comp_getD 0 c1 (cK 0))) fun _ _ ↦ rfl)
      (fun u v m huv hle ↦ by
        dsimp only [step] at hle ⊢
        rw [getD_prefixWord_of_lt_le huv (by omega), getD_prefixWord_of_lt_le huv (by omega)])
      (fun p m ↦ by
        dsimp only [step, F]; rw [getD_prefixWord p (by omega) 0, getD_prefixWord p (by omega) 0])
  refine repLe_iff.mpr (isComputableMap_iff.mpr ⟨_, hF_c, isRealizer_lift_iff.mpr fun p K hp ↦
    ⟨F p, Part.mem_some _, M.mem_coverRep_iff.mpr fun k ↦ ?_⟩⟩)
  rw [M.mem_minCoverRep_iff] at hp; constructor
  · intro hk; rw [isIdealCover_def] at hk
    let s := (Finset.equivBitIndices k).filter fun a ↦ (K.1 ∩ M.stdBallNum a).Nonempty
    obtain ⟨i, hi⟩ := (hp (Finset.equivBitIndices.symm s)).mp (by
      rw [isMinIdealCover_def, isIdealCover_def]; refine ⟨fun x hx ↦ ?_, fun a ha ↦ ?_⟩
      · obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hk hx)
        rw [Finset.equivBitIndices.apply_symm_apply]
        exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, x, hx, hxa⟩, hxa⟩
      · rw [Finset.equivBitIndices.apply_symm_apply] at ha; exact (Finset.mem_filter.mp ha).2)
    refine ⟨Nat.pair i k, ?_⟩; dsimp only [F]
    rw [Nat.unpair_pair, ite_eq_left_iff.mpr fun h ↦ absurd ((hbit_iff _ _).mpr (by
      rw [hi, Finset.equivBitIndices.apply_symm_apply]; exact Finset.filter_subset _ _)) h]
  · rintro ⟨m, rfl⟩; dsimp only [F]; rw [isIdealCover_def]; split_ifs with hsub
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp ((isIdealCover_def _ _ _).mp
        ((isMinIdealCover_def _ _ _).mp ((hp (p m.unpair.1)).mpr ⟨m.unpair.1, rfl⟩)).1 hx)
      exact Set.mem_iUnion₂.mpr ⟨a, (hbit_iff _ _).mp hsub ha, hxa⟩
    · exact (isIdealCover_def _ _ _).mp ((isMinIdealCover_def _ _ _).mp ((hp (p 0)).mpr ⟨0, rfl⟩)).1

private def insBit (a x : ℕ) : ℕ := if x ∈ Finset.equivBitIndices a then a else a + 2 ^ x
private def addEvenPref (u : List ℕ) (N k : ℕ) : ℕ :=
  Nat.rec k (fun i acc ↦
    bif decide (1 ≤ u.getD (2 * i) 0) then insBit acc (u.getD (2 * i) 0 - 1) else acc) N
private def addEvenSeq (pA : ℕ → ℕ) (N k : ℕ) : ℕ :=
  Nat.rec k (fun i acc ↦ bif decide (1 ≤ pA i) then insBit acc (pA i - 1) else acc) N
private lemma addEvenPref_prefixWord (w : ℕ → ℕ) {M N : ℕ} (hM : 2 * N ≤ M) (k : ℕ) :
    addEvenPref (prefixWord w M) N k = addEvenSeq (evenSubseq w) N k := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change (bif decide (1 ≤ (prefixWord w M).getD (2 * N) 0) then
      insBit (addEvenPref (prefixWord w M) N k) ((prefixWord w M).getD (2 * N) 0 - 1)
      else addEvenPref (prefixWord w M) N k) = _
    rw [ih (by omega), getD_prefixWord w (by omega) 0]; rfl
private lemma equivBitIndices_addEvenSeq (pA : ℕ → ℕ) (N k : ℕ) :
    Finset.equivBitIndices (addEvenSeq pA N k) = Finset.equivBitIndices k ∪
      ((Finset.range N).filter fun i ↦ 1 ≤ pA i).image fun i ↦ pA i - 1 := by
  have hins a x : Finset.equivBitIndices (insBit a x) = insert x (Finset.equivBitIndices a) := by
    dsimp only [insBit]; split_ifs with hx; · exact (Finset.insert_eq_of_mem hx).symm
    · have hs : (insert x (Finset.equivBitIndices a)).sum (fun i ↦ 2 ^ i) = a + 2 ^ x := by
        rw [Finset.sum_insert hx, ← Finset.equivBitIndices_symm_apply,
          Finset.equivBitIndices.symm_apply_apply, add_comm]
      rw [← hs, ← Finset.equivBitIndices_symm_apply, Finset.equivBitIndices.apply_symm_apply]
  induction N with
  | zero => simp [addEvenSeq]
  | succ N ih =>
    dsimp only [addEvenSeq] at ih ⊢; by_cases h1 : 1 ≤ pA N
    · rw [decide_eq_true h1, Bool.cond_true, hins, ih, Finset.range_add_one, Finset.filter_insert,
        ite_eq_left_iff.mpr fun h ↦ absurd h1 h, Finset.image_insert, Finset.union_insert]
    · rw [decide_eq_false h1, Bool.cond_false, ih, Finset.range_add_one, Finset.filter_insert,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1]
private lemma computable_addEvenPref :
    Computable fun p : (List ℕ × ℕ) × ℕ ↦ addEvenPref p.1.1 p.1.2 p.2 :=
  let hget := comp_getD 0 (c1.comp (c1.comp c1)) (comp_mul (cK 2) (c1.comp c2))
  let hins : Computable₂ insBit := computable₂_mk (computable_ite_bool
    (Primrec.mem_equivBitIndices.decide.to_comp.comp c1 c2) c1
    (comp_add c1 (Primrec.nat_pow.to_comp.comp (cK 2) c2))) fun _ _ ↦ by simp [insBit]
  (Computable.nat_rec (c2.comp c1) c2 (Computable.cond (comp_le (cK 1) hget)
    (hins.comp (c2.comp c2) (Primrec.pred.to_comp.comp hget)) (c2.comp c2)).to₂).of_eq
    fun _ ↦ by simp [addEvenPref]

/-- Intersection `(A, K) ↦ A ∩ K` is `((closedSetRep M.stdBallNum).prod M.coverRep, M.coverRep)`-
computable. -/
theorem isComputableMap_closed_inter_compact {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    IsComputableMap ((closedSetRep M.stdBallNum).prod M.coverRep) M.coverRep
      ((fun AK : ClosedSets X × CompactSets X ↦
          (⟨AK.1.1 ∩ AK.2.1, AK.2.2.inter_left AK.1.2⟩ : CompactSets X)) :
        ClosedSets X × CompactSets X →. CompactSets X) := by
  let step (u : List ℕ) (m : ℕ) := if u.getD (2 * m.unpair.2.unpair.1 + 1) 0 =
      addEvenPref u m.unpair.2.unpair.2 m.unpair.1 then m.unpair.1 else u.getD 1 0
  let req (m : ℕ) := max 2 (2 * max (m.unpair.2.unpair.1 + 1) m.unpair.2.unpair.2)
  let F (w : ℕ → ℕ) (m : ℕ) := step (prefixWord w (req m)) m
  have hstep : Computable₂ step := computable₂_mk (computable_ite_bool (comp_eq
    (comp_getD 0 c1 (comp_add (comp_mul (cK 2) (computable_unpair21.comp c2)) (cK 1)))
    (computable_addEvenPref.comp ((c1.pair (computable_unpair22.comp c2)).pair
      (computable_unpair1.comp c2)))) (computable_unpair1.comp c2) (comp_getD 0 c1 (cK 1)))
    fun _ _ ↦ by simp [step]
  have hF_c := isType2Computable_of_prefixRead (Primrec.nat_max.to_comp.comp (cK 2)
    (comp_mul (cK 2) (Primrec.nat_max.to_comp.comp (Computable.succ.comp computable_unpair21)
      computable_unpair22))) hstep (fun _ _ ↦ rfl)
  refine isComputableMap_iff.mpr ⟨_, hF_c, isRealizer_lift_iff.mpr fun w ⟨A, K⟩ hAK ↦ ?_⟩
  obtain ⟨hA, hK⟩ := Representation.mem_prod_iff.mp hAK
  rw [mem_closedSetRep_iff] at hA; rw [M.mem_coverRep_iff] at hK
  refine ⟨F w, Part.mem_some _, M.mem_coverRep_iff.mpr fun k ↦ ?_⟩
  let pA := evenSubseq w; let pK := oddSubseq w
  have hF_eq m : F w m = if pK m.unpair.2.unpair.1 =
      addEvenSeq pA m.unpair.2.unpair.2 m.unpair.1 then m.unpair.1 else pK 0 := by
    dsimp only [F, step]; rw [getD_prefixWord w (by dsimp [req]; omega) 0,
      getD_prefixWord w (by dsimp [req]; omega) 0,
      addEvenPref_prefixWord w (by dsimp [req]; omega)]; rfl
  constructor
  · intro hk; rw [isIdealCover_def] at hk
    let Uf : Option ℕ → Set X
      | none => ⋃ a ∈ Finset.equivBitIndices k, M.stdBallNum a
      | some idx => if 1 ≤ pA idx then M.stdBallNum (pA idx - 1) else ∅
    have hcov : K.1 ⊆ ⋃ i, Uf i := fun x hxK ↦ by
      by_cases hxA : x ∈ A.1; · exact Set.mem_iUnion.mpr ⟨none, hk ⟨hxA, hxK⟩⟩
      · obtain ⟨idx, h1, hxi⟩ := mem_openSetOfName_iff.mp
          (not_not.mp (by rwa [hA, Set.mem_compl_iff] at hxA))
        refine Set.mem_iUnion.mpr ⟨some idx, ?_⟩
        dsimp only [Uf]; split_ifs with hp; exacts [hxi, absurd h1 hp]
    have hopen : ∀ i, IsOpen (Uf i)
      | none => isOpen_biUnion fun _ _ ↦ M.stdBallNum.isOpen_apply _
      | some _ => by
        dsimp [Uf]; split_ifs <;> [exact M.stdBallNum.isOpen_apply _; exact isOpen_empty]
    obtain ⟨s, hs⟩ := K.2.elim_finite_subcover Uf hopen hcov
    let N := s.sup (Option.elim · 0 (· + 1))
    have hcovK : IsIdealCover M.stdBallNum K.1 (addEvenSeq pA N k) := by
      rw [isIdealCover_def, equivBitIndices_addEvenSeq]; intro x hxK
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hs hxK); cases i with
      | none => obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hxi
                exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_union_left _ ha, hxa⟩
      | some idx =>
        have hlt : idx < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self idx)
          (s.le_sup (f := (Option.elim · 0 (· + 1))) hi)
        dsimp only [Uf] at hxi; split_ifs at hxi with h1
        · exact Set.mem_iUnion₂.mpr ⟨pA idx - 1, Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h1⟩, rfl⟩), hxi⟩
        · exact False.elim hxi
    obtain ⟨j, hj⟩ := (hK _).mp hcovK
    exact ⟨Nat.pair k (Nat.pair j N), by rw [hF_eq, Nat.unpair_pair, Nat.unpair_pair,
      ite_eq_left_iff.mpr fun h ↦ absurd (show pK j = _ from hj) h]⟩
  · rintro ⟨m, rfl⟩; rw [hF_eq]; split_ifs with heq
    · have hcovK := (hK _).mpr ⟨m.unpair.2.unpair.1, heq⟩; rw [isIdealCover_def] at hcovK ⊢
      intro x ⟨hxA, hxK⟩; obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hcovK hxK)
      rw [equivBitIndices_addEvenSeq, Finset.mem_union, Finset.mem_image] at ha
      rcases ha with hk | ⟨i, hi, rfl⟩
      · exact Set.mem_iUnion₂.mpr ⟨a, hk, hxa⟩
      · exact False.elim ((by rwa [hA] at hxA : x ∉ openSetOfName M.stdBallNum pA)
          (mem_openSetOfName_iff.mpr ⟨i, (Finset.mem_filter.mp hi).2, hxa⟩))
    · have hcov0 := (hK (pK 0)).mpr ⟨0, rfl⟩; rw [isIdealCover_def] at hcov0 ⊢
      exact fun _ ⟨_, hxK⟩ ↦ hcov0 hxK

/-- `(y, l) ↦ Metric.ball y (2^(-(l : ℤ)))` is `((padicRep p).prod natRep, openSetRep)`-
computable. -/
theorem isComputableMap_padic_ball_two_zpow (p : ℕ) [Fact p.Prime] :
    IsComputableMap ((padicRep p).prod Representation.natRep)
      (openSetRep (padicComputableMetricSpace p).stdBallNum)
      ((fun yl : ℚ_[p] × ℕ ↦
          (⟨Metric.ball yl.1 ((2 : ℝ) ^ (-(yl.2 : ℤ))), Metric.isOpen_ball⟩ : OpenSets ℚ_[p])) :
        ℚ_[p] × ℕ →. OpenSets ℚ_[p]) := by
  let step (u : List ℕ) (_ : ℕ) :=
    let l := u.getD 1 0; Nat.pair (u.getD (2 * (l + 1)) 0) (Nat.pair 0 (2 ^ l - 1)) + 1
  have hl := comp_getD 0 (c1 : Computable fun p : List ℕ × ℕ ↦ p.1) (cK 1)
  have hstep : Computable₂ step := (Computable.succ.comp (comp_npair
    (comp_getD 0 c1 (comp_mul (cK 2) (Computable.succ.comp hl)))
    (comp_npair (cK 0) (Primrec.pred.to_comp.comp
      (Primrec.nat_pow.to_comp.comp (cK 2) hl))))).to₂.of_eq fun _ ↦ rfl
  let F (w : ℕ → ℕ) (_ : ℕ) := Nat.pair (w (2 * (w 1 + 1))) (Nat.pair 0 (2 ^ (w 1) - 1)) + 1
  have hF := isType2Computable_of_twoStageRead (F := F) (cK 1)
    (comp_add (comp_mul (cK 2) (Computable.succ.comp c1)) (cK 1)).to₂ hstep fun p _ ↦ by
      dsimp only [step, F]
      have h1 : (prefixWord p (max (1 + 1) (2 * (p 1).succ + 1))).getD 1 0 = p 1 :=
        getD_prefixWord p (lt_max_of_lt_left (by omega)) 0
      rw [h1, getD_prefixWord p (lt_max_of_lt_right (Nat.lt_succ_self _)) 0]
  refine isComputableMap_iff.mpr ⟨_, hF, isRealizer_lift_iff.mpr fun w ⟨y, l⟩ hyl ↦ ?_⟩
  obtain ⟨hy, hl'⟩ := Representation.mem_prod_iff.mp hyl
  rw [Representation.mem_natRep_iff, ← sndStream_eq_oddSubseq, sndStream_apply] at hl'
  refine ⟨F w, Part.mem_some _, mem_openSetRep_iff.mpr (Set.ext fun z ↦ ?_)⟩
  have hball := (padicComputableMetricSpace p).dist_denseSeq_le_of_mem_cauchyRep hy (l + 1)
  have hlt : (2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(l : ℤ)) :=
    zpow_lt_zpow_right₀ (by norm_num) (by omega)
  have hrad : (posRatNum (Nat.pair 0 (2 ^ l - 1)) : ℝ) = (2 : ℝ) ^ (-(l : ℤ)) := by
    rw [posRatNum_def, Nat.unpair_pair, Nat.sub_add_cancel Nat.one_le_two_pow]
    push_cast; rw [one_div, zpow_neg, zpow_natCast]
  have hf_eq (i : ℕ) : F w i = Nat.pair (evenSubseq w (l + 1)) (Nat.pair 0 (2 ^ l - 1)) + 1 := by
    dsimp only [F, evenSubseq_apply]; rw [← hl']
  simp only [mem_openSetOfName_iff, hf_eq, exists_const, Nat.le_add_left, Nat.add_sub_cancel,
    true_and, ComputableMetricSpace.stdBallNum_apply, Nat.unpair_pair, hrad, Metric.mem_ball]
  exact ⟨fun hz ↦ (dist_triangle_max _ y _).trans_lt (max_lt hz
      (by rw [dist_comm] at hball; exact hball.trans_lt hlt)),
    fun hz ↦ (dist_triangle_max _ _ _).trans_lt (max_lt hz (hball.trans_lt hlt))⟩

private def ratFinsetSum (sCode : ℕ) (f : ℕ → ℚ) : ℚ :=
  Nat.rec (0 : ℚ) (fun j acc ↦
    bif decide (j ∈ Finset.equivBitIndices sCode) then acc + f j else acc) (sCode + 1)
private lemma ratFinsetSum_eq_sum (sCode : ℕ) (f : ℕ → ℚ) :
    ratFinsetSum sCode f = ∑ j ∈ Finset.equivBitIndices sCode, f j := by
  have h n : Nat.rec (motive := fun _ ↦ ℚ) (0 : ℚ) (fun j acc ↦
      bif decide (j ∈ Finset.equivBitIndices sCode) then acc + f j else acc) n =
      ∑ j ∈ (Finset.range n).filter (· ∈ Finset.equivBitIndices sCode), f j := by
    induction n with
    | zero => simp
    | succ n ih =>
      dsimp only; rw [ih, Finset.range_add_one, Finset.filter_insert]
      by_cases hn : n ∈ Finset.equivBitIndices sCode
      · rw [decide_eq_true hn, Bool.cond_true, ite_eq_left_iff.mpr fun h ↦ absurd hn h,
          Finset.sum_insert (by simp), add_comm]
      · rw [decide_eq_false hn, Bool.cond_false, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
  exact (h (sCode + 1)).trans (Finset.sum_congr (Finset.ext fun j ↦
    ⟨fun hj ↦ (Finset.mem_filter.mp hj).2,
     fun hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mem_equivBitIndices_lt_succ hj), hj⟩⟩)
    fun _ _ ↦ rfl)
private lemma computable_ratFinsetSum {α : Type*} [Primcodable α] {s : α → ℕ} {f : α → ℕ → ℚ}
    (hs : Computable s) (hf : Computable₂ f) : Computable fun a ↦ ratFinsetSum (s a) (f a) :=
  (Computable.nat_rec (Computable.succ.comp hs) (cK (0 : ℚ)) (Computable.cond
    (Primrec.mem_equivBitIndices.decide.to_comp.comp (hs.comp c1) (c1.comp c2))
    (computable_rat_add.comp (c2.comp c2) (hf.comp c1 (c1.comp c2))) (c2.comp c2)).to₂).of_eq
    fun _ ↦ rfl

private def finsetSumItem (φ : List ℕ → List ℕ) (u : List ℕ) (k j : ℕ) : Bool :=
  !decide (j ∈ Finset.equivBitIndices (u.getD 1 0)) ||
    decide (k + 2 < (φ (icStrided 2 u (u.length / 2) j)).length)
private lemma computable_finsetSumItem {φ : List ℕ → List ℕ} (hφ : Computable φ) :
    Computable fun p : (List ℕ × ℕ) × ℕ ↦ finsetSumItem φ p.1.1 p.1.2 p.2 := by
  have hu : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1.1 := c1.comp c1
  have hk : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1.2 := c2.comp c1
  have hj : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.2 := c2
  have hb1 : Computable fun p : (List ℕ × ℕ) × ℕ ↦
      !decide (p.2 ∈ Finset.equivBitIndices (p.1.1.getD 1 0)) :=
    comp_not (Primrec.mem_equivBitIndices.decide.to_comp.comp (comp_getD 0 hu (cK 1)) hj)
  have hlen : Computable fun p : (List ℕ × ℕ) × ℕ ↦
      (φ (icStrided 2 p.1.1 (p.1.1.length / 2) p.2)).length :=
    Computable.list_length.comp (hφ.comp ((computable_icStrided 2).comp
      ((hu.pair (Primrec.nat_div.to_comp.comp (Computable.list_length.comp hu) (cK 2))).pair
        hj)))
  exact (comp_or hb1 (comp_lt (comp_add hk (cK 2)) hlen)).of_eq fun _ ↦ rfl
private def finsetSumPred (φ : List ℕ → List ℕ) (u : List ℕ) (k _ : ℕ) : Bool :=
  decide (2 ≤ u.length) && allLt (u.getD 1 0 + 1) (finsetSumItem φ u k)
private def finsetSumExt (φ : List ℕ → List ℕ) (u : List ℕ) (k _ : ℕ) : ℕ :=
  encodeRat (ratFinsetSum (u.getD 1 0) fun j ↦
    Denumerable.ofNat ℚ (listGetNat (φ (icStrided 2 u (u.length / 2) j)) (k + 2)))

private lemma isComputableMap_padic_finsetSum {Z : Type*} {δZ : Representation Z}
    (p : ℕ) [Fact p.Prime] {g : Z × ℕ →. ℚ_[p]}
    (hg : IsComputableMap (δZ.prod Representation.natRep) (padicRep p) g) :
    IsComputableMap (δZ.prod Representation.natRep) (padicRep p)
      (fun zs : Z × ℕ ↦ ⟨∀ j ∈ Finset.equivBitIndices zs.2, (g (zs.1, j)).Dom,
        fun h ↦ (Finset.equivBitIndices zs.2).attach.sum fun j ↦
          (g (zs.1, j.1)).get (h j.1 j.2)⟩) := by
  obtain ⟨G, hG_c, hG_r⟩ := isComputableMap_iff.mp hg
  obtain ⟨φ, hφ_c, hφ_m, rfl⟩ := isType2Computable_iff.mp hG_c
  have hpred : Computable fun q : (List ℕ × ℕ) × ℕ ↦ finsetSumPred φ q.1.1 q.1.2 q.2 :=
    (comp_and (comp_le (cK 2) (Computable.list_length.comp (c1.comp c1)))
      (computable_allLt (Computable.succ.comp (comp_getD 0 (c1.comp c1) (cK 1)))
        ((computable_finsetSumItem hφ_c).comp ((c1.comp c1).pair c2)).to₂)).of_eq fun _ ↦ rfl
  have hext : Computable fun q : (List ℕ × ℕ) × ℕ ↦ finsetSumExt φ q.1.1 q.1.2 q.2 :=
    (Computable.encode.comp (computable_ratFinsetSum (comp_getD 0 (c1.comp c1) (cK 1))
      ((Computable.ofNat ℚ).comp (comp_listGet (hφ_c.comp ((computable_icStrided 2).comp
        (((c1.comp (c1.comp c1)).pair (Primrec.nat_div.to_comp.comp
          (Computable.list_length.comp (c1.comp (c1.comp c1))) (cK 2))).pair c2)))
        (comp_add (c2.comp (c1.comp c1)) (cK 2)))).to₂)).of_eq fun _ ↦ rfl
  obtain ⟨hF_c, hF_r⟩ := evalWordMachine_hitStep_ok hpred hext
  refine isComputableMap_iff.mpr ⟨_, hF_c, isRealizer_iff.mpr fun w ⟨z, sCode⟩ y hw hy ↦ ?_⟩
  obtain ⟨hz, hs⟩ := Representation.mem_prod_iff.mp hw
  rw [Representation.mem_natRep_iff, oddSubseq_apply] at hs; obtain ⟨hdom, rfl⟩ := hy
  have hterm j (hj : j ∈ Finset.equivBitIndices sCode) :
      ∃ q ∈ evalWordMachine φ (interleaveSeq (evenSubseq w) (fun _ ↦ j)),
        (g (z, j)).get (hdom j hj) ∈ padicRep p q :=
    isRealizer_iff.mp hG_r (Representation.mem_prod_iff.mpr ⟨by simp [hz],
      by simp [Representation.mem_natRep_iff]⟩) (Part.get_mem (hdom j hj))
  classical
  let qF j := if hj : j ∈ Finset.equivBitIndices sCode then (hterm j hj).choose else fun _ ↦ 0
  have hqF j (hj : j ∈ Finset.equivBitIndices sCode) :
      qF j ∈ evalWordMachine φ (interleaveSeq (evenSubseq w) (fun _ ↦ j)) ∧
        (g (z, j)).get (hdom j hj) ∈ padicRep p (qF j) := by
    dsimp only [qF]; split_ifs; exact (hterm j hj).choose_spec
  have hex k : ∃ m, finsetSumPred φ (prefixWord w (m + 1)) k m = true := by
    have hN j : ∃ Nj, j ∈ Finset.equivBitIndices sCode →
        (φ (prefixWord (interleaveSeq (evenSubseq w) (fun _ ↦ j)) (2 * Nj)))[k + 2]? =
          some (qF j (k + 2)) := by
      by_cases hj : j ∈ Finset.equivBitIndices sCode
      · obtain ⟨Nj, hNj⟩ := (hφ_m.mem_evalWordMachine_iff_exists_getElem?.mp (hqF j hj).1) (k + 2)
        exact ⟨Nj, fun _ ↦ hφ_m.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (by omega)) hNj⟩
      · exact ⟨0, fun h ↦ absurd h hj⟩
    choose NF hNF using hN; let N := max 1 ((Finset.range (sCode + 1)).sup NF)
    refine ⟨2 * N, ?_⟩; dsimp only [finsetSumPred]
    rw [length_prefixWord, getD_prefixWord w (by omega) 0, ← hs,
      Bool.and_eq_true, decide_eq_true_eq, allLt_eq_true_iff]
    refine ⟨by omega, fun j _ ↦ ?_⟩
    dsimp only [finsetSumItem]
    rw [length_prefixWord, getD_prefixWord w (by omega) 0, ← hs, show (2 * N + 1) / 2 = N by omega,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    refine (em (j ∈ Finset.equivBitIndices sCode)).elim (fun hj ↦ Or.inr ?_) Or.inl
    rw [icStrided_prefixWord 2 w fun t ht ↦ by omega]
    have hle : NF j ≤ N := (Finset.le_sup (f := NF)
      (Finset.mem_range.mpr (mem_equivBitIndices_lt_succ hj))).trans (le_max_right 1 _)
    exact (List.getElem?_eq_some_iff.mp (hφ_m.getElem?_eq_some (prefixWord_isPrefix_iff.mpr
      (by omega)) (hNF j hj))).1
  obtain ⟨q, hq_ev, hq_sp⟩ := hF_r hex
  refine ⟨q, hq_ev, mem_cauchyRep_of_approx_succ fun k ↦ ?_⟩
  obtain ⟨m, hmt, hqm⟩ := hq_sp k; dsimp only [finsetSumPred] at hmt
  rw [length_prefixWord, getD_prefixWord w (by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmt; omega) 0, ← hs,
    Bool.and_eq_true, decide_eq_true_eq, allLt_eq_true_iff] at hmt
  have hsum : (Denumerable.ofNat ℚ (q k) : ℚ_[p]) =
      ∑ j ∈ Finset.equivBitIndices sCode, (Denumerable.ofNat ℚ (qF j (k + 2)) : ℚ_[p]) := by
    rw [hqm]; dsimp only [finsetSumExt]
    rw [getD_prefixWord w (by omega) 0, ← hs, ofNat_encodeRat, ratFinsetSum_eq_sum, Rat.cast_sum,
      length_prefixWord]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := hmt.2 j (mem_equivBitIndices_lt_succ hj)
    dsimp only [finsetSumItem] at hj'
    rw [getD_prefixWord w (by omega) 0, ← hs, length_prefixWord, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at hj'
    rw [icStrided_prefixWord 2 w fun t ht ↦ by omega] at hj' ⊢
    rw [listGetNat_eq_of_mem_evalWordMachine hφ_m
      (show qF j ∈ evalWordMachine φ (interleaveSeq (fun i ↦ w (2 * i)) fun _ ↦ j) from
        (hqF j hj).1) (hj'.elim (fun h ↦ False.elim (h hj)) id)]
  rw [padicComputableMetricSpace_denseSeq, hsum, dist_eq_norm, ← Finset.sum_attach
    (Finset.equivBitIndices sCode) (fun j ↦ (Denumerable.ofNat ℚ (qF j (k + 2)) : ℚ_[p])),
    ← Finset.sum_sub_distrib]
  by_cases hSne : (Finset.equivBitIndices sCode).Nonempty
  · obtain ⟨j₀, hj₀⟩ := hSne
    obtain ⟨j, _, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      ⟨⟨j₀, hj₀⟩, Finset.mem_attach _ _⟩ fun j ↦
        (g (z, j.1)).get (hdom j.1 j.2) - (Denumerable.ofNat ℚ (qF j.1 (k + 2)) : ℚ_[p])
    have hd := (padicComputableMetricSpace p).dist_denseSeq_le_of_mem_cauchyRep
      (hqF j.1 j.2).2 (k + 2)
    rw [dist_comm, dist_eq_norm, padicComputableMetricSpace_denseSeq] at hd
    exact (hj.trans hd).trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by omega))
  · have hmt0 := Finset.not_nonempty_iff_eq_empty.mp hSne
    have hsum0 : (∑ j ∈ (Finset.equivBitIndices sCode).attach, ((g (z, j.1)).get (hdom j.1 j.2) -
        (Denumerable.ofNat ℚ (qF j.1 (k + 2)) : ℚ_[p]))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ False.elim (Finset.notMem_empty j.1 (hmt0 ▸ j.2))
    rw [hsum0, norm_zero]; exact zpow_pos (by norm_num) _

end HelpersAndBuildingBlocks

/-! ### Retraction Operator `nonarchimedeanRetractOp` (L2677–2699) -/

section NonarchimedeanRetractProblem

/-- Input tuple `(A, D, f, h)` for `nonarchimedeanRetractOp` (Theorem 2, L2678–2680). -/
abbrev NonarchRetractTuple {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] :=
  ClosedSets X × DugundjiSys X × (ℕ → RelCont M.cauchyRep (padicRep p) IsOpen) ×
    RelCont M.cauchyRep (padicRep p) IsClosed

/-- Image `h(A) ⊆ ℚ_[p]` of the partial map `h` on `A`. -/
def NonarchRetractTuple.hImg {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {p : ℕ} [Fact p.Prime] (z : NonarchRetractTuple M p) : Set ℚ_[p] :=
  {c : ℚ_[p] | ∃ x ∈ z.1.1, c ∈ z.2.2.2.1 x}
/-- Definitional equality for `NonarchRetractTuple.hImg`. -/
theorem NonarchRetractTuple.hImg_def {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {p : ℕ} [Fact p.Prime] (z : NonarchRetractTuple M p) :
    z.hImg = {c : ℚ_[p] | ∃ x ∈ z.1.1, c ∈ z.2.2.2.1 x} := by rfl
/-- Membership characterization for `NonarchRetractTuple.hImg`. -/
@[simp] theorem NonarchRetractTuple.mem_hImg_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {p : ℕ} [Fact p.Prime] {z : NonarchRetractTuple M p}
    {c : ℚ_[p]} : c ∈ z.hImg ↔ ∃ x ∈ z.1.1, c ∈ z.2.2.2.1 x := Iff.rfl

/-- Domain condition `z ∈ dom θ` of Theorem 2 (L2684–2691). -/
structure IsNonarchRetractInput {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] (z : NonarchRetractTuple M p) : Prop where
  /-- `A` is nonempty. -/ nonempty_A : z.1.1.Nonempty
  /-- `A ≠ X`. -/ ne_univ_A : z.1.1 ≠ Set.univ
  /-- The Dugundji system projects to `A`: `π((V_i), (y_i)) = A`. -/
  proj_eq : (dugundjiProj z.2.1).1 = z.1
  /-- `(f_i)` is a `p`-adic partition of unity subordinate to `(V_i)`. -/
  isPOU : IsNonarchimedeanPOU M p z.2.1.1.1 z.2.2.1
  /-- Domain of `h` equals `A`. -/ dom_h_eq : z.2.2.2.1.Dom = z.1.1
  /-- `h(A)` is ultrametrically convex in `ℚ_[p]`. -/ convex_range : IsUltrametricallyConvex z.hImg
  /-- `h` restricts to a homeomorphism `A ≃ₜ h(A)`. -/
  isHomeomorph_h : ∃ hHom : z.1.1 ≃ₜ z.hImg, ∀ x : z.1.1, (hHom x).1 ∈ z.2.2.2.1 x.1
/-- Definitional equality for `IsNonarchRetractInput`. -/
theorem isNonarchRetractInput_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] (z : NonarchRetractTuple M p) : IsNonarchRetractInput M p z =
      (z.1.1.Nonempty ∧ z.1.1 ≠ Set.univ ∧ (dugundjiProj z.2.1).1 = z.1 ∧
        IsNonarchimedeanPOU M p z.2.1.1.1 z.2.2.1 ∧ z.2.2.2.1.Dom = z.1.1 ∧
        IsUltrametricallyConvex z.hImg ∧
        ∃ hHom : z.1.1 ≃ₜ z.hImg, ∀ x : z.1.1, (hHom x).1 ∈ z.2.2.2.1 x.1) :=
  propext ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩
/-- Unfolding equivalence for `IsNonarchRetractInput`. -/
@[simp] theorem isNonarchRetractInput_iff {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {p : ℕ} [Fact p.Prime] {z : NonarchRetractTuple M p} : IsNonarchRetractInput M p z ↔
      z.1.1.Nonempty ∧ z.1.1 ≠ Set.univ ∧ (dugundjiProj z.2.1).1 = z.1 ∧
      IsNonarchimedeanPOU M p z.2.1.1.1 z.2.2.1 ∧ z.2.2.2.1.Dom = z.1.1 ∧
      IsUltrametricallyConvex z.hImg ∧
      ∃ hHom : z.1.1 ≃ₜ z.hImg, ∀ x : z.1.1, (hHom x).1 ∈ z.2.2.2.1 x.1 := by
  rw [isNonarchRetractInput_def]

/-- Input domain `Z := dom θ` for Theorem 2. -/
abbrev NonarchRetractInput {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] := {z : NonarchRetractTuple M p // IsNonarchRetractInput M p z}
/-- Underlying set `A` equals `(⋃ i, V_i)ᶜ`. -/
theorem NonarchRetractInput.A_eq_compl {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {p : ℕ} [Fact p.Prime] (z : NonarchRetractInput M p) :
    z.1.1.1 = (⋃ i, (z.1.2.1.1.1 i).1)ᶜ := by rw [← z.2.proj_eq, dugundjiProj_val_val]
/-- Each Dugundji witness point `y_j` belongs to `dom h`. -/
theorem NonarchRetractInput.mem_dom_h {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {p : ℕ} [Fact p.Prime] (z : NonarchRetractInput M p) (j : ℕ) :
    z.1.2.1.1.2 j ∈ z.1.2.2.2.1.Dom := by
  rw [z.2.dom_h_eq, z.A_eq_compl]; exact z.1.2.1.2.mem_A j

/-- Representation `δ := [δ_range ⊓ δ_dist^>, δ_3, [δ_X → δ_K]_{Σ⁰₁}^ω, [δ_X → δ_K]_{Π⁰₁}]`. -/
noncomputable def nonarchRetractTupleRep {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] : Representation (NonarchRetractTuple M p) :=
  M.rangeDistRep.prod (M.dugundjiSysRep.prod
    ((relContRep M.cauchyRep (padicRep p) (openSetRep M.stdBallNum)).seqRep.prod
      (relContRep M.cauchyRep (padicRep p) (closedSetRep M.stdBallNum))))
/-- Definitional equality for `nonarchRetractTupleRep`. -/
theorem nonarchRetractTupleRep_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] :
    nonarchRetractTupleRep M p = M.rangeDistRep.prod (M.dugundjiSysRep.prod
      ((relContRep M.cauchyRep (padicRep p) (openSetRep M.stdBallNum)).seqRep.prod
        (relContRep M.cauchyRep (padicRep p) (closedSetRep M.stdBallNum)))) := by rfl
/-- Membership characterization for `nonarchRetractTupleRep`. -/
@[simp] theorem mem_nonarchRetractTupleRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {p : ℕ} [Fact p.Prime] {w : ℕ → ℕ}
    {z : NonarchRetractTuple M p} :
    z ∈ nonarchRetractTupleRep M p w ↔ z.1 ∈ M.rangeDistRep (evenSubseq w) ∧
      z.2.1 ∈ M.dugundjiSysRep (evenSubseq (oddSubseq w)) ∧
      z.2.2.1 ∈ (relContRep M.cauchyRep (padicRep p) (openSetRep M.stdBallNum)).seqRep
        (evenSubseq (oddSubseq (oddSubseq w))) ∧
      z.2.2.2 ∈ relContRep M.cauchyRep (padicRep p) (closedSetRep M.stdBallNum)
        (oddSubseq (oddSubseq (oddSubseq w))) := by
  simp [nonarchRetractTupleRep, Representation.mem_prod_iff]

/-- Restriction `δ|^Z` of `nonarchRetractTupleRep` to `NonarchRetractInput M p`. -/
noncomputable def nonarchRetractInputRep {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] : Representation (NonarchRetractInput M p) :=
  (nonarchRetractTupleRep M p).subtype (IsNonarchRetractInput M p)
/-- Definitional equality for `nonarchRetractInputRep`. -/
theorem nonarchRetractInputRep_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] : nonarchRetractInputRep M p =
      (nonarchRetractTupleRep M p).subtype (IsNonarchRetractInput M p) := by rfl
/-- Membership characterization for `nonarchRetractInputRep`. -/
@[simp] theorem mem_nonarchRetractInputRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {p : ℕ} [Fact p.Prime] {w : ℕ → ℕ}
    {z : NonarchRetractInput M p} :
    z ∈ nonarchRetractInputRep M p w ↔ z.1 ∈ nonarchRetractTupleRep M p w :=
  Representation.mem_subtype_iff

/-- Transferred homeomorphism `((⋃ i, (V_i))ᶜ : Set X) ≃ₜ z.1.hImg`. -/
noncomputable def retractHomeo {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {p : ℕ} [Fact p.Prime] (z : NonarchRetractInput M p) :
    ((⋃ i, (z.1.2.1.1.1 i).1)ᶜ : Set X) ≃ₜ z.1.hImg :=
  (Homeomorph.setCongr z.A_eq_compl.symm).trans z.2.isHomeomorph_h.choose
private lemma retractHomeo_apply {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {p : ℕ} [Fact p.Prime] (z : NonarchRetractInput M p) {x : X}
    (hx : x ∈ (⋃ i, (z.1.2.1.1.1 i).1)ᶜ) : (retractHomeo z ⟨x, hx⟩).1 ∈ z.1.2.2.2.1 x :=
  z.2.isHomeomorph_h.choose_spec ⟨x, z.A_eq_compl.symm ▸ hx⟩

/-- Underlying `X → ℚ_[p]` map `h ∘ r` for `nonarchimedeanRetractFun`. -/
noncomputable def retractMap {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] (z : NonarchRetractInput M p) (x : X) : ℚ_[p] :=
  (retractHomeo z ⟨nonarchimedeanRetract M p z.1.2.1.2 z.2.isPOU z.2.convex_range
    (retractHomeo z) x, nonarchimedeanRetract_mem M p z.1.2.1.2 z.2.isPOU z.2.convex_range
    (retractHomeo z) x⟩).1

/-- Output function `θ(A, D, f, h) := h ∘ r` in `TotCont M.cauchyRep (padicRep p)`. -/
noncomputable def nonarchimedeanRetractFun {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ) [Fact p.Prime] (z : NonarchRetractInput M p) :
    TotCont M.cauchyRep (padicRep p) :=
  TotCont.ofTotal (retractMap M p z) (isContinuousMap_of_continuous_cauchyRep M
    (padicComputableMetricSpace p) (continuous_subtype_val.comp ((retractHomeo z).continuous.comp
    ((continuous_nonarchimedeanRetract M p z.1.2.1.2 z.2.isPOU z.2.convex_range
      (retractHomeo z)).subtype_mk _))))
/-- Definitional equality for `nonarchimedeanRetractFun`. -/
theorem nonarchimedeanRetractFun_def {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ) [Fact p.Prime] (z : NonarchRetractInput M p) :
    (nonarchimedeanRetractFun M p z).apply = retractMap M p z :=
  funext fun x ↦ TotCont.apply_ofTotal _ _ x
/-- On `x ∈ A`, `θ(z)(x)` agrees with `h(x)`. -/
theorem nonarchimedeanRetractFun_apply_of_mem {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {p : ℕ} [Fact p.Prime] {z : NonarchRetractInput M p}
    {x : X} (hx : x ∈ z.1.1.1) :
    (nonarchimedeanRetractFun M p z).apply x ∈ z.1.2.2.2.1 x := by
  have hxD : x ∈ (⋃ i, (z.1.2.1.1.1 i).1)ᶜ := z.A_eq_compl ▸ hx
  rw [nonarchimedeanRetractFun_def, retractMap]
  simpa [nonarchimedeanRetract_of_mem M p z.1.2.1.2 z.2.isPOU z.2.convex_range
    (retractHomeo z) hxD] using retractHomeo_apply z hxD
/-- On `x ∉ A`, `θ(z)(x)` equals `∑ i ∈ S, f_i(x) * h(y_i)` for any `S ⊇ {i | x ∈ V_i}`. -/
theorem nonarchimedeanRetractFun_apply_of_notMem {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {p : ℕ} [Fact p.Prime] {z : NonarchRetractInput M p}
    {x : X} (hx : x ∉ z.1.1.1) {S : Finset ℕ} (hS : ∀ i : ℕ, x ∈ (z.1.2.1.1.1 i).1 → i ∈ S) :
    (nonarchimedeanRetractFun M p z).apply x = ∑ i ∈ S,
      ((z.1.2.2.1 i).1 x).get (z.2.isPOU.mem_dom i (z.1.2.1.2.iUnion_eq_compl.symm ▸
        z.A_eq_compl ▸ hx)) * (z.1.2.2.2.1 (z.1.2.1.1.2 i)).get (z.mem_dom_h i) := by
  have hxD : x ∉ (⋃ i, (z.1.2.1.1.1 i).1)ᶜ := z.A_eq_compl ▸ hx
  have hxU : x ∈ ⋃ i, (z.1.2.1.1.1 i).1 := z.1.2.1.2.iUnion_eq_compl.symm ▸ hxD
  let sumVal := ∑ i ∈ S, ((z.1.2.2.1 i).1 x).get (z.2.isPOU.mem_dom i hxU) *
    ((retractHomeo z ⟨z.1.2.1.1.2 i, z.1.2.1.2.mem_A i⟩).1)
  have hmem : sumVal ∈ z.1.hImg := z.2.convex_range.finset_sum_mem S _ _
    (fun i _ ↦ (retractHomeo z _).2) (fun i _ ↦ z.2.isPOU.norm_le_one i x _)
    (z.2.isPOU.sum_eq_one x hxU S hS)
  rw [nonarchimedeanRetractFun_def, retractMap, show (⟨nonarchimedeanRetract M p z.1.2.1.2
      z.2.isPOU z.2.convex_range (retractHomeo z) x, _⟩ : ((⋃ i, (z.1.2.1.1.1 i).1)ᶜ : Set X)) =
      (retractHomeo z).symm ⟨sumVal, hmem⟩ from Subtype.ext (nonarchimedeanRetract_eq_of_notMem M p
      z.1.2.1.2 z.2.isPOU z.2.convex_range (retractHomeo z) hxD hS hmem),
    (retractHomeo z).apply_symm_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (Part.mem_unique
    (retractHomeo_apply z (z.1.2.1.2.mem_A i)) (Part.get_mem (z.mem_dom_h i)))
/-- Engelking ultrametric bound for `nonarchimedeanRetractFun`: for `x ∉ A` and `c : ℚ_[p]`,
some `i` with `x ∈ V_i` has `dist (θ(z)(x)) c ≤ dist (h(y_i)) c`. -/
theorem exists_index_dist_retractFun_le {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {p : ℕ} [Fact p.Prime] {z : NonarchRetractInput M p}
    {x : X} (hx : x ∉ z.1.1.1) (c : ℚ_[p]) :
    ∃ i : ℕ, x ∈ (z.1.2.1.1.1 i).1 ∧
      dist ((nonarchimedeanRetractFun M p z).apply x) c ≤
        dist ((z.1.2.2.2.1 (z.1.2.1.1.2 i)).get (z.mem_dom_h i)) c := by
  have hxD : x ∉ (⋃ i, (z.1.2.1.1.1 i).1)ᶜ := z.A_eq_compl ▸ hx
  obtain ⟨i, hxi, hle⟩ := exists_index_dist_hHom_retract_le M p z.1.2.1.2 z.2.isPOU
    z.2.convex_range (retractHomeo z) hxD c
  refine ⟨i, hxi, ?_⟩
  have heq : (retractHomeo z ⟨z.1.2.1.1.2 i, z.1.2.1.2.mem_A i⟩).1 =
      (z.1.2.2.2.1 (z.1.2.1.1.2 i)).get (z.mem_dom_h i) :=
    Part.mem_unique (retractHomeo_apply z (z.1.2.1.2.mem_A i)) (Part.get_mem (z.mem_dom_h i))
  rwa [nonarchimedeanRetractFun_def, retractMap, ← heq]

/-- Generalized nonarchimedean retraction problem `θ` of Theorem 2 (L2678–2691). -/
noncomputable def nonarchimedeanRetractOp {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ) [Fact p.Prime] :
    Problem (NonarchRetractInput M p) (TotCont M.cauchyRep (padicRep p)) :=
  Problem.ofFun (nonarchRetractInputRep M p) (totContRep M.cauchyRep (padicRep p))
    (nonarchimedeanRetractFun M p)
/-- Definitional equality for `nonarchimedeanRetractOp`. -/
theorem nonarchimedeanRetractOp_def {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ) [Fact p.Prime] :
    nonarchimedeanRetractOp M p = Problem.ofFun (nonarchRetractInputRep M p)
      (totContRep M.cauchyRep (padicRep p)) (nonarchimedeanRetractFun M p) := by rfl
/-- Input representation of `nonarchimedeanRetractOp`. -/
@[simp] theorem nonarchimedeanRetractOp_ρX {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ) [Fact p.Prime] :
    (nonarchimedeanRetractOp M p).ρX = nonarchRetractInputRep M p := by rfl
/-- Output representation of `nonarchimedeanRetractOp`. -/
@[simp] theorem nonarchimedeanRetractOp_ρY {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ) [Fact p.Prime] :
    (nonarchimedeanRetractOp M p).ρY = totContRep M.cauchyRep (padicRep p) := by rfl
/-- Solution membership characterization for `nonarchimedeanRetractOp`. -/
@[simp] theorem mem_nonarchimedeanRetractOp_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {p : ℕ} [Fact p.Prime] {z : NonarchRetractInput M p}
    {g : TotCont M.cauchyRep (padicRep p)} :
    g ∈ (nonarchimedeanRetractOp M p).toMultifunction z ↔ g = nonarchimedeanRetractFun M p z := by
  rw [nonarchimedeanRetractOp_def, Problem.ofFun_def, Multifunction.ofFun_def]; rfl
/-- Domain characterization for `nonarchimedeanRetractOp`. -/
theorem nonarchimedeanRetractOp_dom {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ) [Fact p.Prime] :
    (nonarchimedeanRetractOp M p).dom = Set.univ := by
  rw [nonarchimedeanRetractOp_def, Problem.ofFun_dom]

end NonarchimedeanRetractProblem

/-! ### Proof of Theorem 2 (L2723–2912) -/

section RetractPreimageAndMain

/-- Membership in `A` implies membership in `dom h`. -/
theorem NonarchRetractInput.dom_h {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {p : ℕ} [Fact p.Prime] (z : NonarchRetractInput M p) {x : X} (hx : x ∈ z.1.1.1) :
    (z.1.2.2.2.1 x).Dom := show x ∈ z.1.2.2.2.1.Dom from z.2.dom_h_eq ▸ hx

private lemma exists_realizer_cauchyPreimg {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ) [Fact p.Prime] {Z : Set X → Prop}
    (δZ : Representation {S : Set X // Z S}) :
    ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧
      ∀ ⦃w : ℕ → ℕ⦄ ⦃f : RelCont M.cauchyRep (padicRep p) Z⦄ ⦃U : OpenSets ℚ_[p]⦄,
        f ∈ relContRep M.cauchyRep (padicRep p) δZ (evenSubseq w) →
        U ∈ openSetRep (padicComputableMetricSpace p).stdBallNum (oddSubseq w) →
        ∃ q ∈ F w, openSetOfName M.stdBallNum q ∩ f.1.Dom =
          {x : X | ∃ y ∈ f.1 x, y ∈ U.1} := by
  have hX := repLe_iff.mpr
    (Representation.computablyEquiv_iff.mp M.computablyEquiv_cauchyRep_stdUnpaddedRep).2
  have hY := repLe_iff.mpr (Representation.computablyEquiv_iff.mp
    (padicComputableMetricSpace p).computablyEquiv_cauchyRep_stdUnpaddedRep).1
  obtain ⟨Fm, hm_c, hm_r⟩ := isComputableMap_iff.mp (isComputableMap_relCont_mono δZ hX hY)
  obtain ⟨Fp, hp_c, hp_r⟩ := isComputableProblem_iff.mp (isComputableProblem_preimgProblem
    M.stdBallNum (padicComputableMetricSpace p).stdBallNum M.isCERel_stdBallFormalIncl
    M.isFormalInclusion_stdBall M.formalInclAx3_stdBall
    (padicComputableMetricSpace p).isCERel_stdBallFormalIncl
    (padicComputableMetricSpace p).isFormalInclusion_stdBall
    (padicComputableMetricSpace p).formalInclAx3_stdBall.ax1 δZ)
  refine ⟨fun w ↦ (Fm (evenSubseq w)).bind fun wm ↦ Fp (interleaveSeq wm (oddSubseq w)),
    (by simpa only [Part.bind_some] using
      t2_bindPair (t2_compFn hm_c (t2_e .id)) (t2_o .id) hp_c), fun w f U hf hU ↦ ?_⟩
  obtain ⟨wm, hwm, hfm⟩ := isRealizer_lift_iff.mp hm_r hf
  let f' := RelCont.mono hX hY f
  obtain ⟨V, hVo, hVeq⟩ := isOpen_induced_iff.mp (U.2.preimage f.continuous_dom)
  have hdom : (f', U) ∈ (preimgProblem M.stdBallNum (padicComputableMetricSpace p).stdBallNum
      δZ).dom := by
    rw [preimgProblem_def]; refine ⟨⟨V, hVo⟩, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, f', RelCont.mono_val]; constructor
    · rintro ⟨hxV, hxd⟩; exact ⟨_, Part.get_mem hxd, (Set.ext_iff.mp hVeq ⟨x, hxd⟩).mp hxV⟩
    · rintro ⟨y, hy, hyU⟩; have hxD := (PFun.mem_dom _ _).mpr ⟨y, hy⟩
      exact ⟨(Set.ext_iff.mp hVeq ⟨x, hxD⟩).mpr (by
        simpa [Part.mem_unique hy (Part.get_mem hxD)] using hyU), hxD⟩
  have hprod : (f', U) ∈ (preimgProblem M.stdBallNum (padicComputableMetricSpace p).stdBallNum
      δZ).ρX (interleaveSeq wm (oddSubseq w)) := by
    rw [preimgProblem_def, Representation.mem_prod_iff, evenSubseq_interleaveSeq,
      oddSubseq_interleaveSeq]; exact ⟨hfm, hU⟩
  obtain ⟨q, hq, Vout, hVq, hVout⟩ := Problem.isPartialRealizer_iff.mp hp_r hprod hdom
  rw [preimgProblem_def] at hVq hVout; change Vout.1 ∩ f'.1.Dom = _ at hVout
  refine ⟨q, Part.mem_bind_iff.mpr ⟨wm, hwm, hq⟩, ?_⟩
  rw [← mem_openSetRep_iff.mp hVq]; simpa only [f', RelCont.mono_val] using hVout

private noncomputable def sumEvalTerm {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] (zxj : (NonarchRetractInput M p × X) × ℕ) : Part ℚ_[p] :=
  ((zxj.1.1.1.2.2.1 zxj.2).1 zxj.1.2).bind fun a ↦
    (zxj.1.1.1.2.2.2.1 (zxj.1.1.1.2.1.1.2 zxj.2)).map fun b ↦ a * b

private lemma isComputableMap_sumEvalFun {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ) [Fact p.Prime] :
    IsComputableMap (((nonarchRetractInputRep M p).prod Representation.natRep).prod M.cauchyRep)
      (padicRep p) (fun zsx : (NonarchRetractInput M p × ℕ) × X ↦
        ⟨∀ j ∈ Finset.equivBitIndices zsx.1.2, (sumEvalTerm M p ((zsx.1.1, zsx.2), j)).Dom,
          fun h ↦ (Finset.equivBitIndices zsx.1.2).attach.sum fun j ↦
            (sumEvalTerm M p ((zsx.1.1, zsx.2), j.1)).get (h j.1 j.2)⟩) := by
  let δI := nonarchRetractInputRep M p; let δIX := δI.prod M.cauchyRep
  have hPF : IsComputableMap δI
      (relContRep M.cauchyRep (padicRep p) (openSetRep M.stdBallNum)).seqRep (·.1.2.2.1) :=
    isComputableMap_iff.mpr ⟨_, t2_e (t2_o (t2_o .id)), isRealizer_lift_iff.mpr fun _ _ hw ↦
      ⟨_, Part.mem_some _, (mem_nonarchRetractTupleRep_iff.mp
        (mem_nonarchRetractInputRep_iff.mp hw)).2.2.1⟩⟩
  have hPY : IsComputableMap δI M.cauchyRep.seqRep (·.1.2.1.1.2) :=
    isComputableMap_iff.mpr ⟨_, t2_o (t2_e (t2_o .id)), isRealizer_lift_iff.mpr fun _ _ hw ↦
      ⟨_, Part.mem_some _, (M.mem_dugundjiSysRep_iff.mp (mem_nonarchRetractTupleRep_iff.mp
        (mem_nonarchRetractInputRep_iff.mp hw)).2.1).2⟩⟩
  have hPH : IsComputableMap δI (relContRep M.cauchyRep (padicRep p) (closedSetRep M.stdBallNum))
      (·.1.2.2.2) :=
    isComputableMap_iff.mpr ⟨_, t2_o (t2_o (t2_o .id)), isRealizer_lift_iff.mpr fun _ _ hw ↦
      ⟨_, Part.mem_some _, (mem_nonarchRetractTupleRep_iff.mp
        (mem_nonarchRetractInputRep_iff.mp hw)).2.2.2⟩⟩
  have hZ : IsComputableMap (δIX.prod Representation.natRep) δI (·.1.1) :=
    (isComputableMap_fst δI M.cauchyRep).comp_total (isComputableMap_fst δIX Representation.natRep)
  have h1 := (isComputableMap_relContEval M.cauchyRep (padicRep p) (openSetRep M.stdBallNum)).comp
    (((isComputableMap_seqRep_apply _).comp_total ((hPF.comp_total hZ).prodMk_total
      (isComputableMap_snd δIX Representation.natRep))).prodMk_total
      ((isComputableMap_snd δI M.cauchyRep).comp_total
        (isComputableMap_fst δIX Representation.natRep)))
  have h2 := (isComputableMap_relContEval M.cauchyRep (padicRep p)
    (closedSetRep M.stdBallNum)).comp
    ((hPH.comp_total hZ).prodMk_total ((isComputableMap_seqRep_apply M.cauchyRep).comp_total
      ((hPY.comp_total hZ).prodMk_total (isComputableMap_snd δIX Representation.natRep))))
  have hg : IsComputableMap (δIX.prod Representation.natRep) (padicRep p)
      (sumEvalTerm M p : (NonarchRetractInput M p × X) × ℕ →. ℚ_[p]) := by
    refine isComputableMap_of_eq (IsComputableMap.comp (f := PFun.prodLift _ _)
      (isComputableMap_padic_mul p) (h1.prodLift h2)) fun zxj ↦ Part.ext_iff.mpr fun v ↦ ?_
    rw [PFun.comp_apply]; erw [Part.mem_bind_iff]
    simp only [PFun.mem_prodLift, PFun.coe_val, Part.mem_some_iff]
    erw [PFun.comp_apply, PFun.comp_apply, Part.bind_some, Part.bind_some]
    simp only [relContEval_def, sumEvalTerm, Part.mem_bind_iff, Part.mem_map_iff]
    exact ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, he⟩ ↦ ⟨a, ha, b, hb, he.symm⟩,
      fun ⟨a, ha, b, hb, he⟩ ↦ ⟨(a, b), ⟨ha, hb⟩, he.symm⟩⟩
  have hSwap : IsComputableMap (δI.prod Representation.natRep |>.prod M.cauchyRep)
      (δIX.prod Representation.natRep)
      ((fun zsx : (NonarchRetractInput M p × ℕ) × X ↦ ((zsx.1.1, zsx.2), zsx.1.2)) :
        (NonarchRetractInput M p × ℕ) × X →. (NonarchRetractInput M p × X) × ℕ) :=
    (((isComputableMap_fst δI Representation.natRep).comp_total
        (isComputableMap_fst (δI.prod Representation.natRep) M.cauchyRep)).prodMk_total
      (isComputableMap_snd (δI.prod Representation.natRep) M.cauchyRep)).prodMk_total
      ((isComputableMap_snd δI Representation.natRep).comp_total
        (isComputableMap_fst (δI.prod Representation.natRep) M.cauchyRep))
  exact isComputableMap_of_eq ((isComputableMap_padic_finsetSum p hg).comp hSwap) fun zsx ↦
    Part.bind_some _ _

private lemma sumEvalRel_sub {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {p : ℕ} [Fact p.Prime] (zs : NonarchRetractInput M p × ℕ) {x : X} {y : ℚ_[p]}
    (hy : y ∈ (⟨x ∈ ⋃ i, (zs.1.1.2.1.1.1 i).1, fun hx ↦
      ∑ j ∈ Finset.equivBitIndices zs.2, ((zs.1.1.2.2.1 j).1 x).get (zs.1.2.isPOU.mem_dom j hx) *
        (zs.1.1.2.2.2.1 (zs.1.1.2.1.1.2 j)).get (zs.1.mem_dom_h j)⟩ : Part ℚ_[p])) :
    y ∈ (⟨∀ j ∈ Finset.equivBitIndices zs.2, (sumEvalTerm M p ((zs.1, x), j)).Dom,
      fun h ↦ (Finset.equivBitIndices zs.2).attach.sum fun j ↦
        (sumEvalTerm M p ((zs.1, x), j.1)).get (h j.1 j.2)⟩ : Part ℚ_[p]) := by
  obtain ⟨hx, rfl⟩ := hy
  have hd : ∀ j ∈ Finset.equivBitIndices zs.2, (sumEvalTerm M p ((zs.1, x), j)).Dom :=
    fun j _ ↦ Part.dom_iff_mem.mpr ⟨_, Part.mem_bind_iff.mpr ⟨_, Part.get_mem
      (zs.1.2.isPOU.mem_dom j hx), (Part.mem_map_iff _).mpr
      ⟨_, Part.get_mem (zs.1.mem_dom_h j), rfl⟩⟩⟩
  refine ⟨hd, ?_⟩; dsimp only
  rw [← Finset.sum_attach (Finset.equivBitIndices zs.2) (fun j ↦
    ((zs.1.1.2.2.1 j).1 x).get (zs.1.2.isPOU.mem_dom j hx) *
      (zs.1.1.2.2.2.1 (zs.1.1.2.1.1.2 j)).get (zs.1.mem_dom_h j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := Part.get_mem (hd j.1 j.2)
  simp only [sumEvalTerm, Part.mem_bind_iff, Part.mem_map_iff] at hj
  obtain ⟨a, ha, b, hb, hab⟩ := hj; dsimp only [sumEvalTerm]
  rw [← hab, Part.mem_unique ha (Part.get_mem (zs.1.2.isPOU.mem_dom j.1 hx)),
    Part.mem_unique hb (Part.get_mem (zs.1.mem_dom_h j.1))]

/-- Partial finite-sum map `g_k(x) = ∑_{j ∈ S} f_j(x) * h(y_j)` on `⋃ i, V_i` (L2769–2770). -/
noncomputable def sumEvalRel {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] (zs : NonarchRetractInput M p × ℕ) :
    RelCont M.cauchyRep (padicRep p) IsOpen :=
  have hc := isContinuousMap_slice_of_prod (isComputableMap_sumEvalFun M p) zs
  ⟨fun x ↦ ⟨x ∈ ⋃ i, (zs.1.1.2.1.1.1 i).1, fun hx ↦
    ∑ j ∈ Finset.equivBitIndices zs.2, ((zs.1.1.2.2.1 j).1 x).get (zs.1.2.isPOU.mem_dom j hx) *
      (zs.1.1.2.2.2.1 (zs.1.1.2.1.1.2 j)).get (zs.1.mem_dom_h j)⟩,
    by obtain ⟨F, hFc, hFr⟩ := isContinuousMap_iff.mp hc
       exact isContinuousMap_iff.mpr ⟨F, hFc, isRealizer_iff.mpr fun _ _ _ hx hy ↦
         isRealizer_iff.mp hFr hx (sumEvalRel_sub zs hy)⟩,
    isOpen_iUnion fun i ↦ (zs.1.1.2.1.1.1 i).2⟩

/-- Pointwise evaluation characterization of `sumEvalRel`. -/
@[simp] theorem mem_sumEvalRel_iff {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {p : ℕ} [Fact p.Prime] {zs : NonarchRetractInput M p × ℕ} {x : X} {y : ℚ_[p]} :
    y ∈ (sumEvalRel M p zs).1 x ↔ ∃ hx : x ∈ ⋃ i, (zs.1.1.2.1.1.1 i).1,
      ∑ j ∈ Finset.equivBitIndices zs.2,
        ((zs.1.1.2.2.1 j).1 x).get (zs.1.2.isPOU.mem_dom j hx) *
          (zs.1.1.2.2.2.1 (zs.1.1.2.1.1.2 j)).get (zs.1.mem_dom_h j) = y := Iff.rfl

private lemma isComputableMap_sumEvalRel {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime] :
    IsComputableMap ((nonarchRetractInputRep M p).prod Representation.natRep)
      (relContRep M.cauchyRep (padicRep p) (openSetRep M.stdBallNum))
      (sumEvalRel M p :
        NonarchRetractInput M p × ℕ →. RelCont M.cauchyRep (padicRep p) IsOpen) := by
  have hdom_c : IsType2Computable (fun w ↦ Part.some (fun i ↦ w (64 * i + 18))) :=
    isType2Computable_of_prefixRead (comp_add (comp_mul (cK 64) .id) (cK 19))
      (comp_getD 0 c1 (comp_add (comp_mul (cK 64) c2) (cK 18))).to₂
      fun p i ↦ by rw [getD_prefixWord p (by dsimp; omega) 0]
  obtain ⟨S, hS_c, hS_r⟩ := exists_s_smn_of_prod (isComputableMap_sumEvalFun M p)
  refine isComputableMap_iff.mpr ⟨_, isType2Computable_interleave hS_c hdom_c,
    isRealizer_lift_iff.mpr fun w zs hw ↦ ⟨_, Part.mem_some _, mem_relContRep_iff.mpr ?_⟩⟩
  rw [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
  refine ⟨isRealizer_iff.mpr fun _ _ _ hx hy ↦
    isRealizer_iff.mp (hS_r hw) hx (sumEvalRel_sub zs hy), ?_⟩
  obtain ⟨hz, -⟩ := Representation.mem_prod_iff.mp hw
  have hD := (M.mem_dugundjiSysRep_iff.mp
    (mem_nonarchRetractTupleRep_iff.mp (mem_nonarchRetractInputRep_iff.mp hz)).2.1).1
  rw [mem_lfRep2_iff] at hD; refine mem_openSetRep_iff.mpr ?_
  change (⋃ i, (zs.1.1.2.1.1.1 i).1) = openSetOfName M.stdBallNum _
  rw [hD.2.1, openSetOfName_def]; ext x; simp only [Set.mem_iUnion]
  refine exists_congr fun i ↦ ?_
  have hidx : evenSubseq (oddSubseq (evenSubseq (evenSubseq (oddSubseq (evenSubseq w))))) i =
      w (64 * i + 18) := by
    simp only [evenSubseq_apply, oddSubseq_apply]; exact congrArg w (by omega)
  rw [hidx]; cases w (64 * i + 18) with
  | zero => rw [BasisNumbering.shift_zero, shiftNum_zero]
  | succ a => rw [BasisNumbering.shift_succ, shiftNum_succ]

/-- Correctness specification for the four auxiliary prefix-monotone word machines
`(φ_VG, φ_hzn, φ_VH, φ_I)` used in the proof of Theorem 2 (L2754–2809). -/
def FourMachinesOk {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime]
    (hK : ∀ (x : X) (N : ℕ), IsCompact (Metric.closedBall x ((2 : ℝ) ^ (-(N : ℤ)))))
    (φ_VG φ_hzn φ_VH φ_I : List ℕ → List ℕ) (z : NonarchRetractInput M p)
    (U : OpenSets ℚ_[p]) (w_z q_U : ℕ → ℕ) : Prop :=
  (∀ k : ℕ, ∃ q_VG ∈ evalWordMachine φ_VG (interleaveSeq (interleaveSeq w_z q_U) (fun _ ↦ k)),
    openSetOfName M.stdBallNum q_VG ∩ (⋃ i, (z.1.2.1.1.1 i).1) =
      {x : X | ∃ y ∈ (sumEvalRel M p (z, w_z (32 * k + 25))).1 x, y ∈ U.1}) ∧
  (∀ n : ℕ, ∃ zn, ∃ hznA : zn ∈ z.1.1.1,
    zn ∈ M.cauchyRep (decStream (unpairSeq (evenSubseq (evenSubseq w_z)) n)) ∧
    (∃ q_hzn ∈ evalWordMachine φ_hzn (interleaveSeq w_z (fun _ ↦ Nat.pair n 0)),
      (z.1.2.2.2.1 zn).get (z.dom_h hznA) ∈ padicRep p q_hzn) ∧
    (∀ l : ℕ, ∃ q_VH ∈ evalWordMachine φ_VH (interleaveSeq w_z (fun _ ↦ Nat.pair n l)),
      openSetOfName M.stdBallNum q_VH ∩ z.1.1.1 =
        {x : X | ∃ y ∈ z.1.2.2.2.1 x,
          y ∈ Metric.ball ((z.1.2.2.2.1 zn).get (z.dom_h hznA)) ((2 : ℝ) ^ (-(l : ℤ)))}) ∧
    (∀ N : ℕ, ∃ q_I ∈ evalWordMachine φ_I (interleaveSeq w_z (fun _ ↦ Nat.pair n N)),
      (⟨z.1.1.1 ∩ Metric.closedBall zn ((2 : ℝ) ^ (-(N : ℤ))),
        (hK zn N).inter_left z.1.1.2⟩ : CompactSets X) ∈ M.coverRep q_I))

/-- Definitional equality for `FourMachinesOk`. -/
theorem fourMachinesOk_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime]
    (hK : ∀ (x : X) (N : ℕ), IsCompact (Metric.closedBall x ((2 : ℝ) ^ (-(N : ℤ)))))
    (φ_VG φ_hzn φ_VH φ_I : List ℕ → List ℕ) (z : NonarchRetractInput M p)
    (U : OpenSets ℚ_[p]) (w_z q_U : ℕ → ℕ) :
    FourMachinesOk M p hK φ_VG φ_hzn φ_VH φ_I z U w_z q_U =
      ((∀ k : ℕ, ∃ q_VG ∈ evalWordMachine φ_VG (interleaveSeq (interleaveSeq w_z q_U) (fun _ ↦ k)),
        openSetOfName M.stdBallNum q_VG ∩ (⋃ i, (z.1.2.1.1.1 i).1) =
          {x : X | ∃ y ∈ (sumEvalRel M p (z, w_z (32 * k + 25))).1 x, y ∈ U.1}) ∧
      (∀ n : ℕ, ∃ zn, ∃ hznA : zn ∈ z.1.1.1,
        zn ∈ M.cauchyRep (decStream (unpairSeq (evenSubseq (evenSubseq w_z)) n)) ∧
        (∃ q_hzn ∈ evalWordMachine φ_hzn (interleaveSeq w_z (fun _ ↦ Nat.pair n 0)),
          (z.1.2.2.2.1 zn).get (z.dom_h hznA) ∈ padicRep p q_hzn) ∧
        (∀ l : ℕ, ∃ q_VH ∈ evalWordMachine φ_VH (interleaveSeq w_z (fun _ ↦ Nat.pair n l)),
          openSetOfName M.stdBallNum q_VH ∩ z.1.1.1 =
            {x : X | ∃ y ∈ z.1.2.2.2.1 x,
              y ∈ Metric.ball ((z.1.2.2.2.1 zn).get (z.dom_h hznA)) ((2 : ℝ) ^ (-(l : ℤ)))}) ∧
        (∀ N : ℕ, ∃ q_I ∈ evalWordMachine φ_I (interleaveSeq w_z (fun _ ↦ Nat.pair n N)),
          (⟨z.1.1.1 ∩ Metric.closedBall zn ((2 : ℝ) ^ (-(N : ℤ))),
            (hK zn N).inter_left z.1.1.2⟩ : CompactSets X) ∈ M.coverRep q_I))) := by rfl

/-- Existence of the four computable prefix-monotone word machines `(φ_VG, φ_hzn, φ_VH, φ_I)`
used in the proof of Theorem 2 (L2754–2809). -/
theorem exists_four_machines {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (p : ℕ) [Fact p.Prime]
    {hK : ∀ (x : X) (N : ℕ), IsCompact (Metric.closedBall x ((2 : ℝ) ^ (-(N : ℤ))))}
    (hβ : IsComputableMap (M.cauchyRep.prod Representation.natRep) M.coverRep
      ((fun xN : X × ℕ ↦ (⟨Metric.closedBall xN.1 ((2 : ℝ) ^ (-(xN.2 : ℤ))),
        hK xN.1 xN.2⟩ : CompactSets X)) : X × ℕ →. CompactSets X)) :
    ∃ φ_VG φ_hzn φ_VH φ_I : List ℕ → List ℕ,
      Computable φ_VG ∧ IsPrefixMonotone φ_VG ∧ Computable φ_hzn ∧ IsPrefixMonotone φ_hzn ∧
      Computable φ_VH ∧ IsPrefixMonotone φ_VH ∧ Computable φ_I ∧ IsPrefixMonotone φ_I ∧
      ∀ ⦃z : NonarchRetractInput M p⦄ ⦃U : OpenSets ℚ_[p]⦄ ⦃w_z q_U : ℕ → ℕ⦄,
        z ∈ nonarchRetractInputRep M p w_z →
        U ∈ openSetRep (padicComputableMetricSpace p).stdBallNum q_U →
        FourMachinesOk M p hK φ_VG φ_hzn φ_VH φ_I z U w_z q_U := by
  obtain ⟨F_sum, hSum_c, hSum_r⟩ := isComputableMap_iff.mp (isComputableMap_sumEvalRel M p)
  obtain ⟨F_preO, hPreO_c, hPreO_r⟩ := exists_realizer_cauchyPreimg M p (openSetRep M.stdBallNum)
  obtain ⟨F_ev, hEv_c, hEv_r⟩ := isComputableMap_iff.mp
    (isComputableMap_relContEval M.cauchyRep (padicRep p) (closedSetRep M.stdBallNum))
  obtain ⟨F_ball, hBall_c, hBall_r⟩ :=
    isComputableMap_iff.mp (isComputableMap_padic_ball_two_zpow p)
  obtain ⟨F_preC, hPreC_c, hPreC_r⟩ := exists_realizer_cauchyPreimg M p (closedSetRep M.stdBallNum)
  obtain ⟨F_β, hβ_c, hβ_r⟩ := isComputableMap_iff.mp hβ
  obtain ⟨F_rd, hRd_c, hRd_r⟩ :=
    isComputableMap_iff.mp (repLe_iff.mp (repLe_rangeDistRep_closedSetRep M))
  obtain ⟨F_inter, hInter_c, hInter_r⟩ :=
    isComputableMap_iff.mp (isComputableMap_closed_inter_compact M)
  let znS (w : ℕ → ℕ) (t : ℕ) := (w (8 * Nat.pair (w 1).unpair.1 t)).pred
  let sfS (w : ℕ → ℕ) (m : ℕ) := w (bif m.bodd then 128 * w 1 + 100 else 4 * m.div2)
  let whS (w : ℕ → ℕ) := oddSubseq (oddSubseq (oddSubseq (evenSubseq w)))
  let a2S (w : ℕ → ℕ) (_ : ℕ) := (w 1).unpair.2
  have ht2_zn : IsType2Computable (fun w ↦ Part.some (znS w)) :=
    t2_readMap (comp_mul (cK 8) (comp_npair (computable_unpair1.comp c1) c2)).to₂
      Primrec.pred.to_comp
  have ht2_sf : IsType2Computable (fun w ↦ Part.some (sfS w)) :=
    t2_readMap (Computable.cond (Primrec.nat_bodd.to_comp.comp c2)
      (comp_add (comp_mul (cK 128) c1) (cK 100))
      (comp_mul (cK 4) (Primrec.nat_div2.to_comp.comp c2))).to₂ .id
  have ht2_wh : IsType2Computable (fun w ↦ Part.some (whS w)) := t2_o (t2_o (t2_o (t2_e .id)))
  have ht2_a2 : IsType2Computable (fun w ↦ Part.some (a2S w)) :=
    isType2Computable_of_prefixRead (cK 2) (computable_unpair2.comp (comp_getD 0 c1 (cK 1))).to₂
      fun p _ ↦ by dsimp only [a2S]; rw [getD_prefixWord p (by omega) 0]
  let F_VG w := (F_sum (sfS w)).bind fun qg ↦ F_preO (interleaveSeq qg (oddSubseq (evenSubseq w)))
  let F_hzn w := F_ev (interleaveSeq (whS w) (znS w))
  let F_VH w := ((F_hzn w).bind fun qh ↦ F_ball (interleaveSeq qh (a2S w))).bind fun qB ↦
    F_preC (interleaveSeq (whS w) qB)
  let F_I w := (F_rd (evenSubseq (evenSubseq w))).bind fun qA ↦
    (F_β (interleaveSeq (znS w) (a2S w))).bind fun qK ↦ F_inter (interleaveSeq qA qK)
  have hVG_c : IsType2Computable F_VG := by
    simpa [F_VG] using t2_bindPair (t2_compFn hSum_c ht2_sf) (t2_o (t2_e .id)) hPreO_c
  have hHzn_c : IsType2Computable F_hzn :=
    t2_compFn hEv_c (isType2Computable_interleave ht2_wh ht2_zn)
  have hVH_c : IsType2Computable F_VH := by
    simpa [F_VH] using t2_bindPair ht2_wh (t2_bindPair hHzn_c ht2_a2 hBall_c) hPreC_c
  have hI_c : IsType2Computable F_I := by
    simpa [F_I] using t2_bindPair (t2_compFn hRd_c (t2_e (t2_e .id)))
      (t2_compFn hβ_c (isType2Computable_interleave ht2_zn ht2_a2)) hInter_c
  obtain ⟨φ_VG, hφVG_c, hφVG_m, hVG_eq⟩ := isType2Computable_iff.mp hVG_c
  obtain ⟨φ_hzn, hφHzn_c, hφHzn_m, hHzn_eq⟩ := isType2Computable_iff.mp hHzn_c
  obtain ⟨φ_VH, hφVH_c, hφVH_m, hVH_eq⟩ := isType2Computable_iff.mp hVH_c
  obtain ⟨φ_I, hφI_c, hφI_m, hI_eq⟩ := isType2Computable_iff.mp hI_c
  refine ⟨φ_VG, φ_hzn, φ_VH, φ_I, hφVG_c, hφVG_m, hφHzn_c, hφHzn_m, hφVH_c, hφVH_m,
    hφI_c, hφI_m, fun z U w_z q_U hwz hqU ↦ ?_⟩
  have hwz' := mem_nonarchRetractTupleRep_iff.mp (mem_nonarchRetractInputRep_iff.mp hwz)
  refine ⟨fun k ↦ ?_, fun n ↦ ?_⟩
  · let w := interleaveSeq (interleaveSeq w_z q_U) (fun _ ↦ k)
    have hsfin : sfS w = interleaveSeq w_z (fun _ ↦ w_z (32 * k + 25)) := by
      ext m; dsimp only [sfS]; rw [← pairStream_eq_interleaveSeq, pairStream_apply]
      cases m.bodd <;> simp only [Bool.cond_false, Bool.cond_true, w, ← pairStream_eq_interleaveSeq]
      · rw [show 4 * m.div2 = 2 * (2 * m.div2) by omega, pairStream_two_mul, pairStream_two_mul]
      · rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, pairStream_two_mul_add_one,
          show 128 * k + 100 = 2 * (2 * (32 * k + 25)) by omega,
          pairStream_two_mul, pairStream_two_mul]
    obtain ⟨qg, hqg_m, hqg_r⟩ := isRealizer_lift_iff.mp hSum_r (show (z, w_z (32 * k + 25)) ∈
        ((nonarchRetractInputRep M p).prod Representation.natRep) (sfS w) by
      rw [hsfin, Representation.mem_prod_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
      exact ⟨hwz, by simp [Representation.mem_natRep_iff]⟩)
    obtain ⟨q_VG, hqVG_m, hqVG_eq⟩ := hPreO_r (w := interleaveSeq qg q_U)
      (f := sumEvalRel M p (z, w_z (32 * k + 25))) (U := U)
      (by rwa [evenSubseq_interleaveSeq]) (by rwa [oddSubseq_interleaveSeq])
    dsimp only [sumEvalRel] at hqVG_eq; refine ⟨q_VG, ?_, hqVG_eq⟩
    rw [← hVG_eq]; exact Part.mem_bind_iff.mpr ⟨qg, hqg_m, by simpa [w] using hqVG_m⟩
  · have hrange := M.mem_rangeRep_iff.mp (M.mem_rangeDistRep_iff.mp hwz'.1).1
    rw [M.isRangeName_def] at hrange
    rcases hrange.2 with ⟨hemp, _⟩ | ⟨_, hall, _⟩
    · exact False.elim (z.2.nonempty_A.ne_empty hemp)
    · obtain ⟨zn, hznA, hzn_rep⟩ := (hall n).2; have hdom : (z.1.2.2.2.1 zn).Dom := z.dom_h hznA
      have hznStr a : znS (interleaveSeq w_z (fun _ ↦ Nat.pair n a)) =
          decStream (unpairSeq (evenSubseq (evenSubseq w_z)) n) := by
        ext t; dsimp only [znS]
        rw [decStream_apply, unpairSeq_apply, evenSubseq_apply, evenSubseq_apply,
          ← pairStream_eq_interleaveSeq, show (1 : ℕ) = 2 * 0 + 1 by rfl,
          pairStream_two_mul_add_one, Nat.unpair_pair, Nat.pred_eq_sub_one,
          show 8 * Nat.pair n t = 2 * (4 * Nat.pair n t) by omega, pairStream_two_mul,
          show 4 * Nat.pair n t = 2 * (2 * Nat.pair n t) by omega]
      have hwhExt a : whS (interleaveSeq w_z (fun _ ↦ Nat.pair n a)) =
          oddSubseq (oddSubseq (oddSubseq w_z)) := by simp [whS]
      have harg a : a2S (interleaveSeq w_z (fun _ ↦ Nat.pair n a)) = fun _ ↦ a := by
        ext _; dsimp only [a2S]; rw [← pairStream_eq_interleaveSeq,
          show (1 : ℕ) = 2 * 0 + 1 by rfl, pairStream_two_mul_add_one, Nat.unpair_pair]
      have h_hzn a : ∃ qh ∈ F_hzn (interleaveSeq w_z (fun _ ↦ Nat.pair n a)),
          (z.1.2.2.2.1 zn).get hdom ∈ padicRep p qh := by
        dsimp only [F_hzn]; rw [hwhExt a, hznStr a]
        exact isRealizer_iff.mp hEv_r (show (z.1.2.2.2, zn) ∈ ((relContRep M.cauchyRep
            (padicRep p) (closedSetRep M.stdBallNum)).prod M.cauchyRep) _ from
          Representation.mem_prod_iff.mpr (by
            rw [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]; exact ⟨hwz'.2.2.2, hzn_rep⟩))
          (by rw [relContEval_def]; exact Part.get_mem hdom)
      refine ⟨zn, hznA, hzn_rep, ?_, fun l ↦ ?_, fun N ↦ ?_⟩
      · obtain ⟨qh, hqh_m, hqh_r⟩ := h_hzn 0; exact ⟨qh, hHzn_eq ▸ hqh_m, hqh_r⟩
      · obtain ⟨qh, hqh_m, hqh_r⟩ := h_hzn l
        obtain ⟨qB, hqB_m, hqB_r⟩ := isRealizer_lift_iff.mp hBall_r
          (show (((z.1.2.2.2.1 zn).get hdom, l) : ℚ_[p] × ℕ) ∈
              ((padicRep p).prod Representation.natRep) (interleaveSeq qh (fun _ ↦ l)) by
            rw [Representation.mem_prod_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
            exact ⟨hqh_r, by simp [Representation.mem_natRep_iff]⟩)
        obtain ⟨q_VH, hqVH_m, hqVH_eq⟩ := hPreC_r
          (w := interleaveSeq (oddSubseq (oddSubseq (oddSubseq w_z))) qB) (f := z.1.2.2.2)
          (U := ⟨Metric.ball ((z.1.2.2.2.1 zn).get hdom) ((2 : ℝ) ^ (-(l : ℤ))),
            Metric.isOpen_ball⟩)
          (by rw [evenSubseq_interleaveSeq]; exact hwz'.2.2.2)
          (by rw [oddSubseq_interleaveSeq]; exact hqB_r)
        refine ⟨q_VH, ?_, by simpa [z.2.dom_h_eq] using hqVH_eq⟩
        rw [← hVH_eq]; exact Part.mem_bind_iff.mpr ⟨qB, Part.mem_bind_iff.mpr
          ⟨qh, hqh_m, by simpa [harg l] using hqB_m⟩, by simpa [hwhExt l] using hqVH_m⟩
      · obtain ⟨qA, hqA_m, hqA_r⟩ := isRealizer_lift_iff.mp hRd_r hwz'.1
        obtain ⟨qK, hqK_m, hqK_r⟩ := isRealizer_lift_iff.mp hβ_r
          (show (zn, N) ∈ (M.cauchyRep.prod Representation.natRep)
              (interleaveSeq (znS (interleaveSeq w_z (fun _ ↦ Nat.pair n N))) (fun _ ↦ N)) by
            rw [Representation.mem_prod_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq,
              hznStr N]; exact ⟨hzn_rep, by simp [Representation.mem_natRep_iff]⟩)
        obtain ⟨q_I, hqI_m, hqI_r⟩ := isRealizer_lift_iff.mp hInter_r
          (show (z.1.1, ⟨Metric.closedBall zn ((2 : ℝ) ^ (-(N : ℤ))), hK zn N⟩) ∈
              ((closedSetRep M.stdBallNum).prod M.coverRep) (interleaveSeq qA qK) by
            rw [Representation.mem_prod_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
            exact ⟨hqA_r, hqK_r⟩)
        refine ⟨q_I, ?_, hqI_r⟩
        rw [← hI_eq]; exact Part.mem_bind_iff.mpr ⟨qA, by simpa using hqA_m,
          Part.mem_bind_iff.mpr ⟨qK, by simpa [harg N] using hqK_m, hqI_m⟩⟩

end RetractPreimageAndMain
end Papers.arxiv_1801_10280
