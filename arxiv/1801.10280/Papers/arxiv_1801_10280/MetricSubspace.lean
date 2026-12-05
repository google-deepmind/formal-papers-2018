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

public import Papers.arxiv_1801_10280.RelContSpace

import PaperLib.Computability.Primrec.NormalForm
import Papers.arxiv_1801_10280.BasisReducibility
import Papers.arxiv_1801_10280.CompTools
import TauCeti.Computability.RE

/-!
# Metric Distance Computability, Cauchy Equivalence, and Subspace Separability

This module formalizes Section 2 computable metric space properties and effective subspace
separability from Robert Kenny, *"Dugundji systems and a retract characterization of effective
zero-dimensionality"* (`arXiv:1801.10280v5`):

- Computability of `M.denseSeq`, `(x, y) ↦ dist x y`, and c.e. status of `M.stdBallFormalIncl`.
- Computable equivalence `M.cauchyRep ≡ stdUnpaddedRep M.stdBallNum` (`ρ_ν ≡ δ_X`).
- Effective separability of metric subspaces (`subspaceComputableMetricSpace`), c.e. refined
  subspace formal inclusions (`subspaceFormalIncl₀`, `subspaceFormalIncl₁`), and the resulting
  computable equivalence `openSetRep (inducedBasisNum M.stdBallNum Y) ≡ openSetRep β`.

## Source correspondence

- `short5crev2.tex`, Section 2:
  - L506–544: `ComputableMetricSpace.isComputableMap_denseSeq`,
    `ComputableMetricSpace.isComputableMap_dist`,
    `ComputableMetricSpace.isCERel_stdBallFormalIncl`,
    `ComputableMetricSpace.repLe_cauchyRep_stdUnpaddedRep`,
    `ComputableMetricSpace.repLe_stdUnpaddedRep_cauchyRep`,
    `ComputableMetricSpace.computablyEquiv_cauchyRep_stdUnpaddedRep`.
  - Lemma 2 (L584–626): `subspaceComputableMetricSpace`, `subspaceComputableMetricSpace_denseSeq`,
    `subspaceFormalIncl₀`, `subspaceFormalIncl₁`, `isCERel_subspaceFormalIncl₀`,
    `isCERel_subspaceFormalIncl₁`, `isRefinedInclusion_subspaceFormalIncl₀`,
    `isRefinedInclusion_subspaceFormalIncl₁`, `computablyEquiv_openSetRep_subspace`.
-/

public section

open scoped Topology
open Weihrauch Computability

namespace Papers.arxiv_1801_10280

/-! ### Metric distance computability, `stdBallFormalIncl` c.e., and `ρ_ν ≡ δ_X` (L506–544) -/

section MetricCauchyAndBalls

private lemma isComputableMap_nat_dist_denseSeq {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    IsComputableMap Representation.natRep cauchyRepReal
      ((fun n : ℕ ↦ dist (M.denseSeq n.unpair.1) (M.denseSeq n.unpair.2)) : ℕ →. ℝ) :=
  M.computable_dist.comp_total isComputableMap_natRep_unpair

/-- Every dense-sequence point `M.denseSeq n` is computable uniformly from `n : ℕ`. -/
theorem ComputableMetricSpace.isComputableMap_denseSeq {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    IsComputableMap Representation.natRep M.cauchyRep (M.denseSeq : ℕ →. X) := by
  refine isComputableMap_iff.mpr ⟨_, isType2Computable_apply_zero Computable.fst.to₂,
    isRealizer_lift_iff.mpr fun p n hn ↦ ?_⟩
  rw [Representation.mem_natRep_iff] at hn
  exact ⟨fun _ ↦ p 0, Part.mem_some _, hn ▸ M.mem_cauchyRep_const (p 0)⟩

/-- Metric distance `(x, y) ↦ dist x y` on a `ComputableMetricSpace X` is
`((M.cauchyRep).prod M.cauchyRep, cauchyRepReal)`-computable. -/
theorem ComputableMetricSpace.isComputableMap_dist {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    IsComputableMap (M.cauchyRep.prod M.cauchyRep) cauchyRepReal
      ((fun xy : X × X ↦ dist xy.1 xy.2) : X × X →. ℝ) := by
  obtain ⟨μ, hμ_comp, hμ_bnd⟩ :=
    isComputableMap_nat_cauchyRepReal_iff.mp (isComputableMap_nat_dist_denseSeq M)
  let req : ℕ → ℕ := fun m ↦ 2 * (m + 3) + 2
  let val : List ℕ → ℕ → ℚ := fun w m ↦
    μ (Nat.pair (w.getD (2 * (m + 3)) 0) (w.getD (2 * (m + 3) + 1) 0)) (m + 3)
  let R : (ℕ → ℕ) → ℕ → ℚ := fun w m ↦
    μ (Nat.pair (evenSubseq w (m + 3)) (oddSubseq w (m + 3))) (m + 3)
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) := fun w m ↦ encodeRat (R w m)
  have hm3 : Computable fun wm : List ℕ × ℕ ↦ wm.2 + 3 :=
    comp_add Computable.snd (Computable.const 3)
  have hreq : Computable req :=
    comp_add (comp_mul (Computable.const 2) (comp_add Computable.id (Computable.const 3)))
      (Computable.const 2)
  have idx1 : Computable fun wm : List ℕ × ℕ ↦ 2 * (wm.2 + 3) :=
    comp_mul (Computable.const 2) hm3
  have hval : Computable₂ val := (hμ_comp.comp (comp_npair
    (comp_getD (0 : ℕ) Computable.fst idx1)
    (comp_getD (0 : ℕ) Computable.fst (Computable.succ.comp idx1))) hm3).to₂
  have hF := isType2Computable_of_fixed_req (F := Φ) hreq (Computable.encode.comp hval).to₂
    (fun u v m huv hle ↦ by
      dsimp only [val, req] at hle ⊢
      rw [getD_prefixWord_of_lt_le huv (by omega), getD_prefixWord_of_lt_le huv (by omega)])
    (fun w m ↦ by
      dsimp only [Φ, val, R, req]
      rw [getD_prefixWord w (by omega) 0, getD_prefixWord w (by omega) 0,
        ← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq, fstStream_apply, sndStream_apply])
  refine isComputableMap_iff.mpr ⟨_, hF, isRealizer_lift_iff.mpr fun w xy hxy ↦ ?_⟩
  obtain ⟨hx, hy⟩ := Representation.mem_prod_iff.mp hxy
  refine ⟨Φ w, Part.mem_some _, mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_⟩
  rw [show (Denumerable.ofNat ℚ (Φ w m) : ℝ) = (R w m : ℝ) by dsimp only [Φ]; rw [ofNat_encodeRat]]
  let a := evenSubseq w (m + 3); let b := oddSubseq w (m + 3)
  have hx_err := M.dist_denseSeq_le_of_mem_cauchyRep hx (m + 3)
  have hy_err := M.dist_denseSeq_le_of_mem_cauchyRep hy (m + 3)
  have hμ_err : |dist (M.denseSeq a) (M.denseSeq b) - (R w m : ℝ)| ≤
      (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) := by
    simpa [R, a, b, Nat.unpair_pair] using hμ_bnd (Nat.pair a b) (m + 3)
  have htri1 := dist_triangle4 xy.1 (M.denseSeq a) (M.denseSeq b) xy.2
  have htri2 := dist_triangle4 (M.denseSeq a) xy.1 xy.2 (M.denseSeq b)
  rw [dist_comm xy.1 (M.denseSeq a)] at htri1; rw [dist_comm xy.2 (M.denseSeq b)] at htri2
  have hdist_abs : |dist xy.1 xy.2 - dist (M.denseSeq a) (M.denseSeq b)| ≤
      (2 : ℝ) * (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpow : (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) = (2 : ℝ) ^ (-((m : ℤ) + 1)) * (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact congrArg ((2 : ℝ) ^ ·) (by omega)
  have hsum : (2 : ℝ) * (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) +
      (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
    rw [hpow]; linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-((m : ℤ) + 1))]
  exact ((abs_sub_le _ _ _).trans (add_le_add hdist_abs hμ_err)).trans hsum

/-- The standard ball formal inclusion `M.stdBallFormalIncl` is c.e. (`IsCERel`). -/
theorem ComputableMetricSpace.isCERel_stdBallFormalIncl {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : IsCERel M.stdBallFormalIncl := by
  rw [isCERel_iff]
  have h1 := isComputableMap_natPair_to_nat (computable_unpair1.comp Computable.fst)
  have h2 := isComputableMap_natPair_to_nat (computable_unpair1.comp Computable.snd)
  have hq : Computable fun cd : ℕ × ℕ ↦ posRatNum cd.2.unpair.2 - posRatNum cd.1.unpair.2 :=
    computable_rat_sub.comp
      (computable_posRatNum.comp (computable_unpair2.comp Computable.snd))
      (computable_posRatNum.comp (computable_unpair2.comp Computable.fst))
  refine (rePred_natProd_real_lt_rat (M.computable_dist.comp_total (h1.prodMk_total h2))
    hq).of_eq fun cd ↦ ?_
  rw [M.stdBallFormalIncl_def]; push_cast; exact lt_sub_iff_add_lt

/-- Forward reducibility `M.cauchyRep ≤ stdUnpaddedRep M.stdBallNum`. -/
theorem ComputableMetricSpace.repLe_cauchyRep_stdUnpaddedRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : RepLe M.cauchyRep (stdUnpaddedRep M.stdBallNum) := by
  let R : ℕ × ℕ → Prop := fun p ↦
    dist (M.denseSeq p.1) (M.denseSeq p.2.unpair.1.unpair.1) +
      (2 : ℝ) ^ (-(p.2.unpair.2 : ℤ) + 1) < (posRatNum p.2.unpair.1.unpair.2 : ℝ)
  have hR_re : REPred R := by
    have h1 := isComputableMap_natPair_to_nat Computable.fst
    have h2 := isComputableMap_natPair_to_nat
      (computable_unpair1.comp (computable_unpair1.comp Computable.snd))
    let ps : Computable fun p : ℕ × ℕ ↦ p.2 := Computable.snd
    have hq1 : Computable fun p : ℕ × ℕ ↦ posRatNum p.2.unpair.1.unpair.2 :=
      computable_posRatNum.comp (computable_unpair2.comp (computable_unpair1.comp ps))
    have hq2 : Computable fun p : ℕ × ℕ ↦ (2 : ℚ) / (2 : ℚ) ^ p.2.unpair.2 :=
      computable_rat_div.comp (Computable.const 2) (computable_rat_pow.comp (Computable.const 2)
        (computable_unpair2.comp ps))
    have hq : Computable fun p : ℕ × ℕ ↦
        posRatNum p.2.unpair.1.unpair.2 - (2 : ℚ) / (2 : ℚ) ^ p.2.unpair.2 :=
      computable_rat_sub.comp hq1 hq2
    refine (rePred_natProd_real_lt_rat (M.computable_dist.comp_total (h1.prodMk_total h2))
      hq).of_eq fun p ↦ ?_
    dsimp only [R, Function.comp_def]
    have hcast : ((posRatNum p.2.unpair.1.unpair.2 -
        (2 : ℚ) / (2 : ℚ) ^ p.2.unpair.2 : ℚ) : ℝ) =
        (posRatNum p.2.unpair.1.unpair.2 : ℝ) - (2 : ℝ) ^ (-(p.2.unpair.2 : ℤ) + 1) := by
      push_cast; rw [show (-(p.2.unpair.2 : ℤ) + 1) = 1 + -(p.2.unpair.2 : ℤ) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_neg, zpow_natCast, div_eq_mul_inv]
    rw [hcast]; exact lt_sub_iff_add_lt
  obtain ⟨r, hr_prim, hr_iff⟩ := rePred_iff_exists_primrec₂_bool.mp hR_re
  let req : ℕ → ℕ := fun k ↦ max 1 (k.unpair.2.unpair.1 + 1)
  let out : List ℕ → ℕ → ℕ := fun w k ↦
    let a := k.unpair.1; let i := k.unpair.2.unpair.1; let s := k.unpair.2.unpair.2
    if r (w.getD i 0, Nat.pair a i) s = true then a else Nat.pair (w.getD 0 0) (posRatCode 2)
  have hreq : Computable req := Primrec.nat_max.to_comp.comp (Computable.const 1)
    (Computable.succ.comp computable_unpair21)
  have ha : Computable fun wk : List ℕ × ℕ ↦ wk.2.unpair.1 :=
    computable_unpair1.comp Computable.snd
  have hi : Computable fun wk : List ℕ × ℕ ↦ wk.2.unpair.2.unpair.1 :=
    computable_unpair21.comp Computable.snd
  have hs : Computable fun wk : List ℕ × ℕ ↦ wk.2.unpair.2.unpair.2 :=
    computable_unpair22.comp Computable.snd
  have hout : Computable₂ out :=
    (Computable.cond (hr_prim.to_comp.comp ((comp_getD (0 : ℕ) Computable.fst hi).pair
      (comp_npair ha hi)) hs) ha
      (comp_npair (comp_getD (0 : ℕ) Computable.fst (Computable.const 0))
        (Computable.const (posRatCode 2)))).to₂.of_eq fun _ ↦ by simp [out]
  have hF := isType2Computable_of_fixed_req hreq hout
    (fun u v k huv hle ↦ by
      dsimp only [out, req] at hle ⊢
      rw [getD_prefixWord_of_lt_le huv (by omega), getD_prefixWord_of_lt_le huv (by omega)])
    (fun _ _ ↦ rfl)
  refine repLe_iff.mpr (isComputableMap_iff.mpr ⟨_, hF, isRealizer_lift_iff.mpr fun p x hxp ↦ ?_⟩)
  refine ⟨fun k ↦ out (prefixWord p (req k)) k, Part.mem_some _,
    mem_stdUnpaddedRep_iff.mpr fun a ↦ ?_⟩
  have hfall : x ∈ M.stdBallNum (Nat.pair (p 0) (posRatCode 2)) := by
    have h0 := M.mem_ball_two_zpow_of_mem_cauchyRep hxp 0
    rw [M.stdBallNum_apply, Nat.unpair_pair, posRatNum_posRatCode (by norm_num)]; simpa using h0
  constructor
  · intro hxa; rw [M.stdBallNum_apply, Metric.mem_ball] at hxa
    have htend : Filter.Tendsto (fun i : ℕ ↦ (3 : ℝ) * ((2 : ℝ)⁻¹) ^ i) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by positivity) (by norm_num)).const_mul (3 : ℝ)
    obtain ⟨i, hi⟩ := (htend.eventually (gt_mem_nhds (sub_pos.mpr hxa))).exists
    have hR : R (p i, Nat.pair a i) := by
      dsimp only [R]; rw [Nat.unpair_pair]
      have hd1 := M.dist_denseSeq_le_of_mem_cauchyRep hxp i
      have htwo : (2 : ℝ) ^ (-(i : ℤ)) = ((2 : ℝ)⁻¹) ^ i := by rw [zpow_neg, zpow_natCast, inv_pow]
      have htwo1 : (2 : ℝ) ^ (-(i : ℤ) + 1) = (2 : ℝ) * ((2 : ℝ)⁻¹) ^ i := by
        rw [show (-(i : ℤ) + 1) = 1 + -(i : ℤ) by omega,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, htwo]
      have htri := dist_triangle (M.denseSeq (p i)) x (M.denseSeq a.unpair.1)
      rw [htwo] at hd1; rw [htwo1]; linarith
    obtain ⟨s, hs⟩ := (hr_iff (p i, Nat.pair a i)).mp hR
    refine ⟨Nat.pair a (Nat.pair i s), ?_⟩; dsimp only [out, req]
    rw [Nat.unpair_pair, Nat.unpair_pair, getD_prefixWord p (by omega) 0,
      ite_eq_left_iff.mpr fun h ↦ absurd hs h]
  · rintro ⟨k, rfl⟩
    dsimp only [out, req]; rw [getD_prefixWord p (by omega) 0, getD_prefixWord p (by omega) 0]
    split_ifs with hs
    · have hR :=
        (hr_iff (p k.unpair.2.unpair.1, Nat.pair k.unpair.1 k.unpair.2.unpair.1)).mpr ⟨_, hs⟩
      dsimp only [R] at hR; rw [Nat.unpair_pair] at hR
      have hi := M.mem_ball_two_zpow_of_mem_cauchyRep hxp k.unpair.2.unpair.1
      rw [Metric.mem_ball] at hi; rw [M.stdBallNum_apply, Metric.mem_ball]
      have htri := dist_triangle x (M.denseSeq (p k.unpair.2.unpair.1))
        (M.denseSeq k.unpair.1.unpair.1)
      linarith
    · exact hfall

/-- Converse reducibility `stdUnpaddedRep M.stdBallNum ≤ M.cauchyRep`. -/
theorem ComputableMetricSpace.repLe_stdUnpaddedRep_cauchyRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : RepLe (stdUnpaddedRep M.stdBallNum) M.cauchyRep := by
  let pred : List ℕ × ℕ → ℕ → Bool := fun wk m ↦
    decide (posRatNum (wk.1.getD m 0).unpair.2 < (1 : ℚ) / 2 ^ (wk.2 + 2))
  let step : List ℕ → ℕ → Option ℕ := fun w k ↦
    (firstHit pred (w, k) w.length).map fun m ↦ (w.getD m 0).unpair.1
  have hpred_comp : Computable₂ pred := by
    have hlhs : Computable fun wkm : (List ℕ × ℕ) × ℕ ↦ posRatNum (wkm.1.1.getD wkm.2 0).unpair.2 :=
      computable_posRatNum.comp (computable_unpair2.comp
        (comp_getD (0 : ℕ) (Computable.fst.comp Computable.fst) Computable.snd))
    have hrhs : Computable fun wkm : (List ℕ × ℕ) × ℕ ↦ (1 : ℚ) / 2 ^ (wkm.1.2 + 2) :=
      computable_rat_div.comp (Computable.const 1) (computable_rat_pow.comp (Computable.const 2)
        (Computable.succ.comp (Computable.succ.comp (Computable.snd.comp Computable.fst))))
    exact (computable_rat_lt_decide.comp (hlhs.pair hrhs)).to₂
  have hcomp : Computable₂ step := (Computable.option_map
    (computable_firstHit hpred_comp (Computable.list_length.comp Computable.fst))
    (computable_unpair1.comp
      (comp_getD (0 : ℕ) (Computable.fst.comp Computable.fst) Computable.snd)).to₂).to₂
  have hcons : IsPrefixConsistent step := by
    rw [isPrefixConsistent_iff]; intro u v huv k b hb; dsimp only [step] at hb ⊢
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨hmlt, hm_true, hm_min⟩ := (firstHit_spec pred (u, k) u.length).2 m |>.mp hm
    have hget_eq : ∀ j ≤ m, v.getD j 0 = u.getD j 0 := fun j hj ↦
      getD_prefixWord_of_lt_le huv (lt_of_le_of_lt hj hmlt)
    have hpred_eq : ∀ j ≤ m, pred (v, k) j = pred (u, k) j := fun j hj ↦ by
      dsimp only [pred]; rw [hget_eq j hj]
    have hm_v : firstHit pred (v, k) v.length = some m :=
      ((firstHit_spec pred (v, k) v.length).2 m).mpr ⟨lt_of_lt_of_le hmlt huv.length_le,
        (hpred_eq m le_rfl).symm ▸ hm_true, fun j hj ↦ (hpred_eq j hj.le).symm ▸ hm_min j hj⟩
    rw [hm_v, Option.map_some, hget_eq m le_rfl]
  have hF : IsType2Computable (evalWordMachine (wordMachineOfStep step)) :=
    isType2Computable_iff.mpr ⟨wordMachineOfStep step, computable_wordMachineOfStep hcomp,
      hcons.isPrefixMonotone_wordMachineOfStep, rfl⟩
  refine repLe_iff.mpr (isComputableMap_iff.mpr ⟨_, hF, isRealizer_lift_iff.mpr fun p x hxp ↦ ?_⟩)
  rw [mem_stdUnpaddedRep_iff] at hxp
  have hex : ∀ k : ℕ, ∃ m : ℕ, posRatNum (p m).unpair.2 < (1 : ℚ) / 2 ^ (k + 2) := fun k ↦ by
    have hrad_pos : (0 : ℚ) < (1 : ℚ) / 2 ^ (k + 3) := by positivity
    obtain ⟨_, ⟨a, rfl⟩, hxa⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq x) _
      (show (0 : ℝ) < ((1 : ℚ) / 2 ^ (k + 3) : ℝ) by exact_mod_cast hrad_pos)
    obtain ⟨m, hm⟩ := (hxp (Nat.pair a (posRatCode ((1 : ℚ) / 2 ^ (k + 3))))).mp (by
      rw [M.stdBallNum_apply, Nat.unpair_pair, posRatNum_posRatCode hrad_pos, Metric.mem_ball]
      simpa using hxa)
    refine ⟨m, ?_⟩; rw [hm, Nat.unpair_pair, posRatNum_posRatCode hrad_pos]
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
  classical
  let q : ℕ → ℕ := fun k ↦ (p (Nat.find (hex k))).unpair.1
  have hq_mem : q ∈ evalWordMachine (wordMachineOfStep step) p := by
    rw [hcons.mem_evalWordMachine_wordMachineOfStep_iff]
    intro k; let m₀ := Nat.find (hex k); refine ⟨m₀ + 1, ?_⟩; dsimp only [step]
    have hhit : firstHit pred (prefixWord p (m₀ + 1), k) (prefixWord p (m₀ + 1)).length =
        some m₀ := by
      rw [length_prefixWord]
      refine ((firstHit_spec pred (prefixWord p (m₀ + 1), k) (m₀ + 1)).2 m₀).mpr
        ⟨Nat.lt_succ_self m₀, ?_, fun j hj ↦ ?_⟩
      · dsimp only [pred]; rw [getD_prefixWord p (Nat.lt_succ_self m₀) 0]
        exact decide_eq_true (Nat.find_spec (hex k))
      · dsimp only [pred]; rw [getD_prefixWord p (hj.trans (Nat.lt_succ_self m₀)) 0]
        exact decide_eq_false (Nat.find_min (hex k) hj)
    rw [hhit, Option.map_some, getD_prefixWord p (Nat.lt_succ_self m₀) 0]
  have hbound : ∀ k : ℕ, dist (M.denseSeq (q k)) x < (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) := fun k ↦ by
    let m₀ := Nat.find (hex k)
    have hxball : x ∈ M.stdBallNum (p m₀) := (hxp (p m₀)).mpr ⟨m₀, rfl⟩
    rw [M.stdBallNum_apply, Metric.mem_ball, dist_comm] at hxball
    have hsp : posRatNum (p m₀).unpair.2 < (1 : ℚ) / 2 ^ (k + 2) := Nat.find_spec (hex k)
    have hlt : (posRatNum (p m₀).unpair.2 : ℝ) < (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) := by
      have h' : (posRatNum (p m₀).unpair.2 : ℝ) < (((1 : ℚ) / 2 ^ (k + 2) : ℚ) : ℝ) := by
        exact_mod_cast hsp
      have hpow : (((1 : ℚ) / 2 ^ (k + 2) : ℚ) : ℝ) = (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_natCast, one_div]; push_cast; rfl
      exact hpow ▸ h'
    exact hxball.trans hlt
  refine ⟨q, hq_mem, M.mem_cauchyRep_iff.mpr ⟨?_, ?_⟩⟩
  · rw [M.isRapidCauchy_def]; intro i j
    have hi : -((min i j + 1 : ℕ) : ℤ) ≥ -((i + 2 : ℕ) : ℤ) := by have := min_le_left i j; omega
    have hj : -((min i j + 1 : ℕ) : ℤ) ≥ -((j + 2 : ℕ) : ℤ) := by have := min_le_right i j; omega
    have h1 := (hbound i).trans_le (zpow_le_zpow_right₀ (by norm_num) hi)
    have h2 : dist x (M.denseSeq (q j)) < (2 : ℝ) ^ (-((min i j + 1 : ℕ) : ℤ)) := by
      rw [dist_comm]; exact (hbound j).trans_le (zpow_le_zpow_right₀ (by norm_num) hj)
    calc dist (M.denseSeq (q i)) (M.denseSeq (q j))
        ≤ dist (M.denseSeq (q i)) x + dist x (M.denseSeq (q j)) := dist_triangle _ _ _
      _ < (2 : ℝ) ^ (-((min i j + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((min i j + 1 : ℕ) : ℤ)) :=
          add_lt_add h1 h2
      _ = (2 : ℝ) ^ (-(min i j : ℤ)) := by
          rw [show -((min i j + 1 : ℕ) : ℤ) = -(min i j : ℤ) - 1 by omega,
            zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
  · rw [Metric.tendsto_atTop]; intro ε hε
    have ht : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1)) Filter.atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 1)
    obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun n hn ↦ (hbound n).trans_le ((?_ : (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) ≤
      ((2 : ℝ)⁻¹) ^ (N + 1)).trans hN.le)⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)

/-- Computable equivalence `M.cauchyRep ≡ stdUnpaddedRep M.stdBallNum` (`ρ_ν ≡ δ_X`). -/
theorem ComputableMetricSpace.computablyEquiv_cauchyRep_stdUnpaddedRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    M.cauchyRep.ComputablyEquiv (stdUnpaddedRep M.stdBallNum) :=
  Representation.computablyEquiv_iff.mpr
    ⟨repLe_iff.mp M.repLe_cauchyRep_stdUnpaddedRep,
     repLe_iff.mp M.repLe_stdUnpaddedRep_cauchyRep⟩

end MetricCauchyAndBalls

/-! ### Effective separability of subsets `Y ⊆ X` (Lemma 2, L584–626) -/

section SubspaceSeparability

/-- Subspace `ComputableMetricSpace Y` induced by a computable sequence `seq : ℕ → X` with
`Set.range seq ⊆ Y ⊆ closure (Set.range seq)` (Section 2, L584–591). -/
def subspaceComputableMetricSpace {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (Y : Set X) (seq : ℕ → X)
    (hseq_comp : IsComputableMap Representation.natRep M.cauchyRep (seq : ℕ →. X))
    (hseq_sub : Set.range seq ⊆ Y) (hY_sub : Y ⊆ closure (Set.range seq)) :
    ComputableMetricSpace Y where
  denseSeq i := ⟨seq i, hseq_sub ⟨i, rfl⟩⟩
  denseRange_denseSeq := fun ⟨y, hy⟩ ↦ by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨z, ⟨i, rfl⟩, hyz⟩ := Metric.mem_closure_iff.mp (hY_sub hy) ε hε
    exact ⟨⟨seq i, hseq_sub ⟨i, rfl⟩⟩, ⟨i, rfl⟩, by simpa [Subtype.dist_eq] using hyz⟩
  computable_dist := by
    have h1 := hseq_comp.comp_total
      (isComputableMap_fst Representation.natRep Representation.natRep)
    have h2 := hseq_comp.comp_total
      (isComputableMap_snd Representation.natRep Representation.natRep)
    have hdist :
        (((fun xy : X × X ↦ dist xy.1 xy.2) ∘
          fun z : ℕ × ℕ ↦ ((seq ∘ Prod.fst) z, (seq ∘ Prod.snd) z)) : ℕ × ℕ →. ℝ) =
        ((fun p : ℕ × ℕ ↦
          dist (⟨seq p.1, hseq_sub ⟨p.1, rfl⟩⟩ : Y) ⟨seq p.2, hseq_sub ⟨p.2, rfl⟩⟩) :
            ℕ × ℕ →. ℝ) := by
      funext p; simp [Subtype.dist_eq]
    rw [← hdist]
    exact M.isComputableMap_dist.comp_total (h1.prodMk_total h2)

/-- Value of `(subspaceComputableMetricSpace ...).denseSeq i`. -/
@[simp] theorem subspaceComputableMetricSpace_denseSeq {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (Y : Set X) (seq : ℕ → X)
    (hseq_comp : IsComputableMap Representation.natRep M.cauchyRep (seq : ℕ →. X))
    (hseq_sub : Set.range seq ⊆ Y) (hY_sub : Y ⊆ closure (Set.range seq)) (i : ℕ) :
    ((subspaceComputableMetricSpace M Y seq hseq_comp hseq_sub hY_sub).denseSeq i).1 = seq i := by
  rfl

/-- Formal inclusion `sqsubset₀` of `inducedBasisNum M.stdBallNum Y` with respect to the
subspace standard ball numbering (Section 2, L594–595). -/
def subspaceFormalIncl₀ {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (seq : ℕ → X) (a b : ℕ) : Prop :=
  dist (seq b.unpair.1) (M.denseSeq a.unpair.1) + (posRatNum a.unpair.2 : ℝ) <
    (posRatNum b.unpair.2 : ℝ)

/-- Definitional equality for `subspaceFormalIncl₀`. -/
theorem subspaceFormalIncl₀_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (seq : ℕ → X) (a b : ℕ) :
    subspaceFormalIncl₀ M seq a b =
      (dist (seq b.unpair.1) (M.denseSeq a.unpair.1) + (posRatNum a.unpair.2 : ℝ) <
        (posRatNum b.unpair.2 : ℝ)) := by rfl

/-- Formal inclusion `sqsubset₁` of the subspace standard ball numbering with respect to
`inducedBasisNum M.stdBallNum Y` (Section 2, L596–597). -/
def subspaceFormalIncl₁ {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (seq : ℕ → X) (a b : ℕ) : Prop :=
  dist (M.denseSeq b.unpair.1) (seq a.unpair.1) + (posRatNum a.unpair.2 : ℝ) <
    (posRatNum b.unpair.2 : ℝ)

/-- Definitional equality for `subspaceFormalIncl₁`. -/
theorem subspaceFormalIncl₁_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (seq : ℕ → X) (a b : ℕ) :
    subspaceFormalIncl₁ M seq a b =
      (dist (M.denseSeq b.unpair.1) (seq a.unpair.1) + (posRatNum a.unpair.2 : ℝ) <
        (posRatNum b.unpair.2 : ℝ)) := by rfl

/-- `subspaceFormalIncl₀` is c.e. (`IsCERel`). -/
theorem isCERel_subspaceFormalIncl₀ {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (seq : ℕ → X) (hseq_comp : IsComputableMap Representation.natRep M.cauchyRep (seq : ℕ →. X)) :
    IsCERel (subspaceFormalIncl₀ M seq) := by
  rw [isCERel_iff]
  have h1 := hseq_comp.comp_total
    (isComputableMap_natPair_to_nat (computable_unpair1.comp Computable.snd))
  have h2 := M.isComputableMap_denseSeq.comp_total
    (isComputableMap_natPair_to_nat (computable_unpair1.comp Computable.fst))
  have hq : Computable fun p : ℕ × ℕ ↦ posRatNum p.2.unpair.2 - posRatNum p.1.unpair.2 :=
    computable_rat_sub.comp
      (computable_posRatNum.comp (computable_unpair2.comp Computable.snd))
      (computable_posRatNum.comp (computable_unpair2.comp Computable.fst))
  refine (rePred_natProd_real_lt_rat (M.isComputableMap_dist.comp_total (h1.prodMk_total h2))
    hq).of_eq fun p ↦ ?_
  rw [subspaceFormalIncl₀_def]; push_cast; exact lt_sub_iff_add_lt

/-- `subspaceFormalIncl₁` is c.e. (`IsCERel`). -/
theorem isCERel_subspaceFormalIncl₁ {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (seq : ℕ → X) (hseq_comp : IsComputableMap Representation.natRep M.cauchyRep (seq : ℕ →. X)) :
    IsCERel (subspaceFormalIncl₁ M seq) := by
  rw [isCERel_iff]
  have h1 := M.isComputableMap_denseSeq.comp_total
    (isComputableMap_natPair_to_nat (computable_unpair1.comp Computable.snd))
  have h2 := hseq_comp.comp_total
    (isComputableMap_natPair_to_nat (computable_unpair1.comp Computable.fst))
  have hq : Computable fun p : ℕ × ℕ ↦ posRatNum p.2.unpair.2 - posRatNum p.1.unpair.2 :=
    computable_rat_sub.comp
      (computable_posRatNum.comp (computable_unpair2.comp Computable.snd))
      (computable_posRatNum.comp (computable_unpair2.comp Computable.fst))
  refine (rePred_natProd_real_lt_rat (M.isComputableMap_dist.comp_total (h1.prodMk_total h2))
    hq).of_eq fun p ↦ ?_
  rw [subspaceFormalIncl₁_def]; push_cast; exact lt_sub_iff_add_lt

/-- `subspaceFormalIncl₀` is a refined inclusion of `inducedBasisNum M.stdBallNum Y` with
respect to `(subspaceComputableMetricSpace M Y seq ...).stdBallNum` (Lemma 2, L594–616). -/
theorem isRefinedInclusion_subspaceFormalIncl₀ {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (Y : Set X) (seq : ℕ → X)
    (hseq_comp : IsComputableMap Representation.natRep M.cauchyRep (seq : ℕ →. X))
    (hseq_sub : Set.range seq ⊆ Y) (hY_sub : Y ⊆ closure (Set.range seq)) :
    IsRefinedInclusion (inducedBasisNum M.stdBallNum Y)
      (subspaceComputableMetricSpace M Y seq hseq_comp hseq_sub hY_sub).stdBallNum
      (subspaceFormalIncl₀ M seq) := by
  let subM := subspaceComputableMetricSpace M Y seq hseq_comp hseq_sub hY_sub
  rw [isRefinedInclusion_iff, isFormalInclusion_iff, formalInclAx1_iff]
  refine ⟨fun a b hab y hy ↦ ?_, fun b y hy ↦ ?_⟩
  · rw [subspaceFormalIncl₀_def] at hab
    rw [inducedBasisNum_apply, Set.mem_preimage, M.stdBallNum_apply, Metric.mem_ball] at hy
    rw [subM.stdBallNum_apply, Metric.mem_ball, Subtype.dist_eq,
      subspaceComputableMetricSpace_denseSeq]
    exact (dist_triangle_right y.1 (seq b.unpair.1) (M.denseSeq a.unpair.1)).trans_lt (by linarith)
  · rw [subM.stdBallNum_apply, Metric.mem_ball, Subtype.dist_eq,
      subspaceComputableMetricSpace_denseSeq] at hy
    have hgap : (0 : ℝ) < (posRatNum b.unpair.2 : ℝ) - dist y.1 (seq b.unpair.1) := sub_pos.mpr hy
    obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (show (0 : ℝ) <
      ((posRatNum b.unpair.2 : ℝ) - dist y.1 (seq b.unpair.1)) / 2 by linarith)
    have hq_rat : (0 : ℚ) < q := by exact_mod_cast hq_pos
    obtain ⟨_, ⟨k, rfl⟩, hky⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq y.1) q hq_pos
    let l := posRatCode q
    refine ⟨Nat.pair k l, ?_, ?_⟩
    · rw [inducedBasisNum_apply, Set.mem_preimage, M.stdBallNum_apply, Nat.unpair_pair,
        posRatNum_posRatCode hq_rat, Metric.mem_ball]
      simpa [dist_comm] using hky
    · rw [subspaceFormalIncl₀_def, Nat.unpair_pair, posRatNum_posRatCode hq_rat]
      have htri := dist_triangle (seq b.unpair.1) y.1 (M.denseSeq k)
      rw [dist_comm (seq b.unpair.1) y.1] at htri
      linarith

/-- `subspaceFormalIncl₁` is a refined inclusion of the subspace standard ball numbering with
respect to `inducedBasisNum M.stdBallNum Y` (Lemma 2, L596–625). -/
theorem isRefinedInclusion_subspaceFormalIncl₁ {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (Y : Set X) (seq : ℕ → X)
    (hseq_comp : IsComputableMap Representation.natRep M.cauchyRep (seq : ℕ →. X))
    (hseq_sub : Set.range seq ⊆ Y) (hY_sub : Y ⊆ closure (Set.range seq)) :
    IsRefinedInclusion
      (subspaceComputableMetricSpace M Y seq hseq_comp hseq_sub hY_sub).stdBallNum
      (inducedBasisNum M.stdBallNum Y)
      (subspaceFormalIncl₁ M seq) := by
  let subM := subspaceComputableMetricSpace M Y seq hseq_comp hseq_sub hY_sub
  rw [isRefinedInclusion_iff, isFormalInclusion_iff, formalInclAx1_iff]
  refine ⟨fun a b hab y hy ↦ ?_, fun b y hy ↦ ?_⟩
  · rw [subspaceFormalIncl₁_def] at hab
    rw [subM.stdBallNum_apply, Metric.mem_ball, Subtype.dist_eq,
      subspaceComputableMetricSpace_denseSeq] at hy
    rw [inducedBasisNum_apply, Set.mem_preimage, M.stdBallNum_apply, Metric.mem_ball]
    have htri := dist_triangle y.1 (seq a.unpair.1) (M.denseSeq b.unpair.1)
    rw [dist_comm (seq a.unpair.1) (M.denseSeq b.unpair.1)] at htri
    linarith
  · rw [inducedBasisNum_apply, Set.mem_preimage, M.stdBallNum_apply, Metric.mem_ball] at hy
    have hgap : (0 : ℝ) < (posRatNum b.unpair.2 : ℝ) - dist y.1 (M.denseSeq b.unpair.1) :=
      sub_pos.mpr hy
    obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (show (0 : ℝ) <
      ((posRatNum b.unpair.2 : ℝ) - dist y.1 (M.denseSeq b.unpair.1)) / 2 by linarith)
    have hq_rat : (0 : ℚ) < q := by exact_mod_cast hq_pos
    obtain ⟨_, ⟨k, rfl⟩, hky⟩ := Metric.mem_closure_iff.mp (hY_sub y.2) q hq_pos
    let l := posRatCode q
    refine ⟨Nat.pair k l, ?_, ?_⟩
    · rw [subM.stdBallNum_apply, Nat.unpair_pair, posRatNum_posRatCode hq_rat,
        Metric.mem_ball, Subtype.dist_eq, subspaceComputableMetricSpace_denseSeq]
      simpa [dist_comm] using hky
    · rw [subspaceFormalIncl₁_def, Nat.unpair_pair, posRatNum_posRatCode hq_rat]
      have htri := dist_triangle (M.denseSeq b.unpair.1) y.1 (seq k)
      rw [dist_comm (M.denseSeq b.unpair.1) y.1] at htri
      linarith

/-- Equivalence `openSetRep (inducedBasisNum M.stdBallNum Y) ≡ openSetRep β` for effectively
separable subsets `Y ⊆ X` (Section 2, L626). -/
theorem computablyEquiv_openSetRep_subspace {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (Y : Set X) (seq : ℕ → X)
    (hseq_comp : IsComputableMap Representation.natRep M.cauchyRep (seq : ℕ →. X))
    (hseq_sub : Set.range seq ⊆ Y) (hY_sub : Y ⊆ closure (Set.range seq)) :
    (openSetRep (inducedBasisNum M.stdBallNum Y)).ComputablyEquiv
      (openSetRep (subspaceComputableMetricSpace M Y seq hseq_comp hseq_sub hY_sub).stdBallNum) :=
  Representation.computablyEquiv_iff.mpr
    ⟨repLe_iff.mp (repLe_openSetRep_of_isRefinedInclusion
        (isCERel_subspaceFormalIncl₁ M seq hseq_comp)
        (isRefinedInclusion_subspaceFormalIncl₁ M Y seq hseq_comp hseq_sub hY_sub)),
     repLe_iff.mp (repLe_openSetRep_of_isRefinedInclusion
        (isCERel_subspaceFormalIncl₀ M seq hseq_comp)
        (isRefinedInclusion_subspaceFormalIncl₀ M Y seq hseq_comp hseq_sub hY_sub))⟩

end SubspaceSeparability

end Papers.arxiv_1801_10280
