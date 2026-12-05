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

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_1801_10280.DugundjiConstruction
public import Papers.arxiv_1801_10280.EffParacompactness
public import Papers.arxiv_1801_10280.LFShrink
public import Papers.arxiv_1801_10280.NonarchimedeanRetractMain
public import Papers.arxiv_1801_10280.ZeroDimRetractConverse
public import Papers.arxiv_1801_10280.ZeroDimSubsetsEquiv

import PaperLib.Computability.Primrec.NormalForm
import PaperLib.Topology.Dimension.ZeroDimensional
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Papers.arxiv_1801_10280.CompTools
import Papers.arxiv_1801_10280.CompactHyperspace
import Papers.arxiv_1801_10280.SeparationT4
import TauCeti.Computability.RE

/-!
# Unconditional Non-Vacuity Witnesses on `ℚ_[2]`

Unconditional, non-degenerate joint-hypothesis witnesses on `ℚ_[2]` (`padicComputableMetricSpace 2`)
for the headline theorems of Robert Kenny, *"Dugundji systems and a retract characterization of
effective zero-dimensionality"* (`arXiv:1801.10280v5`): Theorem 2
(`nonvacuity_thm_b_padic2`), `zeroDimSubsets_computable_tfae`
(`nonvacuity_zeroDimSubsets_tfae_padic2`), Proposition 4 and Theorem 1
(`nonvacuity_thm_a_padic2`), Proposition 5 and Corollary 3
(`nonvacuity_prn_aconverse_padic2`), Lemma 6 and Proposition 1
(`nonvacuity_effParac_lfShrink_padic2`), and Proposition 2
(`nonvacuity_dugundji_padic2`).
-/

public section

open scoped Topology NNReal ENNReal
open Weihrauch Computability TopologicalSpace

namespace Papers.arxiv_1801_10280

/-! ### Zero-dimensionality and compact closed balls in `ℚ_[p]` -/

section PadicTopology

/-- Every subset of `ℚ_[p]` is zero-dimensional (ultrametric closed balls are clopen). -/
theorem zeroDimensionalSpace_subspace_padic (p : ℕ) [Fact p.Prime] (S : Set ℚ_[p]) :
    ZeroDimensionalSpace S := by
  rw [Metric.zeroDimensionalSpace_iff_forall_pos_exists_isClopen_dist_le]
  intro x ε hε
  have hcl := IsUltrametricDist.isClopen_closedBall x.1 (ne_of_gt (half_pos hε))
  refine ⟨(Subtype.val : S → ℚ_[p]) ⁻¹' Metric.closedBall x.1 (ε / 2),
    ⟨hcl.isClosed.preimage continuous_subtype_val, hcl.isOpen.preimage continuous_subtype_val⟩,
    Metric.mem_closedBall_self (half_pos hε).le, fun y hy z hz ↦ ?_⟩
  rw [Subtype.dist_eq]
  have hy' : dist y.1 x.1 ≤ ε / 2 := Metric.mem_closedBall.mp hy
  have hz' : dist z.1 x.1 ≤ ε / 2 := Metric.mem_closedBall.mp hz
  rw [dist_comm] at hz'; linarith [dist_triangle y.1 x.1 z.1]

/-- The `p`-adic field `ℚ_[p]` is zero-dimensional. -/
theorem zeroDimensionalSpace_padic (p : ℕ) [Fact p.Prime] : ZeroDimensionalSpace ℚ_[p] := by
  rw [Metric.zeroDimensionalSpace_iff_forall_pos_exists_isClopen_dist_le]
  intro x ε hε
  refine ⟨Metric.closedBall x (ε / 2),
    IsUltrametricDist.isClopen_closedBall x (ne_of_gt (half_pos hε)),
    Metric.mem_closedBall_self (half_pos hε).le, fun y hy z hz ↦ ?_⟩
  have hy' := Metric.mem_closedBall.mp hy; have hz' := Metric.mem_closedBall.mp hz
  rw [dist_comm] at hz'; linarith [dist_triangle y x z]

/-- Every closed dyadic ball `Metric.closedBall x (2 ^ (-N))` in `ℚ_[p]` is compact. -/
theorem isCompact_closedBall_padic (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (N : ℕ) :
    IsCompact (Metric.closedBall x ((2 : ℝ) ^ (-(N : ℤ)))) := isCompact_closedBall x _

end PadicTopology

/-! ### Computability of `(x, N) ↦ closedBall x (2 ^ (-N))` into `coverRep` on `ℚ_[2]` -/

section PadicCoverMap

private lemma cK {α β : Type*} [Primcodable α] [Primcodable β] (b : β) :
    Computable fun _ : α ↦ b := Computable.const b
private lemma c1 {α β : Type*} [Primcodable α] [Primcodable β] :
    Computable fun p : α × β ↦ p.1 := Computable.fst
private lemma c2 {α β : Type*} [Primcodable α] [Primcodable β] :
    Computable fun p : α × β ↦ p.2 := Computable.snd

private lemma computable_natCast_rat : Computable (Nat.cast : ℕ → ℚ) := by
  refine (computable_ite_bool (comp_eq Computable.id (cK 0)) (cK (0 : ℚ))
    (computable_posRatNum.comp (comp_npair Primrec.pred.to_comp (cK 0)))).of_eq fun n ↦ ?_
  cases n <;> simp [posRatNum_def]

private def anyTrue {α : Type*} (P : α → ℕ → Bool) (a : α) (b : ℕ) : Bool :=
  !allTrue (fun x y ↦ !P x y) a b

private lemma anyTrue_eq_true_iff {α : Type*} {P : α → ℕ → Bool} {a : α} {b : ℕ} :
    anyTrue P a b = true ↔ ∃ y < b, P a y = true := by
  simp only [anyTrue, Bool.not_eq_true', Bool.eq_false_iff, allTrue_eq_true_iff, ne_eq, not_forall]
  exact exists_congr fun y ↦ by cases P a y <;> simp

private lemma computable_anyTrue {α : Type*} [Primcodable α] {P : α → ℕ → Bool}
    (hP : Computable₂ P) : Computable₂ (anyTrue P) :=
  Computable₂.mk <| (comp_not ((computable_allTrue (comp_not hP).to₂).comp c1 c2)).of_eq fun _ ↦ rfl

private lemma padic2_norm_two : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))

private lemma padic2_norm_two_pow (n : ℕ) : ‖(2 : ℚ_[2]) ^ n‖ = (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [norm_pow, padic2_norm_two, inv_pow, ← zpow_natCast, ← zpow_neg]

private lemma padic2_dist_rat (q r : ℚ) :
    dist (q : ℚ_[2]) (r : ℚ_[2]) = (padicNorm 2 (q - r) : ℝ) := by
  rw [dist_eq_norm, ← Rat.cast_sub, Padic.eq_padicNorm]

private lemma padic2_norm_natCast_le_one (j : ℕ) : ‖(j : ℚ_[2])‖ ≤ 1 := by
  have h : ((j : ℤ_[2]) : ℚ_[2]) = (j : ℚ_[2]) := by simp
  rw [← h]; exact PadicInt.norm_le_one (j : ℤ_[2])

private lemma padic_appr_bound (z : ℤ_[2]) (m : ℕ) :
    ‖(z : ℚ_[2]) - ((z.appr m : ℚ) : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec m z)
  have hcoe : (z : ℚ_[2]) - ((z.appr m : ℚ) : ℚ_[2]) = (2 : ℚ_[2]) ^ m * (r : ℚ_[2]) := by
    have h := congrArg (algebraMap ℤ_[2] ℚ_[2]) hr
    simp only [map_sub, map_mul, map_pow, map_natCast] at h
    simpa [Rat.cast_natCast] using h
  rw [hcoe, norm_mul, padic2_norm_two_pow]
  exact mul_le_of_le_one_right (zpow_nonneg (by norm_num) _) (PadicInt.norm_le_one r)

private noncomputable def padicCoverAtom (c N k m j a : ℕ) : Bool :=
  decide (a ∈ Finset.equivBitIndices k) &&
    decide (padicNorm 2 (Denumerable.ofNat ℚ c + (j : ℚ) * (2 : ℚ) ^ N -
      Denumerable.ofNat ℚ a.unpair.1) < posRatNum a.unpair.2) &&
    decide ((1 : ℚ) / 2 ^ (N + m) < posRatNum a.unpair.2)

private noncomputable def padicCoverCheck (c N k m : ℕ) : Bool :=
  allTrue (fun (p : (ℕ × ℕ) × (ℕ × ℕ)) (j : ℕ) ↦
    anyTrue (fun (q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (a : ℕ) ↦
      padicCoverAtom q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2 a) (p, j) (p.2.1 + 1))
    ((c, N), (k, m)) (2 ^ m)

private lemma computable_padicCoverCheck :
    Computable fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ padicCoverCheck p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hatom : Computable₂ fun (q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (a : ℕ) ↦
      padicCoverAtom q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2 a := by
    let T := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ
    have hc : Computable fun x : T ↦ x.1.1.1.1 := c1.comp (c1.comp (c1.comp c1))
    have hN : Computable fun x : T ↦ x.1.1.1.2 := c2.comp (c1.comp (c1.comp c1))
    have hk : Computable fun x : T ↦ x.1.1.2.1 := c1.comp (c2.comp (c1.comp c1))
    have hm : Computable fun x : T ↦ x.1.1.2.2 := c2.comp (c2.comp (c1.comp c1))
    have hj : Computable fun x : T ↦ x.1.2 := c2.comp c1
    have ha : Computable fun x : T ↦ x.2 := c2
    have hrad := computable_posRatNum.comp (computable_unpair2.comp ha)
    have hpt := computable_rat_sub.comp (computable_rat_add.comp ((Computable.ofNat ℚ).comp hc)
      (computable_rat_mul.comp (computable_natCast_rat.comp hj)
        (computable_rat_pow.comp (cK (2 : ℚ)) hN)))
      ((Computable.ofNat ℚ).comp (computable_unpair1.comp ha))
    exact (comp_and (comp_and (Primrec.mem_equivBitIndices.decide.to_comp.comp hk ha)
      (computable_rat_lt_decide.comp (((computable_padicNorm 2).comp hpt).pair hrad)))
      (computable_rat_lt_decide.comp ((computable_rat_div.comp (cK (1 : ℚ))
        (computable_rat_pow.comp (cK (2 : ℚ)) (comp_add hN hm))).pair hrad))).to₂.of_eq fun _ ↦ rfl
  exact ((computable_allTrue ((computable_anyTrue hatom).comp Computable.id
    (Computable.succ.comp (c1.comp (c2.comp c1)))).to₂).comp Computable.id
    (Primrec.nat_pow.to_comp.comp (cK 2) (c2.comp c2))).of_eq fun _ ↦ rfl

private lemma isIdealCover_padic_closedBall_iff (c N k : ℕ) :
    IsIdealCover (padicComputableMetricSpace 2).stdBallNum
      (Metric.closedBall ((Denumerable.ofNat ℚ c : ℚ) : ℚ_[2]) ((2 : ℝ) ^ (-(N : ℤ)))) k ↔
      ∃ m : ℕ, padicCoverCheck c N k m = true := by
  let q : ℚ := Denumerable.ofNat ℚ c
  let K : Set ℚ_[2] := Metric.closedBall (q : ℚ_[2]) ((2 : ℝ) ^ (-(N : ℤ)))
  have htwoN := padic2_norm_two_pow N; have htwoN_ne : (2 : ℚ_[2]) ^ N ≠ 0 :=
    pow_ne_zero N (by norm_num)
  constructor
  · intro hcov; rw [isIdealCover_def] at hcov
    have hex : ∀ y : K, ∃ am : ℕ × ℕ, am.1 ∈ Finset.equivBitIndices k ∧
        dist y.1 ((padicComputableMetricSpace 2).denseSeq am.1.unpair.1) <
          (posRatNum am.1.unpair.2 : ℝ) ∧
        (2 : ℝ) ^ (-((N + am.2 : ℕ) : ℤ)) < (posRatNum am.1.unpair.2 : ℝ) := fun y ↦ by
      obtain ⟨a, ha, hya⟩ := Set.mem_iUnion₂.mp (hcov y.2)
      rw [ComputableMetricSpace.stdBallNum_apply, Metric.mem_ball] at hya
      have hpos : (0 : ℝ) < (posRatNum a.unpair.2 : ℝ) := by exact_mod_cast posRatNum_pos a.unpair.2
      obtain ⟨m, hm⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by positivity) (by norm_num)).comp (Filter.tendsto_add_atTop_nat N)).eventually
        (gt_mem_nhds hpos)).exists
      exact ⟨(a, m), ha, hya, by
        simpa only [Function.comp_apply, zpow_neg, zpow_natCast, inv_pow, add_comm m N] using hm⟩
    classical
    choose am ham using hex
    obtain ⟨s, hs⟩ := (isCompact_closedBall_padic 2 (q : ℚ_[2]) N).elim_finite_subcover
      (fun y : K ↦ Metric.closedBall y.1 ((2 : ℝ) ^ (-((N + (am y).2 : ℕ) : ℤ))))
      (fun y ↦ IsUltrametricDist.isOpen_closedBall y.1
        (ne_of_gt (zpow_pos (by norm_num : (0 : ℝ) < 2) _)))
      (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩,
        Metric.mem_closedBall_self (zpow_nonneg (by norm_num) _)⟩)
    let m : ℕ := s.sup fun y ↦ (am y).2
    refine ⟨m, ?_⟩; rw [padicCoverCheck, allTrue_eq_true_iff]; intro j _; rw [anyTrue_eq_true_iff]
    let w : ℚ_[2] := ((q + (j : ℚ) * (2 : ℚ) ^ N : ℚ) : ℚ_[2])
    have hwK : w ∈ K := by
      rw [Metric.mem_closedBall, dist_eq_norm, show w - (q : ℚ_[2]) = (j : ℚ_[2]) * (2 : ℚ_[2]) ^ N
        by simp [w], norm_mul, htwoN]
      exact mul_le_of_le_one_left (zpow_nonneg (by norm_num) _) (padic2_norm_natCast_le_one j)
    obtain ⟨y, hys, hwy⟩ := Set.mem_iUnion₂.mp (hs hwK)
    obtain ⟨ha_mem, hy_ball, hmy_lt⟩ := ham y
    refine ⟨(am y).1, mem_equivBitIndices_lt_succ ha_mem, ?_⟩
    simp only [padicCoverAtom, Bool.and_eq_true, decide_eq_true_eq]
    have hle_m : (am y).2 ≤ m := Finset.le_sup (f := fun y ↦ (am y).2) hys
    have hpow_le : (2 : ℝ) ^ (-((N + m : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((N + (am y).2 : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hdist_w : dist w ((padicComputableMetricSpace 2).denseSeq (am y).1.unpair.1) <
        (posRatNum (am y).1.unpair.2 : ℝ) :=
      (dist_triangle_max w y.1 _).trans_lt
        (max_lt ((Metric.mem_closedBall.mp hwy).trans_lt hmy_lt) hy_ball)
    refine ⟨⟨ha_mem, ?_⟩, ?_⟩
    · rw [← Rat.cast_lt (K := ℝ), ← padic2_dist_rat]
      simpa only [w, padicComputableMetricSpace_denseSeq] using hdist_w
    · rw [← Rat.cast_lt (K := ℝ), Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
        one_div, ← zpow_natCast, ← zpow_neg]
      exact hpow_le.trans_lt hmy_lt
  · rintro ⟨m, hm⟩; rw [padicCoverCheck, allTrue_eq_true_iff] at hm
    rw [isIdealCover_def]; intro y hy; rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hz_norm : ‖(y - (q : ℚ_[2])) / (2 : ℚ_[2]) ^ N‖ ≤ 1 := by
      rw [norm_div, htwoN]; exact (div_le_one (zpow_pos (by norm_num) _)).mpr hy
    let z : ℤ_[2] := ⟨(y - (q : ℚ_[2])) / (2 : ℚ_[2]) ^ N, hz_norm⟩
    let j : ℕ := z.appr m
    obtain ⟨a, _, ha_ok⟩ := anyTrue_eq_true_iff.mp (hm j (PadicInt.appr_lt z m))
    simp only [padicCoverAtom, Bool.and_eq_true, decide_eq_true_eq] at ha_ok
    obtain ⟨⟨ha_mem, hlt1⟩, hlt2⟩ := ha_ok
    refine Set.mem_iUnion₂.mpr ⟨a, ha_mem, ?_⟩
    rw [ComputableMetricSpace.stdBallNum_apply, Metric.mem_ball]
    let w : ℚ_[2] := ((q + (j : ℚ) * (2 : ℚ) ^ N : ℚ) : ℚ_[2])
    have hdw_a : dist w ((padicComputableMetricSpace 2).denseSeq a.unpair.1) <
        (posRatNum a.unpair.2 : ℝ) := by
      rw [padicComputableMetricSpace_denseSeq, padic2_dist_rat]; exact_mod_cast hlt1
    have hdy_w : dist y w ≤ (2 : ℝ) ^ (-((N + m : ℕ) : ℤ)) := by
      rw [dist_eq_norm, show y - w = (2 : ℚ_[2]) ^ N * ((z : ℚ_[2]) - ((j : ℚ) : ℚ_[2])) by
        have hzval : (z : ℚ_[2]) = (y - (q : ℚ_[2])) / (2 : ℚ_[2]) ^ N := rfl
        rw [hzval]; simp only [w, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
        field_simp [htwoN_ne]; ring, norm_mul, htwoN]
      calc (2 : ℝ) ^ (-(N : ℤ)) * ‖(z : ℚ_[2]) - ((j : ℚ) : ℚ_[2])‖
          ≤ (2 : ℝ) ^ (-(N : ℤ)) * (2 : ℝ) ^ (-(m : ℤ)) :=
            mul_le_mul_of_nonneg_left (padic_appr_bound z m) (zpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (-((N + m : ℕ) : ℤ)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    have hpow_lt : (2 : ℝ) ^ (-((N + m : ℕ) : ℤ)) < (posRatNum a.unpair.2 : ℝ) := by
      have hlt2' : (((1 : ℚ) / 2 ^ (N + m) : ℚ) : ℝ) < (posRatNum a.unpair.2 : ℝ) := by
        exact_mod_cast hlt2
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, one_div] at hlt2'
      rwa [zpow_neg, zpow_natCast]
    exact (dist_triangle_max y w _).trans_lt (max_lt (hdy_w.trans_lt hpow_lt) hdw_a)

/-- The map `(x, N) ↦ closedBall x (2 ^ (-N))` on `ℚ_[2]` is computable into `coverRep`,
fulfilling the `hβ` hypothesis of Theorem 2. -/
theorem isComputableMap_closedBall_coverRep_padic2 :
    IsComputableMap ((padicComputableMetricSpace 2).cauchyRep.prod Representation.natRep)
      (padicComputableMetricSpace 2).coverRep
      ((fun xN : ℚ_[2] × ℕ ↦
        (⟨Metric.closedBall xN.1 ((2 : ℝ) ^ (-(xN.2 : ℤ))),
          isCompact_closedBall_padic 2 xN.1 xN.2⟩ : CompactSets ℚ_[2])) :
        ℚ_[2] × ℕ →. CompactSets ℚ_[2]) := by
  let fallback (c N : ℕ) : ℕ := 2 ^ (Nat.pair c (posRatCode ((2 : ℚ) / 2 ^ N)))
  let step (u : List ℕ) (n : ℕ) : ℕ :=
    let N := u.getD 1 0; let c := u.getD (2 * N) 0
    if padicCoverCheck c N n.unpair.1 n.unpair.2 = true then n.unpair.1 else fallback c N
  have hN_c : Computable fun p : List ℕ × ℕ ↦ p.1.getD 1 0 := comp_getD 0 c1 (cK 1)
  have hc_c : Computable fun p : List ℕ × ℕ ↦ p.1.getD (2 * p.1.getD 1 0) 0 :=
    comp_getD 0 c1 (comp_mul (cK 2) hN_c)
  have hstep_c : Computable₂ step :=
    (computable_ite_bool (computable_padicCoverCheck.comp ((hc_c.pair hN_c).pair
      ((computable_unpair1.comp c2).pair (computable_unpair2.comp c2))))
      (computable_unpair1.comp c2) (Primrec.nat_pow.to_comp.comp (cK 2)
        (comp_npair hc_c (computable_posRatCode.comp (computable_rat_div.comp (cK (2 : ℚ))
          (computable_rat_pow.comp (cK (2 : ℚ)) hN_c)))))).to₂.of_eq fun _ ↦ rfl
  let F (w : ℕ → ℕ) (n : ℕ) : ℕ :=
    let N := w 1; let c := w (2 * N)
    if padicCoverCheck c N n.unpair.1 n.unpair.2 = true then n.unpair.1 else fallback c N
  have hF_c : IsType2Computable (fun w ↦ Part.some (F w)) :=
    isType2Computable_of_twoStageRead (F := F) (cK 1)
      (comp_add (comp_mul (cK 2) c1) (cK 1)).to₂ hstep_c fun p _ ↦ by
        dsimp only [step, F]
        have h1 : (prefixWord p (max (1 + 1) (2 * p 1 + 1))).getD 1 0 = p 1 :=
          getD_prefixWord p (lt_max_of_lt_left (by omega)) 0
        rw [h1, getD_prefixWord p (lt_max_of_lt_right (by omega)) 0]
  refine isComputableMap_iff.mpr ⟨_, hF_c, isRealizer_lift_iff.mpr fun w ⟨x, N⟩ hxN ↦ ?_⟩
  obtain ⟨hx, hN⟩ := Representation.mem_prod_iff.mp hxN
  rw [Representation.mem_natRep_iff, ← sndStream_eq_oddSubseq, sndStream_apply] at hN
  let c : ℕ := evenSubseq w N; have hw1 : w 1 = N := hN.symm; have hw2N : w (2 * N) = c := rfl
  have hball_eq : Metric.closedBall x ((2 : ℝ) ^ (-(N : ℤ))) =
      Metric.closedBall ((Denumerable.ofNat ℚ c : ℚ) : ℚ_[2]) ((2 : ℝ) ^ (-(N : ℤ))) := by
    have hd := (padicComputableMetricSpace 2).dist_denseSeq_le_of_mem_cauchyRep hx N
    rw [padicComputableMetricSpace_denseSeq] at hd
    exact IsUltrametricDist.closedBall_eq_of_mem (Metric.mem_closedBall.mpr hd)
  have hfb_cov : IsIdealCover (padicComputableMetricSpace 2).stdBallNum
      (Metric.closedBall ((Denumerable.ofNat ℚ c : ℚ) : ℚ_[2]) ((2 : ℝ) ^ (-(N : ℤ))))
      (fallback c N) := by
    rw [isIdealCover_def]; intro y hy
    have hbit : Nat.pair c (posRatCode ((2 : ℚ) / 2 ^ N)) ∈
        Finset.equivBitIndices (fallback c N) := by
      dsimp only [fallback]
      have hs : ({Nat.pair c (posRatCode ((2 : ℚ) / 2 ^ N))} : Finset ℕ).sum (fun i ↦ 2 ^ i) =
          2 ^ Nat.pair c (posRatCode ((2 : ℚ) / 2 ^ N)) := by simp
      rw [← hs, ← Finset.equivBitIndices_symm_apply, Finset.equivBitIndices.apply_symm_apply]
      exact Finset.mem_singleton_self _
    refine Set.mem_iUnion₂.mpr ⟨_, hbit, ?_⟩
    rw [ComputableMetricSpace.stdBallNum_apply, Nat.unpair_pair,
      posRatNum_posRatCode (by positivity), padicComputableMetricSpace_denseSeq, Metric.mem_ball,
      show (((2 : ℚ) / 2 ^ N : ℚ) : ℝ) = 2 * (2 : ℝ) ^ (-(N : ℤ)) by
        rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]]
    linarith [Metric.mem_closedBall.mp hy, zpow_pos (by norm_num : (0 : ℝ) < 2) (-(N : ℤ))]
  refine ⟨F w, Part.mem_some _, (padicComputableMetricSpace 2).mem_coverRep_iff.mpr fun k ↦ ?_⟩
  change IsIdealCover _ (Metric.closedBall x ((2 : ℝ) ^ (-(N : ℤ)))) k ↔ _
  rw [hball_eq, isIdealCover_padic_closedBall_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨Nat.pair k m, by simp only [F, hw1, hw2N, Nat.unpair_pair, hm, ite_true]⟩
  · rintro ⟨n, rfl⟩; dsimp only [F]; rw [hw1, hw2N]
    split_ifs with hchk
    · exact ⟨n.unpair.2, hchk⟩
    · exact (isIdealCover_padic_closedBall_iff c N (fallback c N)).mp hfb_cov

end PadicCoverMap

/-! ### Non-vacuity witness for Theorem 2 on `ℚ_[2]` -/

section NonVacuityThmB

private lemma padic2_two_inv_not_mem_unitBall :
    (2 : ℚ_[2])⁻¹ ∉ Metric.closedBall (0 : ℚ_[2]) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_inv, padic2_norm_two]; norm_num

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 2
(`isComputableProblem_nonarchimedeanRetractOp`) on `ℚ_[2]`, with proper nonempty closed
`A = Metric.closedBall (0 : ℚ_[2]) 1` and nonconstant retraction map. -/
theorem nonvacuity_thm_b_padic2 :
    ZeroDimensionalSpace ℚ_[2] ∧
    (∀ (x : ℚ_[2]) (N : ℕ), IsCompact (Metric.closedBall x ((2 : ℝ) ^ (-(N : ℤ))))) ∧
    IsComputableProblem (nonarchimedeanRetractOp (padicComputableMetricSpace 2) 2) ∧
    ∃ z : NonarchRetractInput (padicComputableMetricSpace 2) 2,
      z ∈ (nonarchimedeanRetractOp (padicComputableMetricSpace 2) 2).dom ∧
      z.1.1.1 = Metric.closedBall (0 : ℚ_[2]) 1 ∧
      (0 : ℚ_[2]) ∈ z.1.1.1 ∧ (1 : ℚ_[2]) ∈ z.1.1.1 ∧ (2 : ℚ_[2])⁻¹ ∉ z.1.1.1 ∧
      (nonarchimedeanRetractFun (padicComputableMetricSpace 2) 2 z).apply 0 ≠
        (nonarchimedeanRetractFun (padicComputableMetricSpace 2) 2 z).apply 1 := by
  have : ZeroDimensionalSpace ℚ_[2] := zeroDimensionalSpace_padic 2
  let M2 := padicComputableMetricSpace 2
  have hcomp := isComputableProblem_nonarchimedeanRetractOp M2 2
    (isCompact_closedBall_padic 2) isComputableMap_closedBall_coverRep_padic2
  let A : ClosedSets ℚ_[2] := ⟨Metric.closedBall (0 : ℚ_[2]) 1, Metric.isClosed_closedBall⟩
  have h0A : (0 : ℚ_[2]) ∈ A.1 := Metric.mem_closedBall_self zero_le_one
  have h1A : (1 : ℚ_[2]) ∈ A.1 := by simp [A]
  have hnu : A.1 ≠ Set.univ := fun h ↦
    padic2_two_inv_not_mem_unitBall (by change (2 : ℚ_[2])⁻¹ ∈ A.1; rw [h]; exact Set.mem_univ _)
  obtain ⟨D₀, hD₀⟩ := (dugundjiSystemOneOp_dom M2).symm ▸ Set.mem_univ
    (⟨A, ⟨0, h0A⟩, hnu⟩ : {A : ClosedSets ℚ_[2] // A.1.Nonempty ∧ A.1 ≠ Set.univ})
  have hA_eq : (⋃ i, (D₀.1.1 i).1)ᶜ = A.1 := by
    simpa [dugundjiProj_val_val] using congrArg Subtype.val (mem_dugundjiSystemOneOp_iff.mp hD₀)
  let Yuniv : Set (Set ℚ_[2]) := {Set.univ}
  let δuniv := closedSetSubtypeRep M2 Yuniv (fun Y hY ↦ hY ▸ isClosed_univ)
  obtain ⟨W, hW⟩ := (zdCoverShrinkOp_dom_eq_univ (M := M2) (δY := δuniv)
    (fun Y _ ↦ zeroDimensionalSpace_subspace_padic 2 Y)).symm ▸
    Set.mem_univ (D₀.1.1, (⟨Set.univ, rfl⟩ : {Y : Set ℚ_[2] // Y ∈ Yuniv}))
  obtain ⟨hW_sub, hW_cov, hW_disj⟩ := mem_zdCoverShrinkOp_iff.mp hW
  have hW_union : (⋃ i, (W i).1) = ⋃ i, (D₀.1.1 i).1 := by simpa using hW_cov
  have hD_is : IsDugundjiSystem 1 (⋃ i, (W i).1)ᶜ W D₀.1.2 :=
    { isClosed_A := (isOpen_iUnion fun i ↦ (W i).2).isClosed_compl
      nonempty_A := by rw [hW_union]; exact D₀.2.nonempty_A
      pos_eps := one_pos
      locallyFinite_union := fun x hx ↦ by
        obtain ⟨U, hUo, hxU, hfin⟩ := D₀.2.locallyFinite_union x (hW_union ▸ hx)
        exact ⟨U, hUo, hxU, hfin.subset fun i ⟨y, hyi, hyU⟩ ↦ ⟨y, hW_sub i hyi, hyU⟩⟩
      iUnion_eq_compl := (compl_compl _).symm
      mem_A := fun i ↦ by rw [hW_union]; exact D₀.2.mem_A i
      dist_le := fun i x hx ↦ by rw [hW_union]; exact D₀.2.dist_le i x (hW_sub i hx)
      tendsto_diam_zero := fun n htend ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds
        (D₀.2.tendsto_diam_zero n (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          htend (fun _ ↦ bot_le) fun i ↦ by
            rw [hW_union]; exact le_setEDist fun x hx ↦ setEDist_le_infEDist (hW_sub (n i) hx)))
        (fun _ ↦ bot_le) fun i ↦ Metric.ediam_mono (hW_sub (n i)) }
  let c : ℕ → ℕ → ℚ_[2] := fun i k ↦ if i = k then 1 else 0
  let f := pairwiseDisjointSubCoverPOU M2 2 ⟨W, hW_disj⟩ c
  have hf_pou : IsNonarchimedeanPOU M2 2 W f :=
    isNonarchimedeanPOU_pairwiseDisjointSubCoverPOU M2 2 W ⟨W, hW_disj⟩ c rfl
      (fun i k hne ↦ by have hik : i = k := by by_contra h; simp [c, h] at hne
                        subst hik; exact Set.Subset.rfl)
      (fun i k ↦ by dsimp only [c]; split_ifs <;> simp)
      (fun k _ S hS ↦ by
        rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [c, hik])
          (fun h ↦ absurd (hS k Set.Subset.rfl) h)]; simp [c])
  let hPart : ℚ_[2] →. ℚ_[2] := fun x ↦ ⟨x ∈ A.1, fun _ ↦ x⟩
  let h : RelCont M2.cauchyRep (padicRep 2) IsClosed :=
    ⟨hPart, isContinuousMap_iff.mpr ⟨PFun.id (ℕ → ℕ), IsType2Continuous.id,
      isRealizer_iff.mpr fun p _ _ hxp hy ↦ ⟨p, Part.mem_some p, hy.2 ▸ hxp⟩⟩, A.2⟩
  let tup : NonarchRetractTuple M2 2 := (A, ⟨(W, D₀.1.2), hD_is⟩, f, h)
  have hhImg : tup.hImg = A.1 := by
    ext y; simp only [NonarchRetractTuple.mem_hImg_iff, tup, h, hPart, Part.mem_mk_iff]
    exact ⟨fun ⟨x, hxA, _, hxy⟩ ↦ hxy ▸ hxA, fun hyA ↦ ⟨y, hyA, hyA, rfl⟩⟩
  have hconv : IsUltrametricallyConvex tup.hImg := by
    rw [hhImg, isUltrametricallyConvex_iff_exists_edist_ball]
    refine ⟨0, 1, Or.inl (Set.ext fun x ↦ ?_)⟩
    rw [show A.1 = Metric.closedBall (0 : ℚ_[2]) 1 from rfl, Metric.mem_closedBall, dist_zero_right,
      Set.mem_ofPred_eq, edist_zero_right, ← ENNReal.ofReal_one, ← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff zero_le_one]
  let z : NonarchRetractInput M2 2 := ⟨tup,
    { nonempty_A := ⟨0, h0A⟩, ne_univ_A := hnu
      proj_eq := Subtype.ext (by
        rw [dugundjiProj_val_val]; change (⋃ i, (W i).1)ᶜ = A.1; rw [hW_union, hA_eq])
      isPOU := hf_pou, dom_h_eq := rfl, convex_range := hconv
      isHomeomorph_h := ⟨Homeomorph.setCongr hhImg.symm, fun x ↦ ⟨x.2, rfl⟩⟩ }⟩
  refine ⟨inferInstance, isCompact_closedBall_padic 2, hcomp, z,
    by rw [nonarchimedeanRetractOp_dom]; exact Set.mem_univ z, rfl, h0A, h1A,
    padic2_two_inv_not_mem_unitBall, ?_⟩
  rw [(nonarchimedeanRetractFun_apply_of_mem (z := z) h0A).2.symm,
    (nonarchimedeanRetractFun_apply_of_mem (z := z) h1A).2.symm]; exact zero_ne_one

end NonVacuityThmB

/-! ### Non-vacuity witnesses for `zeroDimSubsets_computable_tfae`, Proposition 4, and Theorem 1 -/

section NonVacuityThmA

private noncomputable def padicBallDisj (b m : ℕ) : Bool :=
  !decide (padicNorm 2 (Denumerable.ofNat ℚ b.unpair.1 - Denumerable.ofNat ℚ m.unpair.1) <
      posRatNum b.unpair.2) &&
    !decide (padicNorm 2 (Denumerable.ofNat ℚ b.unpair.1 - Denumerable.ofNat ℚ m.unpair.1) <
      posRatNum m.unpair.2)

private lemma computable_padicBallDisj : Computable₂ padicBallDisj := by
  have hd : Computable fun p : ℕ × ℕ ↦
      padicNorm 2 (Denumerable.ofNat ℚ p.1.unpair.1 - Denumerable.ofNat ℚ p.2.unpair.1) :=
    (computable_padicNorm 2).comp (computable_rat_sub.comp
      ((Computable.ofNat ℚ).comp (computable_unpair1.comp c1))
      ((Computable.ofNat ℚ).comp (computable_unpair1.comp c2)))
  exact (comp_and
    (comp_not (computable_rat_lt_decide.comp
      (hd.pair (computable_posRatNum.comp (computable_unpair2.comp c1)))))
    (comp_not (computable_rat_lt_decide.comp
      (hd.pair (computable_posRatNum.comp (computable_unpair2.comp c2)))))).to₂.of_eq fun _ ↦ rfl

private lemma openSetOfName_padicBallCompl (m : ℕ) :
    openSetOfName (padicComputableMetricSpace 2).stdBallNum
      (fun b ↦ if padicBallDisj b m = true then b + 1 else 0) =
      ((padicComputableMetricSpace 2).stdBallNum m)ᶜ := by
  ext z
  simp only [mem_openSetOfName_iff, Set.mem_compl_iff, ComputableMetricSpace.stdBallNum_apply,
    Metric.mem_ball]
  constructor
  · rintro ⟨b, hge, hzb⟩
    by_cases hbd : padicBallDisj b m = true
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbd h, Nat.add_sub_cancel] at hzb
      simp only [padicBallDisj, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        not_lt] at hbd
      have hrb : (posRatNum b.unpair.2 : ℝ) ≤ dist ((padicComputableMetricSpace 2).denseSeq
          b.unpair.1) ((padicComputableMetricSpace 2).denseSeq m.unpair.1) := by
        rw [padicComputableMetricSpace_denseSeq, padicComputableMetricSpace_denseSeq,
          padic2_dist_rat]; exact_mod_cast hbd.1
      have hrm : (posRatNum m.unpair.2 : ℝ) ≤ dist ((padicComputableMetricSpace 2).denseSeq
          b.unpair.1) ((padicComputableMetricSpace 2).denseSeq m.unpair.1) := by
        rw [padicComputableMetricSpace_denseSeq, padicComputableMetricSpace_denseSeq,
          padic2_dist_rat]; exact_mod_cast hbd.2
      intro hzm
      have htri := dist_triangle_max ((padicComputableMetricSpace 2).denseSeq b.unpair.1) z
        ((padicComputableMetricSpace 2).denseSeq m.unpair.1)
      rw [dist_comm ((padicComputableMetricSpace 2).denseSeq b.unpair.1) z] at htri
      rcases max_cases (dist z ((padicComputableMetricSpace 2).denseSeq b.unpair.1))
          (dist z ((padicComputableMetricSpace 2).denseSeq m.unpair.1)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbd] at hge; omega
  · intro hzm
    obtain ⟨_, ⟨k, rfl⟩, hzk⟩ := Metric.mem_closure_iff.mp
      ((padicComputableMetricSpace 2).denseRange_denseSeq z)
      (posRatNum m.unpair.2 : ℝ) (by exact_mod_cast posRatNum_pos m.unpair.2)
    let b : ℕ := Nat.pair k m.unpair.2
    have hdk : (posRatNum m.unpair.2 : ℝ) ≤ dist ((padicComputableMetricSpace 2).denseSeq k)
        ((padicComputableMetricSpace 2).denseSeq m.unpair.1) := by
      by_contra hlt; push Not at hlt
      exact hzm ((dist_triangle_max z ((padicComputableMetricSpace 2).denseSeq k) _).trans_lt
        (max_lt hzk hlt))
    have hbd : padicBallDisj b m = true := by
      simp only [padicBallDisj, b, Nat.unpair_pair, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt, and_self]
      rw [← Rat.cast_le (K := ℝ), ← padic2_dist_rat]
      simpa only [padicComputableMetricSpace_denseSeq] using hdk
    exact ⟨b, by simp [hbd], by simpa [b, hbd] using hzk⟩

private theorem isComputableProblem_zdClopenBasisOp_padic2
    {Yset : Set (Set ℚ_[2])} (δY : Representation {Y : Set ℚ_[2] // Y ∈ Yset}) :
    IsComputableProblem (zdClopenBasisOp (padicComputableMetricSpace 2) δY) := by
  let M2 := padicComputableMetricSpace 2
  let qU (m _ : ℕ) : ℕ := m + 1
  let qV (m b : ℕ) : ℕ := if padicBallDisj b m = true then b + 1 else 0
  let qUV : ℕ → ℕ := pairSeq fun m k ↦ interleaveSeq (qU m) (qV m) k
  let qR : ℕ → ℕ := fun m ↦ Nat.pair m m + 1
  let qOut : ℕ → ℕ := interleaveSeq qUV qR
  have hstep : Computable fun p : ℕ × ℕ ↦ interleaveSeq (qU p.1) (qV p.1) p.2 :=
    (Computable.cond (Primrec.nat_bodd.to_comp.comp c2)
      (computable_ite_bool (computable_padicBallDisj.comp (Primrec.nat_div2.to_comp.comp c2) c1)
        (Computable.succ.comp (Primrec.nat_div2.to_comp.comp c2)) (cK 0))
      (Computable.succ.comp c1)).of_eq fun ⟨m, k⟩ ↦ by
        rw [← pairStream_eq_interleaveSeq, pairStream_apply]
  have hqUV_c : Computable qUV :=
    (hstep.comp (computable_unpair1.pair computable_unpair2)).of_eq fun n ↦ by
      simp [qUV, pairSeq_apply]
  have hqOut_c : Computable qOut :=
    (Computable.cond Primrec.nat_bodd.to_comp
      ((Computable.succ.comp (comp_npair Computable.id Computable.id)).comp
        Primrec.nat_div2.to_comp)
      (hqUV_c.comp Primrec.nat_div2.to_comp)).of_eq fun n ↦ by
        dsimp only [qOut]; rw [← pairStream_eq_interleaveSeq, pairStream_apply]; rfl
  let UV : ℕ → OpenSets ℚ_[2] × OpenSets ℚ_[2] := fun m ↦
    (⟨M2.stdBallNum m, M2.stdBallNum.isOpen_apply m⟩,
      ⟨(M2.stdBallNum m)ᶜ, by
        rw [M2.stdBallNum_apply]; exact (IsUltrametricDist.isClosed_ball _ _).isOpen_compl⟩)
  let R : Set (ℕ × ℕ) := {(m, c) | m = c}
  have hUV_rep : UV ∈ ((openSetRep M2.stdBallNum).prod (openSetRep M2.stdBallNum)).seqRep qUV := by
    rw [Representation.mem_seqRep_iff]; intro m; rw [Representation.mem_prod_iff]
    simp only [qUV, unpairSeq_pairSeq, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
    exact ⟨mem_openSetRep_iff.mpr (Set.ext fun x ↦ by simp [UV, qU, mem_openSetOfName_iff]),
      mem_openSetRep_iff.mpr (openSetOfName_padicBallCompl m).symm⟩
  have hR_rep : R ∈ cePairSetRep qR := by
    rw [mem_cePairSetRep_iff]; intro m c; simp only [R, Set.mem_ofPred_eq, qR]
    exact ⟨fun h ↦ ⟨m, by rw [h]⟩, fun ⟨l, hl⟩ ↦ by
      have hp := Nat.succ.inj hl; have h1 := congrArg (·.unpair.1) hp
      have h2 := congrArg (·.unpair.2) hp; simp only [Nat.unpair_pair] at h1 h2; omega⟩
  refine isComputableProblem_iff.mpr ⟨fun _ ↦ Part.some qOut, IsType2Computable.const hqOut_c,
    Problem.isPartialRealizer_iff.mpr fun _ Y _ _ ↦ ⟨qOut, Part.mem_some _, (UV, R), ?_, ?_⟩⟩
  · rw [zdClopenBasisOp_ρY, Representation.mem_prod_iff, evenSubseq_interleaveSeq,
      oddSubseq_interleaveSeq]; exact ⟨hUV_rep, hR_rep⟩
  · exact mem_zdClopenBasisOp_iff.mpr ⟨fun m ↦ ⟨disjoint_compl_right, fun _ _ ↦ by simp [UV]⟩,
      fun _ _ hmc ↦ by subst hmc; exact Set.Subset.rfl, fun c _ _ hyc ↦ ⟨c, hyc, rfl⟩⟩

/-- Unconditional non-degenerate witness for `zeroDimSubsets_computable_tfae` on all closed
subsets of `ℚ_[2]`, proving all seven equivalent conditions hold. -/
theorem nonvacuity_zeroDimSubsets_tfae_padic2 :
    let Yset : Set (Set ℚ_[2]) := {A : Set ℚ_[2] | IsClosed A}
    let δY := closedSetSubtypeRep (padicComputableMetricSpace 2) Yset (fun _ h ↦ h)
    List.TFAE
      [IsComputableProblem (zdNormalityOp (padicComputableMetricSpace 2) δY),
       IsComputableProblem (zdRelNormalityOp (padicComputableMetricSpace 2) δY),
       IsComputableProblem (zdMinSepOp (padicComputableMetricSpace 2) δY),
       IsComputableProblem (zdClopenBasisOp (padicComputableMetricSpace 2) δY),
       IsComputableProblem (zdCoverShrinkOp (padicComputableMetricSpace 2) δY),
       IsComputableProblem (zdShrinkOp (padicComputableMetricSpace 2) δY),
       UniformlyEffectivelyZeroDim (padicComputableMetricSpace 2) δY] ∧
    UniformlyEffectivelyZeroDim (padicComputableMetricSpace 2) δY ∧
    IsComputableProblem (zdCoverShrinkOp (padicComputableMetricSpace 2) δY) := by
  let M2 := padicComputableMetricSpace 2
  let Yset : Set (Set ℚ_[2]) := {A : Set ℚ_[2] | IsClosed A}
  let δY := closedSetSubtypeRep M2 Yset (fun _ h ↦ h)
  have htfae := zeroDimSubsets_computable_tfae M2 δY (fun _ h ↦ h)
    (fun Y _ ↦ zeroDimensionalSpace_subspace_padic 2 Y) (RepLe.refl δY)
  have hB : IsComputableProblem (zdClopenBasisOp M2 δY) :=
    isComputableProblem_zdClopenBasisOp_padic2 δY
  exact ⟨htfae, (htfae.out 4 7).mp hB, (htfae.out 4 5).mp hB⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 1
(`isComputableProblem_retractSubspaceOp`) and Proposition 4
(`isComputableProblem_zdRelDugundjiOp`) on `ℚ_[2]`, with proper closed subpair
`Metric.closedBall 0 (1/2) ⊂ Metric.closedBall 0 1 ⊂ ℚ_[2]`. -/
theorem nonvacuity_thm_a_padic2 :
    let Yset : Set (Set ℚ_[2]) := {A : Set ℚ_[2] | IsClosed A}
    let δY := closedSetSubtypeRep (padicComputableMetricSpace 2) Yset (fun _ h ↦ h)
    UniformlyEffectivelyZeroDim (padicComputableMetricSpace 2) δY ∧
    IsComputableProblem (zdRelDugundjiOp (padicComputableMetricSpace 2) δY (fun _ h ↦ h)) ∧
    IsComputableProblem (retractSubspaceOp (padicComputableMetricSpace 2) δY) ∧
    ∃ AB : ClosedSubpair ℚ_[2] Yset,
      AB ∈ (zdRelDugundjiOp (padicComputableMetricSpace 2) δY (fun _ h ↦ h)).dom ∧
      AB ∈ (retractSubspaceOp (padicComputableMetricSpace 2) δY).dom ∧
      AB.1.1.1 = Metric.closedBall (0 : ℚ_[2]) 1 ∧
      AB.1.2.1 = Metric.closedBall (0 : ℚ_[2]) (1 / 2) ∧
      (0 : ℚ_[2]) ∈ AB.1.2.1 ∧ (1 : ℚ_[2]) ∈ AB.1.1.1 ∧ (1 : ℚ_[2]) ∉ AB.1.2.1 ∧
      (2 : ℚ_[2])⁻¹ ∉ AB.1.1.1 := by
  let M2 := padicComputableMetricSpace 2
  let Yset : Set (Set ℚ_[2]) := {A : Set ℚ_[2] | IsClosed A}
  let δY := closedSetSubtypeRep M2 Yset (fun _ h ↦ h)
  have hclosed : ∀ Y ∈ Yset, IsClosed Y := fun _ h ↦ h
  have hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y :=
    fun Y _ ↦ zeroDimensionalSpace_subspace_padic 2 Y
  obtain ⟨_, hU, hS⟩ := nonvacuity_zeroDimSubsets_tfae_padic2
  let A : {Y : Set ℚ_[2] // Y ∈ Yset} :=
    ⟨Metric.closedBall (0 : ℚ_[2]) 1, Metric.isClosed_closedBall⟩
  let B : ClosedSets ℚ_[2] := ⟨Metric.closedBall (0 : ℚ_[2]) (1 / 2), Metric.isClosed_closedBall⟩
  have h0B : (0 : ℚ_[2]) ∈ B.1 := Metric.mem_closedBall_self (by norm_num)
  have h1A : (1 : ℚ_[2]) ∈ A.1 := by simp [A]
  have h1nB : (1 : ℚ_[2]) ∉ B.1 := by simp [B]; norm_num
  have hBne : B.1 ≠ Set.univ := fun h ↦ h1nB (h.symm ▸ Set.mem_univ _)
  let AB : ClosedSubpair ℚ_[2] Yset :=
    ⟨(A, B), ⟨0, h0B⟩, Metric.closedBall_subset_closedBall (by norm_num)⟩
  exact ⟨hU, isComputableProblem_zdRelDugundjiOp M2 δY hclosed hdim hS,
    isComputableProblem_retractSubspaceOp M2 δY hclosed hdim (RepLe.refl δY) hS, AB,
    (zdRelDugundjiOp_dom hclosed hdim).mpr hBne, (retractSubspaceOp_dom hclosed hdim).mpr hBne,
    rfl, rfl, h0B, h1A, h1nB, padic2_two_inv_not_mem_unitBall⟩

end NonVacuityThmA

/-! ### Non-vacuity witnesses for Lemma 6, Proposition 1, and Proposition 2 on `ℚ_[2]` -/

section NonVacuityParacAndDugundji

/-- Unconditional non-degenerate joint-hypothesis witness for Lemma 6
(`isComputableProblem_effParac`), Proposition 1
(`isComputableProblem_lfShrinkExtendedOp`), and Corollary 2
(`isComputableProblem_lfShrinkOp`) on `ℚ_[2]` with its shifted standard ball basis. -/
theorem nonvacuity_effParac_lfShrink_padic2 :
    let M2 := padicComputableMetricSpace 2
    let α := M2.stdBallNum.shift
    ∃ (sqsubset : ℕ → ℕ → Prop) (αHat : ℕ → ClosedSets ℚ_[2]) (t : ℕ → ℕ → ℕ),
      IsCERel sqsubset ∧ IsFormalInclusion α α sqsubset ∧ FormalInclAx3 α α sqsubset ∧
      IsComputableMap Representation.natRep (closedSetRep α) (αHat : ℕ →. ClosedSets ℚ_[2]) ∧
      (αHat 0).1 = ∅ ∧ (∀ a, α a ⊆ (αHat a).1) ∧
      (∀ ⦃a b⦄, sqsubset a b → (αHat a).1 ⊆ α b) ∧
      IsComputableMap Representation.natRep Representation.idBaire (t : ℕ →. (ℕ → ℕ)) ∧
      Dense {x : ℚ_[2] | ∃ n : ℕ, x ∈ stdUnpaddedRep α (t n)} ∧
      IsComputableProblem (effParacProblem α ⟨0, M2.stdBallNum.shift_zero⟩) ∧
      IsComputableProblem (lfShrinkExtendedOp α ⟨0, M2.stdBallNum.shift_zero⟩) ∧
      IsComputableProblem (lfShrinkOp M2) := by
  let M2 := padicComputableMetricSpace 2
  obtain ⟨sq, αHat, hsq_iff, hαHat_succ, hForm, hAx3, hzero, hsub_hat, hhat_sub⟩ :=
    exists_shiftBallData M2
  have hCE : IsCERel sq := by
    obtain ⟨st, hst_comp, hst_spec⟩ :=
      exists_computable_stage_of_isCERel M2.isCERel_stdBallFormalIncl
    have hpred : ComputablePred fun x : (ℕ × ℕ) × ℕ ↦
        (decide (1 ≤ x.1.1) && decide (1 ≤ x.1.2) && st (x.1.1 - 1) (x.1.2 - 1) x.2) = true :=
      (comp_eq (comp_and (comp_and (comp_le (cK 1) (c1.comp c1)) (comp_le (cK 1) (c2.comp c1)))
        (hst_comp.comp (((Primrec.pred.to_comp.comp (c1.comp c1)).pair
          (Primrec.pred.to_comp.comp (c2.comp c1))).pair c2))) (cK true)).computablePred
    rw [isCERel_iff]
    refine (ComputablePred.rePred_exists (p := fun p s ↦
      (decide (1 ≤ p.1) && decide (1 ≤ p.2) && st (p.1 - 1) (p.2 - 1) s) = true)
      hpred).of_eq fun p ↦ ?_
    rw [hsq_iff]; constructor
    · rintro ⟨s, hs⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      exact ⟨hs.1.1, hs.1.2, (hst_spec _ _).mpr ⟨s, hs.2⟩⟩
    · rintro ⟨h1, h2, h⟩; obtain ⟨s, hs⟩ := (hst_spec _ _).mp h
      exact ⟨s, by simp [h1, h2, hs]⟩
  obtain ⟨ψ, hψ_comp, hψ_mem⟩ :=
    isComputableMap_natRep_iff.mp (isComputableMap_stdClosedBall_closedSet M2)
  let g₁ : ℕ → ℕ := fun a ↦ if a = 0 then 0 else a + 1
  have hg₁ : Computable g₁ := (computable_ite_bool
    (comp_eq Computable.id (cK 0)) (cK 0) Computable.succ).of_eq fun _ ↦ by simp [g₁]
  have hαHat_comp : IsComputableMap Representation.natRep (closedSetRep M2.stdBallNum.shift)
      (αHat : ℕ →. ClosedSets ℚ_[2]) := by
    refine isComputableMap_natRep_iff.mpr ⟨fun a k ↦ if a = 0 then k + 2 else g₁ (ψ (a - 1) k),
      (computable_ite_bool (comp_eq c1 (cK 0)) (comp_add c2 (cK 2))
        (hg₁.comp (hψ_comp.comp (Primrec.pred.to_comp.comp c1) c2))).to₂.of_eq fun ⟨_, _⟩ ↦ by
        simp [Nat.pred_eq_sub_one], fun a ↦ ?_⟩
    rw [mem_closedSetRep_iff]; cases a with
    | zero =>
      ext x; simp only [hzero, Set.mem_compl_iff, Set.mem_empty_iff_false, mem_openSetOfName_iff]
      refine ⟨False.elim, fun hnot ↦ hnot ?_⟩
      obtain ⟨_, ⟨b, rfl⟩, hxb, _⟩ :=
        M2.stdBallNum.isTopologicalBasis_range.exists_subset_of_mem_open
        (Set.mem_univ x) isOpen_univ
      exact ⟨b, by simp, by simpa [M2.stdBallNum.shift_succ] using hxb⟩
    | succ n =>
      have h1 : (αHat (n + 1)).1 = (openSetOfName M2.stdBallNum (ψ n))ᶜ := by
        simpa [hαHat_succ n] using mem_closedSetRep_iff.mp (hψ_mem n)
      refine h1.trans (congrArg compl (Set.ext fun x ↦ ?_))
      simp only [mem_openSetOfName_iff]; refine exists_congr fun k ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), Nat.add_sub_cancel]
      cases hψ : ψ n k with
      | zero => simp [g₁]
      | succ m => rw [Nat.add_sub_cancel]; simp [g₁]
  obtain ⟨F₁, hF₁_comp, hF₁_real⟩ := isComputableMap_iff.mp M2.isComputableMap_denseSeq
  obtain ⟨F₂, hF₂_comp, hF₂_real⟩ :=
    isComputableMap_iff.mp (repLe_iff.mp M2.repLe_cauchyRep_stdUnpaddedRep)
  let F₃ : (ℕ → ℕ) →. (ℕ → ℕ) := fun p ↦ Part.some fun k ↦ p k + 1
  have hF₃_comp : IsType2Computable F₃ := isType2Computable_coordMap (Computable.succ.comp c2).to₂
  have hFtot_dom : ∀ n : ℕ, (((F₁ (fun _ ↦ n)).bind F₂).bind F₃).Dom := fun n ↦ by
    obtain ⟨q₁, hq₁, hmem₁⟩ :=
      isRealizer_lift_iff.mp hF₁_real (Representation.mem_natRep_iff.mpr rfl)
    obtain ⟨q₂, hq₂, _⟩ := isRealizer_lift_iff.mp hF₂_real hmem₁
    exact Part.dom_iff_mem.mpr ⟨_, Part.mem_bind_iff.mpr
      ⟨_, Part.mem_bind_iff.mpr ⟨q₁, hq₁, hq₂⟩, Part.mem_some _⟩⟩
  obtain ⟨t, ht_c, ht_mem⟩ :=
    (hF₃_comp.comp (hF₂_comp.comp hF₁_comp)).exists_computable₂_mem_const hFtot_dom
  have ht_comp : IsComputableMap Representation.natRep Representation.idBaire (t : ℕ →. (ℕ → ℕ)) :=
    isComputableMap_iff.mpr ⟨_, isType2Computable_apply_zero ht_c,
      isRealizer_lift_iff.mpr fun p n hn ↦ ⟨t (p 0), Part.mem_some _,
        Representation.mem_idBaire_iff.mpr (congrArg t (Representation.mem_natRep_iff.mp hn))⟩⟩
  have ht_dense : Dense {x : ℚ_[2] | ∃ n : ℕ, x ∈ stdUnpaddedRep M2.stdBallNum.shift (t n)} := by
    refine M2.denseRange_denseSeq.mono ?_
    rintro _ ⟨n, rfl⟩
    obtain ⟨q₁, hq₁, hmem₁⟩ :=
      isRealizer_lift_iff.mp hF₁_real (Representation.mem_natRep_iff.mpr rfl)
    obtain ⟨q₂, hq₂, hmem₂⟩ := isRealizer_lift_iff.mp hF₂_real hmem₁
    have heq : t n = fun k ↦ q₂ k + 1 := Part.mem_unique (ht_mem n)
      (Part.mem_bind_iff.mpr ⟨q₂, Part.mem_bind_iff.mpr ⟨q₁, hq₁, hq₂⟩, Part.mem_some _⟩)
    refine ⟨n, mem_stdUnpaddedRep_iff.mpr fun a ↦ ?_⟩
    cases a with
    | zero => simp [M2.stdBallNum.shift_zero, heq]
    | succ b =>
      rw [M2.stdBallNum.shift_succ, mem_stdUnpaddedRep_iff.mp hmem₂ b, heq]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, congrArg (· + 1) hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, Nat.succ.inj hk⟩⟩
  exact ⟨sq, αHat, t, hCE, hForm, hAx3, hαHat_comp, hzero, hsub_hat, hhat_sub, ht_comp, ht_dense,
    isComputableProblem_effParac M2.stdBallNum.shift 0 M2.stdBallNum.shift_zero sq hCE hForm hAx3
      αHat hαHat_comp hzero hsub_hat hhat_sub t ht_comp ht_dense,
    isComputableProblem_lfShrinkExtendedOp M2.stdBallNum.shift 0 M2.stdBallNum.shift_zero sq hCE
      hForm hAx3 αHat hαHat_comp hzero hsub_hat hhat_sub t ht_comp ht_dense,
    isComputableProblem_lfShrinkOp M2⟩

/-- Unconditional non-degenerate witness for Proposition 2
(`isComputableProblem_dugundjiSystemOp` and `isComputableProblem_dugundjiSystemOneOp`) on `ℚ_[2]`
with concrete proper nonempty closed set `Metric.closedBall (0 : ℚ_[2]) 1`. -/
theorem nonvacuity_dugundji_padic2 :
    IsComputableProblem (dugundjiSystemOp (padicComputableMetricSpace 2)) ∧
    IsComputableProblem (dugundjiSystemOneOp (padicComputableMetricSpace 2)) ∧
    ∃ eA : ℚ × ClosedSets ℚ_[2],
      eA ∈ (dugundjiSystemOp (padicComputableMetricSpace 2)).dom ∧
      eA.1 = 1 ∧ eA.2.1 = Metric.closedBall (0 : ℚ_[2]) 1 ∧
      (0 : ℚ_[2]) ∈ eA.2.1 ∧ (2 : ℚ_[2])⁻¹ ∉ eA.2.1 := by
  let M2 := padicComputableMetricSpace 2
  let A : ClosedSets ℚ_[2] := ⟨Metric.closedBall (0 : ℚ_[2]) 1, Metric.isClosed_closedBall⟩
  have h0A : (0 : ℚ_[2]) ∈ A.1 := Metric.mem_closedBall_self zero_le_one
  have hnu : A.1 ≠ Set.univ := fun h ↦
    padic2_two_inv_not_mem_unitBall (by change (2 : ℚ_[2])⁻¹ ∈ A.1; rw [h]; exact Set.mem_univ _)
  exact ⟨isComputableProblem_dugundjiSystemOp M2, isComputableProblem_dugundjiSystemOneOp M2,
    (1, A), (dugundjiSystemOp_dom M2).mpr ⟨one_pos, ⟨0, h0A⟩, hnu⟩, rfl, rfl, h0A,
    padic2_two_inv_not_mem_unitBall⟩

end NonVacuityParacAndDugundji

/-! ### Non-vacuity witness for Proposition 5 and Corollary 3 -/

section NonVacuityPrnAConverse

private lemma comp_rat_le : Computable fun p : ℚ × ℚ ↦ decide (p.1 ≤ p.2) :=
  (comp_not (computable_rat_lt_decide.comp (c2.pair c1))).of_eq fun ⟨a, b⟩ ↦ by
    by_cases h : a ≤ b
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mp h]

private lemma rat_inv_two_pow_cast (n : ℕ) :
    (((1 : ℚ) / 2 ^ n : ℚ) : ℝ) = (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, one_div, zpow_neg, zpow_natCast]

private noncomputable def padicBallInB (c n b : ℕ) : Bool :=
  decide (padicNorm 2 (Denumerable.ofNat ℚ b.unpair.1 - Denumerable.ofNat ℚ c) ≤
    (1 : ℚ) / 2 ^ n) && decide (posRatNum b.unpair.2 ≤ (1 : ℚ) / 2 ^ n)

private noncomputable def padicBallOutB (c n b : ℕ) : Bool :=
  decide ((1 : ℚ) / 2 ^ n <
    padicNorm 2 (Denumerable.ofNat ℚ b.unpair.1 - Denumerable.ofNat ℚ c)) &&
  decide (posRatNum b.unpair.2 ≤
    padicNorm 2 (Denumerable.ofNat ℚ b.unpair.1 - Denumerable.ofNat ℚ c))

private noncomputable def padicBallIncl (b a : ℕ) : Bool :=
  decide (padicNorm 2 (Denumerable.ofNat ℚ b.unpair.1 - Denumerable.ofNat ℚ a.unpair.1) +
    posRatNum b.unpair.2 < posRatNum a.unpair.2)

private lemma comp_padicBallInB :
    Computable fun p : (ℕ × ℕ) × ℕ ↦ padicBallInB p.1.1 p.1.2 p.2 := by
  have hc : Computable fun p : (ℕ × ℕ) × ℕ ↦ p.1.1 := c1.comp c1
  have hn : Computable fun p : (ℕ × ℕ) × ℕ ↦ p.1.2 := c2.comp c1
  have hb : Computable fun p : (ℕ × ℕ) × ℕ ↦ p.2 := c2
  have hd := (computable_padicNorm 2).comp (computable_rat_sub.comp
    ((Computable.ofNat ℚ).comp (computable_unpair1.comp hb)) ((Computable.ofNat ℚ).comp hc))
  have hr := computable_rat_div.comp (cK (1 : ℚ)) (computable_rat_pow.comp (cK (2 : ℚ)) hn)
  have hbr := computable_posRatNum.comp (computable_unpair2.comp hb)
  exact (comp_and (comp_rat_le.comp (hd.pair hr)) (comp_rat_le.comp (hbr.pair hr))).of_eq
    fun _ ↦ rfl

private lemma comp_padicBallOutB :
    Computable fun p : (ℕ × ℕ) × ℕ ↦ padicBallOutB p.1.1 p.1.2 p.2 := by
  have hc : Computable fun p : (ℕ × ℕ) × ℕ ↦ p.1.1 := c1.comp c1
  have hn : Computable fun p : (ℕ × ℕ) × ℕ ↦ p.1.2 := c2.comp c1
  have hb : Computable fun p : (ℕ × ℕ) × ℕ ↦ p.2 := c2
  have hd := (computable_padicNorm 2).comp (computable_rat_sub.comp
    ((Computable.ofNat ℚ).comp (computable_unpair1.comp hb)) ((Computable.ofNat ℚ).comp hc))
  have hr := computable_rat_div.comp (cK (1 : ℚ)) (computable_rat_pow.comp (cK (2 : ℚ)) hn)
  have hbr := computable_posRatNum.comp (computable_unpair2.comp hb)
  exact (comp_and (computable_rat_lt_decide.comp (hr.pair hd))
    (comp_rat_le.comp (hbr.pair hd))).of_eq fun _ ↦ rfl

private lemma comp_padicBallIncl :
    Computable fun p : ℕ × ℕ ↦ padicBallIncl p.1 p.2 := by
  have hb : Computable fun p : ℕ × ℕ ↦ p.1 := c1
  have ha : Computable fun p : ℕ × ℕ ↦ p.2 := c2
  have hd := (computable_padicNorm 2).comp (computable_rat_sub.comp
    ((Computable.ofNat ℚ).comp (computable_unpair1.comp hb))
    ((Computable.ofNat ℚ).comp (computable_unpair1.comp ha)))
  have hrb := computable_posRatNum.comp (computable_unpair2.comp hb)
  have hra := computable_posRatNum.comp (computable_unpair2.comp ha)
  exact (computable_rat_lt_decide.comp ((computable_rat_add.comp hd hrb).pair hra)).of_eq
    fun _ ↦ rfl

private lemma padicBallInB_sound {c n b : ℕ} (h : padicBallInB c n b = true) :
    (padicComputableMetricSpace 2).stdBallNum b ⊆
      Metric.closedBall ((Denumerable.ofNat ℚ c : ℚ) : ℚ_[2]) ((2 : ℝ) ^ (-(n : ℤ))) := by
  simp only [padicBallInB, Bool.and_eq_true, decide_eq_true_eq] at h
  have hd : dist ((Denumerable.ofNat ℚ b.unpair.1 : ℚ) : ℚ_[2])
      ((Denumerable.ofNat ℚ c : ℚ) : ℚ_[2]) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [padic2_dist_rat, ← rat_inv_two_pow_cast]; exact_mod_cast h.1
  have hr : (posRatNum b.unpair.2 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [← rat_inv_two_pow_cast]; exact_mod_cast h.2
  intro z hz
  rw [ComputableMetricSpace.stdBallNum_apply, padicComputableMetricSpace_denseSeq,
    Metric.mem_ball] at hz
  rw [Metric.mem_closedBall]
  exact (dist_triangle_max z _ _).trans (max_le (hz.le.trans hr) hd)

private lemma padicBallOutB_sound {c n b : ℕ} (h : padicBallOutB c n b = true) :
    Disjoint ((padicComputableMetricSpace 2).stdBallNum b)
      (Metric.closedBall ((Denumerable.ofNat ℚ c : ℚ) : ℚ_[2]) ((2 : ℝ) ^ (-(n : ℤ)))) := by
  simp only [padicBallOutB, Bool.and_eq_true, decide_eq_true_eq] at h
  have hd : (2 : ℝ) ^ (-(n : ℤ)) < dist ((Denumerable.ofNat ℚ b.unpair.1 : ℚ) : ℚ_[2])
      ((Denumerable.ofNat ℚ c : ℚ) : ℚ_[2]) := by
    rw [padic2_dist_rat, ← rat_inv_two_pow_cast]; exact_mod_cast h.1
  have hr : (posRatNum b.unpair.2 : ℝ) ≤ dist ((Denumerable.ofNat ℚ b.unpair.1 : ℚ) : ℚ_[2])
      ((Denumerable.ofNat ℚ c : ℚ) : ℚ_[2]) := by
    rw [padic2_dist_rat]; exact_mod_cast h.2
  refine Set.disjoint_left.mpr fun z hzb hzc ↦ ?_
  rw [ComputableMetricSpace.stdBallNum_apply, padicComputableMetricSpace_denseSeq,
    Metric.mem_ball] at hzb
  rw [Metric.mem_closedBall] at hzc
  have htri := dist_triangle_max ((Denumerable.ofNat ℚ b.unpair.1 : ℚ) : ℚ_[2]) z
    ((Denumerable.ofNat ℚ c : ℚ) : ℚ_[2])
  rw [dist_comm ((Denumerable.ofNat ℚ b.unpair.1 : ℚ) : ℚ_[2]) z] at htri
  exact lt_irrefl _ (htri.trans_lt (max_lt (hzb.trans_le hr) (hzc.trans_lt hd)))

private lemma padicBallIncl_sound {b a : ℕ} (h : padicBallIncl b a = true) :
    (padicComputableMetricSpace 2).stdBallNum b ⊆
      (padicComputableMetricSpace 2).stdBallNum a := by
  simp only [padicBallIncl, decide_eq_true_eq] at h
  have h' : dist ((Denumerable.ofNat ℚ b.unpair.1 : ℚ) : ℚ_[2])
      ((Denumerable.ofNat ℚ a.unpair.1 : ℚ) : ℚ_[2]) + (posRatNum b.unpair.2 : ℝ) <
      (posRatNum a.unpair.2 : ℝ) := by
    rw [padic2_dist_rat]; exact_mod_cast h
  intro z hz
  rw [ComputableMetricSpace.stdBallNum_apply, padicComputableMetricSpace_denseSeq,
    Metric.mem_ball] at hz ⊢
  linarith [dist_triangle z ((Denumerable.ofNat ℚ b.unpair.1 : ℚ) : ℚ_[2])
    ((Denumerable.ofNat ℚ a.unpair.1 : ℚ) : ℚ_[2])]

private lemma exists_stdBall_near_padic2 (z : ℚ_[2]) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℕ, z ∈ (padicComputableMetricSpace 2).stdBallNum b ∧
      (posRatNum b.unpair.2 : ℝ) < ε := by
  obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn hε
  have hq_rat : (0 : ℚ) < q := by exact_mod_cast hq_pos
  obtain ⟨_, ⟨a, rfl⟩, hza⟩ := Metric.mem_closure_iff.mp
    ((padicComputableMetricSpace 2).denseRange_denseSeq z) (q : ℝ) hq_pos
  exact ⟨Nat.pair a (posRatCode q), by
    simpa [ComputableMetricSpace.stdBallNum_apply, posRatNum_posRatCode hq_rat, Metric.mem_ball]
      using hza, by simpa [posRatNum_posRatCode hq_rat] using hq_lt⟩

private lemma exists_minIdealCover_padic2 {K : Set ℚ_[2]} (hK : IsCompact K) :
    ∃ k : ℕ, IsMinIdealCover (padicComputableMetricSpace 2).stdBallNum K k := by
  classical
  let M2 := padicComputableMetricSpace 2
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover M2.stdBallNum M2.stdBallNum.isOpen_apply fun x _ ↦
    let ⟨_, ⟨a, rfl⟩, hxa, _⟩ := M2.stdBallNum.isTopologicalBasis_range.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ; Set.mem_iUnion.mpr ⟨a, hxa⟩
  let T := S.filter fun a ↦ (K ∩ M2.stdBallNum a).Nonempty
  refine ⟨Finset.equivBitIndices.symm T, ?_⟩
  rw [isMinIdealCover_def, isIdealCover_def]
  refine ⟨fun x hx ↦ ?_, fun a ha ↦ ?_⟩
  · rw [Finset.equivBitIndices.apply_symm_apply]
    obtain ⟨a, haS, hxa⟩ := Set.mem_iUnion₂.mp (hS hx)
    exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_filter.mpr ⟨haS, x, hx, hxa⟩, hxa⟩
  · rw [Finset.equivBitIndices.apply_symm_apply] at ha
    exact (Finset.mem_filter.mp ha).2

private noncomputable def padicInterMinCoverOk (c n k ks : ℕ) : Bool :=
  allRange (ks + 1) (fun b ↦
    !decide (b ∈ Finset.equivBitIndices ks) || padicBallOutB c n b ||
      anyRange (k + 1) (fun a ↦ decide (a ∈ Finset.equivBitIndices k) && padicBallIncl b a)) &&
  allRange (k + 1) (fun a ↦
    !decide (a ∈ Finset.equivBitIndices k) ||
      anyRange (ks + 1) (fun b ↦
        decide (b ∈ Finset.equivBitIndices ks) && padicBallIncl b a && padicBallInB c n b))

private lemma comp_padicInterMinCoverOk :
    Computable fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ padicInterMinCoverOk p.1.1 p.1.2 p.2.1 p.2.2 := by
  let T := (ℕ × ℕ) × (ℕ × ℕ)
  have h1_inner : Computable₂ fun (q : T × ℕ) (a : ℕ) ↦
      decide (a ∈ Finset.equivBitIndices q.1.2.1) && padicBallIncl q.2 a :=
    computable₂_mk (comp_and
      (Primrec.mem_equivBitIndices.decide.to_comp.comp (c1.comp (c2.comp (c1.comp c1))) c2)
      (comp_padicBallIncl.comp ((c2.comp c1).pair c2))) fun _ _ ↦ rfl
  have h1_body : Computable₂ fun (p : T) (b : ℕ) ↦
      !decide (b ∈ Finset.equivBitIndices p.2.2) || padicBallOutB p.1.1 p.1.2 b ||
        anyRange (p.2.1 + 1) (fun a ↦ decide (a ∈ Finset.equivBitIndices p.2.1) &&
          padicBallIncl b a) :=
    computable₂_mk (comp_or (comp_or
      (comp_not (Primrec.mem_equivBitIndices.decide.to_comp.comp (c2.comp (c2.comp c1)) c2))
      (comp_padicBallOutB.comp ((c1.comp c1).pair c2)))
      (computable_anyRange (Computable.succ.comp (c1.comp (c2.comp c1))) h1_inner)) fun _ _ ↦ rfl
  have h2_inner : Computable₂ fun (q : T × ℕ) (b : ℕ) ↦
      decide (b ∈ Finset.equivBitIndices q.1.2.2) && padicBallIncl b q.2 &&
        padicBallInB q.1.1.1 q.1.1.2 b :=
    computable₂_mk (comp_and (comp_and
      (Primrec.mem_equivBitIndices.decide.to_comp.comp (c2.comp (c2.comp (c1.comp c1))) c2)
      (comp_padicBallIncl.comp (c2.pair (c2.comp c1))))
      (comp_padicBallInB.comp ((c1.comp (c1.comp c1)).pair c2))) fun _ _ ↦ rfl
  have h2_body : Computable₂ fun (p : T) (a : ℕ) ↦
      !decide (a ∈ Finset.equivBitIndices p.2.1) ||
        anyRange (p.2.2 + 1) (fun b ↦ decide (b ∈ Finset.equivBitIndices p.2.2) &&
          padicBallIncl b a && padicBallInB p.1.1 p.1.2 b) :=
    computable₂_mk (comp_or
      (comp_not (Primrec.mem_equivBitIndices.decide.to_comp.comp (c1.comp (c2.comp c1)) c2))
      (computable_anyRange (Computable.succ.comp (c2.comp (c2.comp c1))) h2_inner)) fun _ _ ↦ rfl
  exact (comp_and
    (computable_allRange (Computable.succ.comp (c2.comp c2)) h1_body)
    (computable_allRange (Computable.succ.comp (c1.comp c2)) h2_body)).of_eq fun _ ↦ rfl

private lemma padicInterMinCoverOk_sound {K : Set ℚ_[2]} {c n k ks : ℕ}
    (hks : IsMinIdealCover (padicComputableMetricSpace 2).stdBallNum K ks)
    (hok : padicInterMinCoverOk c n k ks = true) :
    IsMinIdealCover (padicComputableMetricSpace 2).stdBallNum
      (K ∩ Metric.closedBall ((Denumerable.ofNat ℚ c : ℚ) : ℚ_[2]) ((2 : ℝ) ^ (-(n : ℤ)))) k := by
  let M2 := padicComputableMetricSpace 2
  let B : Set ℚ_[2] :=
    Metric.closedBall ((Denumerable.ofNat ℚ c : ℚ) : ℚ_[2]) ((2 : ℝ) ^ (-(n : ℤ)))
  obtain ⟨hcov, hhit⟩ := Bool.and_eq_true_iff.mp hok
  rw [isMinIdealCover_def, isIdealCover_def] at hks ⊢
  refine ⟨fun z ⟨hzK, hzB⟩ ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨b, hb_mem, hzb⟩ := Set.mem_iUnion₂.mp (hks.1 hzK)
    have hchk := allRange_eq_true.mp hcov b (mem_equivBitIndices_lt_succ hb_mem)
    simp only [Bool.or_eq_true] at hchk
    rcases hchk with (hnot | hout) | hany
    · exact absurd hb_mem (by simpa using hnot)
    · exact absurd hzB (Set.disjoint_left.mp (padicBallOutB_sound hout) hzb)
    · obtain ⟨a, _, hand⟩ := anyRange_eq_true.mp hany
      obtain ⟨ha_mem, hincl⟩ := Bool.and_eq_true_iff.mp hand
      exact Set.mem_iUnion₂.mpr ⟨a, of_decide_eq_true ha_mem, padicBallIncl_sound hincl hzb⟩
  · have hchk := allRange_eq_true.mp hhit a (mem_equivBitIndices_lt_succ ha)
    simp only [Bool.or_eq_true] at hchk
    obtain ⟨b, _, hand⟩ := anyRange_eq_true.mp
      (hchk.resolve_left (by rw [decide_eq_true ha]; decide))
    simp only [Bool.and_eq_true] at hand
    obtain ⟨⟨hb_mem, hincl⟩, hin⟩ := hand
    obtain ⟨z, hzK, hzb⟩ := hks.2 b (of_decide_eq_true hb_mem)
    exact ⟨z, ⟨hzK, padicBallInB_sound hin hzb⟩, padicBallIncl_sound hincl hzb⟩

private lemma padicInterMinCoverOk_complete {K : CompactSets ℚ_[2]} {p : ℕ → ℕ} {c n k : ℕ}
    (hp : K ∈ (padicComputableMetricSpace 2).minCoverRep p)
    (hk : IsMinIdealCover (padicComputableMetricSpace 2).stdBallNum
      (K.1 ∩ Metric.closedBall ((Denumerable.ofNat ℚ c : ℚ) : ℚ_[2]) ((2 : ℝ) ^ (-(n : ℤ)))) k) :
    ∃ s : ℕ, padicInterMinCoverOk c n k (p s) = true := by
  let M2 := padicComputableMetricSpace 2
  let qc : ℚ_[2] := ((Denumerable.ofNat ℚ c : ℚ) : ℚ_[2])
  let B : Set ℚ_[2] := Metric.closedBall qc ((2 : ℝ) ^ (-(n : ℤ)))
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos (by norm_num) _
  rw [isMinIdealCover_def, isIdealCover_def] at hk
  have hex_bA : ∀ a ∈ Finset.equivBitIndices k, ∃ b : ℕ,
      (K.1 ∩ M2.stdBallNum b).Nonempty ∧ padicBallIncl b a = true ∧ padicBallInB c n b = true := by
    intro a ha
    obtain ⟨z, ⟨hzK, hzB⟩, hza⟩ := hk.2 a ha
    have hza' := Metric.mem_ball.mp (M2.stdBallNum_apply a ▸ hza)
    set ε := min ((2 : ℝ) ^ (-(n : ℤ)))
      (((posRatNum a.unpair.2 : ℝ) - dist z (M2.denseSeq a.unpair.1)) / 2)
    have hε : 0 < ε := lt_min hpow_pos (half_pos (sub_pos.mpr hza'))
    obtain ⟨b, hzb, hbrad⟩ := exists_stdBall_near_padic2 z hε
    have hzb' := Metric.mem_ball.mp (M2.stdBallNum_apply b ▸ hzb)
    have hrad_pow : (posRatNum b.unpair.2 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) :=
      hbrad.trans_le (min_le_left _ _)
    have hrad_a : (posRatNum b.unpair.2 : ℝ) <
        ((posRatNum a.unpair.2 : ℝ) - dist z (M2.denseSeq a.unpair.1)) / 2 :=
      hbrad.trans_le (min_le_right _ _)
    refine ⟨b, ⟨z, hzK, hzb⟩, ?_, ?_⟩
    · rw [padicBallIncl, decide_eq_true_iff]
      have ht := dist_triangle (M2.denseSeq b.unpair.1) z (M2.denseSeq a.unpair.1)
      rw [dist_comm (M2.denseSeq b.unpair.1) z] at ht
      have hreal : dist (M2.denseSeq b.unpair.1) (M2.denseSeq a.unpair.1) +
          (posRatNum b.unpair.2 : ℝ) < (posRatNum a.unpair.2 : ℝ) := by linarith
      rw [padicComputableMetricSpace_denseSeq, padicComputableMetricSpace_denseSeq,
        padic2_dist_rat] at hreal
      exact_mod_cast hreal
    · simp only [padicBallInB, Bool.and_eq_true, decide_eq_true_eq]
      have hdist_bc : dist ((Denumerable.ofNat ℚ b.unpair.1 : ℚ) : ℚ_[2]) qc ≤
          (2 : ℝ) ^ (-(n : ℤ)) := by
        have ht := dist_triangle_max ((Denumerable.ofNat ℚ b.unpair.1 : ℚ) : ℚ_[2]) z qc
        rw [dist_comm _ z] at ht
        rw [padicComputableMetricSpace_denseSeq] at hzb'
        exact ht.trans (max_le (hzb'.le.trans hrad_pow.le) (Metric.mem_closedBall.mp hzB))
      rw [padic2_dist_rat, ← rat_inv_two_pow_cast] at hdist_bc
      rw [← rat_inv_two_pow_cast] at hrad_pow
      exact ⟨by exact_mod_cast hdist_bc, by exact_mod_cast hrad_pow.le⟩
  classical
  choose bA hbA_meet hbA_incl hbA_in using hex_bA
  have hK_cov : K.1 ⊆ ⋃ b : {b : ℕ // (K.1 ∩ M2.stdBallNum b).Nonempty ∧
      (padicBallOutB c n b = true ∨ ∃ a ∈ Finset.equivBitIndices k, padicBallIncl b a = true)},
      M2.stdBallNum b.1 := by
    intro z hzK
    by_cases hzB : z ∈ B
    · obtain ⟨a, ha_mem, hza⟩ := Set.mem_iUnion₂.mp (hk.1 ⟨hzK, hzB⟩)
      have hza' := Metric.mem_ball.mp (M2.stdBallNum_apply a ▸ hza)
      obtain ⟨b, hzb, hbrad⟩ := exists_stdBall_near_padic2 z
        (half_pos (sub_pos.mpr hza'))
      have hzb' := Metric.mem_ball.mp (M2.stdBallNum_apply b ▸ hzb)
      have hincl : padicBallIncl b a = true := by
        rw [padicBallIncl, decide_eq_true_iff]
        have ht := dist_triangle (M2.denseSeq b.unpair.1) z (M2.denseSeq a.unpair.1)
        rw [dist_comm (M2.denseSeq b.unpair.1) z] at ht
        have hreal : dist (M2.denseSeq b.unpair.1) (M2.denseSeq a.unpair.1) +
            (posRatNum b.unpair.2 : ℝ) < (posRatNum a.unpair.2 : ℝ) := by linarith
        rw [padicComputableMetricSpace_denseSeq, padicComputableMetricSpace_denseSeq,
          padic2_dist_rat] at hreal
        exact_mod_cast hreal
      exact Set.mem_iUnion.mpr ⟨⟨b, ⟨z, hzK, hzb⟩, Or.inr ⟨a, ha_mem, hincl⟩⟩, hzb⟩
    · have hgt : (2 : ℝ) ^ (-(n : ℤ)) < dist z qc := by
        simpa only [B, Metric.mem_closedBall, not_le] using hzB
      obtain ⟨b, hzb, hbrad⟩ := exists_stdBall_near_padic2 z hpow_pos
      have hzb' := Metric.mem_ball.mp (M2.stdBallNum_apply b ▸ hzb)
      rw [padicComputableMetricSpace_denseSeq] at hzb'
      have hdbc : dist z qc ≤ dist ((Denumerable.ofNat ℚ b.unpair.1 : ℚ) : ℚ_[2]) qc := by
        have ht := dist_triangle_max z ((Denumerable.ofNat ℚ b.unpair.1 : ℚ) : ℚ_[2]) qc
        rcases max_cases (dist z ((Denumerable.ofNat ℚ b.unpair.1 : ℚ) : ℚ_[2]))
            (dist ((Denumerable.ofNat ℚ b.unpair.1 : ℚ) : ℚ_[2]) qc) with ⟨_, h⟩ | ⟨_, h⟩
        · linarith
        · linarith
      have hout : padicBallOutB c n b = true := by
        simp only [padicBallOutB, Bool.and_eq_true, decide_eq_true_eq]
        have h1 : (((1 : ℚ) / 2 ^ n : ℚ) : ℝ) <
            (padicNorm 2 (Denumerable.ofNat ℚ b.unpair.1 - Denumerable.ofNat ℚ c) : ℝ) := by
          rw [rat_inv_two_pow_cast, ← padic2_dist_rat]; exact hgt.trans_le hdbc
        have h2 : (posRatNum b.unpair.2 : ℝ) ≤
            (padicNorm 2 (Denumerable.ofNat ℚ b.unpair.1 - Denumerable.ofNat ℚ c) : ℝ) := by
          rw [← padic2_dist_rat]; exact hbrad.le.trans (hgt.le.trans hdbc)
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      exact Set.mem_iUnion.mpr ⟨⟨b, ⟨z, hzK, hzb⟩, Or.inl hout⟩, hzb⟩
  obtain ⟨S₁, hS₁⟩ := K.2.elim_finite_subcover (fun b : {b : ℕ // _} ↦ M2.stdBallNum b.1)
    (fun b ↦ M2.stdBallNum.isOpen_apply b.1) hK_cov
  let T : Finset ℕ :=
    S₁.image Subtype.val ∪ (Finset.equivBitIndices k).attach.image fun a ↦ bA a.1 a.2
  let ks := Finset.equivBitIndices.symm T
  have hks_min : IsMinIdealCover M2.stdBallNum K.1 ks := by
    rw [isMinIdealCover_def, isIdealCover_def]
    refine ⟨fun z hz ↦ ?_, fun b hb ↦ ?_⟩
    · rw [Finset.equivBitIndices.apply_symm_apply]
      obtain ⟨b, hbS, hzb⟩ := Set.mem_iUnion₂.mp (hS₁ hz)
      exact Set.mem_iUnion₂.mpr ⟨b.1, Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨b, hbS, rfl⟩), hzb⟩
    · rw [Finset.equivBitIndices.apply_symm_apply] at hb
      rcases Finset.mem_union.mp hb with hb1 | hb2
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb1; exact b.2.1
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb2; exact hbA_meet a.1 a.2
  obtain ⟨s, hs⟩ := (M2.mem_minCoverRep_iff.mp hp ks).mp hks_min
  refine ⟨s, ?_⟩
  rw [hs, padicInterMinCoverOk, Bool.and_eq_true, allRange_eq_true, allRange_eq_true]
  constructor
  · intro b _; by_cases hb : b ∈ Finset.equivBitIndices ks
    · have hbT : b ∈ T := by rwa [Finset.equivBitIndices.apply_symm_apply] at hb
      rcases Finset.mem_union.mp hbT with hb1 | hb2
      · obtain ⟨⟨b', _, hcond⟩, _, rfl⟩ := Finset.mem_image.mp hb1
        rcases hcond with hout | ⟨a, ha, hincl⟩
        · simp only [hout, Bool.or_true, Bool.true_or]
        · have hany : anyRange (k + 1) (fun a ↦
              decide (a ∈ Finset.equivBitIndices k) && padicBallIncl b' a) = true :=
            anyRange_eq_true.mpr ⟨a, mem_equivBitIndices_lt_succ ha,
              by simp only [decide_eq_true ha, hincl, Bool.and_self]⟩
          simp only [hany, Bool.or_true]
      · obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hb2
        have hany : anyRange (k + 1) (fun a' ↦
            decide (a' ∈ Finset.equivBitIndices k) && padicBallIncl (bA a ha) a') = true :=
          anyRange_eq_true.mpr ⟨a, mem_equivBitIndices_lt_succ ha,
            by simp only [decide_eq_true ha, hbA_incl a ha, Bool.and_self]⟩
        simp only [hany, Bool.or_true]
    · simp only [decide_eq_false hb, Bool.not_false, Bool.true_or]
  · intro a _; by_cases ha : a ∈ Finset.equivBitIndices k
    · have hb_mem : bA a ha ∈ Finset.equivBitIndices ks := by
        rw [Finset.equivBitIndices.apply_symm_apply]
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
      have hany : anyRange (ks + 1) (fun b ↦ decide (b ∈ Finset.equivBitIndices ks) &&
          padicBallIncl b a && padicBallInB c n b) = true :=
        anyRange_eq_true.mpr ⟨bA a ha, mem_equivBitIndices_lt_succ hb_mem, by
          simp only [decide_eq_true hb_mem, hbA_incl a ha, hbA_in a ha, Bool.and_self]⟩
      simp only [hany, Bool.or_true]
    · simp only [decide_eq_false ha, Bool.not_false, Bool.true_or]

private def padicInterReady (u : List ℕ) (m : ℕ) : Bool :=
  decide (3 ≤ u.length) && decide (4 * u.getD 2 0 + 1 ≤ u.length) &&
    decide (2 * m + 2 ≤ u.length)

private noncomputable def padicInterOk (u : List ℕ) (m : ℕ) : Bool :=
  padicInterMinCoverOk (u.getD (4 * u.getD 2 0) 0) (u.getD 2 0) m.unpair.1
    (u.getD (2 * m.unpair.2 + 1) 0)

private noncomputable def padicInterFilt (wk : List ℕ × ℕ) (m : ℕ) : Bool :=
  padicInterReady wk.1 m && padicInterOk wk.1 m

private noncomputable def padicInterFirstValid (u : List ℕ) : Option ℕ :=
  (firstHit padicInterFilt (u, 0) u.length).map fun m ↦ m.unpair.1

private noncomputable def padicInterTotalStep (u : List ℕ) (m : ℕ) : Option ℕ :=
  if padicInterReady u m = true then
    if padicInterOk u m = true then some m.unpair.1 else padicInterFirstValid u
  else none

private lemma comp_padicInterTotalStep : Computable₂ padicInterTotalStep := by
  have hlen : Computable fun p : List ℕ × ℕ ↦ p.1.length := Computable.list_length.comp c1
  have hn : Computable fun p : List ℕ × ℕ ↦ p.1.getD 2 0 := comp_getD 0 c1 (cK 2)
  have hc : Computable fun p : List ℕ × ℕ ↦ p.1.getD (4 * p.1.getD 2 0) 0 :=
    comp_getD 0 c1 (comp_mul (cK 4) hn)
  have hks : Computable fun p : List ℕ × ℕ ↦ p.1.getD (2 * p.2.unpair.2 + 1) 0 :=
    comp_getD 0 c1 (comp_add (comp_mul (cK 2) (computable_unpair2.comp c2)) (cK 1))
  have hready : Computable fun p : List ℕ × ℕ ↦ padicInterReady p.1 p.2 :=
    (comp_and (comp_and (comp_le (cK 3) hlen) (comp_le (comp_add (comp_mul (cK 4) hn) (cK 1)) hlen))
      (comp_le (comp_add (comp_mul (cK 2) c2) (cK 2)) hlen)).of_eq fun _ ↦ rfl
  have hok : Computable fun p : List ℕ × ℕ ↦ padicInterOk p.1 p.2 :=
    (comp_padicInterMinCoverOk.comp
      ((hc.pair hn).pair ((computable_unpair1.comp c2).pair hks))).of_eq fun _ ↦ rfl
  have hfilt : Computable₂ padicInterFilt :=
    computable₂_mk (comp_and (hready.comp ((c1.comp c1).pair c2))
      (hok.comp ((c1.comp c1).pair c2))) fun _ _ ↦ rfl
  have hfv : Computable padicInterFirstValid :=
    (Computable.option_map
      ((computable_firstHit hfilt (Computable.list_length.comp c1)).comp
        (Computable.id.pair (cK 0)))
      (computable_unpair1.comp c2).to₂).of_eq fun _ ↦ rfl
  exact computable₂_mk (computable_ite_bool hready
    (computable_ite_bool hok (Computable.option_some.comp (computable_unpair1.comp c2))
      (hfv.comp c1)) (cK none)) fun _ _ ↦ rfl

private lemma isComputableMap_inter_closedBall_minCoverRep_padic2 :
    let M2 := padicComputableMetricSpace 2
    IsComputableMap ((M2.cauchyRep.prod Representation.natRep).prod M2.minCoverRep) M2.minCoverRep
      (PFun.lift fun p : (ℚ_[2] × ℕ) × CompactSets ℚ_[2] ↦
        (⟨p.2.1 ∩ Metric.closedBall p.1.1 ((2 : ℝ) ^ (-(p.1.2 : ℤ))),
          p.2.2.inter_right Metric.isClosed_closedBall⟩ : CompactSets ℚ_[2])) := by
  let M2 := padicComputableMetricSpace 2
  have hready_mono : ∀ {u v : List ℕ} {m : ℕ}, u <+: v → padicInterReady u m = true →
      padicInterReady v m = true ∧ padicInterOk v m = padicInterOk u m := by
    intro u v m huv hr
    simp only [padicInterReady, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨h3, h4⟩, h2m⟩ := hr
    have hu2 : v.getD 2 0 = u.getD 2 0 := getD_prefixWord_of_lt_le huv (by omega)
    have hms : m.unpair.2 ≤ m := Nat.unpair_right_le m
    refine ⟨⟨⟨h3.trans huv.length_le, by rw [hu2]; exact h4.trans huv.length_le⟩,
      h2m.trans huv.length_le⟩, ?_⟩
    dsimp only [padicInterOk]; rw [hu2, getD_prefixWord_of_lt_le huv (by omega),
      getD_prefixWord_of_lt_le huv (by omega)]
  have hfv_mono : ∀ {u v : List ℕ} {a : ℕ}, u <+: v → padicInterFirstValid u = some a →
      padicInterFirstValid v = some a := by
    intro u v a huv h
    dsimp only [padicInterFirstValid] at h ⊢
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hlt, ht, hmin⟩ := ((firstHit_spec padicInterFilt (u, 0) u.length).2 m).mp hm
    obtain ⟨hrm, hokm⟩ := Bool.and_eq_true_iff.mp ht
    have hrm' := hready_mono huv hrm
    have hfh : firstHit padicInterFilt (v, 0) v.length = some m :=
      ((firstHit_spec padicInterFilt (v, 0) v.length).2 m).mpr
        ⟨lt_of_lt_of_le hlt huv.length_le,
          Bool.and_eq_true_iff.mpr ⟨hrm'.1, hrm'.2.trans hokm⟩, fun j hj ↦ by
            have hjm := hmin j hj
            simp only [padicInterReady, Bool.and_eq_true, decide_eq_true_eq] at hrm
            have hrj : padicInterReady u j = true := by
              simp only [padicInterReady, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hrm.1.1, hrm.1.2⟩, by omega⟩
            have hrj' := hready_mono huv hrj
            dsimp only [padicInterFilt] at hjm ⊢; rw [hrj] at hjm; rw [hrj'.1, hrj'.2]; exact hjm⟩
    rw [hfh, Option.map_some]
  have hcons : IsPrefixConsistent padicInterTotalStep :=
    isPrefixConsistent_iff.mpr fun u v huv m a ha ↦ by
      dsimp only [padicInterTotalStep] at ha ⊢; split_ifs at ha with hr hok
      · have hr' := hready_mono huv hr
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hr'.1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd (hr'.2.trans hok) h]; exact ha
      · have hr' := hready_mono huv hr
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hr'.1 h,
          ite_eq_right_iff.mpr fun h ↦ absurd (hr'.2.symm.trans h) hok]
        exact hfv_mono huv ha
  refine isComputableMap_iff.mpr ⟨evalWordMachine (wordMachineOfStep padicInterTotalStep),
    IsType2Computable.of_step comp_padicInterTotalStep hcons
      fun _ _ ↦ hcons.mem_evalWordMachine_wordMachineOfStep_iff,
    isRealizer_lift_iff.mpr fun w ⟨⟨x, n⟩, K⟩ hw ↦ ?_⟩
  obtain ⟨hxn, hK⟩ := Representation.mem_prod_iff.mp hw
  obtain ⟨hx, hn⟩ := Representation.mem_prod_iff.mp hxn
  have hw2 : w 2 = n := by
    simpa [evenSubseq_apply, oddSubseq_apply] using (Representation.mem_natRep_iff.mp hn).symm
  let c : ℕ := w (4 * n)
  have hball_eq : Metric.closedBall x ((2 : ℝ) ^ (-(n : ℤ))) =
      Metric.closedBall ((Denumerable.ofNat ℚ c : ℚ) : ℚ_[2]) ((2 : ℝ) ^ (-(n : ℤ))) := by
    have hd := M2.dist_denseSeq_le_of_mem_cauchyRep hx n
    rw [padicComputableMetricSpace_denseSeq] at hd
    have h4 : evenSubseq (evenSubseq w) n = c := by
      simp [c, evenSubseq_apply, show 2 * (2 * n) = 4 * n by omega]
    rw [h4] at hd
    exact IsUltrametricDist.closedBall_eq_of_mem (Metric.mem_closedBall.mpr hd)
  let B : Set ℚ_[2] :=
    Metric.closedBall ((Denumerable.ofNat ℚ c : ℚ) : ℚ_[2]) ((2 : ℝ) ^ (-(n : ℤ)))
  have hreq_eq : ∀ {m N : ℕ}, 3 ≤ N → 4 * n + 1 ≤ N → 2 * m + 2 ≤ N →
      padicInterReady (prefixWord w N) m = true ∧
      padicInterOk (prefixWord w N) m =
        padicInterMinCoverOk c n m.unpair.1 (oddSubseq w m.unpair.2) := by
    intro m N h3 h4 h2m
    have hms : m.unpair.2 ≤ m := Nat.unpair_right_le m
    have hget2 : (prefixWord w N).getD 2 0 = n := by rw [getD_prefixWord w (by omega) 0, hw2]
    refine ⟨by simp only [padicInterReady, length_prefixWord, hget2, Bool.and_eq_true,
        decide_eq_true_eq]; exact ⟨⟨h3, h4⟩, h2m⟩, ?_⟩
    dsimp only [padicInterOk]
    rw [hget2, getD_prefixWord w (by omega) 0, getD_prefixWord w (by omega) 0]; rfl
  obtain ⟨k₀, hk₀⟩ := exists_minIdealCover_padic2 (K.2.inter_right Metric.isClosed_closedBall)
  rw [hball_eq] at hk₀
  obtain ⟨s₀, hs₀⟩ := padicInterMinCoverOk_complete hK hk₀
  let m₀ := Nat.pair k₀ s₀
  let N₀ := max (max 3 (4 * n + 1)) (2 * m₀ + 2)
  have ⟨a₀, ha₀_fv, ha₀_min⟩ : ∃ a₀, padicInterFirstValid (prefixWord w N₀) = some a₀ ∧
      IsMinIdealCover M2.stdBallNum (K.1 ∩ B) a₀ := by
    rcases hfh : firstHit padicInterFilt (prefixWord w N₀, 0) (prefixWord w N₀).length with _ | m₁
    · have h0 := (firstHit_spec padicInterFilt (prefixWord w N₀, 0)
        (prefixWord w N₀).length).1.mp hfh m₀ (by rw [length_prefixWord]; omega)
      have heq0 := hreq_eq (m := m₀) (N := N₀) (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
      dsimp only [padicInterFilt] at h0
      rw [heq0.1, heq0.2, show m₀.unpair.1 = k₀ from by simp [m₀],
        show m₀.unpair.2 = s₀ from by simp [m₀], hs₀] at h0
      exact absurd h0.symm Bool.false_ne_true
    · obtain ⟨_, ht₁, _⟩ := ((firstHit_spec padicInterFilt (prefixWord w N₀, 0)
        (prefixWord w N₀).length).2 m₁).mp hfh
      obtain ⟨hr₁, hok₁⟩ := Bool.and_eq_true_iff.mp ht₁
      simp only [padicInterReady, length_prefixWord, Bool.and_eq_true, decide_eq_true_eq] at hr₁
      have hget2 : (prefixWord w N₀).getD 2 0 = n := by rw [getD_prefixWord w (by omega) 0, hw2]
      rw [hget2] at hr₁
      have heq₁ := hreq_eq (m := m₁) (N := N₀) hr₁.1.1 hr₁.1.2 hr₁.2
      rw [heq₁.2] at hok₁
      have hks₁ := (M2.mem_minCoverRep_iff.mp hK (oddSubseq w m₁.unpair.2)).mpr ⟨m₁.unpair.2, rfl⟩
      exact ⟨m₁.unpair.1, by dsimp only [padicInterFirstValid]; rw [hfh, Option.map_some],
        padicInterMinCoverOk_sound hks₁ hok₁⟩
  let r : ℕ → ℕ := fun m ↦
    if padicInterMinCoverOk c n m.unpair.1 (oddSubseq w m.unpair.2) = true then m.unpair.1 else a₀
  have hr_mem : r ∈ evalWordMachine (wordMachineOfStep padicInterTotalStep) w := by
    refine hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun m ↦ ?_
    let N := max (max (max 3 (4 * n + 1)) (2 * m + 2)) N₀
    refine ⟨N, ?_⟩
    have heq := hreq_eq (m := m) (N := N) (by omega) (by omega) (by omega)
    have hfvN : padicInterFirstValid (prefixWord w N) = some a₀ :=
      hfv_mono (prefixWord_isPrefix_iff.mpr (le_max_right _ _)) ha₀_fv
    dsimp only [padicInterTotalStep, r]
    rw [heq.1, heq.2, hfvN]; simp only [↓reduceIte]; split_ifs <;> rfl
  refine ⟨r, hr_mem, M2.mem_minCoverRep_iff.mpr fun k ↦ ?_⟩
  change IsMinIdealCover M2.stdBallNum (K.1 ∩ Metric.closedBall x ((2 : ℝ) ^ (-(n : ℤ)))) k ↔ _
  rw [hball_eq]
  constructor
  · intro hk
    obtain ⟨s, hs⟩ := padicInterMinCoverOk_complete hK hk
    exact ⟨Nat.pair k s, by dsimp only [r]; simp only [Nat.unpair_pair, hs, ↓reduceIte]⟩
  · rintro ⟨m, rfl⟩; dsimp only [r]; split_ifs with hok
    · exact padicInterMinCoverOk_sound
        ((M2.mem_minCoverRep_iff.mp hK (oddSubseq w m.unpair.2)).mpr ⟨m.unpair.2, rfl⟩) hok
    · exact ha₀_min

private lemma isComputableMap_adjSingleton_minCoverRep_padic2 :
    let M2 := padicComputableMetricSpace 2
    IsComputableMap (M2.cauchyRep.prod M2.minCoverRep) M2.minCoverRep
      (PFun.lift fun p : ℚ_[2] × CompactSets ℚ_[2] ↦
        (⟨p.2.1 ∪ {p.1}, p.2.2.union isCompact_singleton⟩ : CompactSets ℚ_[2])) := by
  let M2 := padicComputableMetricSpace 2
  obtain ⟨Fs, hFs_c, hFs⟩ := isComputableMap_iff.mp (isComputableMap_singleton_minCoverRep M2)
  obtain ⟨Fu, hFu_c, hFu⟩ := isComputableMap_iff.mp (isComputableMap_minCoverRep_union M2)
  have h1 : IsType2Computable (fun w ↦ Fs (evenSubseq w)) := by
    have heq : (fun w ↦ (Part.some (fstStream w)).bind Fs) = fun w ↦ Fs (evenSubseq w) :=
      funext fun w ↦ (Part.bind_some (fstStream w) Fs).trans
        (congrArg Fs (congrFun fstStream_eq_evenSubseq w))
    exact heq ▸ hFs_c.comp isType2Computable_fstStream
  have h2 : IsType2Computable (fun w ↦ (Part.some (oddSubseq w)).bind fun a ↦
      (Fs (evenSubseq w)).map fun b ↦ interleaveSeq a b) := by
    simpa only [← sndStream_eq_oddSubseq, pairStream_eq_interleaveSeq] using
      isType2Computable_sndStream.pair h1
  refine isComputableMap_iff.mpr ⟨_, hFu_c.comp h2, isRealizer_lift_iff.mpr fun w ⟨x, K⟩ hw ↦ ?_⟩
  obtain ⟨hx, hK⟩ := Representation.mem_prod_iff.mp hw
  obtain ⟨qS, hqS_mem, hqS⟩ := isRealizer_lift_iff.mp hFs hx
  have hpair : (K, (⟨{x}, isCompact_singleton⟩ : CompactSets ℚ_[2])) ∈
      (M2.minCoverRep.prod M2.minCoverRep) (interleaveSeq (oddSubseq w) qS) :=
    Representation.mem_prod_iff.mpr
      ⟨by simpa only [evenSubseq_interleaveSeq] using hK,
        by simpa only [oddSubseq_interleaveSeq] using hqS⟩
  obtain ⟨qU, hqU_mem, hqU⟩ := isRealizer_lift_iff.mp hFu hpair
  exact ⟨qU, Part.mem_bind_iff.mpr ⟨interleaveSeq (oddSubseq w) qS,
    Part.mem_bind_iff.mpr ⟨oddSubseq w, Part.mem_some _,
      (Part.mem_map_iff _).mpr ⟨qS, hqS_mem, rfl⟩⟩, hqU_mem⟩, hqU⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Proposition 5
(`isComputableProblem_zdMinSepOp_of_retractSubspaceOp`) and the main Section 4 Corollary
(`isComputableProblem_retractSubspaceOp_iff_uniformlyEffectivelyZeroDim`) on `ℚ_[2]` with
the hyperspace of compact subsets represented by `minCoverRep`. -/
theorem nonvacuity_prn_aconverse_padic2 :
    let M2 := padicComputableMetricSpace 2
    let Yset : Set (Set ℚ_[2]) := {K : Set ℚ_[2] | IsCompact K}
    let δY : Representation {Y : Set ℚ_[2] // Y ∈ Yset} := M2.minCoverRep
    let hclosed : ∀ Y ∈ Yset, IsClosed Y := fun _ h ↦ h.isClosed
    let hγ_mem : ∀ (x : ℚ_[2]) (Y : {Y : Set ℚ_[2] // Y ∈ Yset}), Y.1 ∪ {x} ∈ Yset :=
      fun _ Y ↦ Y.2.union isCompact_singleton
    let hβ_comp : ∀ (x : ℚ_[2]) (n : ℕ) (Y : {Y : Set ℚ_[2] // Y ∈ Yset}),
        IsCompact (Y.1 ∩ Metric.closedBall x ((2 : ℝ) ^ (-(n : ℤ)))) :=
      fun _ _ Y ↦ Y.2.inter_right Metric.isClosed_closedBall
    (∀ Y ∈ Yset, ZeroDimensionalSpace Y) ∧
    RepLe δY (closedSetSubtypeRep M2 Yset hclosed) ∧
    IsComputableMap (M2.cauchyRep.prod δY) δY
      (PFun.lift fun p : ℚ_[2] × {Y : Set ℚ_[2] // Y ∈ Yset} ↦
        (⟨p.2.1 ∪ {p.1}, hγ_mem p.1 p.2⟩ : {Y : Set ℚ_[2] // Y ∈ Yset})) ∧
    IsComputableMap ((M2.cauchyRep.prod Representation.natRep).prod δY) M2.minCoverRep
      (PFun.lift fun p : (ℚ_[2] × ℕ) × {Y : Set ℚ_[2] // Y ∈ Yset} ↦
        (⟨p.2.1 ∩ Metric.closedBall p.1.1 ((2 : ℝ) ^ (-(p.1.2 : ℤ))),
          hβ_comp p.1.1 p.1.2 p.2⟩ : CompactSets ℚ_[2])) ∧
    IsComputableProblem (retractSubspaceOp M2 δY) ∧
    IsComputableProblem (zdMinSepOp M2 δY) ∧
    UniformlyEffectivelyZeroDim M2 δY ∧
    (IsComputableProblem (retractSubspaceOp M2 δY) ↔ UniformlyEffectivelyZeroDim M2 δY) ∧
    Metric.closedBall (0 : ℚ_[2]) 1 ∈ Yset ∧
    (0 : ℚ_[2]) ∈ Metric.closedBall (0 : ℚ_[2]) 1 ∧
    (1 : ℚ_[2]) ∈ Metric.closedBall (0 : ℚ_[2]) 1 ∧
    (2 : ℚ_[2])⁻¹ ∉ Metric.closedBall (0 : ℚ_[2]) 1 := by
  let M2 := padicComputableMetricSpace 2
  let Yset : Set (Set ℚ_[2]) := {K : Set ℚ_[2] | IsCompact K}
  let δY : Representation {Y : Set ℚ_[2] // Y ∈ Yset} := M2.minCoverRep
  have hclosed : ∀ Y ∈ Yset, IsClosed Y := fun _ h ↦ h.isClosed
  have hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y :=
    fun Y _ ↦ zeroDimensionalSpace_subspace_padic 2 Y
  have hrep : RepLe δY (closedSetSubtypeRep M2 Yset hclosed) :=
    (repLe_closedSetSubtypeRep_iff hclosed).mpr (repLe_closedSetRep_minCoverRep M2)
  have hγ_mem : ∀ (x : ℚ_[2]) (Y : {Y : Set ℚ_[2] // Y ∈ Yset}), Y.1 ∪ {x} ∈ Yset :=
    fun _ Y ↦ Y.2.union isCompact_singleton
  have hγ_comp : IsComputableMap (M2.cauchyRep.prod δY) δY
      (PFun.lift fun p : ℚ_[2] × {Y : Set ℚ_[2] // Y ∈ Yset} ↦
        (⟨p.2.1 ∪ {p.1}, hγ_mem p.1 p.2⟩ : {Y : Set ℚ_[2] // Y ∈ Yset})) :=
    isComputableMap_adjSingleton_minCoverRep_padic2
  have hβ_comp : ∀ (x : ℚ_[2]) (n : ℕ) (Y : {Y : Set ℚ_[2] // Y ∈ Yset}),
      IsCompact (Y.1 ∩ Metric.closedBall x ((2 : ℝ) ^ (-(n : ℤ)))) :=
    fun _ _ Y ↦ Y.2.inter_right Metric.isClosed_closedBall
  have hβ_map : IsComputableMap ((M2.cauchyRep.prod Representation.natRep).prod δY) M2.minCoverRep
      (PFun.lift fun p : (ℚ_[2] × ℕ) × {Y : Set ℚ_[2] // Y ∈ Yset} ↦
        (⟨p.2.1 ∩ Metric.closedBall p.1.1 ((2 : ℝ) ^ (-(p.1.2 : ℤ))),
          hβ_comp p.1.1 p.1.2 p.2⟩ : CompactSets ℚ_[2])) :=
    isComputableMap_inter_closedBall_minCoverRep_padic2
  have htfae := zeroDimSubsets_computable_tfae M2 δY hclosed hdim hrep
  have hU : UniformlyEffectivelyZeroDim M2 δY :=
    (htfae.out 4 7).mp (isComputableProblem_zdClopenBasisOp_padic2 δY)
  have hiff : IsComputableProblem (retractSubspaceOp M2 δY) ↔ UniformlyEffectivelyZeroDim M2 δY :=
    isComputableProblem_retractSubspaceOp_iff_uniformlyEffectivelyZeroDim M2 δY hclosed hdim hrep
      hγ_mem hγ_comp hβ_comp hβ_map
  have hE' : IsComputableProblem (retractSubspaceOp M2 δY) := hiff.mpr hU
  have hM : IsComputableProblem (zdMinSepOp M2 δY) :=
    isComputableProblem_zdMinSepOp_of_retractSubspaceOp M2 δY hclosed hdim hrep hγ_mem hγ_comp
      hβ_comp hβ_map hE'
  have hK : Metric.closedBall (0 : ℚ_[2]) 1 ∈ Yset := isCompact_closedBall (0 : ℚ_[2]) 1
  exact ⟨hdim, hrep, hγ_comp, hβ_map, hE', hM, hU, hiff, hK,
    Metric.mem_closedBall_self zero_le_one, by simp, padic2_two_inv_not_mem_unitBall⟩

end NonVacuityPrnAConverse

end Papers.arxiv_1801_10280
