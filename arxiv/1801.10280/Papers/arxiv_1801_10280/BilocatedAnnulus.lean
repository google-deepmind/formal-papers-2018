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

public import Papers.arxiv_1801_10280.SeparationT4
public import Papers.arxiv_1801_10280.PreimageOps

import PaperLib.Computability.Primrec.NormalForm
import Papers.arxiv_1801_10280.CompTools

/-!
# Constructive Bilocated Radii and Annulus Compactness

Constructive bilocated-radius and annulus `minCoverRep` computability
(`exists_computable_bilocated_annulus`) used in Proposition 5 of Robert Kenny,
*"Dugundji systems and a retract characterization of effective zero-dimensionality"*
(`arXiv:1801.10280v5`).
-/

public section

open scoped Topology
open Weihrauch Computability TopologicalSpace

namespace Papers.arxiv_1801_10280

/-! ### Internal stream, metric, and ball-predicate helpers -/

section Helpers

private lemma cK {α β : Type*} [Primcodable α] [Primcodable β] (b : β) :
    Computable fun _ : α ↦ b := Computable.const b
private lemma c1 {α β : Type*} [Primcodable α] [Primcodable β] :
    Computable fun p : α × β ↦ p.1 := Computable.fst
private lemma c2 {α β : Type*} [Primcodable α] [Primcodable β] :
    Computable fun p : α × β ↦ p.2 := Computable.snd
private lemma t2_e {f : (ℕ → ℕ) → ℕ → ℕ} (hf : IsType2Computable (fun p ↦ Part.some (f p))) :
    IsType2Computable (fun p ↦ Part.some (evenSubseq (f p))) := by
  simpa only [Part.bind_some, ← fstStream_eq_evenSubseq] using isType2Computable_fstStream.comp hf
private lemma t2_compFn {G : (ℕ → ℕ) →. (ℕ → ℕ)} {f : (ℕ → ℕ) → ℕ → ℕ} (hG : IsType2Computable G)
    (hf : IsType2Computable (fun p ↦ Part.some (f p))) : IsType2Computable (fun p ↦ G (f p)) :=
  (funext fun p ↦ (Part.bind_some (f p) G).symm) ▸ hG.comp hf
private lemma t2_pairMap {F₁ F₂ : (ℕ → ℕ) →. (ℕ → ℕ)} (h₁ : IsType2Computable F₁)
    (h₂ : IsType2Computable F₂) : IsType2Computable (fun p ↦ (F₁ p).bind fun q₁ ↦
      (F₂ p).map fun q₂ ↦ interleaveSeq q₁ q₂) := by
  simpa only [pairStream_eq_interleaveSeq] using h₁.pair h₂
private lemma t2_pairMapTotal {f : (ℕ → ℕ) → ℕ → ℕ} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hf : IsType2Computable (fun p ↦ Part.some (f p))) (hF : IsType2Computable F) :
    IsType2Computable (fun p ↦ (F p).map fun q ↦ interleaveSeq (f p) q) := by
  simpa only [Part.bind_some] using t2_pairMap hf hF
private lemma t2_interleave {f₁ f₂ : (ℕ → ℕ) → ℕ → ℕ}
    (h₁ : IsType2Computable (fun p ↦ Part.some (f₁ p)))
    (h₂ : IsType2Computable (fun p ↦ Part.some (f₂ p))) :
    IsType2Computable (fun p ↦ Part.some (interleaveSeq (f₁ p) (f₂ p))) := by
  simpa only [Part.bind_some, Part.map_some] using t2_pairMap h₁ h₂
private lemma mem_pairMap {P₁ P₂ : Part (ℕ → ℕ)} {q₁ q₂ : ℕ → ℕ} (h₁ : q₁ ∈ P₁) (h₂ : q₂ ∈ P₂) :
    interleaveSeq q₁ q₂ ∈ P₁.bind fun a ↦ P₂.map fun b ↦ interleaveSeq a b :=
  Part.mem_bind_iff.mpr ⟨q₁, h₁, (Part.mem_map_iff _).mpr ⟨q₂, h₂, rfl⟩⟩

private lemma two_zpow_neg (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ)⁻¹ ^ k := by
  rw [zpow_neg, zpow_natCast, inv_pow]
private lemma pow2_lt (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ ℓ : ℕ, c * (2 : ℝ)⁻¹ ^ ℓ < ε :=
  (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity)
    (by norm_num)).const_mul c).eventually (gt_mem_nhds (by simpa using hε))).exists
private lemma stdBall_sub_cl {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) {c : ℕ}
    {z : X} (hz : z ∈ M.stdBallNum c) : z ∈ M.stdClosedBallNum c := by
  rw [M.stdClosedBallNum_def]; rw [M.stdBallNum_apply] at hz; exact Metric.ball_subset_closedBall hz
private lemma exists_stdBall_near {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ, x ∈ M.stdBallNum c ∧ (posRatNum c.unpair.2 : ℝ) < ε := by
  obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn hε
  have hq_rat : (0 : ℚ) < q := by exact_mod_cast hq_pos
  obtain ⟨_, ⟨a, rfl⟩, hxa⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq x) (q : ℝ) hq_pos
  exact ⟨Nat.pair a (posRatCode q), by
    simpa [M.stdBallNum_apply, posRatNum_posRatCode hq_rat, Metric.mem_ball] using hxa,
    by simpa [posRatNum_posRatCode hq_rat] using hq_lt⟩
private abbrev IsDistApprox {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (μ : ℕ → ℕ → ℚ) : Prop := ∀ i j ℓ : ℕ,
  |dist (M.denseSeq i) (M.denseSeq j) - (μ (Nat.pair i j) ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ))
private theorem ex_distApprox {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    ∃ μ : ℕ → ℕ → ℚ, Computable₂ μ ∧ IsDistApprox M μ :=
  let ⟨μ, hc, ha⟩ := isComputableMap_nat_cauchyRepReal_iff.mp
    (M.computable_dist.comp_total isComputableMap_natRep_unpair)
  ⟨μ, hc, fun i j ℓ ↦ by simpa using ha (Nat.pair i j) ℓ⟩
private lemma mem_equivBitIndices_lt {a k : ℕ} (ha : a ∈ Finset.equivBitIndices k) : a < k + 1 :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_succ_of_le
    (Finset.equivBitIndices.symm_apply_apply k ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha))
private lemma list_getD_le_enc : ∀ (l : List ℕ) (r : ℕ), l.getD r 0 ≤ Encodable.encode l
  | [], _ => Nat.zero_le _ | a :: _, 0 => (Nat.left_le_pair a _).trans (Nat.le_succ _)
  | _ :: l, r + 1 => (list_getD_le_enc l r).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))
private lemma epField_le_self (r j : ℕ) : epField r j ≤ j := by
  rw [epField_apply, decList_apply, Denumerable.decode_eq_ofNat, Option.getD_some]
  simpa [Denumerable.encode_ofNat] using list_getD_le_enc (Denumerable.ofNat (List ℕ) j) r
private lemma finset_exists_pos_le {α : Type*} (S : Finset α) (f : ∀ a ∈ S, ℝ)
    (hf : ∀ a (ha : a ∈ S), 0 < f a ha) : ∃ δ > (0 : ℝ), ∀ a (ha : a ∈ S), δ ≤ f a ha := by
  by_cases hS : S.Nonempty
  · exact ⟨S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) fun a ↦ f a.1 a.2,
      (Finset.lt_inf'_iff _).mpr fun a _ ↦ hf a.1 a.2, fun a ha ↦ Finset.inf'_le
        (f := fun a : {a // a ∈ S} ↦ f a.1 a.2) (Finset.mem_attach S ⟨a, ha⟩)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    exact ⟨1, one_pos, fun a ha ↦ absurd (hS ▸ ha) (Finset.notMem_empty a)⟩
private lemma exists_minCover_code_of_finset {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {K : Set X} (hK : IsCompact K) (S₀ : Finset ℕ)
    (hS₀ : ∀ a ∈ S₀, (K ∩ M.stdBallNum a).Nonempty) :
    ∃ k : ℕ, IsMinIdealCover M.stdBallNum K k ∧ S₀ ⊆ Finset.equivBitIndices k := by
  classical
  obtain ⟨S₁, hS₁⟩ := hK.elim_finite_subcover M.stdBallNum M.stdBallNum.isOpen_apply fun x _ ↦
    let ⟨_, ⟨a, rfl⟩, hxa, _⟩ := M.stdBallNum.isTopologicalBasis_range.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ; Set.mem_iUnion.mpr ⟨a, hxa⟩
  let S := S₀ ∪ S₁.filter fun a ↦ (K ∩ M.stdBallNum a).Nonempty
  refine ⟨Finset.equivBitIndices.symm S, ?_, fun a ha ↦ by
    rw [Finset.equivBitIndices.apply_symm_apply]; exact Finset.mem_union_left _ ha⟩
  rw [isMinIdealCover_def, isIdealCover_def]; refine ⟨fun x hx ↦ ?_, fun a ha ↦ ?_⟩
  · rw [Finset.equivBitIndices.apply_symm_apply]
    obtain ⟨a, haS₁, hxa⟩ := Set.mem_iUnion₂.mp (hS₁ hx)
    exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨haS₁, x, hx, hxa⟩), hxa⟩
  · rw [Finset.equivBitIndices.apply_symm_apply] at ha
    exact (Finset.mem_union.mp ha).elim (hS₀ a) fun ha₁ ↦ (Finset.mem_filter.mp ha₁).2

private def ballInclChkB (μ : ℕ → ℕ → ℚ) (c d ℓ : ℕ) : Bool :=
  decide (μ (Nat.pair c.unpair.1 d.unpair.1) ℓ + (2 : ℚ)⁻¹ ^ ℓ + posRatNum c.unpair.2 <
    posRatNum d.unpair.2)
private def ballDisjChkB (μ : ℕ → ℕ → ℚ) (c d ℓ : ℕ) : Bool :=
  decide (posRatNum c.unpair.2 + posRatNum d.unpair.2 + (2 : ℚ)⁻¹ ^ ℓ <
    μ (Nat.pair c.unpair.1 d.unpair.1) ℓ)
private def annBallInChk (μ : ℕ → ℕ → ℚ) (q_j t_j j c ℓ : ℕ) (isUpper : Bool) : Bool :=
  let qt := Denumerable.ofNat ℚ t_j; let d := μ (Nat.pair c.unpair.1 q_j) ℓ
  let rc := posRatNum c.unpair.2
  if isUpper then decide (d + (2 : ℚ)⁻¹ ^ ℓ + rc + 2 * (2 : ℚ)⁻¹ ^ j < qt)
  else decide (qt + rc + 2 * (2 : ℚ)⁻¹ ^ j + (2 : ℚ)⁻¹ ^ ℓ < d)

private lemma comp_ballInclChkB {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable fun p : ℕ × (ℕ × ℕ) ↦ ballInclChkB μ p.1 p.2.1 p.2.2 :=
  (computable_rat_lt_decide.comp ((computable_rat_add.comp (computable_rat_add.comp
    (hμ.comp (computable_natPair.comp (computable_unpair1.comp c1)
      (computable_unpair1.comp (c1.comp c2))) (c2.comp c2))
    (computable_rat_pow.comp (cK ((2 : ℚ)⁻¹)) (c2.comp c2)))
    (computable_posRatNum.comp (computable_unpair2.comp c1))).pair
    (computable_posRatNum.comp (computable_unpair2.comp (c1.comp c2))))).of_eq fun _ ↦ rfl
private lemma comp_ballDisjChkB {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable fun p : ℕ × (ℕ × ℕ) ↦ ballDisjChkB μ p.1 p.2.1 p.2.2 :=
  (computable_rat_lt_decide.comp ((computable_rat_add.comp (computable_rat_add.comp
    (computable_posRatNum.comp (computable_unpair2.comp c1))
    (computable_posRatNum.comp (computable_unpair2.comp (c1.comp c2))))
    (computable_rat_pow.comp (cK ((2 : ℚ)⁻¹)) (c2.comp c2))).pair
    (hμ.comp (computable_natPair.comp (computable_unpair1.comp c1)
      (computable_unpair1.comp (c1.comp c2))) (c2.comp c2)))).of_eq fun _ ↦ rfl
private lemma comp_annBallInChk {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × Bool) ↦
      annBallInChk μ p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2 := by
  have hp1 : Computable fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × Bool) ↦ p.1 := c1
  have hp2 : Computable fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × Bool) ↦ p.2 := c2
  have hd := hμ.comp (computable_natPair.comp (computable_unpair1.comp (c2.comp (c2.comp hp1)))
    (c1.comp (c1.comp hp1))) (c1.comp hp2)
  have hqt := (Computable.ofNat ℚ).comp (c2.comp (c1.comp hp1))
  have hrc := computable_posRatNum.comp (computable_unpair2.comp (c2.comp (c2.comp hp1)))
  have hpℓ := computable_rat_pow.comp (cK ((2 : ℚ)⁻¹)) (c1.comp hp2)
  have h2pj := computable_rat_mul.comp (cK (2 : ℚ))
    (computable_rat_pow.comp (cK ((2 : ℚ)⁻¹)) (c1.comp (c2.comp hp1)))
  exact (computable_ite_bool (c2.comp hp2)
    (computable_rat_lt_decide.comp ((computable_rat_add.comp (computable_rat_add.comp
      (computable_rat_add.comp hd hpℓ) hrc) h2pj).pair hqt))
    (computable_rat_lt_decide.comp ((computable_rat_add.comp (computable_rat_add.comp
      (computable_rat_add.comp hqt hrc) h2pj) hpℓ).pair hd))).of_eq fun _ ↦ rfl

private lemma ballInclChkB_sound {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) {c d ℓ : ℕ} (h : ballInclChkB μ c d ℓ = true) :
    M.stdBallFormalIncl c d := by
  rw [ballInclChkB, decide_eq_true_iff] at h
  have hq : ((μ (Nat.pair c.unpair.1 d.unpair.1) ℓ + (2 : ℚ)⁻¹ ^ ℓ + posRatNum c.unpair.2 : ℚ) :
      ℝ) < (posRatNum d.unpair.2 : ℝ) := by exact_mod_cast h
  push_cast at hq; rw [← two_zpow_neg] at hq; rw [M.stdBallFormalIncl_def]
  linarith [sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hμ c.unpair.1 d.unpair.1 ℓ)).1]
private lemma ballInclChkB_of_lt {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) {c d ℓ : ℕ}
    (h : dist (M.denseSeq c.unpair.1) (M.denseSeq d.unpair.1) + (posRatNum c.unpair.2 : ℝ) +
      2 * (2 : ℝ)⁻¹ ^ ℓ < (posRatNum d.unpair.2 : ℝ)) : ballInclChkB μ c d ℓ = true := by
  rw [ballInclChkB, decide_eq_true_iff]
  have hμc := (abs_sub_le_iff.mp (hμ c.unpair.1 d.unpair.1 ℓ)).2; rw [two_zpow_neg] at hμc
  exact_mod_cast (by push_cast; linarith : ((μ (Nat.pair c.unpair.1 d.unpair.1) ℓ + (2 : ℚ)⁻¹ ^ ℓ +
    posRatNum c.unpair.2 : ℚ) : ℝ) < (posRatNum d.unpair.2 : ℝ))
private lemma ballDisjChkB_sound {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) {c d ℓ : ℕ} (h : ballDisjChkB μ c d ℓ = true) :
    Disjoint (M.stdClosedBallNum c) (M.stdClosedBallNum d) := by
  rw [ballDisjChkB, decide_eq_true_iff] at h
  have hq : ((posRatNum c.unpair.2 + posRatNum d.unpair.2 + (2 : ℚ)⁻¹ ^ ℓ : ℚ) : ℝ) <
      (μ (Nat.pair c.unpair.1 d.unpair.1) ℓ : ℝ) := by exact_mod_cast h
  push_cast at hq; rw [← two_zpow_neg] at hq; refine Set.disjoint_left.mpr fun z hzc hzd ↦ ?_
  rw [M.stdClosedBallNum_def, Metric.mem_closedBall] at hzc hzd
  have hμc := (abs_sub_le_iff.mp (hμ c.unpair.1 d.unpair.1 ℓ)).2
  have ht := dist_triangle (M.denseSeq c.unpair.1) z (M.denseSeq d.unpair.1)
  rw [dist_comm (M.denseSeq c.unpair.1) z] at ht; linarith
private lemma ballDisjChkB_of_lt {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) {c d ℓ : ℕ}
    (h : (posRatNum c.unpair.2 : ℝ) + (posRatNum d.unpair.2 : ℝ) + 2 * (2 : ℝ)⁻¹ ^ ℓ <
      dist (M.denseSeq c.unpair.1) (M.denseSeq d.unpair.1)) : ballDisjChkB μ c d ℓ = true := by
  rw [ballDisjChkB, decide_eq_true_iff]
  have hμc := (abs_sub_le_iff.mp (hμ c.unpair.1 d.unpair.1 ℓ)).1; rw [two_zpow_neg] at hμc
  exact_mod_cast (by push_cast; linarith : ((posRatNum c.unpair.2 + posRatNum d.unpair.2 +
    (2 : ℚ)⁻¹ ^ ℓ : ℚ) : ℝ) < (μ (Nat.pair c.unpair.1 d.unpair.1) ℓ : ℝ))
private lemma annBallIn_sound_raw {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) {q : ℕ → ℕ} {x : X} {α : ℝ}
    (hx : x ∈ M.cauchyRep q) {j t_j c ℓ : ℕ} {isUpper : Bool}
    (hαj : |α - (Denumerable.ofNat ℚ t_j : ℝ)| ≤ (2 : ℝ) ^ (-(j : ℤ)))
    (h : annBallInChk μ (q j) t_j j c ℓ isUpper = true) :
    (isUpper = true → M.stdClosedBallNum c ⊆ Metric.ball x α) ∧
    (isUpper = false → M.stdClosedBallNum c ⊆ (Metric.closedBall x α)ᶜ) := by
  have hxj := M.dist_denseSeq_le_of_mem_cauchyRep hx j
  refine ⟨fun ht z hz ↦ ?_, fun hf z hz hzx ↦ ?_⟩
  · subst ht; dsimp only [annBallInChk] at h; simp only [↓reduceIte, decide_eq_true_eq] at h
    have hq : ((μ (Nat.pair c.unpair.1 (q j)) ℓ + (2 : ℚ)⁻¹ ^ ℓ + posRatNum c.unpair.2 +
        2 * (2 : ℚ)⁻¹ ^ j : ℚ) : ℝ) < (Denumerable.ofNat ℚ t_j : ℝ) := by exact_mod_cast h
    push_cast at hq; rw [← two_zpow_neg, ← two_zpow_neg] at hq
    rw [M.stdClosedBallNum_def, Metric.mem_closedBall] at hz; rw [Metric.mem_ball]
    linarith [(abs_sub_le_iff.mp (hμ c.unpair.1 (q j) ℓ)).1, (abs_sub_le_iff.mp hαj).2,
      dist_triangle z (M.denseSeq c.unpair.1) x, dist_triangle (M.denseSeq c.unpair.1)
        (M.denseSeq (q j)) x]
  · subst hf; dsimp only [annBallInChk] at h
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
    have hq : ((Denumerable.ofNat ℚ t_j + posRatNum c.unpair.2 + 2 * (2 : ℚ)⁻¹ ^ j +
        (2 : ℚ)⁻¹ ^ ℓ : ℚ) : ℝ) < (μ (Nat.pair c.unpair.1 (q j)) ℓ : ℝ) := by exact_mod_cast h
    push_cast at hq; rw [← two_zpow_neg, ← two_zpow_neg] at hq
    rw [M.stdClosedBallNum_def, Metric.mem_closedBall] at hz; rw [Metric.mem_closedBall] at hzx
    have ht1 := dist_triangle (M.denseSeq c.unpair.1) z (M.denseSeq (q j))
    have ht2 := dist_triangle z x (M.denseSeq (q j))
    rw [dist_comm (M.denseSeq c.unpair.1) z] at ht1; rw [dist_comm x (M.denseSeq (q j))] at ht2
    linarith [(abs_sub_le_iff.mp (hμ c.unpair.1 (q j) ℓ)).2, (abs_sub_le_iff.mp hαj).1]
private lemma annBallIn_of_lt_raw {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) {q : ℕ → ℕ} {x : X} {α : ℝ}
    (hx : x ∈ M.cauchyRep q) {j t_j c ℓ : ℕ} {isUpper : Bool}
    (hαj : |α - (Denumerable.ofNat ℚ t_j : ℝ)| ≤ (2 : ℝ) ^ (-(j : ℤ)))
    (h1 : isUpper = true → dist (M.denseSeq c.unpair.1) x + (posRatNum c.unpair.2 : ℝ) +
      4 * (2 : ℝ)⁻¹ ^ j + 2 * (2 : ℝ)⁻¹ ^ ℓ < α)
    (h2 : isUpper = false → α + (posRatNum c.unpair.2 : ℝ) +
      4 * (2 : ℝ)⁻¹ ^ j + 2 * (2 : ℝ)⁻¹ ^ ℓ < dist (M.denseSeq c.unpair.1) x) :
    annBallInChk μ (q j) t_j j c ℓ isUpper = true := by
  have hxj := M.dist_denseSeq_le_of_mem_cauchyRep hx j
  cases isUpper
  · dsimp only [annBallInChk]; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    have hlt := h2 rfl; have hμc := (abs_sub_le_iff.mp (hμ c.unpair.1 (q j) ℓ)).1
    have hα2 := (abs_sub_le_iff.mp hαj).2; rw [two_zpow_neg] at hxj hα2 hμc
    have ht := dist_triangle (M.denseSeq c.unpair.1) (M.denseSeq (q j)) x
    exact_mod_cast (by push_cast; linarith : ((Denumerable.ofNat ℚ t_j + posRatNum c.unpair.2 +
      2 * (2 : ℚ)⁻¹ ^ j + (2 : ℚ)⁻¹ ^ ℓ : ℚ) : ℝ) < (μ (Nat.pair c.unpair.1 (q j)) ℓ : ℝ))
  · dsimp only [annBallInChk]; simp only [↓reduceIte, decide_eq_true_eq]
    have hlt := h1 rfl; have hμc := (abs_sub_le_iff.mp (hμ c.unpair.1 (q j) ℓ)).2
    have hα1 := (abs_sub_le_iff.mp hαj).1; rw [two_zpow_neg] at hxj hα1 hμc
    have ht := dist_triangle (M.denseSeq c.unpair.1) x (M.denseSeq (q j))
    rw [dist_comm x (M.denseSeq (q j))] at ht
    exact_mod_cast (by push_cast; linarith : ((μ (Nat.pair c.unpair.1 (q j)) ℓ + (2 : ℚ)⁻¹ ^ ℓ +
      posRatNum c.unpair.2 + 2 * (2 : ℚ)⁻¹ ^ j : ℚ) : ℝ) < (Denumerable.ofNat ℚ t_j : ℝ))
private lemma abs_sub_encodeRat_le (r : ℚ) (j : ℕ) :
    |(r : ℝ) - (Denumerable.ofNat ℚ (encodeRat r) : ℝ)| ≤ (2 : ℝ) ^ (-(j : ℤ)) := by
  rw [ofNat_encodeRat, sub_self, abs_zero]; exact zpow_nonneg (by norm_num) _

end Helpers

/-! ### Constructive bilocated radii and annulus `minCoverRep` computability -/

section BilocatedAnnulus

private def optNat : Option ℕ → ℕ
  | none => 0
  | some n => n + 1
private lemma comp_optNat : Computable optNat :=
  (Computable.option_casesOn .id (cK (0 : ℕ)) (Primrec.succ.to_comp.comp c2).to₂).of_eq fun o ↦ by
    cases o <;> rfl
private def bilocPt (lr : ℕ) (k : ℚ) : ℕ :=
  posRatCode (posRatNum lr.unpair.1 + k * ((posRatNum lr.unpair.2 - posRatNum lr.unpair.1) / 5))
private def bilocNextPair (lr : ℕ) (isUpper side : Bool) : ℕ :=
  if isUpper then
    if !side then Nat.pair (bilocPt lr 3) (bilocPt lr 4) else Nat.pair (bilocPt lr 1) (bilocPt lr 2)
  else
    if !side then Nat.pair (bilocPt lr 1) (bilocPt lr 2) else Nat.pair (bilocPt lr 3) (bilocPt lr 4)
private lemma bilocPt_eq {lr : ℕ} (hlr : posRatNum lr.unpair.1 < posRatNum lr.unpair.2)
    {k : ℚ} (hk : 0 ≤ k) :
    posRatNum (bilocPt lr k) =
      posRatNum lr.unpair.1 + k * ((posRatNum lr.unpair.2 - posRatNum lr.unpair.1) / 5) :=
  posRatNum_posRatCode (by
    nlinarith [posRatNum_pos lr.unpair.1, div_pos (sub_pos.mpr hlr) (show (0 : ℚ) < 5 by norm_num)])
private lemma bilocNextPair_spec {lr : ℕ} (hlr : posRatNum lr.unpair.1 < posRatNum lr.unpair.2)
    (isUpper side : Bool) :
    let lr' := bilocNextPair lr isUpper side
    posRatNum lr.unpair.1 < posRatNum lr'.unpair.1 ∧
    posRatNum lr'.unpair.1 < posRatNum lr'.unpair.2 ∧
    posRatNum lr'.unpair.2 < posRatNum lr.unpair.2 ∧
    posRatNum lr'.unpair.2 - posRatNum lr'.unpair.1 =
      (posRatNum lr.unpair.2 - posRatNum lr.unpair.1) / 5 := by
  have h1 := bilocPt_eq hlr (k := 1) (by norm_num); have h2 := bilocPt_eq hlr (k := 2) (by norm_num)
  have h3 := bilocPt_eq hlr (k := 3) (by norm_num); have h4 := bilocPt_eq hlr (k := 4) (by norm_num)
  dsimp only [bilocNextPair]; cases isUpper <;> cases side <;>
    simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, Nat.unpair_pair,
      h1, h2, h3, h4] <;> refine ⟨by linarith, by linarith, by linarith, by ring⟩

private def bilocStagePred (μ : ℕ → ℕ → ℚ) (u : List ℕ) (stage lr w : ℕ) : Bool :=
  let b₁ := bilocPt lr 2; let a₂ := bilocPt lr 3
  let isUpper := !stage.bodd; let t := stage.div2; let ci := t.unpair.1
  let r0 := posRatNum t.unpair.2.unpair.1
  let c0 := Nat.pair ci (posRatCode r0)
  let c1 := Nat.pair ci (posRatCode (r0 + posRatNum t.unpair.2.unpair.2))
  let side := w.unpair.1.bodd; let s := w.unpair.1.div2; let a := w.unpair.2.unpair.1
  let j := w.unpair.2.unpair.2.unpair.1; let ℓ := w.unpair.2.unpair.2.unpair.2
  let ks := u.getD (2 * s) 0; let qj := u.getD (2 * j + 1) 0
  decide (2 * w + 2 ≤ u.length) &&
  if !side then
    decide (a ∈ Finset.equivBitIndices ks) && ballInclChkB μ a c1 ℓ &&
      annBallInChk μ qj (encodeRat (posRatNum (if isUpper then a₂ else b₁))) j a ℓ isUpper
  else
    allRange (ks + 1) fun b ↦ !decide (b ∈ Finset.equivBitIndices ks) ||
      ballDisjChkB μ b c0 ℓ ||
      annBallInChk μ qj (encodeRat (posRatNum (if isUpper then b₁ else a₂))) j b ℓ (!isUpper)
private def bilocStageHit (μ : ℕ → ℕ → ℚ) (u : List ℕ) (stage lr : ℕ) : ℕ :=
  optNat ((firstHit (fun (q : List ℕ × ℕ) w ↦ bilocStagePred μ q.1 q.2.unpair.1 q.2.unpair.2 w)
    (u, Nat.pair stage lr) u.length).map fun w ↦ bilocNextPair lr (!stage.bodd) w.unpair.1.bodd)
private def bilocChainAux (hit : List ℕ → ℕ → ℕ → ℕ) (u : List ℕ) (lr₀ m : ℕ) : ℕ :=
  Nat.rec (lr₀ + 1) (fun k acc ↦ if decide (acc = 0) then 0 else hit u k (acc - 1)) m
private def bilocRatStepAux (hit : List ℕ → ℕ → ℕ → ℕ) (u : List ℕ) (lr₀ m : ℕ) : Option ℕ :=
  let c := bilocChainAux hit u lr₀ (m + 2)
  if decide (c = 0) then none
  else some (encodeRat ((posRatNum (c - 1).unpair.1 + posRatNum (c - 1).unpair.2) / 2))

private lemma comp_bilocPt (k : ℚ) : Computable fun lr : ℕ ↦ bilocPt lr k :=
  (computable_posRatCode.comp (computable_rat_add.comp
    (computable_posRatNum.comp computable_unpair1) (computable_rat_mul.comp (cK k)
      (computable_rat_div.comp (computable_rat_sub.comp
        (computable_posRatNum.comp computable_unpair2)
        (computable_posRatNum.comp computable_unpair1)) (cK (5 : ℚ)))))).of_eq fun _ ↦ rfl
private lemma comp_bilocNextPair :
    Computable fun p : ℕ × (Bool × Bool) ↦ bilocNextPair p.1 p.2.1 p.2.2 := by
  have h1 : Computable fun p : ℕ × (Bool × Bool) ↦ p.1 := c1
  have h2 : Computable fun p : ℕ × (Bool × Bool) ↦ p.2 := c2
  have hp1 := computable_natPair.comp ((comp_bilocPt 1).comp h1) ((comp_bilocPt 2).comp h1)
  have hp2 := computable_natPair.comp ((comp_bilocPt 3).comp h1) ((comp_bilocPt 4).comp h1)
  exact (computable_ite_bool (c1.comp h2)
    (computable_ite_bool (comp_not (c2.comp h2)) hp2 hp1)
    (computable_ite_bool (comp_not (c2.comp h2)) hp1 hp2)).of_eq fun _ ↦ rfl
private lemma comp_bilocStagePred {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable₂ fun (q : List ℕ × ℕ) (w : ℕ) ↦
      bilocStagePred μ q.1 q.2.unpair.1 q.2.unpair.2 w := by
  have hp1 : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1 := c1
  have hp2 : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.2 := c2
  have hu := c1.comp hp1; have hst := computable_unpair1.comp (c2.comp hp1)
  have hlr := computable_unpair2.comp (c2.comp hp1)
  have hb₁ := (comp_bilocPt 2).comp hlr; have ha₂ := (comp_bilocPt 3).comp hlr
  have hup := comp_not (Primrec.nat_bodd.to_comp.comp hst)
  have ht := Primrec.nat_div2.to_comp.comp hst
  have hr0 := computable_posRatNum.comp (computable_unpair21.comp ht)
  have hc0 := computable_natPair.comp (computable_unpair1.comp ht) (computable_posRatCode.comp hr0)
  have hc1 := computable_natPair.comp (computable_unpair1.comp ht) (computable_posRatCode.comp
    (computable_rat_add.comp hr0 (computable_posRatNum.comp (computable_unpair22.comp ht))))
  have hside := Primrec.nat_bodd.to_comp.comp (computable_unpair1.comp hp2)
  have hks := comp_getD 0 hu (comp_mul (cK (2 : ℕ)) (Primrec.nat_div2.to_comp.comp
    (computable_unpair1.comp hp2)))
  have ha := computable_unpair21.comp hp2; have hj := computable_unpair221.comp hp2
  have hℓ := computable_unpair222.comp hp2
  have hqj := comp_getD 0 hu (comp_add (comp_mul (cK (2 : ℕ)) hj) (cK (1 : ℕ)))
  have hlen := comp_le (comp_add (comp_mul (cK (2 : ℕ)) hp2) (cK (2 : ℕ)))
    (Computable.list_length.comp hu)
  have htA := (Computable.encode (α := ℚ)).comp (computable_posRatNum.comp
    (computable_ite_bool hup ha₂ hb₁))
  have hbrA := comp_and (comp_and (Primrec.mem_equivBitIndices.decide.to_comp.comp hks ha)
    ((comp_ballInclChkB hμ).comp (ha.pair (hc1.pair hℓ))))
    ((comp_annBallInChk hμ).comp (((hqj.pair htA).pair (hj.pair ha)).pair (hℓ.pair hup)))
  have hq1 : Computable fun q : ((List ℕ × ℕ) × ℕ) × ℕ ↦ q.1 := c1
  have hq2 : Computable fun q : ((List ℕ × ℕ) × ℕ) × ℕ ↦ q.2 := c2
  have htB := (Computable.encode (α := ℚ)).comp (computable_posRatNum.comp
    (computable_ite_bool (hup.comp hq1) (hb₁.comp hq1) (ha₂.comp hq1)))
  have hpredB := (comp_or (comp_or (comp_not
    (Primrec.mem_equivBitIndices.decide.to_comp.comp (hks.comp hq1) hq2))
    ((comp_ballDisjChkB hμ).comp (hq2.pair ((hc0.comp hq1).pair (hℓ.comp hq1)))))
    ((comp_annBallInChk hμ).comp ((((hqj.comp hq1).pair htB).pair ((hj.comp hq1).pair hq2)).pair
      ((hℓ.comp hq1).pair (comp_not (hup.comp hq1)))))).to₂
  exact computable₂_mk (comp_and hlen (computable_ite_bool (comp_not hside) hbrA
    (computable_allRange (Primrec.succ.to_comp.comp hks) hpredB))) fun _ _ ↦ rfl
private lemma comp_bilocStageHit {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable fun p : (List ℕ × ℕ) × ℕ ↦ bilocStageHit μ p.1.1 p.1.2 p.2 :=
  (comp_optNat.comp (Computable.option_map ((computable_firstHit (comp_bilocStagePred hμ)
    (Computable.list_length.comp c1)).comp ((c1.comp c1).pair (computable_natPair.comp
      (c2.comp c1) c2)))
    (comp_bilocNextPair.comp ((c2.comp c1).pair ((comp_not (Primrec.nat_bodd.to_comp.comp
      (c2.comp (c1.comp c1)))).pair (Primrec.nat_bodd.to_comp.comp
        (computable_unpair1.comp c2))))).to₂)).of_eq fun _ ↦ rfl
private lemma comp_bilocRatStepAux {hit : List ℕ → ℕ → ℕ → ℕ}
    (hhit : Computable fun p : (List ℕ × ℕ) × ℕ ↦ hit p.1.1 p.1.2 p.2) :
    Computable fun p : (List ℕ × ℕ) × ℕ ↦ bilocRatStepAux hit p.1.1 p.1.2 p.2 := by
  have hstep : Computable₂ fun (q : (List ℕ × ℕ) × ℕ) (kacc : ℕ × ℕ) ↦
      if decide (kacc.2 = 0) then 0 else hit q.1.1 kacc.1 (kacc.2 - 1) :=
    computable₂_mk (computable_ite_bool (comp_eq (c2.comp c2) (cK (0 : ℕ))) (cK (0 : ℕ))
      (hhit.comp (((c1.comp (c1.comp c1)).pair (c1.comp c2)).pair
        (Primrec.pred.to_comp.comp (c2.comp c2))))) fun _ _ ↦ rfl
  have hchain : Computable fun p : (List ℕ × ℕ) × ℕ ↦ bilocChainAux hit p.1.1 p.1.2 (p.2 + 2) :=
    (Computable.nat_rec (comp_add c2 (cK (2 : ℕ))) (Primrec.succ.to_comp.comp (c2.comp c1))
      hstep).of_eq fun _ ↦ rfl
  have hc1 := Primrec.pred.to_comp.comp hchain
  have hmid := (Computable.encode (α := ℚ)).comp (computable_rat_div.comp (computable_rat_add.comp
    (computable_posRatNum.comp (computable_unpair1.comp hc1))
    (computable_posRatNum.comp (computable_unpair2.comp hc1))) (cK (2 : ℚ)))
  exact (computable_ite_bool (comp_eq hchain (cK (0 : ℕ))) (cK (none : Option ℕ))
    (Computable.option_some.comp hmid)).of_eq fun _ ↦ rfl

private lemma bilocStagePred_eq_of_le (μ : ℕ → ℕ → ℚ) {u v : List ℕ} (huv : u <+: v)
    {stage lr w : ℕ} (hw : 2 * w + 2 ≤ u.length) :
    bilocStagePred μ v stage lr w = bilocStagePred μ u stage lr w := by
  have h1 := Nat.unpair_left_le w
  have h2 := (Nat.unpair_left_le w.unpair.2.unpair.2).trans
    ((Nat.unpair_right_le w.unpair.2).trans (Nat.unpair_right_le w))
  have hs : 2 * w.unpair.1.div2 < u.length := by rw [Nat.div2_val]; omega
  dsimp only [bilocStagePred]
  rw [decide_eq_true hw, decide_eq_true (hw.trans huv.length_le),
    getD_prefixWord_of_lt_le huv hs, getD_prefixWord_of_lt_le huv (by omega)]
private lemma bilocStageHit_mono (μ : ℕ → ℕ → ℚ) {u v : List ℕ} (huv : u <+: v)
    {stage lr res : ℕ} (h : bilocStageHit μ u stage lr = res + 1) :
    bilocStageHit μ v stage lr = res + 1 := by
  dsimp only [bilocStageHit] at h ⊢
  rcases hfh0 : firstHit (fun (q : List ℕ × ℕ) w ↦
      bilocStagePred μ q.1 q.2.unpair.1 q.2.unpair.2 w) (u, Nat.pair stage lr) u.length with _ | w
  · simp [hfh0, optNat] at h
  · rw [hfh0, Option.map_some] at h
    have hres : bilocNextPair lr (!stage.bodd) w.unpair.1.bodd = res := Nat.succ.inj h
    obtain ⟨hlt, ht, hmin⟩ := ((firstHit_spec _ _ u.length).2 w).mp hfh0
    have hlen : 2 * w + 2 ≤ u.length := by
      simp only [Nat.unpair_pair, bilocStagePred, Bool.and_eq_true, decide_eq_true_eq] at ht
      exact ht.1
    have hfh : firstHit (fun (q : List ℕ × ℕ) w ↦
        bilocStagePred μ q.1 q.2.unpair.1 q.2.unpair.2 w) (v, Nat.pair stage lr) v.length =
        some w := ((firstHit_spec _ _ v.length).2 w).mpr
      ⟨lt_of_lt_of_le hlt huv.length_le, by
        simp only [Nat.unpair_pair] at ht ⊢; rwa [bilocStagePred_eq_of_le μ huv hlen],
        fun j hj ↦ by
          simp only [Nat.unpair_pair]; rw [bilocStagePred_eq_of_le μ huv (by omega)]
          simpa using hmin j hj⟩
    rw [hfh, Option.map_some, hres]; rfl
private lemma bilocChain_mono (μ : ℕ → ℕ → ℚ) {u v : List ℕ} (huv : u <+: v)
    {lr₀ m res : ℕ} (h : bilocChainAux (bilocStageHit μ) u lr₀ m = res + 1) :
    bilocChainAux (bilocStageHit μ) v lr₀ m = res + 1 := by
  induction m generalizing res with
  | zero => exact h
  | succ m ih =>
    change (if decide (bilocChainAux (bilocStageHit μ) u lr₀ m = 0) then 0
      else bilocStageHit μ u m (bilocChainAux (bilocStageHit μ) u lr₀ m - 1)) = res + 1 at h
    change (if decide (bilocChainAux (bilocStageHit μ) v lr₀ m = 0) then 0
      else bilocStageHit μ v m (bilocChainAux (bilocStageHit μ) v lr₀ m - 1)) = res + 1
    rcases hm : bilocChainAux (bilocStageHit μ) u lr₀ m with _ | lr
    · simp [hm] at h
    · simp only [hm, Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.add_sub_cancel] at h
      rw [ih hm]; simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.add_sub_cancel]; exact bilocStageHit_mono μ huv h

private lemma bilocStage_step_props {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) {p q : ℕ → ℕ} {K : CompactSets X} {x : X}
    (hp : K ∈ M.minCoverRep p) (hx : x ∈ M.cauchyRep q) (stage lr : ℕ)
    (hlr : posRatNum lr.unpair.1 < posRatNum lr.unpair.2) :
    ∃ N lr', bilocStageHit μ (prefixWord (interleaveSeq p q) N) stage lr = lr' + 1 ∧
      posRatNum lr.unpair.1 < posRatNum lr'.unpair.1 ∧
      posRatNum lr'.unpair.1 < posRatNum lr'.unpair.2 ∧
      posRatNum lr'.unpair.2 < posRatNum lr.unpair.2 ∧
      posRatNum lr'.unpair.2 - posRatNum lr'.unpair.1 =
        (posRatNum lr.unpair.2 - posRatNum lr.unpair.1) / 5 ∧
      (∀ α : ℝ, (posRatNum lr'.unpair.1 : ℝ) ≤ α → α ≤ (posRatNum lr'.unpair.2 : ℝ) →
        let t := stage.div2; let ci := t.unpair.1
        let r0 := (posRatNum t.unpair.2.unpair.1 : ℝ)
        let r1 := r0 + (posRatNum t.unpair.2.unpair.2 : ℝ)
        if !stage.bodd then
          (K.1 ∩ Metric.closedBall (M.denseSeq ci) r0 ∩ Metric.closedBall x α).Nonempty →
            (K.1 ∩ Metric.ball (M.denseSeq ci) r1 ∩ Metric.ball x α).Nonempty
        else
          (K.1 ∩ Metric.closedBall (M.denseSeq ci) r0 ∩ (Metric.ball x α)ᶜ).Nonempty →
            (K.1 ∩ Metric.ball (M.denseSeq ci) r1 ∩ (Metric.closedBall x α)ᶜ).Nonempty) := by
  rw [M.mem_minCoverRep_iff] at hp
  set b₁ := bilocPt lr 2; set a₂ := bilocPt lr 3
  have hb₁_lt_a₂ : (posRatNum b₁ : ℝ) < (posRatNum a₂ : ℝ) := by
    have h2 := bilocPt_eq hlr (k := 2) (by norm_num)
    have h3 := bilocPt_eq hlr (k := 3) (by norm_num)
    exact_mod_cast (show posRatNum b₁ < posRatNum a₂ by rw [h2, h3]; linarith)
  set isUpper := !stage.bodd; set t := stage.div2; set ci := t.unpair.1
  set r0 := posRatNum t.unpair.2.unpair.1; set r1 := r0 + posRatNum t.unpair.2.unpair.2
  have hr0_pos : (0 : ℚ) < r0 := posRatNum_pos _
  have hr1_pos : (0 : ℚ) < r1 := add_pos hr0_pos (posRatNum_pos _)
  set c0 := Nat.pair ci (posRatCode r0); set c1 := Nat.pair ci (posRatCode r1)
  have hc0_eq : M.stdClosedBallNum c0 = Metric.closedBall (M.denseSeq ci) (r0 : ℝ) := by
    rw [M.stdClosedBallNum_def, Nat.unpair_pair, posRatNum_posRatCode hr0_pos]
  have hc1_eq : M.stdBallNum c1 = Metric.ball (M.denseSeq ci) (r1 : ℝ) := by
    rw [M.stdBallNum_apply, Nat.unpair_pair, posRatNum_posRatCode hr1_pos]
  have hex_w : ∃ w N : ℕ, w < N ∧
      bilocStagePred μ (prefixWord (interleaveSeq p q) N) stage lr w = true := by
    by_cases hA : if isUpper then
        (K.1 ∩ Metric.ball (M.denseSeq ci) (r1 : ℝ) ∩ Metric.ball x (posRatNum a₂ : ℝ)).Nonempty
      else
        (K.1 ∩ Metric.ball (M.denseSeq ci) (r1 : ℝ) ∩
          (Metric.closedBall x (posRatNum b₁ : ℝ))ᶜ).Nonempty
    · have ⟨z, ⟨hzK, hzc1⟩, hzx⟩ : ∃ z ∈ K.1 ∩ Metric.ball (M.denseSeq ci) (r1 : ℝ),
          if isUpper then z ∈ Metric.ball x (posRatNum a₂ : ℝ)
          else z ∈ (Metric.closedBall x (posRatNum b₁ : ℝ))ᶜ := by
        cases hup : isUpper <;> simp only [hup, Bool.false_eq_true, ↓reduceIte] at hA ⊢ <;>
          exact let ⟨z, h1, h2⟩ := hA; ⟨z, h1, h2⟩
      set δ1 := (r1 : ℝ) - dist z (M.denseSeq ci)
      set δ2 := if isUpper then (posRatNum a₂ : ℝ) - dist z x else dist z x - (posRatNum b₁ : ℝ)
      have hδ1 : 0 < δ1 := sub_pos.mpr (Metric.mem_ball.mp hzc1)
      have hδ2 : 0 < δ2 := by
        dsimp only [δ2]; cases hup : isUpper <;> simp only [hup, Bool.false_eq_true,
          ↓reduceIte] at hzx ⊢
        · exact sub_pos.mpr (not_le.mp (by simpa [Metric.mem_closedBall] using hzx))
        · exact sub_pos.mpr (Metric.mem_ball.mp hzx)
      obtain ⟨a, hza, harad⟩ := exists_stdBall_near M z
        (show (0 : ℝ) < min δ1 δ2 / 4 by exact div_pos (lt_min hδ1 hδ2) (by norm_num))
      have hza_m := Metric.mem_ball.mp (M.stdBallNum_apply a ▸ hza)
      have hlt1 : (posRatNum a.unpair.2 : ℝ) < δ1 / 4 :=
        harad.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      have hlt2 : (posRatNum a.unpair.2 : ℝ) < δ2 / 4 :=
        harad.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      have hform : dist (M.denseSeq a.unpair.1) (M.denseSeq c1.unpair.1) +
          (posRatNum a.unpair.2 : ℝ) < (posRatNum c1.unpair.2 : ℝ) := by
        simp only [c1, Nat.unpair_pair, posRatNum_posRatCode hr1_pos]
        have ht := dist_triangle (M.denseSeq a.unpair.1) z (M.denseSeq ci)
        rw [dist_comm (M.denseSeq a.unpair.1) z] at ht; linarith
      set m1 := (posRatNum c1.unpair.2 : ℝ) -
        (dist (M.denseSeq a.unpair.1) (M.denseSeq c1.unpair.1) + (posRatNum a.unpair.2 : ℝ))
      set m2 := if isUpper then (posRatNum a₂ : ℝ) -
          (dist (M.denseSeq a.unpair.1) x + (posRatNum a.unpair.2 : ℝ))
        else dist (M.denseSeq a.unpair.1) x - ((posRatNum b₁ : ℝ) + (posRatNum a.unpair.2 : ℝ))
      set δ' := min m1 m2
      have hδ' : 0 < δ' := lt_min (sub_pos.mpr hform) (by
        have ha_pos : (0 : ℝ) < (posRatNum a.unpair.2 : ℝ) := by exact_mod_cast posRatNum_pos _
        dsimp only [m2, δ2] at hlt2 ⊢; rcases Bool.eq_false_or_eq_true isUpper with hup | hup
        · simp only [hup, ↓reduceIte] at hlt2 ⊢
          have ht := dist_triangle (M.denseSeq a.unpair.1) z x
          rw [dist_comm (M.denseSeq a.unpair.1) z] at ht; linarith
        · simp only [hup, Bool.false_eq_true, ↓reduceIte] at hlt2 ⊢
          linarith [dist_triangle z (M.denseSeq a.unpair.1) x])
      obtain ⟨j', hj'⟩ := pow2_lt 4 (show (0 : ℝ) < δ' / 2 by linarith)
      obtain ⟨ℓ', hℓ'⟩ := pow2_lt 2 (show (0 : ℝ) < δ' / 2 by linarith)
      have hle1 : δ' ≤ m1 := min_le_left m1 m2; have hle2 : δ' ≤ m2 := min_le_right m1 m2
      have hincl : ballInclChkB μ a c1 ℓ' = true := ballInclChkB_of_lt hμ (by linarith)
      have hhit : annBallInChk μ (q j')
          (encodeRat (posRatNum (if isUpper then a₂ else b₁))) j' a ℓ' isUpper = true :=
        annBallIn_of_lt_raw hμ hx (abs_sub_encodeRat_le _ _)
          (fun hup ↦ by dsimp only [m2] at hle2; simp only [hup, ↓reduceIte] at hle2 ⊢; linarith)
          (fun hup ↦ by dsimp only [m2] at hle2; simp only [hup, Bool.false_eq_true,
            ↓reduceIte] at hle2 ⊢; linarith)
      obtain ⟨k, hk_min, ha_mem⟩ := exists_minCover_code_of_finset M K.2 {a}
        (fun b hb ↦ (Finset.mem_singleton.mp hb) ▸ ⟨z, hzK, hza⟩)
      obtain ⟨s, hs⟩ := (hp k).mp hk_min
      let w := Nat.pair (2 * s) (Nat.pair a (Nat.pair j' ℓ'))
      have hws_le : 2 * s ≤ w := Nat.left_le_pair (2 * s) _
      have hwj_le : j' ≤ w := (Nat.left_le_pair j' ℓ').trans
        ((Nat.right_le_pair a _).trans (Nat.right_le_pair (2 * s) _))
      refine ⟨w, 2 * w + 2, by omega, ?_⟩; dsimp only [bilocStagePred]
      rw [show w.unpair.1.bodd = false by simp [w, Nat.bodd_mul],
        show w.unpair.1.div2 = s by simp [w, Nat.div2_val],
        show w.unpair.2.unpair.1 = a by simp [w],
        show w.unpair.2.unpair.2.unpair.1 = j' by simp [w],
        show w.unpair.2.unpair.2.unpair.2 = ℓ' by simp [w], length_prefixWord,
        getD_prefixWord _ (by omega) 0, getD_prefixWord _ (by omega) 0,
        interleaveSeq_even, interleaveSeq_odd, hs]
      simp only [Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ⟨ha_mem (Finset.mem_singleton_self a), hincl⟩, hhit⟩
    · have hcov : K.1 ⊆ (Metric.closedBall (M.denseSeq ci) (r0 : ℝ))ᶜ ∪
          (if isUpper then (Metric.closedBall x (posRatNum b₁ : ℝ))ᶜ
            else Metric.ball x (posRatNum a₂ : ℝ)) := by
        intro z hzK; by_contra hnot
        simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
        rcases hnot with ⟨hzc0, hzx⟩
        have hzc1 : z ∈ Metric.ball (M.denseSeq ci) (r1 : ℝ) := by
          rw [Metric.mem_closedBall] at hzc0; rw [Metric.mem_ball]
          have : (r0 : ℝ) < (r1 : ℝ) := by exact_mod_cast (lt_add_of_pos_right r0 (posRatNum_pos _))
          linarith
        cases hup : isUpper <;> simp only [hup, Bool.false_eq_true, ↓reduceIte] at hA hzx
        · rw [Metric.mem_ball, not_lt] at hzx
          exact hA ⟨z, ⟨hzK, hzc1⟩, by rw [Set.mem_compl_iff, Metric.mem_closedBall]; linarith⟩
        · rw [Set.mem_compl_iff, not_not, Metric.mem_closedBall] at hzx
          exact hA ⟨z, ⟨hzK, hzc1⟩, Metric.mem_ball.mpr (by linarith)⟩
      classical
      have hball_cov : K.1 ⊆ ⋃ b : {b : ℕ // (K.1 ∩ M.stdBallNum b).Nonempty ∧
          (((posRatNum b.unpair.2 : ℝ) + (r0 : ℝ) < dist (M.denseSeq b.unpair.1) (M.denseSeq ci)) ∨
           (isUpper = true ∧
             (posRatNum b₁ : ℝ) + (posRatNum b.unpair.2 : ℝ) < dist (M.denseSeq b.unpair.1) x) ∨
           (isUpper = false ∧
             dist (M.denseSeq b.unpair.1) x + (posRatNum b.unpair.2 : ℝ) < (posRatNum a₂ : ℝ)))},
          M.stdBallNum b.1 := by
        intro z hzK; rcases hcov hzK with hz1 | hz2
        · have hlt : (r0 : ℝ) < dist z (M.denseSeq ci) := by simpa [Metric.mem_closedBall] using hz1
          obtain ⟨b, hzb, hbrad⟩ := exists_stdBall_near M z
            (show (0 : ℝ) < (dist z (M.denseSeq ci) - (r0 : ℝ)) / 4 by linarith)
          have hzb' := Metric.mem_ball.mp (M.stdBallNum_apply b ▸ hzb)
          have ht := dist_triangle z (M.denseSeq b.unpair.1) (M.denseSeq ci)
          exact Set.mem_iUnion.mpr ⟨⟨b, ⟨z, hzK, hzb⟩, Or.inl (by linarith)⟩, hzb⟩
        · cases hup : isUpper <;> simp only [hup, Bool.false_eq_true, ↓reduceIte] at hz2
          · have hlt := Metric.mem_ball.mp hz2
            obtain ⟨b, hzb, hbrad⟩ := exists_stdBall_near M z
              (show (0 : ℝ) < ((posRatNum a₂ : ℝ) - dist z x) / 4 by linarith)
            have hzb' := Metric.mem_ball.mp (M.stdBallNum_apply b ▸ hzb); rw [dist_comm] at hzb'
            have ht := dist_triangle (M.denseSeq b.unpair.1) z x
            exact Set.mem_iUnion.mpr ⟨⟨b, ⟨z, hzK, hzb⟩, Or.inr (Or.inr ⟨by rw [← hup],
              by linarith⟩)⟩, hzb⟩
          · have hlt : (posRatNum b₁ : ℝ) < dist z x := by simpa [Metric.mem_closedBall] using hz2
            obtain ⟨b, hzb, hbrad⟩ := exists_stdBall_near M z
              (show (0 : ℝ) < (dist z x - (posRatNum b₁ : ℝ)) / 4 by linarith)
            have hzb' := Metric.mem_ball.mp (M.stdBallNum_apply b ▸ hzb)
            have ht := dist_triangle z (M.denseSeq b.unpair.1) x
            exact Set.mem_iUnion.mpr ⟨⟨b, ⟨z, hzK, hzb⟩, Or.inr (Or.inl ⟨by rw [← hup],
              by linarith⟩)⟩, hzb⟩
      obtain ⟨S, hS⟩ := K.2.elim_finite_subcover (fun b : {b : ℕ // _} ↦ M.stdBallNum b.1)
        (fun b ↦ M.stdBallNum.isOpen_apply b.1) hball_cov
      let T := S.image Subtype.val; let k := Finset.equivBitIndices.symm T
      have hk_min : IsMinIdealCover M.stdBallNum K.1 k := by
        rw [isMinIdealCover_def, isIdealCover_def]; refine ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩
        · rw [Finset.equivBitIndices.apply_symm_apply]
          obtain ⟨b, hbS, hzb⟩ := Set.mem_iUnion₂.mp (hS hz)
          exact Set.mem_iUnion₂.mpr ⟨b.1, Finset.mem_image.mpr ⟨b, hbS, rfl⟩, hzb⟩
        · rw [Finset.equivBitIndices.apply_symm_apply] at ha
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha; exact b.2.1
      obtain ⟨s, hs⟩ := (hp k).mp hk_min
      have hδ_pos : ∀ b ∈ T, ∃ δ > (0 : ℝ),
          ((posRatNum b.unpair.2 : ℝ) + (r0 : ℝ) + δ <
            dist (M.denseSeq b.unpair.1) (M.denseSeq ci)) ∨
          (isUpper = true ∧
            (posRatNum b₁ : ℝ) + (posRatNum b.unpair.2 : ℝ) + δ < dist (M.denseSeq b.unpair.1) x) ∨
          (isUpper = false ∧
            dist (M.denseSeq b.unpair.1) x + (posRatNum b.unpair.2 : ℝ) + δ <
              (posRatNum a₂ : ℝ)) := by
        intro b hbT; obtain ⟨⟨b', _, hcond⟩, _, rfl⟩ := Finset.mem_image.mp hbT
        rcases hcond with h1 | ⟨hup, h2⟩ | ⟨hup, h3⟩
        · exact ⟨(dist (M.denseSeq b'.unpair.1) (M.denseSeq ci) -
            ((posRatNum b'.unpair.2 : ℝ) + (r0 : ℝ))) / 2, by linarith, Or.inl (by linarith)⟩
        · exact ⟨(dist (M.denseSeq b'.unpair.1) x -
            ((posRatNum b₁ : ℝ) + (posRatNum b'.unpair.2 : ℝ))) / 2, by linarith,
            Or.inr (Or.inl ⟨hup, by linarith⟩)⟩
        · exact ⟨((posRatNum a₂ : ℝ) -
            (dist (M.denseSeq b'.unpair.1) x + (posRatNum b'.unpair.2 : ℝ))) / 2, by linarith,
            Or.inr (Or.inr ⟨hup, by linarith⟩)⟩
      choose δFn hδFn_pos hδFn_spec using hδ_pos
      obtain ⟨δ, hδ_p, hδ_le⟩ := finset_exists_pos_le T δFn hδFn_pos
      obtain ⟨j', hj'⟩ := pow2_lt 4 (show (0 : ℝ) < δ / 2 by linarith)
      obtain ⟨ℓ', hℓ'⟩ := pow2_lt 2 (show (0 : ℝ) < δ / 2 by linarith)
      have hall_ok : allRange (k + 1) (fun b ↦ !decide (b ∈ Finset.equivBitIndices k) ||
          ballDisjChkB μ b c0 ℓ' ||
          annBallInChk μ (q j') (encodeRat (posRatNum (if isUpper then b₁ else a₂))) j' b ℓ'
            (!isUpper)) = true := by
        rw [allRange_eq_true]; intro b _
        by_cases hb : b ∈ Finset.equivBitIndices k
        · have hbT : b ∈ T := by rwa [Finset.equivBitIndices.apply_symm_apply] at hb
          have hleδ := hδ_le b hbT
          rcases hδFn_spec b hbT with h1 | ⟨hup, h2⟩ | ⟨hup, h3⟩
          · have hdisj : ballDisjChkB μ b c0 ℓ' = true := ballDisjChkB_of_lt hμ (by
              simp only [c0, Nat.unpair_pair, posRatNum_posRatCode hr0_pos]; linarith)
            simp [hdisj]
          · have hhit := annBallIn_of_lt_raw hμ hx (j := j') (c := b) (ℓ := ℓ')
              (isUpper := !isUpper) (abs_sub_encodeRat_le (posRatNum b₁) j')
              (fun h ↦ by simp [hup] at h) (fun _ ↦ by linarith)
            simp only [hup, Bool.not_true] at hhit; simp [hup, hhit]
          · have hhit := annBallIn_of_lt_raw hμ hx (j := j') (c := b) (ℓ := ℓ')
              (isUpper := !isUpper) (abs_sub_encodeRat_le (posRatNum a₂) j')
              (fun _ ↦ by linarith) (fun h ↦ by simp [hup] at h)
            simp only [hup, Bool.not_false] at hhit; simp [hup, hhit]
        · simp only [hb, decide_false, Bool.not_false, Bool.true_or]
      let w := Nat.pair (2 * s + 1) (Nat.pair 0 (Nat.pair j' ℓ'))
      have hws_le : 2 * s + 1 ≤ w := Nat.left_le_pair (2 * s + 1) _
      have hwj_le : j' ≤ w := (Nat.left_le_pair j' ℓ').trans
        ((Nat.right_le_pair 0 _).trans (Nat.right_le_pair (2 * s + 1) _))
      refine ⟨w, 2 * w + 2, by omega, ?_⟩; dsimp only [bilocStagePred]
      rw [show w.unpair.1.bodd = true by simp [w, Nat.bodd_succ, Nat.bodd_mul],
        show w.unpair.1.div2 = s by simp [w, Nat.div2_val],
        show w.unpair.2.unpair.2.unpair.1 = j' by simp [w],
        show w.unpair.2.unpair.2.unpair.2 = ℓ' by simp [w], length_prefixWord,
        getD_prefixWord _ (by omega) 0, getD_prefixWord _ (by omega) 0,
        interleaveSeq_even, interleaveSeq_odd, hs]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hall_ok⟩
  obtain ⟨w₀, N, hw₀N, hw₀_ok⟩ := hex_w
  rcases hfh : firstHit (fun (q : List ℕ × ℕ) w ↦ bilocStagePred μ q.1 q.2.unpair.1 q.2.unpair.2 w)
      (prefixWord (interleaveSeq p q) N, Nat.pair stage lr)
      (prefixWord (interleaveSeq p q) N).length with _ | w₁
  · exact absurd (((firstHit_spec _ _ _).1.mp hfh w₀ (by simpa using hw₀N)).symm.trans
      (by simpa using hw₀_ok)) Bool.false_ne_true
  · obtain ⟨_, ht₁, _⟩ := ((firstHit_spec _ _ _).2 w₁).mp hfh
    simp only [Nat.unpair_pair] at ht₁
    set side := w₁.unpair.1.bodd; set lr' := bilocNextPair lr isUpper side
    have hhit_eq : bilocStageHit μ (prefixWord (interleaveSeq p q) N) stage lr = lr' + 1 := by
      dsimp only [bilocStageHit]; rw [hfh, Option.map_some]; rfl
    dsimp only [bilocStagePred] at ht₁
    simp only [Bool.and_eq_true, decide_eq_true_eq, length_prefixWord] at ht₁
    rcases ht₁ with ⟨hw₁N, hbr⟩
    have h1 := Nat.unpair_left_le w₁
    have h2 := (Nat.unpair_left_le w₁.unpair.2.unpair.2).trans
      ((Nat.unpair_right_le w₁.unpair.2).trans (Nat.unpair_right_le w₁))
    have hsN : 2 * w₁.unpair.1.div2 < N := by rw [Nat.div2_val]; omega
    rw [getD_prefixWord _ hsN 0, getD_prefixWord _ (by omega) 0,
      interleaveSeq_even, interleaveSeq_odd] at hbr
    have hmin_s := (isMinIdealCover_def _ _ _).mp
      ((hp (p w₁.unpair.1.div2)).mpr ⟨w₁.unpair.1.div2, rfl⟩)
    rw [isIdealCover_def] at hmin_s
    obtain ⟨hl1, hl2, hl3, hw'⟩ := bilocNextPair_spec hlr isUpper side
    refine ⟨N, lr', hhit_eq, hl1, hl2, hl3, hw', fun α hα1 hα2 ↦ ?_⟩
    cases hsd : side
    · have hsd' : w₁.unpair.1.bodd = false := hsd
      simp only [hsd', Bool.not_false, ↓reduceIte] at hbr
      rcases Bool.and_eq_true_iff.mp hbr with ⟨h1, hhit⟩
      rcases Bool.and_eq_true_iff.mp h1 with ⟨ha_mem, hincl⟩
      obtain ⟨z, hzK, hza⟩ := hmin_s.2 _ (of_decide_eq_true ha_mem)
      have hzc1 : z ∈ Metric.ball (M.denseSeq ci)
          ((r0 : ℝ) + (posRatNum t.unpair.2.unpair.2 : ℝ)) := by
        rw [← Rat.cast_add, ← hc1_eq]
        exact (isFormalInclusion_iff.mp M.isFormalInclusion_stdBall)
          (ballInclChkB_sound hμ hincl) hza
      have hza_cl := stdBall_sub_cl M hza
      rcases Bool.eq_false_or_eq_true (!stage.bodd) with hup | hup
      · simp only [isUpper, hup, ↓reduceIte] at hhit ⊢
        have hzx_a2 := (annBallIn_sound_raw hμ hx (abs_sub_encodeRat_le _ _) hhit).1 rfl hza_cl
        have hα_ge : (posRatNum a₂ : ℝ) ≤ α := by
          simpa [lr', bilocNextPair, isUpper, hup, hsd, Nat.unpair_pair] using hα1
        exact fun _ ↦ ⟨z, ⟨hzK, hzc1⟩, Metric.ball_subset_ball hα_ge hzx_a2⟩
      · simp only [isUpper, hup, Bool.false_eq_true, ↓reduceIte] at hhit ⊢
        have hzx_b1 := (annBallIn_sound_raw hμ hx (abs_sub_encodeRat_le _ _) hhit).2 rfl hza_cl
        have hα_le : α ≤ (posRatNum b₁ : ℝ) := by
          simpa [lr', bilocNextPair, isUpper, hup, hsd, Nat.unpair_pair] using hα2
        exact fun _ ↦ ⟨z, ⟨hzK, hzc1⟩,
          fun hzx_α ↦ hzx_b1 (Metric.closedBall_subset_closedBall hα_le hzx_α)⟩
    · have hsd' : w₁.unpair.1.bodd = true := hsd
      simp only [hsd', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      have hhitB : ∀ z ∈ K.1, z ∈ Metric.closedBall (M.denseSeq ci) (r0 : ℝ) →
          ∃ b, z ∈ M.stdClosedBallNum b ∧
            annBallInChk μ (q w₁.unpair.2.unpair.2.unpair.1)
              (encodeRat (posRatNum (if !stage.bodd then b₁ else a₂)))
              w₁.unpair.2.unpair.2.unpair.1 b w₁.unpair.2.unpair.2.unpair.2 (!!stage.bodd) =
            true := fun z hzK hzc0 ↦ by
        obtain ⟨b, hb_mem, hzb⟩ := Set.mem_iUnion₂.mp (hmin_s.1 hzK)
        have hchk := allRange_eq_true.mp hbr b (mem_equivBitIndices_lt hb_mem)
        simp only [hb_mem, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hchk
        exact ⟨b, stdBall_sub_cl M hzb, hchk.resolve_left fun hdisj ↦
          absurd (hc0_eq ▸ hzc0)
            (Set.disjoint_left.mp (ballDisjChkB_sound hμ hdisj) (stdBall_sub_cl M hzb))⟩
      rcases Bool.eq_false_or_eq_true (!stage.bodd) with hup | hup
      · simp only [isUpper, hup, ↓reduceIte]; rintro ⟨z, ⟨hzK, hzc0⟩, hzx_α⟩
        obtain ⟨b, hzb_cl, hhit⟩ := hhitB z hzK hzc0
        simp only [hup, Bool.not_true, ↓reduceIte] at hhit
        have hα_le : α ≤ (posRatNum b₁ : ℝ) := by
          simpa [lr', bilocNextPair, isUpper, hup, hsd, Nat.unpair_pair] using hα2
        exact absurd (Metric.closedBall_subset_closedBall hα_le hzx_α)
          ((annBallIn_sound_raw hμ hx (abs_sub_encodeRat_le _ _) hhit).2 rfl hzb_cl)
      · simp only [isUpper, hup, Bool.false_eq_true, ↓reduceIte]; rintro ⟨z, ⟨hzK, hzc0⟩, hzx_α⟩
        obtain ⟨b, hzb_cl, hhit⟩ := hhitB z hzK hzc0
        simp only [hup, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hhit
        have hα_ge : (posRatNum a₂ : ℝ) ≤ α := by
          simpa [lr', bilocNextPair, isUpper, hup, hsd, Nat.unpair_pair] using hα1
        exact absurd (Metric.ball_subset_ball hα_ge
          ((annBallIn_sound_raw hμ hx (abs_sub_encodeRat_le _ _) hhit).1 rfl hzb_cl)) hzx_α

private lemma comp_evenSlice :
    Computable fun u : List ℕ ↦ (List.range (u.length / 2)).map fun i ↦ u.getD (2 * i) 0 := by
  have hstep : Computable₂ fun (un : List ℕ × ℕ) (nacc : ℕ × List ℕ) ↦
      nacc.2 ++ [un.1.getD (2 * nacc.1) 0] :=
    computable₂_mk (Primrec.list_append.to_comp.comp (c2.comp c2)
      (Primrec.list_cons.to_comp.comp (comp_getD 0 (c1.comp c1)
        (comp_mul (cK (2 : ℕ)) (c1.comp c2))) (cK ([] : List ℕ)))) fun _ _ ↦ rfl
  have haux : Computable₂ fun (u : List ℕ) (n : ℕ) ↦ (List.range n).map fun i ↦ u.getD (2 * i) 0 :=
    (Computable.nat_rec c2 (cK ([] : List ℕ)) hstep).of_eq fun p ↦ by
      induction p.2 with
      | zero => rfl
      | succ n ih => dsimp only at ih ⊢; rw [List.range_succ, List.map_append, ← ih]; rfl
  exact haux.comp .id ((Primrec.nat_div2.to_comp.comp Computable.list_length).of_eq fun u ↦ by
    rw [Nat.div2_val])

private lemma exists_computable_bilocated_radius_aux {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧
      ∀ ⦃p q : ℕ → ℕ⦄ ⦃K : CompactSets X⦄ ⦃x : X⦄ ⦃l₀ r₀ : ℚ⦄,
        0 < l₀ → l₀ < r₀ → r₀ - l₀ ≤ 1 →
        K ∈ M.minCoverRep p → x ∈ M.cauchyRep q →
        ∃ t ∈ F (interleaveSeq (interleaveSeq p q)
            (fun _ ↦ Nat.pair (posRatCode l₀) (posRatCode r₀))),
          ∃ α : ℝ, α ∈ cauchyRepReal t ∧ (l₀ : ℝ) < α ∧ α < (r₀ : ℝ) ∧
            closure (K.1 ∩ Metric.ball x α) = K.1 ∩ Metric.closedBall x α ∧
            K.1 \ Metric.ball x α = closure (K.1 \ Metric.closedBall x α) := by
  obtain ⟨μ, hμ_c, hμ⟩ := ex_distApprox M
  let hit := bilocStageHit μ
  let step : List ℕ → ℕ → Option ℕ := fun u m ↦
    if 1 < u.length then
      bilocRatStepAux hit ((List.range (u.length / 2)).map fun i ↦ u.getD (2 * i) 0)
        (u.getD 1 0) m
    else none
  have hstep_c : Computable₂ step := by
    have hres := (comp_bilocRatStepAux (comp_bilocStageHit hμ_c)).comp
      (((comp_evenSlice.comp c1).pair (comp_getD 0 c1 (cK (1 : ℕ)))).pair c2)
    exact computable₂_mk (computable_ite_bool
      (comp_lt (cK (1 : ℕ)) (Computable.list_length.comp c1)) hres (cK none)) fun u m ↦ by
      dsimp only [step, hit]; by_cases h : 1 < u.length <;> simp [h]
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv m a ha ↦ by
    dsimp only [step] at ha ⊢; split_ifs at ha with hlen
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le hlen huv.length_le) h,
      getD_prefixWord_of_lt_le huv hlen]
    have hpq_pref : ((List.range (u.length / 2)).map fun i ↦ u.getD (2 * i) 0) <+:
        ((List.range (v.length / 2)).map fun i ↦ v.getD (2 * i) 0) := by
      rw [List.prefix_iff_eq_take]
      refine List.ext_getElem (by simp [Nat.div_le_div_right huv.length_le]) fun i hi _ ↦ ?_
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_take]
      exact (getD_prefixWord_of_lt_le huv (by omega)).symm
    rcases hc : bilocChainAux hit ((List.range (u.length / 2)).map fun i ↦ u.getD (2 * i) 0)
      (u.getD 1 0) (m + 2) with _ | lr
    · dsimp only [bilocRatStepAux] at ha; rw [hc] at ha; simp at ha
    · dsimp only [bilocRatStepAux] at ha ⊢
      rw [hc] at ha; rw [bilocChain_mono μ hpq_pref hc]; exact ha
  refine ⟨evalWordMachine (wordMachineOfStep step),
    IsType2Computable.of_step hstep_c hcons
      fun _ _ ↦ hcons.mem_evalWordMachine_wordMachineOfStep_iff,
    fun p q K x l₀ r₀ hl₀ hlr₀ hwidth hp hx ↦ ?_⟩
  let lr₀ := Nat.pair (posRatCode l₀) (posRatCode r₀)
  let w := interleaveSeq (interleaveSeq p q) (fun _ ↦ lr₀)
  have hlr₀_lt : posRatNum lr₀.unpair.1 < posRatNum lr₀.unpair.2 := by
    simp [lr₀, posRatNum_posRatCode hl₀, posRatNum_posRatCode (hl₀.trans hlr₀), hlr₀]
  have hlr₀_w : posRatNum lr₀.unpair.2 - posRatNum lr₀.unpair.1 = r₀ - l₀ := by
    simp [lr₀, posRatNum_posRatCode hl₀, posRatNum_posRatCode (hl₀.trans hlr₀)]
  have hex_chain : ∀ m : ℕ, ∃ N lr,
      bilocChainAux hit (prefixWord (interleaveSeq p q) N) lr₀ m = lr + 1 ∧
      posRatNum lr.unpair.1 < posRatNum lr.unpair.2 ∧
      posRatNum lr.unpair.2 - posRatNum lr.unpair.1 = (r₀ - l₀) / 5 ^ m ∧
      (∀ k < m, ∃ lr_k lr_k1,
        bilocChainAux hit (prefixWord (interleaveSeq p q) N) lr₀ k = lr_k + 1 ∧
        bilocChainAux hit (prefixWord (interleaveSeq p q) N) lr₀ (k + 1) = lr_k1 + 1 ∧
        posRatNum lr_k.unpair.1 < posRatNum lr_k1.unpair.1 ∧
        posRatNum lr_k1.unpair.2 < posRatNum lr_k.unpair.2 ∧
        (∀ α : ℝ, (posRatNum lr_k1.unpair.1 : ℝ) ≤ α → α ≤ (posRatNum lr_k1.unpair.2 : ℝ) →
          let t := k.div2; let ci := t.unpair.1
          let r0 := (posRatNum t.unpair.2.unpair.1 : ℝ)
          let r1 := r0 + (posRatNum t.unpair.2.unpair.2 : ℝ)
          if !k.bodd then
            (K.1 ∩ Metric.closedBall (M.denseSeq ci) r0 ∩ Metric.closedBall x α).Nonempty →
              (K.1 ∩ Metric.ball (M.denseSeq ci) r1 ∩ Metric.ball x α).Nonempty
          else
            (K.1 ∩ Metric.closedBall (M.denseSeq ci) r0 ∩ (Metric.ball x α)ᶜ).Nonempty →
              (K.1 ∩ Metric.ball (M.denseSeq ci) r1 ∩ (Metric.closedBall x α)ᶜ).Nonempty)) := by
    intro m; induction m with
    | zero =>
      exact ⟨0, lr₀, rfl, hlr₀_lt, by simp [hlr₀_w], fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨N_m, lr_m, hcm, hlt_m, hw_m, hprev⟩ := ih
      obtain ⟨N_s, lr', hhit, hl1, hl2, hl3, hw', hprop⟩ :=
        bilocStage_step_props hμ hp hx m lr_m hlt_m
      let N := max N_m N_s
      have hp1 := prefixWord_isPrefix_iff (p := interleaveSeq p q).mpr (le_max_left N_m N_s)
      have hp2 := prefixWord_isPrefix_iff (p := interleaveSeq p q).mpr (le_max_right N_m N_s)
      have hcmN := bilocChain_mono μ hp1 hcm
      have hcm1 : bilocChainAux hit (prefixWord (interleaveSeq p q) N) lr₀ (m + 1) = lr' + 1 := by
        change (if decide (bilocChainAux hit (prefixWord (interleaveSeq p q) N) lr₀ m = 0) then 0
          else hit (prefixWord (interleaveSeq p q) N) m
            (bilocChainAux hit (prefixWord (interleaveSeq p q) N) lr₀ m - 1)) = lr' + 1
        rw [hcmN]; simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
          Nat.add_sub_cancel]; exact bilocStageHit_mono μ hp2 hhit
      refine ⟨N, lr', hcm1, hl2, by rw [hw', hw_m, pow_succ]; ring, fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · obtain ⟨a, b, ha, hb, h1, h2, h3⟩ := hprev k hlt
        exact ⟨a, b, bilocChain_mono μ hp1 ha, bilocChain_mono μ hp1 hb, h1, h2, h3⟩
      · exact ⟨lr_m, lr', hcmN, hcm1, hl1, hl3, hprop⟩
  choose NFn lrFn hchFn hltFn hwFn hprevFn using hex_chain
  have huniq : ∀ {m N₁ N₂ a b},
      bilocChainAux hit (prefixWord (interleaveSeq p q) N₁) lr₀ m = a + 1 →
      bilocChainAux hit (prefixWord (interleaveSeq p q) N₂) lr₀ m = b + 1 → a = b :=
    fun {m N₁ N₂ a b} h1 h2 ↦ Nat.succ.inj
      ((bilocChain_mono μ (prefixWord_isPrefix_iff.mpr (le_max_left N₁ N₂)) h1).symm.trans
        (bilocChain_mono μ (prefixWord_isPrefix_iff.mpr (le_max_right N₁ N₂)) h2))
  have hnest : ∀ m, posRatNum (lrFn m).unpair.1 < posRatNum (lrFn (m + 1)).unpair.1 ∧
      posRatNum (lrFn (m + 1)).unpair.2 < posRatNum (lrFn m).unpair.2 := fun m ↦ by
    obtain ⟨a, b, ha, hb, h1, h2, _⟩ := hprevFn (m + 1) m (Nat.lt_succ_self m)
    obtain rfl := huniq ha (hchFn m); obtain rfl := huniq hb (hchFn (m + 1)); exact ⟨h1, h2⟩
  have hlr0_eq : lrFn 0 = lr₀ := Nat.succ.inj (hchFn 0).symm
  have hmono_l : StrictMono fun m ↦ (posRatNum (lrFn m).unpair.1 : ℝ) :=
    strictMono_nat_of_lt_succ fun m ↦ by exact_mod_cast (hnest m).1
  have hanti_r : StrictAnti fun m ↦ (posRatNum (lrFn m).unpair.2 : ℝ) :=
    strictAnti_nat_of_succ_lt fun m ↦ by exact_mod_cast (hnest m).2
  have hlt_lr : ∀ m, (posRatNum (lrFn m).unpair.1 : ℝ) < (posRatNum (lrFn m).unpair.2 : ℝ) :=
    fun m ↦ by exact_mod_cast hltFn m
  have hbnd : BddAbove (Set.range fun m ↦ (posRatNum (lrFn m).unpair.1 : ℝ)) :=
    ⟨(posRatNum (lrFn 0).unpair.2 : ℝ), by
      rintro _ ⟨m, rfl⟩; exact (hlt_lr m).le.trans (hanti_r.antitone (Nat.zero_le m))⟩
  let α : ℝ := ⨆ m, (posRatNum (lrFn m).unpair.1 : ℝ)
  have hl_le_α : ∀ m, (posRatNum (lrFn m).unpair.1 : ℝ) ≤ α := fun m ↦ le_ciSup hbnd m
  have hα_le_r : ∀ m, α ≤ (posRatNum (lrFn m).unpair.2 : ℝ) := fun m ↦ ciSup_le fun k ↦ by
    rcases le_total k m with hkm | hmk
    · exact (hmono_l.monotone hkm).trans (hlt_lr m).le
    · exact (hlt_lr k).le.trans (hanti_r.antitone hmk)
  have hα_gt : (l₀ : ℝ) < α := by
    rw [show (l₀ : ℝ) = (posRatNum (lrFn 0).unpair.1 : ℝ) by
      rw [hlr0_eq]; simp [lr₀, posRatNum_posRatCode hl₀]]
    exact (hmono_l Nat.zero_lt_one).trans_le (hl_le_α 1)
  have hα_lt : α < (r₀ : ℝ) := by
    rw [show (r₀ : ℝ) = (posRatNum (lrFn 0).unpair.2 : ℝ) by
      rw [hlr0_eq]; simp [lr₀, posRatNum_posRatCode (hl₀.trans hlr₀)]]
    exact (hα_le_r 1).trans_lt (hanti_r Nat.zero_lt_one)
  let t : ℕ → ℕ := fun m ↦
    encodeRat ((posRatNum (lrFn (m + 2)).unpair.1 + posRatNum (lrFn (m + 2)).unpair.2) / 2)
  have ht_mem : t ∈ evalWordMachine (wordMachineOfStep step) w := by
    refine hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun m ↦ ?_
    let L := 2 * max 1 (NFn (m + 2)); refine ⟨L, ?_⟩
    have hLgt : 1 < (prefixWord w L).length := by rw [length_prefixWord]; omega
    dsimp only [step]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hLgt h]
    have h1 : (prefixWord w L).getD 1 0 = lr₀ := by
      rw [getD_prefixWord w (by omega) 0]; exact interleaveSeq_odd (interleaveSeq p q) _ 0
    have hpq_eq : ((List.range ((prefixWord w L).length / 2)).map fun i ↦
        (prefixWord w L).getD (2 * i) 0) =
          prefixWord (interleaveSeq p q) (max 1 (NFn (m + 2))) := by
      refine List.ext_getElem (by simp [L]) fun i hi _ ↦ ?_
      simp only [List.length_map, List.length_range, length_prefixWord, L] at hi
      simp only [List.getElem_map, List.getElem_range, getElem_prefixWord]
      rw [getD_prefixWord w (by omega) 0]; exact interleaveSeq_even (interleaveSeq p q) _ i
    rw [h1, hpq_eq]; dsimp only [bilocRatStepAux]
    rw [bilocChain_mono μ (prefixWord_isPrefix_iff.mpr (le_max_right 1 _)) (hchFn (m + 2))]
    simp [t]
  have ht_rep : α ∈ cauchyRepReal t := mem_cauchyRepReal_of_abs_sub_le fun m ↦ by
    rw [show (Denumerable.ofNat ℚ (t m) : ℝ) =
      (((posRatNum (lrFn (m + 2)).unpair.1 : ℝ) + (posRatNum (lrFn (m + 2)).unpair.2 : ℝ)) / 2)
      by dsimp only [t]; rw [ofNat_encodeRat]; push_cast; rfl]
    have h1 := hl_le_α (m + 2); have h2 := hα_le_r (m + 2)
    have hw : (posRatNum (lrFn (m + 2)).unpair.2 : ℝ) -
        (posRatNum (lrFn (m + 2)).unpair.1 : ℝ) = ((r₀ : ℝ) - (l₀ : ℝ)) / (5 : ℝ) ^ (m + 2) := by
      exact_mod_cast hwFn (m + 2)
    have h5 : (2 : ℝ) ^ (m + 1) ≤ (5 : ℝ) ^ (m + 2) :=
      (pow_le_pow_left₀ (by positivity) (by norm_num) _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hdiv : ((r₀ : ℝ) - (l₀ : ℝ)) / (5 : ℝ) ^ (m + 2) ≤ (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
      rw [show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← one_div]
      exact (div_le_div_of_nonneg_right (by exact_mod_cast hwidth) (by positivity)).trans
        (one_div_le_one_div_of_le (by positivity) h5)
    rw [abs_le]; constructor <;> linarith
  have hclose : ∀ (b : Bool) (z : X), z ∈ K.1 →
      (if b then z ∈ Metric.closedBall x α else z ∉ Metric.ball x α) →
      ∀ ε > (0 : ℝ), ∃ y, (if b then y ∈ K.1 ∩ Metric.ball x α
        else y ∈ K.1 \ Metric.closedBall x α) ∧ dist z y < ε := by
    intro b z hzK hzx ε hε
    obtain ⟨q₀, hq₀_pos, hq₀_lt⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 4 by linarith)
    have hq₀_rat : (0 : ℚ) < q₀ := by exact_mod_cast hq₀_pos
    obtain ⟨_, ⟨ci, rfl⟩, hzc⟩ :=
      Metric.mem_closure_iff.mp (M.denseRange_denseSeq z) (q₀ : ℝ) hq₀_pos
    let t0 := Nat.pair ci (Nat.pair (posRatCode q₀) (posRatCode q₀))
    let k := if b then 2 * t0 else 2 * t0 + 1
    obtain ⟨_, bk, _, hb, _, _, hprop⟩ := hprevFn (k + 1) k (Nat.lt_succ_self k)
    obtain rfl := huniq hb (hchFn (k + 1))
    have hsp := hprop α (hl_le_α (k + 1)) (hα_le_r (k + 1))
    have hz_cl : z ∈ Metric.closedBall (M.denseSeq ci) (q₀ : ℝ) := Metric.mem_closedBall.mpr hzc.le
    have hkb : k.bodd = !b := by cases b <;> simp [k, Nat.bodd_succ, Nat.bodd_mul]
    have hkd : k.div2 = t0 := by cases b <;> simp [k, Nat.div2_val]
    simp only [hkb, hkd, Bool.not_not, t0, Nat.unpair_pair, posRatNum_posRatCode hq₀_rat] at hsp
    have hy : ∃ y, (if b then y ∈ K.1 ∩ Metric.ball x α else y ∈ K.1 \ Metric.closedBall x α) ∧
        y ∈ Metric.ball (M.denseSeq ci) ((q₀ : ℝ) + (q₀ : ℝ)) := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsp hzx ⊢
        obtain ⟨y, ⟨hyK, hyc⟩, hyx⟩ := hsp ⟨z, ⟨hzK, hz_cl⟩, hzx⟩; exact ⟨y, ⟨hyK, hyx⟩, hyc⟩
      · simp only [↓reduceIte] at hsp hzx ⊢
        obtain ⟨y, ⟨hyK, hyc⟩, hyx⟩ := hsp ⟨z, ⟨hzK, hz_cl⟩, hzx⟩; exact ⟨y, ⟨hyK, hyx⟩, hyc⟩
    obtain ⟨y, hy1, hyc⟩ := hy; rw [Metric.mem_ball] at hyc
    have ht := dist_triangle z (M.denseSeq ci) y; rw [dist_comm (M.denseSeq ci) y] at ht
    exact ⟨y, hy1, by linarith⟩
  exact ⟨t, ht_mem, α, ht_rep, hα_gt, hα_lt,
    Set.Subset.antisymm (closure_minimal (fun z ⟨hzK, hzb⟩ ↦
      ⟨hzK, Metric.ball_subset_closedBall hzb⟩) (K.2.isClosed.inter Metric.isClosed_closedBall))
      fun z ⟨hzK, hzx⟩ ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ hclose true z hzK hzx ε hε,
    Set.Subset.antisymm
      (fun z ⟨hzK, hzx⟩ ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ hclose false z hzK hzx ε hε)
      (closure_minimal (fun z ⟨hzK, hzx⟩ ↦ ⟨hzK, fun hb ↦ hzx (Metric.ball_subset_closedBall hb)⟩)
        (K.2.isClosed.sdiff Metric.isOpen_ball))⟩

private def annMinCoverOk (μ : ℕ → ℕ → ℚ) (u : List ℕ) (m : ℕ) : Bool :=
  let k := epField 0 m; let s := epField 1 m; let j := epField 2 m; let ℓ := epField 3 m
  let ks := u.getD (4 * s) 0; let qj := u.getD (4 * j + 2) 0
  let t0j := u.getD (4 * j + 1) 0; let t1j := u.getD (4 * j + 3) 0
  (allRange (ks + 1) fun b ↦ !decide (b ∈ Finset.equivBitIndices ks) ||
    annBallInChk μ qj t0j j b ℓ true || annBallInChk μ qj t1j j b ℓ false ||
    anyRange (k + 1) fun a ↦ decide (a ∈ Finset.equivBitIndices k) && ballInclChkB μ b a ℓ) &&
  (allRange (k + 1) fun a ↦ !decide (a ∈ Finset.equivBitIndices k) ||
    anyRange (ks + 1) fun b ↦
      decide (b ∈ Finset.equivBitIndices ks) && ballInclChkB μ b a ℓ &&
      annBallInChk μ qj t0j j b ℓ false && annBallInChk μ qj t1j j b ℓ true)

private lemma comp_annMinCoverOk {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable₂ (annMinCoverOk μ) := by
  have hk := (computable_epField 0).comp (c2 : Computable fun p : List ℕ × ℕ ↦ p.2)
  have hs := (computable_epField 1).comp (c2 : Computable fun p : List ℕ × ℕ ↦ p.2)
  have hj := (computable_epField 2).comp (c2 : Computable fun p : List ℕ × ℕ ↦ p.2)
  have hℓ := (computable_epField 3).comp (c2 : Computable fun p : List ℕ × ℕ ↦ p.2)
  have hks := comp_getD 0 c1 (comp_mul (cK (4 : ℕ)) hs)
  have hqj := comp_getD 0 c1 (comp_add (comp_mul (cK (4 : ℕ)) hj) (cK (2 : ℕ)))
  have ht0j := comp_getD 0 c1 (comp_add (comp_mul (cK (4 : ℕ)) hj) (cK (1 : ℕ)))
  have ht1j := comp_getD 0 c1 (comp_add (comp_mul (cK (4 : ℕ)) hj) (cK (3 : ℕ)))
  have hp1 : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1 := c1
  have hp2 : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.2 := c2
  have hq1 : Computable fun q : ((List ℕ × ℕ) × ℕ) × ℕ ↦ q.1 := c1
  have hq2 : Computable fun q : ((List ℕ × ℕ) × ℕ) × ℕ ↦ q.2 := c2
  have hcovIn := (comp_and (Primrec.mem_equivBitIndices.decide.to_comp.comp
    ((hk.comp hp1).comp hq1) hq2) ((comp_ballInclChkB hμ).comp
      ((hp2.comp hq1).pair (hq2.pair ((hℓ.comp hp1).comp hq1))))).to₂
  have hcovB := (comp_or (comp_or (comp_or
    (comp_not (Primrec.mem_equivBitIndices.decide.to_comp.comp (hks.comp hp1) hp2))
    ((comp_annBallInChk hμ).comp ((((hqj.comp hp1).pair (ht0j.comp hp1)).pair
      ((hj.comp hp1).pair hp2)).pair ((hℓ.comp hp1).pair (cK true)))))
    ((comp_annBallInChk hμ).comp ((((hqj.comp hp1).pair (ht1j.comp hp1)).pair
      ((hj.comp hp1).pair hp2)).pair ((hℓ.comp hp1).pair (cK false)))))
    (computable_anyRange (Primrec.succ.to_comp.comp (hk.comp hp1)) hcovIn)).to₂
  have hhitIn := (comp_and (comp_and (comp_and
    (Primrec.mem_equivBitIndices.decide.to_comp.comp ((hks.comp hp1).comp hq1) hq2)
    ((comp_ballInclChkB hμ).comp (hq2.pair ((hp2.comp hq1).pair ((hℓ.comp hp1).comp hq1)))))
    ((comp_annBallInChk hμ).comp (((((hqj.comp hp1).comp hq1).pair ((ht0j.comp hp1).comp hq1)).pair
      (((hj.comp hp1).comp hq1).pair hq2)).pair (((hℓ.comp hp1).comp hq1).pair (cK false)))))
    ((comp_annBallInChk hμ).comp (((((hqj.comp hp1).comp hq1).pair ((ht1j.comp hp1).comp hq1)).pair
      (((hj.comp hp1).comp hq1).pair hq2)).pair (((hℓ.comp hp1).comp hq1).pair (cK true))))).to₂
  have hhitA := (comp_or (comp_not (Primrec.mem_equivBitIndices.decide.to_comp.comp
    (hk.comp hp1) hp2)) (computable_anyRange (Primrec.succ.to_comp.comp (hks.comp hp1)) hhitIn)).to₂
  exact computable₂_mk (comp_and (computable_allRange (Primrec.succ.to_comp.comp hks) hcovB)
    (computable_allRange (Primrec.succ.to_comp.comp hk) hhitA)) fun _ _ ↦ rfl

private lemma exists_computable_annulus_minCover_of_biloc {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    ∃ G : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable G ∧
      ∀ ⦃p q t0 t1 : ℕ → ℕ⦄ ⦃K : CompactSets X⦄ ⦃x : X⦄ ⦃α₀ α₁ : ℝ⦄,
        0 < α₀ → α₀ < α₁ →
        K ∈ M.minCoverRep p → x ∈ M.cauchyRep q →
        α₀ ∈ cauchyRepReal t0 → α₁ ∈ cauchyRepReal t1 →
        closure (K.1 ∩ Metric.ball x α₁) = K.1 ∩ Metric.closedBall x α₁ →
        K.1 \ Metric.ball x α₀ = closure (K.1 \ Metric.closedBall x α₀) →
        ∃ r ∈ G (interleaveSeq (interleaveSeq p q) (interleaveSeq t0 t1)),
          (⟨K.1 ∩ {z : X | α₀ ≤ dist x z ∧ dist x z ≤ α₁},
            K.2.inter_right (IsClosed.inter
              (isClosed_le continuous_const (continuous_const.dist continuous_id))
              (isClosed_le (continuous_const.dist continuous_id) continuous_const))⟩ :
            CompactSets X) ∈ M.minCoverRep r := by
  obtain ⟨μ, hμ_c, hμ⟩ := ex_distApprox M
  let filtPred : List ℕ × ℕ → ℕ → Bool := fun uk m ↦
    decide (4 * m + 4 ≤ uk.1.length) && annMinCoverOk μ uk.1 m
  let firstValid : List ℕ → Option ℕ := fun u ↦
    (firstHit filtPred (u, 0) u.length).map fun m ↦ epField 0 m
  let totalStep : List ℕ → ℕ → Option ℕ := fun u m ↦
    if 4 * m + 4 ≤ u.length then
      if annMinCoverOk μ u m then some (epField 0 m) else firstValid u
    else none
  have hfilt_c : Computable₂ filtPred := computable₂_mk
    (comp_and (comp_le (comp_add (comp_mul (cK (4 : ℕ)) c2) (cK (4 : ℕ)))
      (Computable.list_length.comp (c1.comp c1)))
      ((comp_annMinCoverOk hμ_c).comp (c1.comp c1) c2)) fun _ _ ↦ rfl
  have hfv_c : Computable firstValid :=
    (Computable.option_map (computable_firstHit hfilt_c (Computable.list_length.comp c1))
      ((computable_epField 0).comp c2).to₂).comp (Computable.id.pair (cK (0 : ℕ)))
  have hts_c : Computable₂ totalStep := computable₂_mk
    (computable_ite_bool (comp_le (comp_add (comp_mul (cK (4 : ℕ)) c2) (cK (4 : ℕ)))
      (Computable.list_length.comp c1))
      (computable_ite_bool ((comp_annMinCoverOk hμ_c).comp c1 c2)
        (Computable.option_some.comp ((computable_epField 0).comp c2)) (hfv_c.comp c1))
      (cK none)) fun u m ↦ by dsimp only [totalStep]; by_cases h1 : 4 * m + 4 ≤
        u.length <;> simp [h1]
  have hok_eq : ∀ {u v : List ℕ} {m : ℕ}, u <+: v → 4 * m + 4 ≤ u.length →
      annMinCoverOk μ v m = annMinCoverOk μ u m := fun {u v m} huv hlen ↦ by
    have h1 := epField_le_self 1 m; have h2 := epField_le_self 2 m
    dsimp only [annMinCoverOk]
    rw [getD_prefixWord_of_lt_le huv (by omega), getD_prefixWord_of_lt_le huv (by omega),
      getD_prefixWord_of_lt_le huv (by omega), getD_prefixWord_of_lt_le huv (by omega)]
  have hfv_mono : ∀ {u v : List ℕ} {a : ℕ}, u <+: v → firstValid u = some a →
      firstValid v = some a := fun {u v a} huv h ↦ by
    dsimp only [firstValid] at h ⊢
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hlt, ht, hmin⟩ := ((firstHit_spec filtPred (u, 0) u.length).2 m).mp hm
    simp only [filtPred, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hfh : firstHit filtPred (v, 0) v.length = some m :=
      ((firstHit_spec filtPred (v, 0) v.length).2 m).mpr
        ⟨lt_of_lt_of_le hlt huv.length_le, by
          simp only [filtPred, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨ht.1.trans huv.length_le, (hok_eq huv ht.1).trans ht.2⟩,
          fun j hj ↦ by
            have hjm := hmin j hj; have hjlen : 4 * j + 4 ≤ u.length := by omega
            dsimp only [filtPred] at hjm ⊢; rw [decide_eq_true hjlen] at hjm
            rw [decide_eq_true (hjlen.trans huv.length_le), hok_eq huv hjlen]; exact hjm⟩
    rw [hfh, Option.map_some]
  have hcons : IsPrefixConsistent totalStep := isPrefixConsistent_iff.mpr fun u v huv m a ha ↦ by
    dsimp only [totalStep] at ha ⊢; split_ifs at ha with hlen hok
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hlen.trans huv.length_le) h,
        ite_eq_left_iff.mpr fun h ↦ absurd ((hok_eq huv hlen).trans hok) h]; exact ha
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hlen.trans huv.length_le) h,
        ite_eq_right_iff.mpr fun h ↦ (hok ((hok_eq huv hlen).symm.trans h)).elim]
      exact hfv_mono huv ha
  refine ⟨evalWordMachine (wordMachineOfStep totalStep),
    IsType2Computable.of_step hts_c hcons
      fun _ _ ↦ hcons.mem_evalWordMachine_wordMachineOfStep_iff,
    fun p q t0 t1 K x α₀ α₁ _ hα01 hp hx ht0 ht1 hcl1 hcl0 ↦ ?_⟩
  let w := interleaveSeq (interleaveSeq p q) (interleaveSeq t0 t1)
  let A : Set X := K.1 ∩ {z : X | α₀ ≤ dist x z ∧ dist x z ≤ α₁}
  have hAc : IsCompact A := K.2.inter_right (IsClosed.inter
    (isClosed_le continuous_const (continuous_const.dist continuous_id))
    (isClosed_le (continuous_const.dist continuous_id) continuous_const))
  rw [M.mem_minCoverRep_iff] at hp
  have hw0 : ∀ s, w (4 * s) = p s := fun s ↦ by simp [w, show 4 * s = 2 * (2 * s) by omega]
  have hw2 : ∀ j, w (4 * j + 2) = q j := fun j ↦ by
    simp [w, show 4 * j + 2 = 2 * (2 * j + 1) by omega]
  have hw1 : ∀ j, w (4 * j + 1) = t0 j := fun j ↦ by
    simp [w, show 4 * j + 1 = 2 * (2 * j) + 1 by omega]
  have hw3 : ∀ j, w (4 * j + 3) = t1 j := fun j ↦ by
    simp [w, show 4 * j + 3 = 2 * (2 * j + 1) + 1 by omega]
  have hsound : ∀ {m N}, 4 * m + 4 ≤ N → annMinCoverOk μ (prefixWord w N) m = true →
      IsMinIdealCover M.stdBallNum A (epField 0 m) := by
    intro m N hlen hok
    set k := epField 0 m; set s := epField 1 m; set j := epField 2 m; set ℓ := epField 3 m
    have h1 := epField_le_self 1 m; have h2 := epField_le_self 2 m
    dsimp only [annMinCoverOk] at hok
    rw [getD_prefixWord w (by omega) 0, getD_prefixWord w (by omega) 0,
      getD_prefixWord w (by omega) 0, getD_prefixWord w (by omega) 0,
      hw0, hw2, hw1, hw3] at hok
    obtain ⟨hcov, hhit⟩ := Bool.and_eq_true_iff.mp hok
    have hp_min := (isMinIdealCover_def _ _ _).mp ((hp (p s)).mpr ⟨s, rfl⟩)
    rw [isIdealCover_def] at hp_min; rw [isMinIdealCover_def, isIdealCover_def]
    refine ⟨fun z ⟨hzK, hz1, hz2⟩ ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨b, hb_mem, hzb⟩ := Set.mem_iUnion₂.mp (hp_min.1 hzK)
      have hchk := allRange_eq_true.mp hcov b (mem_equivBitIndices_lt hb_mem)
      simp only [Bool.or_eq_true] at hchk; rcases hchk with (((hnot | h0) | h1) | hany)
      · exact absurd hb_mem (by simpa using hnot)
      · have hzx := Metric.mem_ball.mp ((annBallIn_sound_raw hμ hx
          (abs_sub_ofNat_le_of_mem_cauchyRepReal ht0 j) h0).1 rfl (stdBall_sub_cl M hzb))
        rw [dist_comm] at hzx; linarith
      · exact absurd (Metric.mem_closedBall.mpr (by rwa [dist_comm])) ((annBallIn_sound_raw hμ hx
          (abs_sub_ofNat_le_of_mem_cauchyRepReal ht1 j) h1).2 rfl (stdBall_sub_cl M hzb))
      · obtain ⟨a, _, ha_and⟩ := anyRange_eq_true.mp hany
        obtain ⟨ha_mem, hincl⟩ := Bool.and_eq_true_iff.mp ha_and
        exact Set.mem_iUnion₂.mpr ⟨a, of_decide_eq_true ha_mem,
          (isFormalInclusion_iff.mp M.isFormalInclusion_stdBall) (ballInclChkB_sound hμ hincl) hzb⟩
    · have hchk := allRange_eq_true.mp hhit a (mem_equivBitIndices_lt ha)
      simp only [Bool.or_eq_true] at hchk
      obtain ⟨b, _, hband⟩ := anyRange_eq_true.mp
        (hchk.resolve_left (by rw [decide_eq_true ha]; decide))
      simp only [Bool.and_eq_true] at hband; obtain ⟨⟨⟨hb_mem, hincl⟩, hgt0⟩, hlt1⟩ := hband
      obtain ⟨z, hzK, hzb⟩ := hp_min.2 b (of_decide_eq_true hb_mem)
      have hz0 := (annBallIn_sound_raw hμ hx
        (abs_sub_ofNat_le_of_mem_cauchyRepReal ht0 j) hgt0).2 rfl (stdBall_sub_cl M hzb)
      rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le, dist_comm] at hz0
      have hz1 := Metric.mem_ball.mp ((annBallIn_sound_raw hμ hx
        (abs_sub_ofNat_le_of_mem_cauchyRepReal ht1 j) hlt1).1 rfl (stdBall_sub_cl M hzb))
      rw [dist_comm] at hz1
      exact ⟨z, ⟨hzK, hz0.le, hz1.le⟩,
        (isFormalInclusion_iff.mp M.isFormalInclusion_stdBall) (ballInclChkB_sound hμ hincl) hzb⟩
  have hcompl : ∀ k, IsMinIdealCover M.stdBallNum A k →
      ∃ m, epField 0 m = k ∧ annMinCoverOk μ (prefixWord w (4 * m + 4)) m = true := by
    intro k hk_min; rw [isMinIdealCover_def, isIdealCover_def] at hk_min
    have hopen_dense : ∀ a ∈ Finset.equivBitIndices k,
        ∃ z : X, z ∈ K.1 ∧ α₀ < dist x z ∧ dist x z < α₁ ∧ z ∈ M.stdBallNum a := by
      intro a ha; obtain ⟨z, ⟨hzK, hz0, hz1⟩, hza⟩ := hk_min.2 a ha
      have hUa := M.stdBallNum.isOpen_apply a
      by_cases hgt : α₀ < dist x z
      · have hz_cl1 : z ∈ closure (K.1 ∩ Metric.ball x α₁) := by
          rw [hcl1]; exact ⟨hzK, Metric.mem_closedBall.mpr (by rwa [dist_comm])⟩
        obtain ⟨y, ⟨hya, hy0⟩, hyK, hy1⟩ := mem_closure_iff.mp hz_cl1 _
          (hUa.inter Metric.isClosed_closedBall.isOpen_compl)
          ⟨hza, fun h ↦ not_lt_of_ge (by rwa [Metric.mem_closedBall, dist_comm] at h) hgt⟩
        rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le, dist_comm] at hy0
        rw [Metric.mem_ball, dist_comm] at hy1; exact ⟨y, hyK, hy0, hy1, hya⟩
      · have hz_eq : dist x z = α₀ := le_antisymm (not_lt.mp hgt) hz0
        have hz_cl0 : z ∈ closure (K.1 \ Metric.closedBall x α₀) := by
          rw [← hcl0]; exact ⟨hzK, fun h ↦ not_lt_of_ge hz0 (by rwa [Metric.mem_ball,
            dist_comm] at h)⟩
        obtain ⟨y, ⟨hya, hy1⟩, hyK, hy0⟩ := mem_closure_iff.mp hz_cl0 _
          (hUa.inter Metric.isOpen_ball)
          ⟨hza, Metric.mem_ball.mpr (by rw [dist_comm, hz_eq]; exact hα01)⟩
        rw [Metric.mem_closedBall, not_le, dist_comm] at hy0
        rw [Metric.mem_ball, dist_comm] at hy1; exact ⟨y, hyK, hy0, hy1, hya⟩
    classical
    choose zA hzAK hzA0 hzA1 hzAa using hopen_dense
    have hex_bA : ∀ a (ha : a ∈ Finset.equivBitIndices k), ∃ b : ℕ,
        zA a ha ∈ M.stdBallNum b ∧ M.stdBallFormalIncl b a ∧
        α₀ + (posRatNum b.unpair.2 : ℝ) < dist (M.denseSeq b.unpair.1) x ∧
        dist (M.denseSeq b.unpair.1) x + (posRatNum b.unpair.2 : ℝ) < α₁ := by
      intro a ha; have hza' := Metric.mem_ball.mp (M.stdBallNum_apply a ▸ hzAa a ha)
      set δ := min ((posRatNum a.unpair.2 : ℝ) - dist (zA a ha) (M.denseSeq a.unpair.1))
        (min (dist x (zA a ha) - α₀) (α₁ - dist x (zA a ha)))
      have hδ : 0 < δ := lt_min (sub_pos.mpr hza')
        (lt_min (sub_pos.mpr (hzA0 a ha)) (sub_pos.mpr (hzA1 a ha)))
      obtain ⟨b, hzb, hbrad⟩ := exists_stdBall_near M (zA a ha) (show (0 : ℝ) < δ / 4 by linarith)
      have hzb' := Metric.mem_ball.mp (M.stdBallNum_apply b ▸ hzb)
      have h1 : δ ≤ _ := min_le_left _ _
      have h2 : δ ≤ _ := (min_le_right _ _).trans (min_le_left _ _)
      have h3 : δ ≤ _ := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨b, hzb, ?_, ?_, ?_⟩
      · rw [M.stdBallFormalIncl_def]
        have ht := dist_triangle (M.denseSeq b.unpair.1) (zA a ha) (M.denseSeq a.unpair.1)
        rw [dist_comm (M.denseSeq b.unpair.1) (zA a ha)] at ht; linarith
      · have ht := dist_triangle x (M.denseSeq b.unpair.1) (zA a ha)
        rw [dist_comm x (M.denseSeq b.unpair.1), dist_comm (M.denseSeq b.unpair.1) (zA a ha)] at ht
        linarith
      · have ht := dist_triangle (M.denseSeq b.unpair.1) (zA a ha) x
        rw [dist_comm (M.denseSeq b.unpair.1) (zA a ha), dist_comm (zA a ha) x] at ht; linarith
    choose bA hbAz hbAform hbA0 hbA1 using hex_bA
    have hK_cov : K.1 ⊆ ⋃ b : {b : ℕ // (K.1 ∩ M.stdBallNum b).Nonempty ∧
        (dist (M.denseSeq b.unpair.1) x + (posRatNum b.unpair.2 : ℝ) < α₀ ∨
         α₁ + (posRatNum b.unpair.2 : ℝ) < dist (M.denseSeq b.unpair.1) x ∨
         ∃ a ∈ Finset.equivBitIndices k, M.stdBallFormalIncl b a)}, M.stdBallNum b.1 := by
      intro z hzK; by_cases hlt0 : dist x z < α₀
      · obtain ⟨b, hzb, hbrad⟩ := exists_stdBall_near M z
          (show (0 : ℝ) < (α₀ - dist x z) / 4 by linarith)
        have hzb' := Metric.mem_ball.mp (M.stdBallNum_apply b ▸ hzb); rw [dist_comm] at hzb'
        have ht := dist_triangle (M.denseSeq b.unpair.1) z x; rw [dist_comm z x] at ht
        exact Set.mem_iUnion.mpr ⟨⟨b, ⟨z, hzK, hzb⟩, Or.inl (by linarith)⟩, hzb⟩
      · by_cases hgt1 : α₁ < dist x z
        · obtain ⟨b, hzb, hbrad⟩ := exists_stdBall_near M z
            (show (0 : ℝ) < (dist x z - α₁) / 4 by linarith)
          have hzb' := Metric.mem_ball.mp (M.stdBallNum_apply b ▸ hzb)
          have ht := dist_triangle x (M.denseSeq b.unpair.1) z
          rw [dist_comm x (M.denseSeq b.unpair.1), dist_comm (M.denseSeq b.unpair.1) z] at ht
          exact Set.mem_iUnion.mpr ⟨⟨b, ⟨z, hzK, hzb⟩, Or.inr (Or.inl (by linarith))⟩, hzb⟩
        · obtain ⟨a, ha_mem, hza⟩ := Set.mem_iUnion₂.mp
            (hk_min.1 ⟨hzK, not_lt.mp hlt0, not_lt.mp hgt1⟩)
          rw [M.stdBallNum_apply, Metric.mem_ball] at hza
          obtain ⟨b, hzb, hbrad⟩ := exists_stdBall_near M z
            (show (0 : ℝ) < ((posRatNum a.unpair.2 : ℝ) - dist z (M.denseSeq a.unpair.1)) / 4
              by linarith)
          have hzb' := Metric.mem_ball.mp (M.stdBallNum_apply b ▸ hzb); rw [dist_comm] at hzb'
          have ht := dist_triangle (M.denseSeq b.unpair.1) z (M.denseSeq a.unpair.1)
          exact Set.mem_iUnion.mpr ⟨⟨b, ⟨z, hzK, hzb⟩, Or.inr (Or.inr
            ⟨a, ha_mem, (M.stdBallFormalIncl_def b a).mpr (by linarith)⟩)⟩, hzb⟩
    obtain ⟨S₁, hS₁⟩ := K.2.elim_finite_subcover (fun b : {b : ℕ // _} ↦ M.stdBallNum b.1)
      (fun b ↦ M.stdBallNum.isOpen_apply b.1) hK_cov
    let T : Finset ℕ :=
      S₁.image Subtype.val ∪ (Finset.equivBitIndices k).attach.image fun a ↦ bA a.1 a.2
    let ks := Finset.equivBitIndices.symm T
    have hks_min : IsMinIdealCover M.stdBallNum K.1 ks := by
      rw [isMinIdealCover_def, isIdealCover_def]; refine ⟨fun z hz ↦ ?_, fun b hb ↦ ?_⟩
      · rw [Finset.equivBitIndices.apply_symm_apply]
        obtain ⟨b, hbS, hzb⟩ := Set.mem_iUnion₂.mp (hS₁ hz)
        exact Set.mem_iUnion₂.mpr ⟨b.1, Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨b, hbS, rfl⟩), hzb⟩
      · rw [Finset.equivBitIndices.apply_symm_apply] at hb
        rcases Finset.mem_union.mp hb with hb1 | hb2
        · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb1; exact b.2.1
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb2
          exact ⟨zA a.1 a.2, hzAK a.1 a.2, hbAz a.1 a.2⟩
    obtain ⟨s, hs⟩ := (hp ks).mp hks_min
    have hmargin_T : ∀ b ∈ T, ∃ δ > (0 : ℝ),
        (dist (M.denseSeq b.unpair.1) x + (posRatNum b.unpair.2 : ℝ) + δ < α₀) ∨
        (α₁ + (posRatNum b.unpair.2 : ℝ) + δ < dist (M.denseSeq b.unpair.1) x) ∨
        (∃ a ∈ Finset.equivBitIndices k,
          dist (M.denseSeq b.unpair.1) (M.denseSeq a.unpair.1) + (posRatNum b.unpair.2 : ℝ) + δ <
            (posRatNum a.unpair.2 : ℝ)) := by
      intro b hbT; rcases Finset.mem_union.mp hbT with hb1 | hb2
      · obtain ⟨⟨b', _, hc⟩, _, rfl⟩ := Finset.mem_image.mp hb1
        rcases hc with h1 | h2 | ⟨a, ha, hf⟩
        · exact ⟨(α₀ - (dist (M.denseSeq b'.unpair.1) x + (posRatNum b'.unpair.2 : ℝ))) / 2,
            by linarith, Or.inl (by linarith)⟩
        · exact ⟨(dist (M.denseSeq b'.unpair.1) x - (α₁ + (posRatNum b'.unpair.2 : ℝ))) / 2,
            by linarith, Or.inr (Or.inl (by linarith))⟩
        · rw [M.stdBallFormalIncl_def] at hf
          exact ⟨((posRatNum a.unpair.2 : ℝ) - (dist (M.denseSeq b'.unpair.1)
            (M.denseSeq a.unpair.1) + (posRatNum b'.unpair.2 : ℝ))) / 2, by linarith,
            Or.inr (Or.inr ⟨a, ha, by linarith⟩)⟩
      · obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hb2
        have hf := (M.stdBallFormalIncl_def _ _).mp (hbAform a ha)
        exact ⟨((posRatNum a.unpair.2 : ℝ) - (dist (M.denseSeq (bA a ha).unpair.1)
          (M.denseSeq a.unpair.1) + (posRatNum (bA a ha).unpair.2 : ℝ))) / 2, by linarith,
          Or.inr (Or.inr ⟨a, ha, by linarith⟩)⟩
    have hmargin_A : ∀ a (ha : a ∈ Finset.equivBitIndices k), ∃ δ > (0 : ℝ),
        dist (M.denseSeq (bA a ha).unpair.1) (M.denseSeq a.unpair.1) +
          (posRatNum (bA a ha).unpair.2 : ℝ) + δ < (posRatNum a.unpair.2 : ℝ) ∧
        α₀ + (posRatNum (bA a ha).unpair.2 : ℝ) + δ < dist (M.denseSeq (bA a ha).unpair.1) x ∧
        dist (M.denseSeq (bA a ha).unpair.1) x + (posRatNum (bA a ha).unpair.2 : ℝ) + δ < α₁ := by
      intro a ha; have hf := (M.stdBallFormalIncl_def _ _).mp (hbAform a ha)
      have h0 := hbA0 a ha; have h1 := hbA1 a ha
      set d := min ((posRatNum a.unpair.2 : ℝ) - (dist (M.denseSeq (bA a ha).unpair.1)
          (M.denseSeq a.unpair.1) + (posRatNum (bA a ha).unpair.2 : ℝ)))
        (min (dist (M.denseSeq (bA a ha).unpair.1) x - (α₀ + (posRatNum (bA a ha).unpair.2 : ℝ)))
          (α₁ - (dist (M.denseSeq (bA a ha).unpair.1) x + (posRatNum (bA a ha).unpair.2 : ℝ))))
      have hd : 0 < d := lt_min (sub_pos.mpr hf) (lt_min (sub_pos.mpr h0) (sub_pos.mpr h1))
      have hd1 : d ≤ _ := min_le_left _ _
      have hd2 : d ≤ _ := (min_le_right _ _).trans (min_le_left _ _)
      have hd3 : d ≤ _ := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨d / 2, by linarith, by linarith, by linarith, by linarith⟩
    choose δT hδT_pos hδT_spec using hmargin_T; choose δA hδA_pos hδA_spec using hmargin_A
    obtain ⟨δ₁, hδ₁, hδT_le⟩ := finset_exists_pos_le T δT hδT_pos
    obtain ⟨δ₂, hδ₂, hδA_le⟩ := finset_exists_pos_le (Finset.equivBitIndices k) δA hδA_pos
    set δ := min δ₁ δ₂; have hδ_p : 0 < δ := lt_min hδ₁ hδ₂
    obtain ⟨j, hj⟩ := pow2_lt 4 (show (0 : ℝ) < δ / 2 by linarith)
    obtain ⟨ℓ, hℓ⟩ := pow2_lt 2 (show (0 : ℝ) < δ / 2 by linarith)
    let m := Encodable.encode [k, s, j, ℓ]
    have hm0 : epField 0 m = k := by rw [epField_apply, decList_encode]; rfl
    have hm1 : epField 1 m = s := by rw [epField_apply, decList_encode]; rfl
    have hm2 : epField 2 m = j := by rw [epField_apply, decList_encode]; rfl
    have hm3 : epField 3 m = ℓ := by rw [epField_apply, decList_encode]; rfl
    have hsm : s ≤ m := hm1 ▸ epField_le_self 1 m; have hjm : j ≤ m := hm2 ▸ epField_le_self 2 m
    refine ⟨m, hm0, ?_⟩; dsimp only [annMinCoverOk]
    rw [hm0, hm1, hm2, hm3, getD_prefixWord w (by omega) 0, getD_prefixWord w (by omega) 0,
      getD_prefixWord w (by omega) 0, getD_prefixWord w (by omega) 0, hw0, hw2, hw1, hw3, hs,
      Bool.and_eq_true, allRange_eq_true, allRange_eq_true]
    constructor
    · intro b _; by_cases hb : b ∈ Finset.equivBitIndices ks
      · have hbT : b ∈ T := by rwa [Finset.equivBitIndices.apply_symm_apply] at hb
        have hle := (min_le_left δ₁ δ₂).trans (hδT_le b hbT)
        rcases hδT_spec b hbT with h1 | h2 | ⟨a, ha, h3⟩
        · simp only [annBallIn_of_lt_raw hμ hx (abs_sub_ofNat_le_of_mem_cauchyRepReal ht0 j)
            (c := b) (ℓ := ℓ) (isUpper := true) (fun _ ↦ by linarith) (by simp),
            Bool.or_true, Bool.true_or]
        · simp only [annBallIn_of_lt_raw hμ hx (abs_sub_ofNat_le_of_mem_cauchyRepReal ht1 j)
            (c := b) (ℓ := ℓ) (isUpper := false) (by simp) (fun _ ↦ by linarith),
            Bool.or_true, Bool.true_or]
        · have hany : anyRange (k + 1) (fun a ↦
              decide (a ∈ Finset.equivBitIndices k) && ballInclChkB μ b a ℓ) = true :=
            anyRange_eq_true.mpr ⟨a, mem_equivBitIndices_lt ha, Bool.and_eq_true_iff.mpr
              ⟨decide_eq_true ha, ballInclChkB_of_lt hμ (by linarith)⟩⟩
          simp only [hany, Bool.or_true]
      · simp only [decide_eq_false hb, Bool.not_false, Bool.true_or]
    · intro a _; by_cases ha : a ∈ Finset.equivBitIndices k
      · have hle := (min_le_right δ₁ δ₂).trans (hδA_le a ha); obtain ⟨h1, h2, h3⟩ := hδA_spec a ha
        have hb_mem : bA a ha ∈ Finset.equivBitIndices ks := by
          rw [Finset.equivBitIndices.apply_symm_apply]
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
        have hany : anyRange (ks + 1) (fun b ↦ decide (b ∈ Finset.equivBitIndices ks) &&
            ballInclChkB μ b a ℓ && annBallInChk μ (q j) (t0 j) j b ℓ false &&
            annBallInChk μ (q j) (t1 j) j b ℓ true) = true := by
          rw [anyRange_eq_true]; refine ⟨bA a ha, mem_equivBitIndices_lt hb_mem, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hb_mem, ballInclChkB_of_lt hμ (by linarith)⟩,
            annBallIn_of_lt_raw hμ hx (abs_sub_ofNat_le_of_mem_cauchyRepReal ht0 j)
              (by simp) (fun _ ↦ by linarith)⟩,
            annBallIn_of_lt_raw hμ hx (abs_sub_ofNat_le_of_mem_cauchyRepReal ht1 j)
              (fun _ ↦ by linarith) (by simp)⟩
        simp only [hany, Bool.or_true]
      · simp only [decide_eq_false ha, Bool.not_false, Bool.true_or]
  obtain ⟨k₀, hk₀_min, _⟩ := exists_minCover_code_of_finset M hAc ∅
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
  obtain ⟨m₀, _, hm₀_ok⟩ := hcompl k₀ hk₀_min; let N₀ := 4 * m₀ + 4
  have ⟨a₀, ha₀_fv, ha₀_min⟩ : ∃ a₀, firstValid (prefixWord w N₀) = some a₀ ∧
      IsMinIdealCover M.stdBallNum A a₀ := by
    rcases hfh : firstHit filtPred (prefixWord w N₀, 0) (prefixWord w N₀).length with _ | m₁
    · have h0 := (firstHit_spec filtPred (prefixWord w N₀, 0)
        (prefixWord w N₀).length).1.mp hfh m₀ (by rw [length_prefixWord]; omega)
      dsimp only [filtPred] at h0; rw [length_prefixWord, decide_eq_true (le_refl N₀), hm₀_ok] at h0
      exact absurd h0.symm Bool.false_ne_true
    · obtain ⟨_, ht₁, _⟩ := ((firstHit_spec filtPred (prefixWord w N₀, 0)
        (prefixWord w N₀).length).2 m₁).mp hfh
      simp only [filtPred, length_prefixWord, Bool.and_eq_true, decide_eq_true_eq] at ht₁
      exact ⟨epField 0 m₁, by dsimp only [firstValid]; rw [hfh, Option.map_some],
        hsound ht₁.1 ht₁.2⟩
  let r : ℕ → ℕ := fun m ↦ if annMinCoverOk μ (prefixWord w (4 * m + 4)) m then epField 0 m else a₀
  have hr_mem : r ∈ evalWordMachine (wordMachineOfStep totalStep) w := by
    refine hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun m ↦ ?_
    let N := max (4 * m + 4) N₀; refine ⟨N, ?_⟩; dsimp only [totalStep, r]
    have hNm : 4 * m + 4 ≤ (prefixWord w N).length := by rw [length_prefixWord]; omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hNm h,
      hok_eq (prefixWord_isPrefix_iff.mpr (le_max_left _ _)) (by rw [length_prefixWord]),
      hfv_mono (prefixWord_isPrefix_iff.mpr (le_max_right _ _)) ha₀_fv]
    split_ifs <;> rfl
  refine ⟨r, hr_mem, M.mem_minCoverRep_iff.mpr fun k ↦ ⟨fun hk ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩⟩
  · obtain ⟨m, hm0, hmok⟩ := hcompl k hk
    exact ⟨m, by dsimp only [r]; simp only [hmok, ↓reduceIte, hm0]⟩
  · dsimp only [r] at hm; split_ifs at hm with hok
    · rw [← hm]; exact hsound le_rfl hok
    · rw [← hm]; exact ha₀_min

/-- Given a `M.minCoverRep`-name of a compact set `K`, a `M.cauchyRep`-name of `x`, and a
natural number `n` (`Representation.natRep`), one can computably produce `cauchyRepReal`-names
of bilocated radii `0 < α₀ < α₁ < 2^(-n)` together with a `M.minCoverRep`-name of the closed
annulus intersection `K ∩ {z | α₀ ≤ dist x z ∧ dist x z ≤ α₁}`. -/
theorem exists_computable_bilocated_annulus {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    ∃ H : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable H ∧
      ∀ ⦃p q rn : ℕ → ℕ⦄ ⦃K : CompactSets X⦄ ⦃x : X⦄ ⦃n : ℕ⦄,
        K ∈ M.minCoverRep p → x ∈ M.cauchyRep q → n ∈ Representation.natRep rn →
        ∃ out ∈ H (interleaveSeq (interleaveSeq p q) rn),
          ∃ α₀ α₁ : ℝ, 0 < α₀ ∧ α₀ < α₁ ∧ α₁ < (2 : ℝ) ^ (-(n : ℤ)) ∧
            α₀ ∈ cauchyRepReal (evenSubseq (evenSubseq out)) ∧
            α₁ ∈ cauchyRepReal (oddSubseq (evenSubseq out)) ∧
            (⟨K.1 ∩ {z : X | α₀ ≤ dist x z ∧ dist x z ≤ α₁},
              K.2.inter_right (IsClosed.inter
                (isClosed_le continuous_const (continuous_const.dist continuous_id))
                (isClosed_le (continuous_const.dist continuous_id) continuous_const))⟩ :
              CompactSets X) ∈ M.minCoverRep (oddSubseq out) := by
  obtain ⟨F, hFc, hF⟩ := exists_computable_bilocated_radius_aux M
  obtain ⟨G, hGc, hG⟩ := exists_computable_annulus_minCover_of_biloc M
  let mkBnd : Bool → (ℕ → ℕ) → ℕ → ℕ := fun hi w _ ↦
    let s : ℚ := (2 : ℚ)⁻¹ ^ (oddSubseq w 0)
    if hi then Nat.pair (posRatCode (s / 2)) (posRatCode (7 * s / 8))
    else Nat.pair (posRatCode (s / 8)) (posRatCode (s / 2))
  have hmkBnd_c : ∀ hi : Bool, IsType2Computable (fun w ↦ Part.some (mkBnd hi w)) := fun hi ↦ by
    let out : List ℕ → ℕ → ℕ := fun u _ ↦
      let s : ℚ := (2 : ℚ)⁻¹ ^ (u.getD 1 0)
      if hi then Nat.pair (posRatCode (s / 2)) (posRatCode (7 * s / 8))
      else Nat.pair (posRatCode (s / 8)) (posRatCode (s / 2))
    have hout : Computable₂ out := by
      have hs := computable_rat_pow.comp (cK ((2 : ℚ)⁻¹))
        (comp_getD 0 (c1 : Computable fun p : List ℕ × ℕ ↦ p.1) (cK (1 : ℕ)))
      have h1 := computable_posRatCode.comp (computable_rat_div.comp hs (cK (8 : ℚ)))
      have h2 := computable_posRatCode.comp (computable_rat_div.comp hs (cK (2 : ℚ)))
      have h3 := computable_posRatCode.comp (computable_rat_div.comp
        (computable_rat_mul.comp (cK (7 : ℚ)) hs) (cK (8 : ℚ)))
      cases hi <;> [exact computable₂_mk (computable_natPair.comp h1 h2) fun _ _ ↦ rfl;
        exact computable₂_mk (computable_natPair.comp h2 h3) fun _ _ ↦ rfl]
    refine isType2Computable_of_prefixRead (cK (2 : ℕ)) hout fun w _ ↦ ?_
    dsimp only [mkBnd, out, oddSubseq_apply]; rw [getD_prefixWord w (by omega) 0]
  let F0 : (ℕ → ℕ) →. (ℕ → ℕ) := fun w ↦ F (interleaveSeq (evenSubseq w) (mkBnd false w))
  let F1 : (ℕ → ℕ) →. (ℕ → ℕ) := fun w ↦ F (interleaveSeq (evenSubseq w) (mkBnd true w))
  let T : (ℕ → ℕ) →. (ℕ → ℕ) := fun w ↦
    (F0 w).bind fun t0 ↦ (F1 w).map fun t1 ↦ interleaveSeq t0 t1
  have hTc : IsType2Computable T := t2_pairMap
    (t2_compFn hFc (t2_interleave (t2_e .id) (hmkBnd_c false)))
    (t2_compFn hFc (t2_interleave (t2_e .id) (hmkBnd_c true)))
  let H : (ℕ → ℕ) →. (ℕ → ℕ) := fun w ↦
    (T w).bind fun t01 ↦ (G (interleaveSeq (evenSubseq w) t01)).map fun r ↦ interleaveSeq t01 r
  have hHc : IsType2Computable H := by
    have hG' : IsType2Computable fun w ↦ (T w).bind fun t01 ↦
        G (interleaveSeq (evenSubseq w) t01) :=
      (funext fun w ↦ Part.bind_map _ (T w) G : (fun w ↦ ((T w).map _).bind G) = _) ▸
        hGc.comp (t2_pairMapTotal (t2_e .id) hTc)
    have heq : (fun w ↦ (T w).bind fun t01 ↦ ((T w).bind fun t01' ↦
        G (interleaveSeq (evenSubseq w) t01')).map fun r ↦ interleaveSeq t01 r) = H :=
      funext fun w ↦ Part.ext fun z ↦ by
        simp only [H, Part.mem_bind_iff, Part.mem_map_iff]; constructor
        · rintro ⟨t01, ht01, r, ⟨t01', ht01', hr⟩, rfl⟩
          rw [Part.mem_unique ht01' ht01] at hr; exact ⟨t01, ht01, r, hr, rfl⟩
        · rintro ⟨t01, ht01, r, hr, rfl⟩; exact ⟨t01, ht01, r, ⟨t01, ht01, hr⟩, rfl⟩
    exact heq ▸ t2_pairMap hTc hG'
  refine ⟨H, hHc, fun p q rn K x n hp hx hrn ↦ ?_⟩
  have hrn0 : rn 0 = n := (Representation.mem_natRep_iff.mp hrn).symm
  let w := interleaveSeq (interleaveSeq p q) rn; set s : ℚ := (2 : ℚ)⁻¹ ^ n
  have hs_pos : (0 : ℚ) < s := pow_pos (by norm_num) n
  have hs_le : s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hmk0 : mkBnd false w = fun _ ↦ Nat.pair (posRatCode (s / 8)) (posRatCode (s / 2)) :=
    funext fun _ ↦ by dsimp only [mkBnd, w]; rw [oddSubseq_interleaveSeq, hrn0]; rfl
  have hmk1 : mkBnd true w = fun _ ↦ Nat.pair (posRatCode (s / 2)) (posRatCode (7 * s / 8)) :=
    funext fun _ ↦ by dsimp only [mkBnd, w]; rw [oddSubseq_interleaveSeq, hrn0]; rfl
  obtain ⟨t0, ht0_mem, α₀, hα₀_rep, hα₀_gt, hα₀_lt, _, hcl0⟩ :=
    hF (l₀ := s / 8) (r₀ := s / 2) (by linarith) (by linarith) (by linarith) hp hx
  obtain ⟨t1, ht1_mem, α₁, hα₁_rep, hα₁_gt, hα₁_lt, hcl1, _⟩ :=
    hF (l₀ := s / 2) (r₀ := 7 * s / 8) (by linarith) (by linarith) (by linarith) hp hx
  have hα₀_pos : 0 < α₀ := lt_trans (by exact_mod_cast (show (0 : ℚ) < s / 8 by linarith)) hα₀_gt
  have hα01 : α₀ < α₁ := lt_trans hα₀_lt hα₁_gt
  have hα₁_bnd : α₁ < (2 : ℝ) ^ (-(n : ℤ)) := by
    have h1 : ((7 * s / 8 : ℚ) : ℝ) < (s : ℝ) := by exact_mod_cast (show 7 * s / 8 < s by linarith)
    have h2 : (s : ℝ) = (2 : ℝ) ^ (-(n : ℤ)) := by dsimp only [s]; push_cast; rw [two_zpow_neg]
    linarith
  obtain ⟨r, hr_mem, hr_rep⟩ := hG hα₀_pos hα01 hp hx hα₀_rep hα₁_rep hcl1 hcl0
  refine ⟨interleaveSeq (interleaveSeq t0 t1) r, Part.mem_bind_iff.mpr ⟨interleaveSeq t0 t1,
    mem_pairMap (by simpa [F0, w, hmk0] using ht0_mem) (by simpa [F1, w, hmk1] using ht1_mem),
    (Part.mem_map_iff _).mpr ⟨r, by simpa [w] using hr_mem, rfl⟩⟩, α₀, α₁, hα₀_pos, hα01, hα₁_bnd,
    by simpa only [evenSubseq_interleaveSeq] using hα₀_rep,
    by simpa only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq] using hα₁_rep,
    by simpa only [oddSubseq_interleaveSeq] using hr_rep⟩

end BilocatedAnnulus

end Papers.arxiv_1801_10280
