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
# Ball Hyperspace Maps and Closed-Set Union

This module formalizes closed-set union on `M.rangeDistRep` and open/closed ball computability
maps used in Proposition 5 of Robert Kenny, *"Dugundji systems and a retract
characterization of effective zero-dimensionality"* (`arXiv:1801.10280v5`):

- `isComputableMap_rangeDistRep_union`: binary union on `M.rangeDistRep`.
- `isComputableMap_ball_openSetRep`: `(x, r) ↦ Metric.ball x r` into `openSetRep M.stdBallNum`.
- `isComputableMap_closedBall_closedSetRep`: `(x, r) ↦ Metric.closedBall x r` into
  `closedSetRep M.stdBallNum`.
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
private lemma t2_o {f : (ℕ → ℕ) → ℕ → ℕ} (hf : IsType2Computable (fun p ↦ Part.some (f p))) :
    IsType2Computable (fun p ↦ Part.some (oddSubseq (f p))) := by
  simpa only [Part.bind_some, ← sndStream_eq_oddSubseq] using isType2Computable_sndStream.comp hf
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

private lemma t2_cond_prefix {c : List ℕ → Bool} (hc : Computable c) (req : ℕ)
    {F₁ F₂ : (ℕ → ℕ) →. (ℕ → ℕ)} (h₁ : IsType2Computable F₁) (h₂ : IsType2Computable F₂) :
    IsType2Computable (fun w ↦ if c (prefixWord w req) then F₁ w else F₂ w) := by
  obtain ⟨φ₁, hφ₁c, hφ₁m, rfl⟩ := isType2Computable_iff.mp h₁
  obtain ⟨φ₂, hφ₂c, hφ₂m, rfl⟩ := isType2Computable_iff.mp h₂
  let φ : List ℕ → List ℕ := fun u ↦
    if u.length < req then [] else if c (u.take req) then φ₁ u else φ₂ u
  have hφc : Computable φ := (computable_ite_bool (comp_lt Computable.list_length (cK req)) (cK [])
    (computable_ite_bool (hc.comp (Primrec.list_take.to_comp.comp (cK req) .id))
      hφ₁c hφ₂c)).of_eq fun u ↦ by dsimp only [φ]; by_cases h1 : u.length < req <;> simp [h1]
  have hφm : IsPrefixMonotone φ := isPrefixMonotone_iff.mpr fun u v huv ↦ by
    dsimp only [φ]; by_cases hu : u.length < req
    · simp only [hu, ↓reduceIte]; exact List.nil_prefix
    · have hv : ¬ v.length < req := by have := huv.length_le; omega
      have htake : u.take req = v.take req := by
        rcases huv with ⟨t, rfl⟩; rw [List.take_append_of_le_length (by omega)]
      simp only [hu, hv, htake, ↓reduceIte]; split_ifs
      exacts [isPrefixMonotone_iff.mp hφ₁m huv, isPrefixMonotone_iff.mp hφ₂m huv]
  have heq : (fun w ↦ if c (prefixWord w req) then evalWordMachine φ₁ w else evalWordMachine φ₂ w) =
      evalWordMachine φ := funext fun w ↦ Part.ext fun r ↦ by
    rw [hφm.mem_evalWordMachine_iff_exists_getElem?]
    have htake : ∀ n ≥ req, (prefixWord w n).take req = prefixWord w req := fun n hn ↦ by
      rcases prefixWord_isPrefix_iff (p := w).mpr hn with ⟨t, ht⟩
      rw [← ht, List.take_append_of_le_length (by rw [length_prefixWord])]; simp [length_prefixWord]
    have hbr : ∀ (ψ : List ℕ → List ℕ) (hψm : IsPrefixMonotone ψ),
        (∀ n ≥ req, φ (prefixWord w n) = ψ (prefixWord w n)) →
        (r ∈ evalWordMachine ψ w ↔ ∀ k, ∃ n, (φ (prefixWord w n))[k]? = some (r k)) :=
      fun ψ hψm hfg ↦ by
        rw [hψm.mem_evalWordMachine_iff_exists_getElem?]; refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
        · obtain ⟨n, hn⟩ := h k; refine ⟨max n req, ?_⟩; rw [hfg _ (le_max_right _ _)]
          exact hψm.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_left _ _)) hn
        · obtain ⟨n, hn⟩ := h k
          have hn' := hφm.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_left n req)) hn
          rw [hfg _ (le_max_right _ _)] at hn'; exact ⟨_, hn'⟩
    cases hcw : c (prefixWord w req) <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hbr φ₂ hφ₂m fun n hn ↦ by
        dsimp only [φ]; rw [length_prefixWord, ite_eq_right_iff.mpr (by omega), htake n hn, hcw]
        simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hbr φ₁ hφ₁m fun n hn ↦ by
        dsimp only [φ]; rw [length_prefixWord, ite_eq_right_iff.mpr (by omega), htake n hn, hcw]
        simp only [↓reduceIte]
  exact heq ▸ isType2Computable_iff.mpr ⟨φ, hφc, hφm, rfl⟩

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

private def annBallInChk (μ : ℕ → ℕ → ℚ) (q_j t_j j c ℓ : ℕ) (isUpper : Bool) : Bool :=
  let qt := Denumerable.ofNat ℚ t_j; let d := μ (Nat.pair c.unpair.1 q_j) ℓ
  let rc := posRatNum c.unpair.2
  if isUpper then decide (d + (2 : ℚ)⁻¹ ^ ℓ + rc + 2 * (2 : ℚ)⁻¹ ^ j < qt)
  else decide (qt + rc + 2 * (2 : ℚ)⁻¹ ^ j + (2 : ℚ)⁻¹ ^ ℓ < d)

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
    have hμc := (abs_sub_le_iff.mp (hμ c.unpair.1 (q j) ℓ)).1
    have hα2 := (abs_sub_le_iff.mp hαj).2
    have ht1 := dist_triangle z (M.denseSeq c.unpair.1) x
    have ht2 := dist_triangle (M.denseSeq c.unpair.1) (M.denseSeq (q j)) x; linarith
  · subst hf; dsimp only [annBallInChk] at h
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
    have hq : ((Denumerable.ofNat ℚ t_j + posRatNum c.unpair.2 + 2 * (2 : ℚ)⁻¹ ^ j +
        (2 : ℚ)⁻¹ ^ ℓ : ℚ) : ℝ) < (μ (Nat.pair c.unpair.1 (q j)) ℓ : ℝ) := by exact_mod_cast h
    push_cast at hq; rw [← two_zpow_neg, ← two_zpow_neg] at hq
    rw [M.stdClosedBallNum_def, Metric.mem_closedBall] at hz; rw [Metric.mem_closedBall] at hzx
    have hμc := (abs_sub_le_iff.mp (hμ c.unpair.1 (q j) ℓ)).2
    have hα1 := (abs_sub_le_iff.mp hαj).1
    have ht1 := dist_triangle (M.denseSeq c.unpair.1) z (M.denseSeq (q j))
    have ht2 := dist_triangle z x (M.denseSeq (q j))
    rw [dist_comm (M.denseSeq c.unpair.1) z] at ht1
    rw [dist_comm x (M.denseSeq (q j))] at ht2; linarith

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
    have hα2 := (abs_sub_le_iff.mp hαj).2
    have ht := dist_triangle (M.denseSeq c.unpair.1) (M.denseSeq (q j)) x
    rw [two_zpow_neg] at hxj hα2 hμc
    exact_mod_cast (by push_cast; linarith :
      ((Denumerable.ofNat ℚ t_j + posRatNum c.unpair.2 + 2 * (2 : ℚ)⁻¹ ^ j +
        (2 : ℚ)⁻¹ ^ ℓ : ℚ) : ℝ) < (μ (Nat.pair c.unpair.1 (q j)) ℓ : ℝ))
  · dsimp only [annBallInChk]; simp only [↓reduceIte, decide_eq_true_eq]
    have hlt := h1 rfl; have hμc := (abs_sub_le_iff.mp (hμ c.unpair.1 (q j) ℓ)).2
    have hα1 := (abs_sub_le_iff.mp hαj).1
    have ht := dist_triangle (M.denseSeq c.unpair.1) x (M.denseSeq (q j))
    rw [dist_comm x (M.denseSeq (q j))] at ht; rw [two_zpow_neg] at hxj hα1 hμc
    exact_mod_cast (by push_cast; linarith :
      ((μ (Nat.pair c.unpair.1 (q j)) ℓ + (2 : ℚ)⁻¹ ^ ℓ + posRatNum c.unpair.2 +
        2 * (2 : ℚ)⁻¹ ^ j : ℚ) : ℝ) < (Denumerable.ofNat ℚ t_j : ℝ))

end Helpers

/-! ### Closed-set union on `rangeDistRep` and open/closed ball computability -/

section BallAndUnionMaps

/-- Binary union on `ClosedSets X` is computable with respect to `M.rangeDistRep`. -/
theorem isComputableMap_rangeDistRep_union {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    IsComputableMap (M.rangeDistRep.prod M.rangeDistRep) M.rangeDistRep
      (PFun.lift fun AB : ClosedSets X × ClosedSets X ↦
        (⟨AB.1.1 ∪ AB.2.1, AB.1.2.union AB.2.2⟩ : ClosedSets X)) := by
  obtain ⟨u, hu_comp, hu_eq⟩ := exists_utm_eta
  let rUnion : (ℕ → ℕ) → ℕ → ℕ := fun w idx ↦
    let rA := evenSubseq (evenSubseq w); let rB := evenSubseq (oddSubseq w)
    if decide (rA 0 = 0) then if decide (rB 0 = 0) then 0 else rB idx
    else if decide (rB 0 = 0) then rA idx
    else if idx.unpair.1.bodd then unpairSeq rB idx.unpair.1.div2 idx.unpair.2
      else unpairSeq rA idx.unpair.1.div2 idx.unpair.2
  have hrUnion_comp : IsType2Computable (fun w ↦ Part.some (rUnion w)) := by
    let req : ℕ → ℕ := fun idx ↦
      max 4 (max (4 * idx + 4) (4 * Nat.pair idx.unpair.1.div2 idx.unpair.2 + 4))
    let out : List ℕ → ℕ → ℕ := fun u idx ↦
      if decide (u.getD 0 0 = 0) then
        if decide (u.getD 1 0 = 0) then 0 else u.getD (4 * idx + 1) 0
      else if decide (u.getD 1 0 = 0) then u.getD (4 * idx) 0
      else if idx.unpair.1.bodd then u.getD (4 * Nat.pair idx.unpair.1.div2 idx.unpair.2 + 1) 0
        else u.getD (4 * Nat.pair idx.unpair.1.div2 idx.unpair.2) 0
    have hreq : Computable req := Primrec.nat_max.to_comp.comp (cK (4 : ℕ))
      (Primrec.nat_max.to_comp.comp (comp_add (comp_mul (cK (4 : ℕ)) .id) (cK (4 : ℕ)))
        (comp_add (comp_mul (cK (4 : ℕ)) (computable_natPair.comp
          (Primrec.nat_div2.to_comp.comp computable_unpair1) computable_unpair2)) (cK (4 : ℕ))))
    have hout : Computable₂ out := by
      have hi := computable_unpair1.comp (c2 : Computable fun p : List ℕ × ℕ ↦ p.2)
      have hp := computable_natPair.comp (Primrec.nat_div2.to_comp.comp hi)
        (computable_unpair2.comp c2)
      have hboth := computable_ite_bool (Primrec.nat_bodd.to_comp.comp hi)
        (comp_getD 0 c1 (comp_add (comp_mul (cK (4 : ℕ)) hp) (cK (1 : ℕ))))
        (comp_getD 0 c1 (comp_mul (cK (4 : ℕ)) hp))
      exact computable₂_mk (computable_ite_bool (comp_eq (comp_getD 0 c1 (cK (0 : ℕ))) (cK (0 : ℕ)))
        (computable_ite_bool (comp_eq (comp_getD 0 c1 (cK (1 : ℕ))) (cK (0 : ℕ))) (cK (0 : ℕ))
          (comp_getD 0 c1 (comp_add (comp_mul (cK (4 : ℕ)) c2) (cK (1 : ℕ)))))
        (computable_ite_bool (comp_eq (comp_getD 0 c1 (cK (1 : ℕ))) (cK (0 : ℕ)))
          (comp_getD 0 c1 (comp_mul (cK (4 : ℕ)) c2)) hboth)) fun _ _ ↦ rfl
    refine isType2Computable_of_prefixRead hreq hout fun w idx ↦ ?_
    have h0 : (prefixWord w (req idx)).getD 0 0 = evenSubseq (evenSubseq w) 0 := by
      rw [getD_prefixWord w (lt_of_lt_of_le (by omega) (le_max_left _ _)) 0]; rfl
    have h1 : (prefixWord w (req idx)).getD 1 0 = evenSubseq (oddSubseq w) 0 := by
      rw [getD_prefixWord w (lt_of_lt_of_le (by omega) (le_max_left _ _)) 0]; rfl
    have h4i : (prefixWord w (req idx)).getD (4 * idx) 0 = evenSubseq (evenSubseq w) idx := by
      rw [getD_prefixWord w (lt_of_lt_of_le (by omega) ((le_max_left _ _).trans (le_max_right _ _)))
        0]; simp [evenSubseq_apply]; ring_nf
    have h4i1 : (prefixWord w (req idx)).getD (4 * idx + 1) 0 = evenSubseq (oddSubseq w) idx := by
      rw [getD_prefixWord w (lt_of_lt_of_le (by omega) ((le_max_left _ _).trans (le_max_right _ _)))
        0]; simp [evenSubseq_apply, oddSubseq_apply]; ring_nf
    have h4p : (prefixWord w (req idx)).getD (4 * Nat.pair idx.unpair.1.div2 idx.unpair.2) 0 =
        unpairSeq (evenSubseq (evenSubseq w)) idx.unpair.1.div2 idx.unpair.2 := by
      rw [getD_prefixWord w (lt_of_lt_of_le (by omega)
        ((le_max_right _ _).trans (le_max_right _ _))) 0]
      simp only [evenSubseq_apply, unpairSeq_apply]; ring_nf
    have h4p1 : (prefixWord w (req idx)).getD (4 * Nat.pair idx.unpair.1.div2 idx.unpair.2 + 1) 0 =
        unpairSeq (evenSubseq (oddSubseq w)) idx.unpair.1.div2 idx.unpair.2 := by
      rw [getD_prefixWord w (lt_of_lt_of_le (by omega)
        ((le_max_right _ _).trans (le_max_right _ _))) 0]
      simp only [evenSubseq_apply, oddSubseq_apply, unpairSeq_apply]; ring_nf
    dsimp only [rUnion, out]; rw [h0, h1, h4i, h4i1, h4p, h4p1]
  let fA : (ℕ → ℕ) →. (ℕ → ℕ) := fun wv ↦
    u.1 (interleaveSeq (oddSubseq (evenSubseq (evenSubseq wv))) (oddSubseq wv))
  let fB : (ℕ → ℕ) →. (ℕ → ℕ) := fun wv ↦
    u.1 (interleaveSeq (oddSubseq (oddSubseq (evenSubseq wv))) (oddSubseq wv))
  have hfA_c : IsType2Computable fA :=
    t2_compFn hu_comp (t2_interleave (t2_o (t2_e (t2_e .id))) (t2_o .id))
  have hfB_c : IsType2Computable fB :=
    t2_compFn hu_comp (t2_interleave (t2_o (t2_o (t2_e .id))) (t2_o .id))
  let combFn : (ℕ → ℕ) → ℕ → ℕ := fun sab m ↦
    let a := evenSubseq sab m.unpair.1; let b := oddSubseq sab m.unpair.2
    if decide (1 ≤ a) && decide (a = b) then a else 0
  have hcomb_c : IsType2Computable (fun sab ↦ Part.some (combFn sab)) := by
    let req : ℕ → ℕ := fun m ↦ max (2 * m.unpair.1 + 1) (2 * m.unpair.2 + 2)
    let out : List ℕ → ℕ → ℕ := fun u m ↦
      let a := u.getD (2 * m.unpair.1) 0; let b := u.getD (2 * m.unpair.2 + 1) 0
      if decide (1 ≤ a) && decide (a = b) then a else 0
    have hreq : Computable req := Primrec.nat_max.to_comp.comp
      (comp_add (comp_mul (cK (2 : ℕ)) computable_unpair1) (cK (1 : ℕ)))
      (comp_add (comp_mul (cK (2 : ℕ)) computable_unpair2) (cK (2 : ℕ)))
    have hout : Computable₂ out := by
      have ha := comp_getD 0 (c1 : Computable fun p : List ℕ × ℕ ↦ p.1)
        (comp_mul (cK (2 : ℕ)) (computable_unpair1.comp c2))
      have hb := comp_getD 0 (c1 : Computable fun p : List ℕ × ℕ ↦ p.1)
        (comp_add (comp_mul (cK (2 : ℕ)) (computable_unpair2.comp c2)) (cK (1 : ℕ)))
      exact computable₂_mk (computable_ite_bool
        (comp_and (comp_le (cK (1 : ℕ)) ha) (comp_eq ha hb)) ha (cK (0 : ℕ))) fun _ _ ↦ rfl
    refine isType2Computable_of_prefixRead hreq hout fun sab m ↦ ?_
    dsimp only [combFn, out, req, evenSubseq_apply, oddSubseq_apply]
    rw [getD_prefixWord sab (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) 0,
      getD_prefixWord sab (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) 0]
  let dFun : (ℕ → ℕ) →. (ℕ → ℕ) := fun wv ↦
    if decide ((prefixWord wv 4).getD 0 0 = 0) then
      if decide ((prefixWord wv 4).getD 2 0 = 0) then fA wv else fB wv
    else if decide ((prefixWord wv 4).getD 2 0 = 0) then fA wv
    else ((fA wv).bind fun q₁ ↦ (fB wv).map fun q₂ ↦ interleaveSeq q₁ q₂).bind
      fun sab ↦ Part.some (combFn sab)
  have hdFun_comp : IsType2Computable dFun :=
    t2_cond_prefix (comp_eq (comp_getD 0 .id (cK (0 : ℕ))) (cK (0 : ℕ))) 4
      (t2_cond_prefix (comp_eq (comp_getD 0 .id (cK (2 : ℕ))) (cK (0 : ℕ))) 4 hfA_c hfB_c)
      (t2_cond_prefix (comp_eq (comp_getD 0 .id (cK (2 : ℕ))) (cK (0 : ℕ))) 4 hfA_c
        (hcomb_c.comp (t2_pairMap hfA_c hfB_c)))
  obtain ⟨Sd, hSdc, hSd⟩ := exists_smn_eta
    ⟨_, isBaireContGDelta_iff_isType2Continuous.mpr hdFun_comp.isType2Continuous⟩ hdFun_comp
  refine isComputableMap_iff.mpr ⟨_, t2_pairMapTotal hrUnion_comp hSdc,
    isRealizer_lift_iff.mpr fun w AB hw ↦ ?_⟩
  obtain ⟨hAw, hBw⟩ := Representation.mem_prod_iff.mp hw
  obtain ⟨hrA, hdA⟩ := M.mem_rangeDistRep_iff.mp hAw
  obtain ⟨hrB, hdB⟩ := M.mem_rangeDistRep_iff.mp hBw
  have hrA' := ((M.isRangeName_def _ _).mp (M.mem_rangeRep_iff.mp hrA)).2
  have hrB' := ((M.isRangeName_def _ _).mp (M.mem_rangeRep_iff.mp hrB)).2
  have hzero_iff : ∀ {S : Set X} {r : ℕ → ℕ},
      ((S = ∅ ∧ ∀ i, unpairSeq r i = fun _ ↦ 0) ∨
        (S.Nonempty ∧ (∀ i, (∀ k, 1 ≤ unpairSeq r i k) ∧
            ∃ y ∈ S, y ∈ M.cauchyRep (decStream (unpairSeq r i))) ∧
          ∀ y ∈ S, ∀ U, IsOpen U → y ∈ U →
            ∃ i z, z ∈ S ∧ z ∈ M.cauchyRep (decStream (unpairSeq r i)) ∧ z ∈ U)) →
      (r 0 = 0 ↔ S = ∅) := by
    intro S r hr; have hp00 : Nat.pair 0 0 = 0 := rfl
    rcases hr with ⟨he, h0⟩ | ⟨hne, hall, _⟩
    · exact ⟨fun _ ↦ he, fun _ ↦ by
        have := congrFun (h0 0) 0; simpa only [unpairSeq_apply, hp00] using this⟩
    · have h1 : 1 ≤ r 0 := by
        have := (hall 0).1 0; simpa only [unpairSeq_apply, hp00] using this
      exact ⟨fun h ↦ by omega, fun h ↦ absurd (h ▸ hne) Set.not_nonempty_empty⟩
  have hA0 := hzero_iff hrA'; have hB0 := hzero_iff hrB'
  refine ⟨interleaveSeq (rUnion w) (Sd w), (Part.mem_map_iff _).mpr ⟨Sd w, Part.mem_some _, rfl⟩,
    M.mem_rangeDistRep_iff.mpr ?_⟩
  simp only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
  refine ⟨M.mem_rangeRep_iff.mpr ((M.isRangeName_def _ _).mpr ⟨AB.1.2.union AB.2.2, ?_⟩),
    M.mem_distGreaterRep_iff.mpr (isRealizer_lift_iff.mpr fun v x hx ↦ ?_)⟩
  · by_cases hAe : AB.1.1 = ∅ <;> by_cases hBe : AB.2.1 = ∅
    · have hr0A := hA0.mpr hAe; have hr0B := hB0.mpr hBe
      exact Or.inl ⟨by simp [hAe, hBe], fun i ↦ funext fun k ↦ by
        simp only [unpairSeq_apply, rUnion, hr0A, hr0B, decide_true, ↓reduceIte]⟩
    · have hr0A := hA0.mpr hAe; have hr0B : evenSubseq (oddSubseq w) 0 ≠ 0 := mt hB0.mp hBe
      rcases hrB' with ⟨hBe', _⟩ | ⟨hBne, hall, hdense⟩; · exact absurd hBe' hBe
      have hreq : rUnion w = evenSubseq (oddSubseq w) := funext fun idx ↦ by
        simp only [rUnion, hr0A, hr0B, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hreq]; exact Or.inr ⟨hBne.mono Set.subset_union_right,
        fun i ↦ ⟨(hall i).1, (let ⟨y, hyB, hyc⟩ := (hall i).2; ⟨y, Or.inr hyB, hyc⟩)⟩,
        fun y hy U hU hyU ↦ hy.elim (fun hyA ↦ absurd (hAe ▸ hyA) (Set.notMem_empty y))
          fun hyB ↦ (let ⟨i, z, hzB, hzc, hzU⟩ := hdense y hyB U hU hyU
            ⟨i, z, Or.inr hzB, hzc, hzU⟩)⟩
    · have hr0A : evenSubseq (evenSubseq w) 0 ≠ 0 := mt hA0.mp hAe; have hr0B := hB0.mpr hBe
      rcases hrA' with ⟨hAe', _⟩ | ⟨hAne, hall, hdense⟩; · exact absurd hAe' hAe
      have hreq : rUnion w = evenSubseq (evenSubseq w) := funext fun idx ↦ by
        simp only [rUnion, hr0A, hr0B, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hreq]; exact Or.inr ⟨hAne.mono Set.subset_union_left,
        fun i ↦ ⟨(hall i).1, (let ⟨y, hyA, hyc⟩ := (hall i).2; ⟨y, Or.inl hyA, hyc⟩)⟩,
        fun y hy U hU hyU ↦ hy.elim
          (fun hyA ↦ (let ⟨i, z, hzA, hzc, hzU⟩ := hdense y hyA U hU hyU
            ⟨i, z, Or.inl hzA, hzc, hzU⟩))
          fun hyB ↦ absurd (hBe ▸ hyB) (Set.notMem_empty y)⟩
    · have hr0A : evenSubseq (evenSubseq w) 0 ≠ 0 := mt hA0.mp hAe
      have hr0B : evenSubseq (oddSubseq w) 0 ≠ 0 := mt hB0.mp hBe
      rcases hrA' with ⟨hAe', _⟩ | ⟨hAne, hallA, hdenseA⟩; · exact absurd hAe' hAe
      rcases hrB' with ⟨hBe', _⟩ | ⟨hBne, hallB, hdenseB⟩; · exact absurd hBe' hBe
      have hunp : ∀ i k, unpairSeq (rUnion w) i k =
          if i.bodd then unpairSeq (evenSubseq (oddSubseq w)) i.div2 k
          else unpairSeq (evenSubseq (evenSubseq w)) i.div2 k := fun i k ↦ by
        simp only [unpairSeq_apply, rUnion, Nat.unpair_pair, hr0A, hr0B, decide_false,
          Bool.false_eq_true, ↓reduceIte]
      refine Or.inr ⟨hAne.mono Set.subset_union_left, fun i ↦ ?_, fun y hy U hU hyU ↦ ?_⟩
      · refine ⟨fun k ↦ by rw [hunp]; split_ifs; exacts [(hallB _).1 k, (hallA _).1 k], ?_⟩
        cases hbi : i.bodd
        · have hdec : decStream (unpairSeq (rUnion w) i) =
              decStream (unpairSeq (evenSubseq (evenSubseq w)) i.div2) := funext fun k ↦ by
            simp only [decStream_apply, hunp, hbi, Bool.false_eq_true, ↓reduceIte]
          rw [hdec]; obtain ⟨y, hyA, hyc⟩ := (hallA _).2; exact ⟨y, Or.inl hyA, hyc⟩
        · have hdec : decStream (unpairSeq (rUnion w) i) =
              decStream (unpairSeq (evenSubseq (oddSubseq w)) i.div2) := funext fun k ↦ by
            simp only [decStream_apply, hunp, hbi, ↓reduceIte]
          rw [hdec]; obtain ⟨y, hyB, hyc⟩ := (hallB _).2; exact ⟨y, Or.inr hyB, hyc⟩
      · rcases hy with hyA | hyB
        · obtain ⟨i, z, hzA, hzc, hzU⟩ := hdenseA y hyA U hU hyU
          refine ⟨2 * i, z, Or.inl hzA, ?_, hzU⟩
          have hdec : decStream (unpairSeq (rUnion w) (2 * i)) =
              decStream (unpairSeq (evenSubseq (evenSubseq w)) i) := funext fun k ↦ by
            simp only [decStream_apply, hunp, Nat.bodd_mul, Nat.bodd_two, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, Nat.div2_val]; congr 2; omega
          rwa [hdec]
        · obtain ⟨i, z, hzB, hzc, hzU⟩ := hdenseB y hyB U hU hyU
          refine ⟨2 * i + 1, z, Or.inr hzB, ?_, hzU⟩
          have hdec : decStream (unpairSeq (rUnion w) (2 * i + 1)) =
              decStream (unpairSeq (evenSubseq (oddSubseq w)) i) := funext fun k ↦ by
            have hb : (2 * i + 1).bodd = true := by rw [Nat.bodd_add, Nat.bodd_mul]; rfl
            have hd : (2 * i + 1).div2 = i := by rw [Nat.div2_val]; omega
            simp only [decStream_apply, hunp, hb, hd, ↓reduceIte]
          rwa [hdec]
  · obtain ⟨sA, hsA_mem, hsA_er⟩ := isRealizer_lift_iff.mp (M.mem_distGreaterRep_iff.mp hdA) hx
    obtain ⟨sB, hsB_mem, hsB_er⟩ := isRealizer_lift_iff.mp (M.mem_distGreaterRep_iff.mp hdB) hx
    rw [← hu_eq] at hsA_mem hsB_mem
    have hp0 : (prefixWord (interleaveSeq w v) 4).getD 0 0 = evenSubseq (evenSubseq w) 0 := by
      rw [getD_prefixWord _ (by omega) 0]; rfl
    have hp2 : (prefixWord (interleaveSeq w v) 4).getD 2 0 = evenSubseq (oddSubseq w) 0 := by
      rw [getD_prefixWord _ (by omega) 0]; rfl
    have hfA_eq : fA (interleaveSeq w v) = u.1 (interleaveSeq (oddSubseq (evenSubseq w)) v) := by
      dsimp only [fA]; simp only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
    have hfB_eq : fB (interleaveSeq w v) = u.1 (interleaveSeq (oddSubseq (oddSubseq w)) v) := by
      dsimp only [fB]; simp only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
    by_cases hAe : AB.1.1 = ∅ <;> by_cases hBe : AB.2.1 = ∅
    · have hr0A := hA0.mpr hAe; have hr0B := hB0.mpr hBe
      have heq : (eta (Sd w)).1 v = fA (interleaveSeq w v) := by
        rw [hSd w v]; dsimp only [dFun]; simp only [hp0, hp2, hr0A, hr0B, decide_true, ↓reduceIte]
      exact ⟨sA, heq ▸ hfA_eq.symm ▸ hsA_mem, by simpa [hAe, hBe] using hsA_er⟩
    · have hr0A := hA0.mpr hAe; have hr0B : evenSubseq (oddSubseq w) 0 ≠ 0 := mt hB0.mp hBe
      have heq : (eta (Sd w)).1 v = fB (interleaveSeq w v) := by
        rw [hSd w v]; dsimp only [dFun]
        simp only [hp0, hp2, hr0A, hr0B, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨sB, heq ▸ hfB_eq.symm ▸ hsB_mem, by simpa [hAe] using hsB_er⟩
    · have hr0A : evenSubseq (evenSubseq w) 0 ≠ 0 := mt hA0.mp hAe; have hr0B := hB0.mpr hBe
      have heq : (eta (Sd w)).1 v = fA (interleaveSeq w v) := by
        rw [hSd w v]; dsimp only [dFun]
        simp only [hp0, hp2, hr0A, hr0B, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨sA, heq ▸ hfA_eq.symm ▸ hsA_mem, by simpa [hBe] using hsA_er⟩
    · have hr0A : evenSubseq (evenSubseq w) 0 ≠ 0 := mt hA0.mp hAe
      have hr0B : evenSubseq (oddSubseq w) 0 ≠ 0 := mt hB0.mp hBe
      have hAne : AB.1.1.Nonempty := Set.nonempty_iff_ne_empty.mpr hAe
      have hBne : AB.2.1.Nonempty := Set.nonempty_iff_ne_empty.mpr hBe
      have hs_mem : combFn (interleaveSeq sA sB) ∈ (eta (Sd w)).1 v := by
        rw [hSd w v]; dsimp only [dFun]; simp only [hp0, hp2, hr0A, hr0B, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        exact Part.mem_bind_iff.mpr ⟨interleaveSeq sA sB,
          mem_pairMap (hfA_eq.symm ▸ hsA_mem) (hfB_eq.symm ▸ hsB_mem), Part.mem_some _⟩
      refine ⟨combFn (interleaveSeq sA sB), hs_mem, mem_erealLowerRep_iff.mpr fun n ↦ ?_⟩
      have hlt_union : ((Denumerable.ofNat ℚ n : ℝ) : EReal) <
          setDistEReal (AB.1.1 ∪ AB.2.1) x ↔
          ((Denumerable.ofNat ℚ n : ℝ) : EReal) < setDistEReal AB.1.1 x ∧
          ((Denumerable.ofNat ℚ n : ℝ) : EReal) < setDistEReal AB.2.1 x := by
        rw [setDistEReal_of_nonempty (hAne.mono Set.subset_union_left),
          setDistEReal_of_nonempty hAne, setDistEReal_of_nonempty hBne]
        simp only [EReal.coe_lt_coe_iff]
        refine ⟨fun h ↦ ⟨lt_of_lt_of_le h (Metric.infDist_le_infDist_of_subset
            Set.subset_union_left hAne), lt_of_lt_of_le h (Metric.infDist_le_infDist_of_subset
            Set.subset_union_right hBne)⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
        by_contra hle; push Not at hle
        obtain ⟨z, hzAB, hzd⟩ := (Metric.infDist_lt_iff (hAne.mono Set.subset_union_left)).mp
          (lt_of_le_of_lt hle (lt_min ha hb))
        rcases hzAB with hzA | hzB
        · exact not_lt_of_ge (Metric.infDist_le_dist_of_mem hzA) (hzd.trans_le (min_le_left _ _))
        · exact not_lt_of_ge (Metric.infDist_le_dist_of_mem hzB) (hzd.trans_le (min_le_right _ _))
      rw [hlt_union, mem_erealLowerRep_iff.mp hsA_er n, mem_erealLowerRep_iff.mp hsB_er n]
      constructor
      · rintro ⟨⟨i, hi_ge, hi_eq⟩, ⟨j, hj_ge, hj_eq⟩⟩
        have hab : sA i = sB j := by omega
        have hval : combFn (interleaveSeq sA sB) (Nat.pair i j) = sA i := by
          dsimp only [combFn]; simp only [Nat.unpair_pair, evenSubseq_interleaveSeq,
            oddSubseq_interleaveSeq, decide_eq_true hi_ge, decide_eq_true hab, Bool.and_self,
            ↓reduceIte]
        exact ⟨Nat.pair i j, hval ▸ hi_ge, hval ▸ hi_eq⟩
      · rintro ⟨m, hm_ge, hm_eq⟩; dsimp only [combFn] at hm_ge hm_eq
        simp only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq] at hm_ge hm_eq
        split_ifs at hm_ge hm_eq with hok
        · obtain ⟨h1, hab⟩ := Bool.and_eq_true_iff.mp hok
          have hab' : sA m.unpair.1 = sB m.unpair.2 := of_decide_eq_true hab
          exact ⟨⟨m.unpair.1, of_decide_eq_true h1, hm_eq⟩,
            ⟨m.unpair.2, hab' ▸ of_decide_eq_true h1, hab' ▸ hm_eq⟩⟩
        · omega

private lemma exists_ballOpen_realizer {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (isUpper : Bool) :
    ∃ F : (ℕ → ℕ) → ℕ → ℕ, IsType2Computable (fun w ↦ Part.some (F w)) ∧
      ∀ ⦃w : ℕ → ℕ⦄ ⦃x : X⦄ ⦃r : ℝ⦄, x ∈ M.cauchyRep (evenSubseq w) →
        r ∈ cauchyRepReal (oddSubseq w) →
        openSetOfName M.stdBallNum (F w) =
          if isUpper then Metric.ball x r else (Metric.closedBall x r)ᶜ := by
  obtain ⟨μ, hμ_c, hμ⟩ := ex_distApprox M
  let F : (ℕ → ℕ) → ℕ → ℕ := fun w m ↦
    let c := m.unpair.1; let j := m.unpair.2.unpair.1; let ℓ := m.unpair.2.unpair.2
    if annBallInChk μ (evenSubseq w j) (oddSubseq w j) j c ℓ isUpper then c + 1 else 0
  have hF_comp : IsType2Computable (fun w ↦ Part.some (F w)) := by
    let req : ℕ → ℕ := fun m ↦ 2 * m.unpair.2.unpair.1 + 2
    let out : List ℕ → ℕ → ℕ := fun u m ↦
      let c := m.unpair.1; let j := m.unpair.2.unpair.1; let ℓ := m.unpair.2.unpair.2
      if annBallInChk μ (u.getD (2 * j) 0) (u.getD (2 * j + 1) 0) j c ℓ isUpper then c + 1 else 0
    have hreq : Computable req := comp_add (comp_mul (cK (2 : ℕ)) computable_unpair21) (cK (2 : ℕ))
    have hout : Computable₂ out := by
      have hc := computable_unpair1.comp (c2 : Computable fun p : List ℕ × ℕ ↦ p.2)
      have hj := computable_unpair21.comp (c2 : Computable fun p : List ℕ × ℕ ↦ p.2)
      have hℓ := computable_unpair22.comp (c2 : Computable fun p : List ℕ × ℕ ↦ p.2)
      exact computable₂_mk (computable_ite_bool ((comp_annBallInChk hμ_c).comp
        ((((comp_getD 0 c1 (comp_mul (cK (2 : ℕ)) hj)).pair
          (comp_getD 0 c1 (comp_add (comp_mul (cK (2 : ℕ)) hj) (cK (1 : ℕ))))).pair
          (hj.pair hc)).pair (hℓ.pair (cK isUpper))))
        (Primrec.succ.to_comp.comp hc) (cK (0 : ℕ))) fun _ _ ↦ rfl
    refine isType2Computable_of_prefixRead hreq hout fun w m ↦ ?_
    dsimp only [F, out, req, evenSubseq_apply, oddSubseq_apply]
    rw [getD_prefixWord w (by omega) 0, getD_prefixWord w (by omega) 0]; rfl
  refine ⟨F, hF_comp, fun w x r hx hr ↦ Set.ext fun z ↦ ?_⟩
  rw [mem_openSetOfName_iff]; constructor
  · rintro ⟨m, hge, hzm⟩; dsimp only [F] at hge hzm; split_ifs at hge hzm with hok
    · rw [Nat.add_sub_cancel] at hzm
      have hzm_cl := stdBall_sub_cl M hzm
      have hs := annBallIn_sound_raw hμ hx (abs_sub_ofNat_le_of_mem_cauchyRepReal hr _) hok
      cases isUpper <;> [simpa using hs.2 rfl hzm_cl; simpa using hs.1 rfl hzm_cl]
    · omega
  · intro hz; cases isUpper
    · have hrz : r < dist z x := by simpa [Metric.mem_closedBall] using hz
      obtain ⟨c, hzc, hcrad⟩ := exists_stdBall_near M z (show (0 : ℝ) < (dist z x - r) / 4 by
        linarith)
      obtain ⟨j, hj⟩ := pow2_lt 4 (show (0 : ℝ) < (dist z x - r) / 4 by linarith)
      obtain ⟨ℓ, hℓ⟩ := pow2_lt 2 (show (0 : ℝ) < (dist z x - r) / 4 by linarith)
      have hchk : annBallInChk μ (evenSubseq w j) (oddSubseq w j) j c ℓ false = true :=
        annBallIn_of_lt_raw hμ hx (abs_sub_ofNat_le_of_mem_cauchyRepReal hr j) (by simp) fun _ ↦ by
          have hzc' := hzc; rw [M.stdBallNum_apply, Metric.mem_ball] at hzc'
          have ht := dist_triangle z (M.denseSeq c.unpair.1) x; linarith
      refine ⟨Nat.pair c (Nat.pair j ℓ), ?_, ?_⟩
      · dsimp only [F]; simp only [Nat.unpair_pair, hchk, ↓reduceIte]; omega
      · dsimp only [F]; simp only [Nat.unpair_pair, hchk, ↓reduceIte, Nat.add_sub_cancel]; exact hzc
    · have hzx : dist z x < r := by simpa [Metric.mem_ball] using hz
      obtain ⟨c, hzc, hcrad⟩ := exists_stdBall_near M z (show (0 : ℝ) < (r - dist z x) / 4 by
        linarith)
      obtain ⟨j, hj⟩ := pow2_lt 4 (show (0 : ℝ) < (r - dist z x) / 4 by linarith)
      obtain ⟨ℓ, hℓ⟩ := pow2_lt 2 (show (0 : ℝ) < (r - dist z x) / 4 by linarith)
      have hchk : annBallInChk μ (evenSubseq w j) (oddSubseq w j) j c ℓ true = true :=
        annBallIn_of_lt_raw hμ hx (abs_sub_ofNat_le_of_mem_cauchyRepReal hr j) (fun _ ↦ by
          have hzc' := hzc; rw [M.stdBallNum_apply, Metric.mem_ball, dist_comm] at hzc'
          have ht := dist_triangle (M.denseSeq c.unpair.1) z x; linarith) (by simp)
      refine ⟨Nat.pair c (Nat.pair j ℓ), ?_, ?_⟩
      · dsimp only [F]; simp only [Nat.unpair_pair, hchk, ↓reduceIte]; omega
      · dsimp only [F]; simp only [Nat.unpair_pair, hchk, ↓reduceIte, Nat.add_sub_cancel]; exact hzc

/-- The open-ball map `(x, r) ↦ Metric.ball x r` is computable into `openSetRep M.stdBallNum`. -/
theorem isComputableMap_ball_openSetRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    IsComputableMap (M.cauchyRep.prod cauchyRepReal) (openSetRep M.stdBallNum)
      (PFun.lift fun xr : X × ℝ ↦ (⟨Metric.ball xr.1 xr.2, Metric.isOpen_ball⟩ : OpenSets X)) := by
  obtain ⟨F, hFc, hF⟩ := exists_ballOpen_realizer M true
  refine isComputableMap_iff.mpr ⟨_, hFc, isRealizer_lift_iff.mpr fun w xr hxr ↦ ?_⟩
  obtain ⟨hx, hr⟩ := Representation.mem_prod_iff.mp hxr
  exact ⟨F w, Part.mem_some _, mem_openSetRep_iff.mpr (by simpa using (hF hx hr).symm)⟩

/-- The closed-ball map `(x, r) ↦ Metric.closedBall x r` is computable into
`closedSetRep M.stdBallNum`. -/
theorem isComputableMap_closedBall_closedSetRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    IsComputableMap (M.cauchyRep.prod cauchyRepReal) (closedSetRep M.stdBallNum)
      (PFun.lift fun xr : X × ℝ ↦
        (⟨Metric.closedBall xr.1 xr.2, Metric.isClosed_closedBall⟩ : ClosedSets X)) := by
  obtain ⟨F, hFc, hF⟩ := exists_ballOpen_realizer M false
  refine isComputableMap_iff.mpr ⟨_, hFc, isRealizer_lift_iff.mpr fun w xr hxr ↦ ?_⟩
  obtain ⟨hx, hr⟩ := Representation.mem_prod_iff.mp hxr
  refine ⟨F w, Part.mem_some _, mem_closedSetRep_iff.mpr ?_⟩
  change Metric.closedBall xr.1 xr.2 = (openSetOfName M.stdBallNum (F w))ᶜ; rw [hF hx hr]; simp

end BallAndUnionMaps

end Papers.arxiv_1801_10280
