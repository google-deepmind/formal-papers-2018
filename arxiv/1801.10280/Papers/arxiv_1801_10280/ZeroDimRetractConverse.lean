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

public import Papers.arxiv_1801_10280.ZeroDimRetracts
public import Papers.arxiv_1801_10280.ZeroDimSubsetsEquiv

import Papers.arxiv_1801_10280.BallHyperspaceMaps
import Papers.arxiv_1801_10280.BasisReducibility
import Papers.arxiv_1801_10280.BilocatedAnnulus
import Papers.arxiv_1801_10280.CompTools
import Papers.arxiv_1801_10280.CompactHyperspace
import Papers.arxiv_1801_10280.PreimageOps
import Papers.arxiv_1801_10280.SeparationT4

/-!
# Converse Direction: Retract Characterization of Uniform Effective Zero-Dimensionality

This module formalizes Proposition 5 and Corollary 3 from
Section 4 of Robert Kenny, *"Dugundji systems and a retract characterization of effective
zero-dimensionality"* (`arXiv:1801.10280v5`):

- `isComputableProblem_zdMinSepOp_of_retractSubspaceOp` (Proposition 5,
  `short5crev2.tex` L2344–2443): on a computable metric space with at least two points, under
  computability of singleton adjunction `γ` and local closed-ball compactness `β`, computability of
  `retractSubspaceOp` (`E'`) implies computability of `zdMinSepOp` (`M`).
- `isComputableProblem_retractSubspaceOp_iff_uniformlyEffectivelyZeroDim` (Corollary 3,
  `short5crev2.tex` L2446–2453): `retractSubspaceOp` is computable if and only if `(Yset, δY)` is
  uniformly effectively zero-dimensional.

All results are proved under standard Lean axioms.

## Source correspondence

- `short5crev2.tex`, Section 4:
  - Proposition 5 (L2344–2443): `isComputableProblem_zdMinSepOp_of_retractSubspaceOp`.
  - Corollary 3 (L2446–2453):
    `isComputableProblem_retractSubspaceOp_iff_uniformlyEffectivelyZeroDim`.
-/

public section

open scoped Topology
open Weihrauch Computability TopologicalSpace

namespace Papers.arxiv_1801_10280

/-! ### Internal stream, metric, and domain-continuity helpers -/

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
private lemma t2_pairMapTotal_right {F : (ℕ → ℕ) →. (ℕ → ℕ)} {g : (ℕ → ℕ) → ℕ → ℕ}
    (hF : IsType2Computable F) (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ (F p).map fun q ↦ interleaveSeq q (g p)) := by
  have heq : (fun p ↦ (F p).bind fun q₁ ↦ (Part.some (g p)).map fun q₂ ↦ interleaveSeq q₁ q₂) =
      (fun p ↦ (F p).map fun q ↦ interleaveSeq q (g p)) :=
    funext fun p ↦ Part.ext fun z ↦ by
      rw [Part.mem_bind_iff, Part.mem_map_iff]; constructor
      · rintro ⟨q, hq, hz⟩; rw [Part.map_some, Part.mem_some_iff] at hz; exact ⟨q, hq, hz.symm⟩
      · rintro ⟨q, hq, hz⟩; exact ⟨q, hq, by rw [Part.map_some, Part.mem_some_iff]; exact hz.symm⟩
  exact heq ▸ t2_pairMap hF hg
private lemma t2_interleave {f₁ f₂ : (ℕ → ℕ) → ℕ → ℕ}
    (h₁ : IsType2Computable (fun p ↦ Part.some (f₁ p)))
    (h₂ : IsType2Computable (fun p ↦ Part.some (f₂ p))) :
    IsType2Computable (fun p ↦ Part.some (interleaveSeq (f₁ p) (f₂ p))) := by
  simpa only [Part.bind_some, Part.map_some] using t2_pairMap h₁ h₂
private lemma t2_bind_interleave {f : (ℕ → ℕ) → ℕ → ℕ} {F G : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hf : IsType2Computable (fun w ↦ Part.some (f w))) (hF : IsType2Computable F)
    (hG : IsType2Computable G) :
    IsType2Computable (fun w ↦ (F w).bind fun a ↦ G (interleaveSeq (f w) a)) :=
  (funext fun w ↦ Part.bind_map (interleaveSeq (f w)) (F w) G :
    (fun w ↦ ((F w).map (interleaveSeq (f w))).bind G) = _) ▸ hG.comp (t2_pairMapTotal hf hF)
private lemma t2_bind_withInput {F G : (ℕ → ℕ) →. (ℕ → ℕ)} (hF : IsType2Computable F)
    (hG : IsType2Computable G) :
    IsType2Computable (fun w ↦ (F w).bind fun a ↦ G (interleaveSeq w a)) :=
  t2_bind_interleave .id hF hG
private lemma t2_bindPair {F₁ F₂ G : (ℕ → ℕ) →. (ℕ → ℕ)}
    (h₁ : IsType2Computable F₁) (h₂ : IsType2Computable F₂) (hG : IsType2Computable G) :
    IsType2Computable (fun w ↦ (F₁ w).bind fun a ↦ (F₂ w).bind fun b ↦ G (interleaveSeq a b)) := by
  have heq : (fun w ↦ ((F₁ w).bind fun a ↦ (F₂ w).map fun b ↦ interleaveSeq a b).bind fun ab ↦
      G ab) = (fun w ↦ (F₁ w).bind fun a ↦ (F₂ w).bind fun b ↦ G (interleaveSeq a b)) :=
    funext fun w ↦ Part.ext fun z ↦ by
      rw [Part.mem_bind_iff, Part.mem_bind_iff]; constructor
      · rintro ⟨ab, hab, hz⟩
        obtain ⟨a, ha, hab'⟩ := Part.mem_bind_iff.mp hab
        obtain ⟨b, hb, rfl⟩ := (Part.mem_map_iff _).mp hab'
        exact ⟨a, ha, Part.mem_bind_iff.mpr ⟨b, hb, hz⟩⟩
      · rintro ⟨a, ha, hbz⟩
        obtain ⟨b, hb, hz⟩ := Part.mem_bind_iff.mp hbz
        exact ⟨interleaveSeq a b,
          Part.mem_bind_iff.mpr ⟨a, ha, (Part.mem_map_iff _).mpr ⟨b, hb, rfl⟩⟩, hz⟩
  exact heq ▸ hG.comp (t2_pairMap h₁ h₂)
private lemma mem_pairMap {P₁ P₂ : Part (ℕ → ℕ)} {q₁ q₂ : ℕ → ℕ} (h₁ : q₁ ∈ P₁) (h₂ : q₂ ∈ P₂) :
    interleaveSeq q₁ q₂ ∈ P₁.bind fun a ↦ P₂.map fun b ↦ interleaveSeq a b :=
  Part.mem_bind_iff.mpr ⟨q₁, h₁, (Part.mem_map_iff _).mpr ⟨q₂, h₂, rfl⟩⟩
private lemma mem_prod_interleave {α β : Type*} {δ₁ : Representation α} {δ₂ : Representation β}
    {p q : ℕ → ℕ} {a : α} {b : β} (ha : a ∈ δ₁ p) (hb : b ∈ δ₂ q) :
    (a, b) ∈ (δ₁.prod δ₂) (interleaveSeq p q) :=
  Representation.mem_prod_iff.mpr ⟨by simpa only [evenSubseq_interleaveSeq] using ha,
    by simpa only [oddSubseq_interleaveSeq] using hb⟩
private lemma two_zpow_neg (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ)⁻¹ ^ k := by
  rw [zpow_neg, zpow_natCast, inv_pow]
private lemma pow2_lt (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ ℓ : ℕ, c * (2 : ℝ)⁻¹ ^ ℓ < ε :=
  (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity)
    (by norm_num)).const_mul c).eventually (gt_mem_nhds (by simpa using hε))).exists
private abbrev IsDistApprox {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (μ : ℕ → ℕ → ℚ) : Prop := ∀ i j ℓ : ℕ,
  |dist (M.denseSeq i) (M.denseSeq j) - (μ (Nat.pair i j) ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ))
private theorem ex_distApprox {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    ∃ μ : ℕ → ℕ → ℚ, Computable₂ μ ∧ IsDistApprox M μ :=
  let ⟨μ, hc, ha⟩ := isComputableMap_nat_cauchyRepReal_iff.mp
    (M.computable_dist.comp_total isComputableMap_natRep_unpair)
  ⟨μ, hc, fun i j ℓ ↦ by simpa using ha (Nat.pair i j) ℓ⟩
private lemma two_zpow_add (k : ℕ) :
    (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [← two_mul, show (-(k : ℤ)) = 1 + -((k + 1 : ℕ) : ℤ) by omega,
    zpow_add₀ (by norm_num), zpow_one]
private lemma mem_cRep_succ {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {q : ℕ → ℕ} {x : X}
    (hb : ∀ i : ℕ, dist x (M.denseSeq (q i)) < (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ))) :
    x ∈ M.cauchyRep q := by
  rw [M.mem_cauchyRep_iff, M.isRapidCauchy_def, Metric.tendsto_atTop]
  refine ⟨fun i j ↦ ?_, fun ε hε ↦ ?_⟩
  · have hle k (hk : min i j ≤ k) := (hb k).trans_le (zpow_le_zpow_right₀ (by norm_num)
      (by omega : -((k + 1 : ℕ) : ℤ) ≤ -((min i j + 1 : ℕ) : ℤ)))
    rw [← Nat.cast_min, ← two_zpow_add (min i j)]
    exact (dist_triangle _ x _).trans_lt (add_lt_add
      (by rw [dist_comm]; exact hle i (min_le_left i j)) (hle j (min_le_right i j)))
  · obtain ⟨N, hN⟩ := pow2_lt 1 hε; refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_comm]
    exact (hb n).trans_le ((zpow_le_zpow_right₀ (by norm_num)
      (by omega : -((n + 1 : ℕ) : ℤ) ≤ -(N : ℤ))).trans (by rw [two_zpow_neg]; simpa using hN.le))
private lemma continuous_dom_of_cauchy {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {Z : Set X → Prop} (f : RelCont M.cauchyRep M.cauchyRep Z) :
    Continuous fun x : f.1.Dom ↦ (f.1 x.1).get x.2 := by
  have ex_sub : ∀ x : X, ∃ p : ℕ → ℕ,
      ∀ i : ℕ, dist (M.denseSeq (p i)) x < (2 : ℝ) ^ (-((i + 2 : ℕ) : ℤ)) := fun x ↦ by
    have hex : ∀ i : ℕ, ∃ a : ℕ, dist (M.denseSeq a) x < (2 : ℝ) ^ (-((i + 2 : ℕ) : ℤ)) :=
      fun i ↦ by
        obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq x)
          ((2 : ℝ) ^ (-((i + 2 : ℕ) : ℤ))) (zpow_pos (by norm_num) _)
        exact ⟨a, by rwa [dist_comm]⟩
    exact Classical.axiomOfChoice hex
  obtain ⟨F, hF_cont, hF_real⟩ := isContinuousMap_iff.mp f.2.1; rw [Metric.continuous_iff]
  rintro ⟨x₀, hx₀⟩ ε hε; obtain ⟨k, hk⟩ := pow2_lt 2 hε; obtain ⟨p₀, hp₀⟩ := ex_sub x₀
  obtain ⟨q₀, hq₀_F, hq₀_y⟩ := isRealizer_iff.mp hF_real (mem_cRep_succ fun i ↦ by
    rw [dist_comm]; exact (hp₀ i).trans (zpow_lt_zpow_right₀ (by norm_num) (by omega)))
    (Part.get_mem hx₀)
  obtain ⟨m, hm⟩ := hF_cont.exists_cylinder_eq_of_mem hq₀_F (k + 1)
  refine ⟨(2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ)), zpow_pos (by norm_num) _, fun {x} hxx₀ ↦ ?_⟩
  rw [Subtype.dist_eq] at hxx₀; obtain ⟨a, ha⟩ := ex_sub x.1
  let p : ℕ → ℕ := fun i ↦ if i < m then p₀ i else a i
  have hp_b i : dist x.1 (M.denseSeq (p i)) < (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
    rw [dist_comm]; dsimp only [p]; split_ifs with hi
    · have htri := dist_triangle (M.denseSeq (p₀ i)) x₀ x.1; rw [dist_comm x₀ x.1] at htri
      have h2 := hxx₀.trans_le (zpow_le_zpow_right₀ (by norm_num)
        (by omega : -((m + 2 : ℕ) : ℤ) ≤ -((i + 2 : ℕ) : ℤ)))
      linarith [hp₀ i, two_zpow_add (i + 1)]
    · exact (ha i).trans (zpow_lt_zpow_right₀ (by norm_num) (by omega))
  obtain ⟨q, hq_F, hq_y⟩ := isRealizer_iff.mp hF_real (mem_cRep_succ hp_b) (Part.get_mem x.2)
  have d1 := M.dist_denseSeq_le_of_mem_cauchyRep hq_y k
  have d2 := M.dist_denseSeq_le_of_mem_cauchyRep hq₀_y k
  rw [hm p (PiNat.mem_cylinder_iff.mpr fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h)
    q hq_F k (Nat.lt_succ_self k), dist_comm (M.denseSeq (q₀ k))] at d1
  have htri := dist_triangle ((f.1 x.1).get x.2) (M.denseSeq (q₀ k)) ((f.1 x₀).get hx₀)
  rw [← two_zpow_neg] at hk; linarith
private lemma mem_closedSetRep_inter {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {p q : ℕ → ℕ} {A B : ClosedSets X}
    (hA : A ∈ closedSetRep M.stdBallNum p) (hB : B ∈ closedSetRep M.stdBallNum q) :
    (⟨A.1 ∩ B.1, A.2.inter B.2⟩ : ClosedSets X) ∈
      closedSetRep M.stdBallNum (interleaveSeq p q) := by
  rw [mem_closedSetRep_iff] at hA hB ⊢
  change A.1 ∩ B.1 = (openSetOfName M.stdBallNum (interleaveSeq p q))ᶜ
  rw [openSetOfName_interleaveSeq, Set.compl_union, ← hA, ← hB]

/-! ### Stage 1: Computably finding `n` with `closedBall x (2^(-n)) ⊆ U` and `∃ y, 2^(-n) ≤
  d(x, y)` -/

private def radHitPred (μ : ℕ → ℕ → ℚ) (wk : List ℕ × ℕ) (m : ℕ) : Bool :=
  let n := m.unpair.1; let a := m.unpair.2.unpair.1; let k := m.unpair.2.unpair.2
  let pn := wk.1.getD (2 * n) 0; let qk := wk.1.getD (2 * k + 1) 0; let b := qk - 1
  decide (2 * m + 2 ≤ wk.1.length) && decide (1 ≤ qk) &&
    decide (3 * (2 : ℚ)⁻¹ ^ n < μ (Nat.pair pn a) n) &&
    decide (μ (Nat.pair pn b.unpair.1) n + 3 * (2 : ℚ)⁻¹ ^ n < posRatNum b.unpair.2)
private lemma comp_radHitPred {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable₂ (radHitPred μ) := by
  have hu : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1.1 := Computable.fst.comp c1
  have hm : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.2 := c2
  have hn := computable_unpair1.comp hm; have ha := computable_unpair21.comp hm
  have hk := computable_unpair22.comp hm
  have hpn := comp_getD 0 hu (comp_mul (cK 2) hn)
  have hqk := comp_getD 0 hu (comp_add (comp_mul (cK 2) hk) (cK 1))
  have hb := Primrec.pred.to_comp.comp hqk
  have h3p := computable_rat_mul.comp (cK (3 : ℚ)) (computable_rat_pow.comp (cK ((2 : ℚ)⁻¹)) hn)
  have h1 := comp_le (comp_add (comp_mul (cK 2) hm) (cK 2)) (Computable.list_length.comp hu)
  have h2 := comp_le (cK 1) hqk
  have h3 := computable_rat_lt_decide.comp (h3p.pair (hμ.comp (computable_natPair.comp hpn ha) hn))
  have hμb := hμ.comp (computable_natPair.comp hpn (computable_unpair1.comp hb)) hn
  have hrb := computable_posRatNum.comp (computable_unpair2.comp hb)
  have h4 := computable_rat_lt_decide.comp ((computable_rat_add.comp hμb h3p).pair hrb)
  exact computable₂_mk (comp_and (comp_and (comp_and h1 h2) h3) h4) fun _ _ ↦ rfl
private def radStep (μ : ℕ → ℕ → ℚ) (u : List ℕ) (_ : ℕ) : Option ℕ :=
  (firstHit (radHitPred μ) (u, 0) u.length).map fun m ↦ m.unpair.1
private lemma comp_radStep {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) : Computable₂ (radStep μ) :=
  computable₂_mk (Computable.option_map
    ((computable_firstHit (comp_radHitPred hμ) (Computable.list_length.comp c1)).comp
      (c1.pair (cK 0)))
    (computable_unpair1.comp c2).to₂) fun _ _ ↦ rfl
private lemma radHitPred_prefix_eq {μ : ℕ → ℕ → ℚ} {u v : List ℕ} (huv : u <+: v) {m : ℕ}
    (hm : 2 * m + 2 ≤ u.length) : radHitPred μ (v, 0) m = radHitPred μ (u, 0) m := by
  have hle : 2 * m + 2 ≤ v.length := hm.trans huv.length_le
  have hn : 2 * m.unpair.1 < u.length := by have := Nat.unpair_left_le m; omega
  have hk : 2 * m.unpair.2.unpair.2 + 1 < u.length := by
    have := (Nat.unpair_right_le m.unpair.2).trans (Nat.unpair_right_le m); omega
  dsimp only [radHitPred]
  rw [decide_eq_true hm, decide_eq_true hle, getD_prefixWord_of_lt_le huv hn,
    getD_prefixWord_of_lt_le huv hk]
private lemma isPrefCons_radStep (μ : ℕ → ℕ → ℚ) : IsPrefixConsistent (radStep μ) :=
  isPrefixConsistent_iff.mpr fun u v huv _ _ hval ↦ by
    dsimp only [radStep] at hval ⊢
    obtain ⟨m₀, hm₀, rfl⟩ := Option.map_eq_some_iff.mp hval
    obtain ⟨hm₀_lt, hm₀_t, hm₀_min⟩ := (firstHit_spec (radHitPred μ) (u, 0) u.length).2 m₀ |>.mp hm₀
    have hlen : 2 * m₀ + 2 ≤ u.length := by
      dsimp only [radHitPred] at hm₀_t; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm₀_t
      exact hm₀_t.1.1.1
    have hfh : firstHit (radHitPred μ) (v, 0) v.length = some m₀ :=
      (firstHit_spec (radHitPred μ) (v, 0) v.length).2 m₀ |>.mpr
        ⟨hm₀_lt.trans_le huv.length_le, by rwa [radHitPred_prefix_eq huv hlen], fun j hj ↦ by
          rw [radHitPred_prefix_eq huv (by omega)]; exact hm₀_min j hj⟩
    rw [hfh, Option.map_some]
private lemma exists_computable_radius_index {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) [Nontrivial X] :
    ∃ Fn : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable Fn ∧
      ∀ ⦃p q : ℕ → ℕ⦄ ⦃x : X⦄ ⦃U : OpenSets X⦄,
        x ∈ M.cauchyRep p → U ∈ openSetRep M.stdBallNum q → x ∈ U.1 →
        ∃ rn ∈ Fn (interleaveSeq p q), ∃ n : ℕ, n ∈ Representation.natRep rn ∧
          (∃ y : X, (2 : ℝ) ^ (-(n : ℤ)) ≤ dist x y) ∧
          Metric.closedBall x ((2 : ℝ) ^ (-(n : ℤ))) ⊆ U.1 := by
  obtain ⟨μ, hμ_c, hμ⟩ := ex_distApprox M; have hc := isPrefCons_radStep μ
  refine ⟨evalWordMachine (wordMachineOfStep (radStep μ)),
    IsType2Computable.of_step (comp_radStep hμ_c) hc
      fun _ _ ↦ hc.mem_evalWordMachine_wordMachineOfStep_iff, fun p q x U hx hU hxU ↦ ?_⟩
  let w := interleaveSeq p q; obtain ⟨y₀, hy₀⟩ := exists_ne x
  have hxy₀_pos : 0 < dist x y₀ := dist_pos.mpr hy₀.symm
  obtain ⟨_, ⟨a, rfl⟩, ha_dist⟩ :=
    Metric.mem_closure_iff.mp (M.denseRange_denseSeq y₀) (dist x y₀ / 2) (half_pos hxy₀_pos)
  have hxa_pos : 0 < dist x (M.denseSeq a) := by
    have := dist_triangle x (M.denseSeq a) y₀; rw [dist_comm (M.denseSeq a) y₀] at this; linarith
  rw [mem_openSetRep_iff.mp hU] at hxU
  obtain ⟨k, hk_ge, hxk⟩ := mem_openSetOfName_iff.mp hxU
  set b := q k - 1; have hxk' := hxk; rw [M.stdBallNum_apply, Metric.mem_ball] at hxk'
  set δ := min (dist x (M.denseSeq a)) ((posRatNum b.unpair.2 : ℝ) - dist x (M.denseSeq b.unpair.1))
  obtain ⟨n₁, hn₁⟩ := pow2_lt 5 (lt_min hxa_pos (sub_pos.mpr hxk')); rw [← two_zpow_neg] at hn₁
  let m₁ := Nat.pair n₁ (Nat.pair a k); let N := 2 * m₁ + 2
  have hn₁_le : n₁ ≤ m₁ := by simpa [m₁] using Nat.unpair_left_le m₁
  have hk_le : k ≤ m₁ := by
    have h1 := Nat.unpair_right_le m₁; have h2 := Nat.unpair_right_le m₁.unpair.2
    simp only [m₁, Nat.unpair_pair] at h1 h2; omega
  have hget_n : (prefixWord w N).getD (2 * n₁) 0 = p n₁ := by
    rw [getD_prefixWord w (by omega) 0]; exact interleaveSeq_even p q n₁
  have hget_k : (prefixWord w N).getD (2 * k + 1) 0 = q k := by
    rw [getD_prefixWord w (by omega) 0]; exact interleaveSeq_odd p q k
  have hm₁_true : radHitPred μ (prefixWord w N, 0) m₁ = true := by
    have hx_pn := M.dist_denseSeq_le_of_mem_cauchyRep hx n₁; rw [dist_comm] at hx_pn
    have hμa := (abs_sub_le_iff.mp (hμ (p n₁) a n₁)).1
    have hμb := (abs_sub_le_iff.mp (hμ (p n₁) b.unpair.1 n₁)).2
    have ht1 := dist_triangle x (M.denseSeq (p n₁)) (M.denseSeq a)
    have ht2 := dist_triangle (M.denseSeq (p n₁)) x (M.denseSeq b.unpair.1)
    rw [dist_comm (M.denseSeq (p n₁)) x] at ht2
    have hq1 : 3 * (2 : ℚ)⁻¹ ^ n₁ < μ (Nat.pair (p n₁) a) n₁ := by
      exact_mod_cast (by
        push_cast; rw [← two_zpow_neg]; linarith [min_le_left (dist x (M.denseSeq a))
          ((posRatNum b.unpair.2 : ℝ) - dist x (M.denseSeq b.unpair.1))] :
        ((3 * (2 : ℚ)⁻¹ ^ n₁ : ℚ) : ℝ) < (μ (Nat.pair (p n₁) a) n₁ : ℝ))
    have hq2 : μ (Nat.pair (p n₁) b.unpair.1) n₁ + 3 * (2 : ℚ)⁻¹ ^ n₁ < posRatNum b.unpair.2 := by
      exact_mod_cast (by
        push_cast; rw [← two_zpow_neg]; linarith [min_le_right (dist x (M.denseSeq a))
          ((posRatNum b.unpair.2 : ℝ) - dist x (M.denseSeq b.unpair.1))] :
        ((μ (Nat.pair (p n₁) b.unpair.1) n₁ + 3 * (2 : ℚ)⁻¹ ^ n₁ : ℚ) : ℝ) <
          (posRatNum b.unpair.2 : ℝ))
    dsimp only [radHitPred]
    simp only [m₁, Nat.unpair_pair, length_prefixWord, hget_n, hget_k, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨⟨le_rfl, hk_ge⟩, hq1⟩, hq2⟩
  have hne : firstHit (radHitPred μ) (prefixWord w N, 0) (prefixWord w N).length ≠ none :=
    fun h ↦ Bool.false_ne_true
      ((((firstHit_spec (radHitPred μ) (prefixWord w N, 0) (prefixWord w N).length).1.mp h) m₁
        (by rw [length_prefixWord]; omega)).symm.trans hm₁_true)
  obtain ⟨m₀, hm₀⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨_, hm₀_t, _⟩ :=
    (firstHit_spec (radHitPred μ) (prefixWord w N, 0) (prefixWord w N).length).2 m₀ |>.mp hm₀
  dsimp only [radHitPred] at hm₀_t
  simp only [length_prefixWord, Bool.and_eq_true, decide_eq_true_eq] at hm₀_t
  obtain ⟨⟨⟨h2m₀, hqk₀⟩, hq1₀⟩, hq2₀⟩ := hm₀_t
  set n₀ := m₀.unpair.1; set a₀ := m₀.unpair.2.unpair.1; set k₀ := m₀.unpair.2.unpair.2
  have hn₀_lt : 2 * n₀ < N := by have := Nat.unpair_left_le m₀; omega
  have hk₀_lt : 2 * k₀ + 1 < N := by
    have := (Nat.unpair_right_le m₀.unpair.2).trans (Nat.unpair_right_le m₀); omega
  rw [getD_prefixWord w hn₀_lt 0] at hq1₀ hq2₀; rw [getD_prefixWord w hk₀_lt 0] at hqk₀ hq2₀
  dsimp only [w] at hq1₀ hq2₀ hqk₀
  rw [interleaveSeq_even] at hq1₀ hq2₀; rw [interleaveSeq_odd] at hqk₀ hq2₀
  refine ⟨fun _ ↦ n₀, hc.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun _ ↦
    ⟨N, by dsimp only [radStep]; rw [hm₀, Option.map_some]⟩, n₀,
    Representation.mem_natRep_iff.mpr rfl, ⟨M.denseSeq a₀, ?_⟩, fun z hz ↦ ?_⟩
  · have hq1' : ((3 * (2 : ℚ)⁻¹ ^ n₀ : ℚ) : ℝ) < (μ (Nat.pair (p n₀) a₀) n₀ : ℝ) := by
      exact_mod_cast hq1₀
    push_cast at hq1'; rw [← two_zpow_neg] at hq1'
    have hx_p := M.dist_denseSeq_le_of_mem_cauchyRep hx n₀
    have hμ_r := (abs_sub_le_iff.mp (hμ (p n₀) a₀ n₀)).2
    have ht := dist_triangle (M.denseSeq (p n₀)) x (M.denseSeq a₀); linarith
  · have hq2' : ((μ (Nat.pair (p n₀) (q k₀ - 1).unpair.1) n₀ + 3 * (2 : ℚ)⁻¹ ^ n₀ : ℚ) : ℝ) <
        (posRatNum (q k₀ - 1).unpair.2 : ℝ) := by exact_mod_cast hq2₀
    push_cast at hq2'; rw [← two_zpow_neg] at hq2'; rw [Metric.mem_closedBall] at hz
    have hx_p := M.dist_denseSeq_le_of_mem_cauchyRep hx n₀; rw [dist_comm] at hx_p
    have hμ_l := (abs_sub_le_iff.mp (hμ (p n₀) (q k₀ - 1).unpair.1 n₀)).1
    have ht1 := dist_triangle z x (M.denseSeq (q k₀ - 1).unpair.1)
    have ht2 := dist_triangle x (M.denseSeq (p n₀)) (M.denseSeq (q k₀ - 1).unpair.1)
    rw [mem_openSetRep_iff.mp hU]
    exact mem_openSetOfName_iff.mpr ⟨k₀, hqk₀, by
      rw [M.stdBallNum_apply, Metric.mem_ball]; linarith⟩

/-! ### Stage 2: Computing bilocated annulus radii and the subspace retract `h'` -/

private lemma exists_computable_annulus_retract {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) [Nontrivial X]
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset})
    (hclosed : ∀ Y ∈ Yset, IsClosed Y) (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y)
    (hγ_mem : ∀ (x : X) (Y : {Y : Set X // Y ∈ Yset}), Y.1 ∪ {x} ∈ Yset)
    (hγ_comp : IsComputableMap (M.cauchyRep.prod δY) δY
      (PFun.lift fun p : X × {Y : Set X // Y ∈ Yset} ↦
        (⟨p.2.1 ∪ {p.1}, hγ_mem p.1 p.2⟩ : {Y : Set X // Y ∈ Yset})))
    (hβ_comp : ∀ (x : X) (n : ℕ) (Y : {Y : Set X // Y ∈ Yset}),
      IsCompact (Y.1 ∩ Metric.closedBall x ((2 : ℝ) ^ (-(n : ℤ)))))
    (hβ_map : IsComputableMap
      ((M.cauchyRep.prod Representation.natRep).prod δY) M.minCoverRep
      (PFun.lift fun p : (X × ℕ) × {Y : Set X // Y ∈ Yset} ↦
        (⟨p.2.1 ∩ Metric.closedBall p.1.1 ((2 : ℝ) ^ (-(p.1.2 : ℤ))),
          hβ_comp p.1.1 p.1.2 p.2⟩ : CompactSets X)))
    (hE' : IsComputableProblem (retractSubspaceOp M δY)) :
    ∃ F₁ : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F₁ ∧
      ∀ ⦃w : ℕ → ℕ⦄ ⦃x : X⦄ ⦃U : OpenSets X⦄ ⦃Y : {Y : Set X // Y ∈ Yset}⦄,
        ((x, U), Y) ∈ (zdMinSepOp M δY).ρX w → x ∈ U.1 →
        ∃ out₁ ∈ F₁ w, ∃ α₀ α₁ : ℝ,
          ∃ h' : RelCont (stdUnpaddedRep M.stdBallNum) (stdUnpaddedRep M.stdBallNum) IsClosed,
          0 < α₀ ∧ α₀ < α₁ ∧ Metric.closedBall x α₁ ⊆ U.1 ∧
          α₀ ∈ cauchyRepReal (evenSubseq (evenSubseq out₁)) ∧
          α₁ ∈ cauchyRepReal (oddSubseq (evenSubseq out₁)) ∧
          h' ∈ relContRep (stdUnpaddedRep M.stdBallNum) (stdUnpaddedRep M.stdBallNum)
            (closedSetRep M.stdBallNum) (evenSubseq (oddSubseq out₁)) ∧
          Continuous (fun z : h'.1.Dom ↦ (h'.1 z.1).get z.2) ∧
          h'.1.Dom = Y.1 ∪ {x} ∧
          {y : X | ∃ z ∈ Y.1 ∪ {x}, y ∈ h'.1 z} =
            (Y.1 ∩ {z : X | α₀ ≤ dist x z ∧ dist x z ≤ α₁}) ∪ {x} ∧
          (∀ z ∈ (Y.1 ∩ {z : X | α₀ ≤ dist x z ∧ dist x z ≤ α₁}) ∪ {x}, z ∈ h'.1 z) ∧
          (⟨Y.1 ∪ {x}, hγ_mem x Y⟩ : {Y : Set X // Y ∈ Yset}) ∈
            δY (oddSubseq (oddSubseq out₁)) := by
  obtain ⟨Fn, hFn_c, hFn⟩ := exists_computable_radius_index M
  obtain ⟨Fβ, hFβ_c, hFβ⟩ := isComputableMap_iff.mp hβ_map
  obtain ⟨Hann, hHann_c, hHann⟩ := exists_computable_bilocated_annulus M
  obtain ⟨Fsing, hFsing_c, hFsing⟩ :=
    isComputableMap_iff.mp (isComputableMap_singleton_minCoverRep M)
  obtain ⟨Funion, hFunion_c, hFunion⟩ :=
    isComputableMap_iff.mp (isComputableMap_minCoverRep_union M)
  obtain ⟨Frd, hFrd_c, hFrd⟩ := isComputableMap_iff.mp (repLe_rangeDistRep_minCoverRep_nonempty M)
  obtain ⟨Fγ, hFγ_c, hFγ⟩ := isComputableMap_iff.mp hγ_comp
  obtain ⟨FE', hFE'_c, hFE'⟩ := isComputableProblem_iff.mp hE'
  have hX := repLe_iff.mpr
    (Representation.computablyEquiv_iff.mp M.computablyEquiv_cauchyRep_stdUnpaddedRep).2
  have hY := repLe_iff.mpr
    (Representation.computablyEquiv_iff.mp M.computablyEquiv_cauchyRep_stdUnpaddedRep).1
  obtain ⟨Fmono, hFmono_c, hFmono⟩ := isComputableMap_iff.mp
    (isComputableMap_relCont_mono (closedSetRep M.stdBallNum) hX hY)
  let S_ann : (ℕ → ℕ) →. (ℕ → ℕ) := fun w ↦
    (Fn (evenSubseq w)).bind fun rn ↦
      (Fβ (interleaveSeq (interleaveSeq (evenSubseq (evenSubseq w)) rn) (oddSubseq w))).bind
        fun pK ↦ Hann (interleaveSeq (interleaveSeq pK (evenSubseq (evenSubseq w))) rn)
  have hS_ann_c : IsType2Computable S_ann := by
    let G1 : (ℕ → ℕ) →. (ℕ → ℕ) := fun wrn ↦
      Fβ (interleaveSeq (interleaveSeq (evenSubseq (evenSubseq (evenSubseq wrn))) (oddSubseq wrn))
        (oddSubseq (evenSubseq wrn)))
    let G2 : (ℕ → ℕ) →. (ℕ → ℕ) := fun wrnpK ↦
      Hann (interleaveSeq (interleaveSeq (oddSubseq wrnpK)
        (evenSubseq (evenSubseq (evenSubseq (evenSubseq wrnpK))))) (oddSubseq (evenSubseq wrnpK)))
    have hG1_c : IsType2Computable G1 := t2_compFn hFβ_c
      (t2_interleave (t2_interleave (t2_e (t2_e (t2_e .id))) (t2_o .id)) (t2_o (t2_e .id)))
    have hG2_c : IsType2Computable G2 := t2_compFn hHann_c
      (t2_interleave (t2_interleave (t2_o .id) (t2_e (t2_e (t2_e (t2_e .id))))) (t2_o (t2_e .id)))
    have heq : (fun w ↦ (Fn (evenSubseq w)).bind fun rn ↦
        (G1 (interleaveSeq w rn)).bind fun pK ↦ G2 (interleaveSeq (interleaveSeq w rn) pK)) =
        S_ann := funext fun w ↦ by
      congr 1; funext rn; simp only [G1, G2, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
    exact heq ▸ t2_bind_withInput (t2_compFn hFn_c (t2_e .id)) (t2_bind_withInput hG1_c hG2_c)
  let m_rYx : (ℕ → ℕ) →. (ℕ → ℕ) := fun v ↦
    Fγ (interleaveSeq (evenSubseq (evenSubseq (evenSubseq v))) (oddSubseq (evenSubseq v)))
  let m_qBKx : (ℕ → ℕ) →. (ℕ → ℕ) := fun v ↦
    (Fsing (evenSubseq (evenSubseq (evenSubseq v)))).bind fun pS ↦
      (Funion (interleaveSeq (oddSubseq (oddSubseq v)) pS)).bind Frd
  let m_qh' : (ℕ → ℕ) →. (ℕ → ℕ) := fun v ↦
    ((m_rYx v).bind fun rYx ↦ (m_qBKx v).bind fun qBKx ↦ FE' (interleaveSeq rYx qBKx)).bind Fmono
  let S_ret : (ℕ → ℕ) →. (ℕ → ℕ) := fun v ↦
    (m_qh' v).bind fun qh' ↦ (m_rYx v).map fun rYx ↦
      interleaveSeq (evenSubseq (oddSubseq v)) (interleaveSeq qh' rYx)
  have hm_rYx_c : IsType2Computable m_rYx :=
    t2_compFn hFγ_c (t2_interleave (t2_e (t2_e (t2_e .id))) (t2_o (t2_e .id)))
  have hm_qBKx_c : IsType2Computable m_qBKx := t2_bind_interleave (t2_o (t2_o .id))
    (t2_compFn hFsing_c (t2_e (t2_e (t2_e .id)))) (hFrd_c.comp hFunion_c)
  have hS_ret_c : IsType2Computable S_ret := t2_pairMapTotal (t2_e (t2_o .id))
    (t2_pairMap (hFmono_c.comp (t2_bindPair hm_rYx_c hm_qBKx_c hFE'_c)) hm_rYx_c)
  refine ⟨fun w ↦ (S_ann w).bind fun out_ann ↦ S_ret (interleaveSeq w out_ann),
    t2_bind_withInput hS_ann_c hS_ret_c, fun w x U Y hw hxU ↦ ?_⟩
  rw [zdMinSepOp_ρX, Representation.mem_prod_iff, Representation.mem_prod_iff] at hw
  obtain ⟨⟨hp, hq⟩, hrY⟩ := hw
  let p := evenSubseq (evenSubseq w); let q := oddSubseq (evenSubseq w); let rY := oddSubseq w
  have hpq : interleaveSeq p q = evenSubseq w := by
    dsimp only [p, q]; rw [← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq,
      ← pairStream_eq_interleaveSeq, pairStream_fstStream_sndStream]
  obtain ⟨rn, hrn_mem, n, hrn, ⟨y, hy_dist⟩, hcl_sub⟩ := hFn hp hq hxU
  rw [hpq] at hrn_mem
  let K : CompactSets X := ⟨Y.1 ∩ Metric.closedBall x ((2 : ℝ) ^ (-(n : ℤ))), hβ_comp x n Y⟩
  obtain ⟨pK, hpK_mem, hpK⟩ := isRealizer_lift_iff.mp hFβ
    (mem_prod_interleave (mem_prod_interleave hp hrn) hrY)
  obtain ⟨out_ann, hout_ann_mem, α₀, α₁, hα₀_pos, hα01, hα₁_lt, ht0, ht1, hpBK⟩ :=
    hHann hpK hp hrn
  have hS_ann_mem : out_ann ∈ S_ann w := Part.mem_bind_iff.mpr
    ⟨rn, hrn_mem, Part.mem_bind_iff.mpr ⟨pK, hpK_mem, hout_ann_mem⟩⟩
  let A_ann : Set X := {z : X | α₀ ≤ dist x z ∧ dist x z ≤ α₁}
  have hBK_eq : K.1 ∩ A_ann = Y.1 ∩ A_ann := by
    ext z; simp only [K, A_ann, Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_closedBall]
    exact ⟨fun ⟨⟨hzY, _⟩, hA⟩ ↦ ⟨hzY, hA⟩, fun ⟨hzY, hA⟩ ↦
      ⟨⟨hzY, by rw [dist_comm]; linarith [hA.2]⟩, hA⟩⟩
  obtain ⟨pS, hpS_mem, hpS⟩ := isRealizer_lift_iff.mp hFsing hp
  let BK_cpt : CompactSets X := ⟨K.1 ∩ A_ann, K.2.inter_right (IsClosed.inter
    (isClosed_le continuous_const (continuous_const.dist continuous_id))
    (isClosed_le (continuous_const.dist continuous_id) continuous_const))⟩
  let BKx_cpt : CompactSets X := ⟨BK_cpt.1 ∪ {x}, BK_cpt.2.union isCompact_singleton⟩
  obtain ⟨pBKx, hpBKx_mem, hpBKx⟩ := isRealizer_lift_iff.mp hFunion (mem_prod_interleave hpBK hpS)
  have hBKx_ne : BKx_cpt.1.Nonempty := ⟨x, Or.inr (Set.mem_singleton x)⟩
  have hBKx_sub_rep : (⟨BKx_cpt, hBKx_ne⟩ : {K : CompactSets X // K.1.Nonempty}) ∈
      (M.minCoverRep.subtype fun K : CompactSets X ↦ K.1.Nonempty) pBKx :=
    Representation.mem_subtype_iff.mpr hpBKx
  obtain ⟨qBKx, hqBKx_mem, hqBKx⟩ := isRealizer_lift_iff.mp hFrd hBKx_sub_rep
  let Yx : {Y : Set X // Y ∈ Yset} := ⟨Y.1 ∪ {x}, hγ_mem x Y⟩
  obtain ⟨rYx, hrYx_mem, hrYx⟩ := isRealizer_lift_iff.mp hFγ (mem_prod_interleave hp hrY)
  have hBKx_sub : BKx_cpt.1 ⊆ Yx.1 := by
    rintro z (⟨⟨hzY, _⟩, _⟩ | rfl); exacts [Or.inl hzY, Or.inr rfl]
  have hBKx_ne_univ : BKx_cpt.1 ≠ Set.univ := fun heq ↦ by
    rcases (heq ▸ Set.mem_univ y : y ∈ BKx_cpt.1) with ⟨_, _, hy_le⟩ | rfl
    · linarith
    · rw [dist_self] at hy_dist; linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(n : ℤ))]
  let AB : ClosedSubpair X Yset := ⟨(Yx, ⟨BKx_cpt.1, BKx_cpt.2.isClosed⟩), hBKx_ne, hBKx_sub⟩
  have hAB_rep : AB ∈ (retractSubspaceOp M δY).ρX (interleaveSeq rYx qBKx) := by
    rw [retractSubspaceOp_ρX, mem_relDugundjiPairRep_iff, evenSubseq_interleaveSeq,
      oddSubseq_interleaveSeq]
    exact ⟨hrYx, hqBKx⟩
  obtain ⟨qh, hqh_mem, h, hh_rep, hh_mem⟩ := Problem.isPartialRealizer_iff.mp hFE'
    hAB_rep ((retractSubspaceOp_dom hclosed hdim).mpr hBKx_ne_univ)
  rw [retractSubspaceOp_ρY] at hh_rep
  obtain ⟨_, hh_dom, hh_rng, hh_fix⟩ := mem_retractSubspaceOp_iff.mp hh_mem
  obtain ⟨qh', hqh'_mem, hh'_rep⟩ := isRealizer_lift_iff.mp hFmono hh_rep
  have hS_ret_mem : interleaveSeq (evenSubseq out_ann) (interleaveSeq qh' rYx) ∈
      S_ret (interleaveSeq w out_ann) := by
    dsimp only [S_ret, m_qh', m_rYx, m_qBKx]
    simp only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
    exact Part.mem_bind_iff.mpr ⟨qh', Part.mem_bind_iff.mpr ⟨qh, Part.mem_bind_iff.mpr
      ⟨rYx, hrYx_mem, Part.mem_bind_iff.mpr ⟨qBKx, Part.mem_bind_iff.mpr
        ⟨pS, hpS_mem, Part.mem_bind_iff.mpr ⟨pBKx, hpBKx_mem, hqBKx_mem⟩⟩, hqh_mem⟩⟩, hqh'_mem⟩,
      (Part.mem_map_iff _).mpr ⟨rYx, hrYx_mem, rfl⟩⟩
  have hcont_eq : ∀ {f₁ f₂ : X →. X}, f₁ = f₂ → Continuous (fun z : f₂.Dom ↦ (f₂ z.1).get z.2) →
      Continuous (fun z : f₁.Dom ↦ (f₁ z.1).get z.2) := by rintro _ _ rfl hc; exact hc
  refine ⟨interleaveSeq (evenSubseq out_ann) (interleaveSeq qh' rYx),
    Part.mem_bind_iff.mpr ⟨out_ann, hS_ann_mem, hS_ret_mem⟩, α₀, α₁, RelCont.mono hX hY h,
    hα₀_pos, hα01,
      fun z hz ↦ hcl_sub (Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hz).trans
      hα₁_lt.le)), by simpa only [evenSubseq_interleaveSeq] using ht0,
    by simpa only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq] using ht1,
    by simpa only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq] using hh'_rep,
    hcont_eq (RelCont.mono_val hX hY h) (continuous_dom_of_cauchy h),
    by simpa only [RelCont.mono_val, AB, Yx] using hh_dom,
    by simpa only [RelCont.mono_val, AB, Yx, BKx_cpt, BK_cpt, hBK_eq] using hh_rng,
    by simpa only [RelCont.mono_val, AB, BKx_cpt, BK_cpt, hBK_eq] using hh_fix,
    by simpa only [oddSubseq_interleaveSeq] using hrYx⟩

/-! ### Stage 3: Computing the disjoint closed separation pair `(D, C)` -/

private lemma exists_computable_clopen_sep_pair {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {Yset : Set (Set X)}
    (δY : Representation {Y : Set X // Y ∈ Yset}) (hclosed : ∀ Y ∈ Yset, IsClosed Y)
    (hrep : RepLe δY (closedSetSubtypeRep M Yset hclosed)) :
    ∃ F₂ : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F₂ ∧
      ∀ ⦃p out₁ : ℕ → ℕ⦄ ⦃x : X⦄ ⦃Y : {Y : Set X // Y ∈ Yset}⦄ ⦃hYx : Y.1 ∪ {x} ∈ Yset⦄
        ⦃α₀ α₁ : ℝ⦄ ⦃h' : RelCont (stdUnpaddedRep M.stdBallNum) (stdUnpaddedRep M.stdBallNum)
          IsClosed⦄,
        x ∈ M.cauchyRep p → 0 < α₀ → α₀ < α₁ →
        α₀ ∈ cauchyRepReal (evenSubseq (evenSubseq out₁)) →
        α₁ ∈ cauchyRepReal (oddSubseq (evenSubseq out₁)) →
        h' ∈ relContRep (stdUnpaddedRep M.stdBallNum) (stdUnpaddedRep M.stdBallNum)
          (closedSetRep M.stdBallNum) (evenSubseq (oddSubseq out₁)) →
        Continuous (fun z : h'.1.Dom ↦ (h'.1 z.1).get z.2) →
        h'.1.Dom = Y.1 ∪ {x} →
        {y : X | ∃ z ∈ Y.1 ∪ {x}, y ∈ h'.1 z} =
          (Y.1 ∩ {z : X | α₀ ≤ dist x z ∧ dist x z ≤ α₁}) ∪ {x} →
        (∀ z ∈ (Y.1 ∩ {z : X | α₀ ≤ dist x z ∧ dist x z ≤ α₁}) ∪ {x}, z ∈ h'.1 z) →
        (⟨Y.1 ∪ {x}, hYx⟩ : {Y : Set X // Y ∈ Yset}) ∈ δY (oddSubseq (oddSubseq out₁)) →
        ∃ cd ∈ F₂ (interleaveSeq p out₁), ∃ D C : ClosedSets X,
          (D, C) ∈ (t4Problem M).ρX cd ∧ Disjoint D.1 C.1 ∧ x ∈ D.1 ∧
          D.1 ⊆ Metric.closedBall x α₁ ∧ Y.1 ∪ {x} ⊆ D.1 ∪ C.1 := by
  obtain ⟨Fsing, hFsing_c, hFsing⟩ :=
    isComputableMap_iff.mp (isComputableMap_singleton_minCoverRep M)
  obtain ⟨Fmc_cl, hFmc_cl_c, hFmc_cl⟩ := isComputableMap_iff.mp (repLe_closedSetRep_minCoverRep M)
  obtain ⟨FaZ, hFaZ_c, hFaZ⟩ := isComputableProblem_iff.mp
    (isComputableProblem_closedPreimgProblem M.stdBallNum M.stdBallNum
      M.isCERel_stdBallFormalIncl M.isFormalInclusion_stdBall M.formalInclAx3_stdBall
      M.isCERel_stdBallFormalIncl M.isFormalInclusion_stdBall M.formalInclAx3_stdBall.ax1
      (closedSetRep M.stdBallNum))
  obtain ⟨FclB, hFclB_c, hFclB⟩ :=
    isComputableMap_iff.mp (isComputableMap_closedBall_closedSetRep M)
  obtain ⟨FYcl, hFYcl_c, hFYcl⟩ := isComputableMap_iff.mp
    ((repLe_closedSetSubtypeRep_iff hclosed).mp hrep)
  obtain ⟨FopB, hFopB_c, hFopB⟩ := isComputableMap_iff.mp (isComputableMap_ball_openSetRep M)
  obtain ⟨FvZ, hFvZ_c, hFvZ⟩ := isComputableProblem_iff.mp
    (isComputableProblem_preimgProblem M.stdBallNum M.stdBallNum
      M.isCERel_stdBallFormalIncl M.isFormalInclusion_stdBall M.formalInclAx3_stdBall
      M.isCERel_stdBallFormalIncl M.isFormalInclusion_stdBall M.formalInclAx3_stdBall.ax1
      (closedSetRep M.stdBallNum))
  obtain ⟨FopI, hFopI_c, hFopI⟩ := isComputableMap_iff.mp (isComputableMap_openSet_inter M)
  let m_clB1 : (ℕ → ℕ) →. (ℕ → ℕ) := fun v ↦
    FclB (interleaveSeq (evenSubseq v) (oddSubseq (evenSubseq (oddSubseq v))))
  let m_clPre : (ℕ → ℕ) →. (ℕ → ℕ) := fun v ↦ ((Fsing (evenSubseq v)).bind Fmc_cl).bind fun clS ↦
    FaZ (interleaveSeq (evenSubseq (oddSubseq (oddSubseq v))) clS)
  let m_clYx : (ℕ → ℕ) →. (ℕ → ℕ) := fun v ↦ FYcl (oddSubseq (oddSubseq (oddSubseq v)))
  let m_clD : (ℕ → ℕ) →. (ℕ → ℕ) := fun v ↦ (m_clB1 v).bind fun b1 ↦ ((m_clPre v).bind fun pr ↦
    (m_clYx v).map fun yx ↦ interleaveSeq pr yx).map fun pryx ↦ interleaveSeq b1 pryx
  let m_opB0 : (ℕ → ℕ) →. (ℕ → ℕ) := fun v ↦
    FopB (interleaveSeq (evenSubseq v) (evenSubseq (evenSubseq (oddSubseq v))))
  let m_opPre : (ℕ → ℕ) →. (ℕ → ℕ) := fun v ↦
    (m_opB0 v).bind fun ob0 ↦ FvZ (interleaveSeq (evenSubseq (oddSubseq (oddSubseq v))) ob0)
  let m_opS : (ℕ → ℕ) →. (ℕ → ℕ) := fun v ↦
    (m_opB0 v).bind fun ob0 ↦ (m_opPre v).bind fun opr ↦ FopI (interleaveSeq ob0 opr)
  let m_clC : (ℕ → ℕ) →. (ℕ → ℕ) := fun v ↦
    (m_clYx v).bind fun yx ↦ (m_opS v).map fun opS ↦ interleaveSeq yx opS
  have hm_clYx_c : IsType2Computable m_clYx := t2_compFn hFYcl_c (t2_o (t2_o (t2_o .id)))
  have hm_clD_c : IsType2Computable m_clD := t2_pairMap
    (t2_compFn hFclB_c (t2_interleave (t2_e .id) (t2_o (t2_e (t2_o .id)))))
    (t2_pairMap (t2_bind_interleave (t2_e (t2_o (t2_o .id)))
      (hFmc_cl_c.comp (t2_compFn hFsing_c (t2_e .id))) hFaZ_c) hm_clYx_c)
  have hm_opB0_c : IsType2Computable m_opB0 :=
    t2_compFn hFopB_c (t2_interleave (t2_e .id) (t2_e (t2_e (t2_o .id))))
  have hm_clC_c : IsType2Computable m_clC := t2_pairMap hm_clYx_c
    (t2_bindPair hm_opB0_c (t2_bind_interleave (t2_e (t2_o (t2_o .id))) hm_opB0_c hFvZ_c) hFopI_c)
  refine ⟨fun v ↦ (m_clD v).bind fun d ↦ (m_clC v).map fun c ↦ interleaveSeq d c,
    t2_pairMap hm_clD_c hm_clC_c,
    fun p out₁ x Y hYx α₀ α₁ h' hp hα₀_pos hα01 ht0 ht1 hh'_rep hh'_cont hh'_dom hh'_rng hh'_fix
      hrYx ↦ ?_⟩
  let v := interleaveSeq p out₁
  obtain ⟨pS, hpS_mem, hpS⟩ := isRealizer_lift_iff.mp hFsing hp
  obtain ⟨clS, hclS_mem, hclS⟩ := isRealizer_lift_iff.mp hFmc_cl hpS
  have hpre_eq : ∀ {S₀ : Set X} {T : Set X}, (Subtype.val : h'.1.Dom → X) ⁻¹' S₀ =
      (fun z : h'.1.Dom ↦ (h'.1 z.1).get z.2) ⁻¹' T →
      S₀ ∩ h'.1.Dom = {z : X | ∃ y ∈ h'.1 z, y ∈ T} := fun {S₀ T} hEq ↦ Set.ext fun z ↦ by
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; constructor
    · rintro ⟨hzS, hzd⟩; exact ⟨_, Part.get_mem hzd, (Set.ext_iff.mp hEq ⟨z, hzd⟩).mp hzS⟩
    · rintro ⟨y, hy, hyT⟩; have hzd := (PFun.mem_dom _ _).mpr ⟨y, hy⟩
      exact ⟨(Set.ext_iff.mp hEq ⟨z, hzd⟩).mpr (by
        simpa [Part.mem_unique (Part.get_mem hzd) hy] using hyT), hzd⟩
  have haZ_dom : (h', (⟨{x}, isClosed_singleton⟩ : ClosedSets X)) ∈
      (closedPreimgProblem M.stdBallNum M.stdBallNum (closedSetRep M.stdBallNum)).dom := by
    obtain ⟨E, hEc, hEeq⟩ := isClosed_induced_iff.mp (isClosed_singleton.preimage hh'_cont)
    rw [Problem.dom_eq, Multifunction.dom_def, closedPreimgProblem_def]
    exact ⟨⟨E, hEc⟩, hpre_eq hEeq⟩
  obtain ⟨clPre, hclPre_mem, E₁, hE₁_rep, hE₁_eq⟩ := Problem.isPartialRealizer_iff.mp hFaZ
    (by rw [closedPreimgProblem_def]; exact mem_prod_interleave hh'_rep hclS) haZ_dom
  rw [closedPreimgProblem_def] at hE₁_rep hE₁_eq
  change E₁.1 ∩ h'.1.Dom = {z : X | ∃ y ∈ h'.1 z, y ∈ ({x} : Set X)} at hE₁_eq
  obtain ⟨clB1, hclB1_mem, hclB1⟩ := isRealizer_lift_iff.mp hFclB (mem_prod_interleave hp ht1)
  obtain ⟨clYx, hclYx_mem, hclYx⟩ := isRealizer_lift_iff.mp hFYcl hrYx
  obtain ⟨opB0, hopB0_mem, hopB0⟩ := isRealizer_lift_iff.mp hFopB (mem_prod_interleave hp ht0)
  have hvZ_dom : (h', (⟨Metric.ball x α₀, Metric.isOpen_ball⟩ : OpenSets X)) ∈
      (preimgProblem M.stdBallNum M.stdBallNum (closedSetRep M.stdBallNum)).dom := by
    obtain ⟨S₀, hS₀o, hS₀eq⟩ := isOpen_induced_iff.mp (Metric.isOpen_ball.preimage hh'_cont)
    rw [Problem.dom_eq, Multifunction.dom_def, preimgProblem_def]
    exact ⟨⟨S₀, hS₀o⟩, hpre_eq hS₀eq⟩
  obtain ⟨opPre, hopPre_mem, S₁, hS₁_rep, hS₁_eq⟩ := Problem.isPartialRealizer_iff.mp hFvZ
    (by rw [preimgProblem_def]; exact mem_prod_interleave hh'_rep hopB0) hvZ_dom
  rw [preimgProblem_def] at hS₁_rep hS₁_eq
  change S₁.1 ∩ h'.1.Dom = {z : X | ∃ y ∈ h'.1 z, y ∈ Metric.ball x α₀} at hS₁_eq
  obtain ⟨opS, hopS_mem, hS_rep⟩ := isRealizer_lift_iff.mp hFopI (mem_prod_interleave hopB0 hS₁_rep)
  let S : OpenSets X := ⟨Metric.ball x α₀ ∩ S₁.1, Metric.isOpen_ball.inter S₁.2⟩
  let D : ClosedSets X := ⟨Metric.closedBall x α₁ ∩ (E₁.1 ∩ (Y.1 ∪ {x})),
    Metric.isClosed_closedBall.inter (E₁.2.inter (hclosed _ hYx))⟩
  let C : ClosedSets X := ⟨(Y.1 ∪ {x}) ∩ S.1ᶜ, (hclosed _ hYx).inter S.2.isClosed_compl⟩
  have hS_cl : (⟨S.1ᶜ, S.2.isClosed_compl⟩ : ClosedSets X) ∈ closedSetRep M.stdBallNum opS := by
    rw [mem_closedSetRep_iff]; rw [mem_openSetRep_iff] at hS_rep; exact congrArg compl hS_rep
  have hD_eq : D.1 = S.1 ∩ (Y.1 ∪ {x}) := by
    ext z; simp only [D, S, Set.mem_inter_iff]; rw [← hh'_dom]; constructor
    · rintro ⟨hzB1, hzE1, hzDom⟩
      obtain ⟨y, hy, hyx⟩ : z ∈ {z : X | ∃ y ∈ h'.1 z, y ∈ ({x} : Set X)} :=
        hE₁_eq ▸ ⟨hzE1, hzDom⟩
      obtain rfl : x = y := hyx.symm
      have hzB0 : z ∈ Metric.ball x α₀ := by
        rw [Metric.mem_ball]; by_contra hge; push Not at hge
        have hz_ne : z ≠ x := fun hzx ↦ by rw [hzx, dist_self] at hge; linarith
        have hzY : z ∈ Y.1 := (hh'_dom ▸ hzDom : z ∈ Y.1 ∪ {x}).resolve_right hz_ne
        have hz_in : z ∈ (Y.1 ∩ {w : X | α₀ ≤ dist x w ∧ dist x w ≤ α₁}) ∪ {x} :=
          Or.inl ⟨hzY, by rw [dist_comm]; exact hge, by
            rw [dist_comm]; exact Metric.mem_closedBall.mp hzB1⟩
        exact hz_ne (Part.mem_unique (hh'_fix z hz_in) hy)
      have hzS1 : z ∈ S₁.1 := (hS₁_eq.symm ▸ ⟨x, hy, Metric.mem_ball_self hα₀_pos⟩ :
        z ∈ S₁.1 ∩ h'.1.Dom).1
      exact ⟨⟨hzB0, hzS1⟩, hzDom⟩
    · rintro ⟨⟨hzB0, hzS1⟩, hzDom⟩
      obtain ⟨y, hy, hyB0⟩ : z ∈ {z : X | ∃ y ∈ h'.1 z, y ∈ Metric.ball x α₀} :=
        hS₁_eq ▸ ⟨hzS1, hzDom⟩
      have hy_rng : y ∈ (Y.1 ∩ {w : X | α₀ ≤ dist x w ∧ dist x w ≤ α₁}) ∪ {x} :=
        hh'_rng ▸ ⟨z, hh'_dom ▸ hzDom, hy⟩
      have hy_eq : y = x := by
        rcases hy_rng with ⟨_, hα_le, _⟩ | rfl
        · rw [Metric.mem_ball, dist_comm] at hyB0; linarith
        · rfl
      have hzE1 : z ∈ E₁.1 := (hE₁_eq.symm ▸ ⟨y, hy, hy_eq⟩ : z ∈ E₁.1 ∩ h'.1.Dom).1
      exact ⟨Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hzB0).le.trans hα01.le), hzE1, hzDom⟩
  have hclD_mem : interleaveSeq clB1 (interleaveSeq clPre clYx) ∈ m_clD v := by
    dsimp only [m_clD, m_clB1, m_clPre, m_clYx, v]
    simp only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
    exact mem_pairMap hclB1_mem (mem_pairMap (Part.mem_bind_iff.mpr
      ⟨clS, Part.mem_bind_iff.mpr ⟨pS, hpS_mem, hclS_mem⟩, hclPre_mem⟩) hclYx_mem)
  have hclC_mem : interleaveSeq clYx opS ∈ m_clC v := by
    dsimp only [m_clC, m_clYx, m_opS, m_opB0, m_opPre, v]
    simp only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
    exact mem_pairMap hclYx_mem (Part.mem_bind_iff.mpr ⟨opB0, hopB0_mem,
      Part.mem_bind_iff.mpr ⟨opPre, Part.mem_bind_iff.mpr ⟨opB0, hopB0_mem, hopPre_mem⟩,
        hopS_mem⟩⟩)
  refine ⟨interleaveSeq (interleaveSeq clB1 (interleaveSeq clPre clYx)) (interleaveSeq clYx opS),
    mem_pairMap hclD_mem hclC_mem, D, C, ?_, ?_, ?_, fun _ hz ↦ hz.1, fun z hz ↦ ?_⟩
  · rw [t4Problem_def, Representation.mem_prod_iff, evenSubseq_interleaveSeq,
      oddSubseq_interleaveSeq]
    exact ⟨mem_closedSetRep_inter hclB1 (mem_closedSetRep_inter hE₁_rep hclYx),
      mem_closedSetRep_inter hclYx hS_cl⟩
  · exact Set.disjoint_left.mpr fun z hzD hzC ↦ hzC.2 (hD_eq ▸ hzD).1
  · have hx_fix : x ∈ h'.1 x := hh'_fix x (Or.inr rfl)
    have hxE1 : x ∈ E₁.1 := (hE₁_eq.symm ▸ ⟨x, hx_fix, rfl⟩ : x ∈ E₁.1 ∩ h'.1.Dom).1
    exact ⟨Metric.mem_closedBall_self (hα₀_pos.trans hα01).le, hxE1, Or.inr rfl⟩
  · by_cases hzS : z ∈ S.1
    · exact Or.inl (hD_eq.symm ▸ ⟨hzS, hz⟩)
    · exact Or.inr ⟨hz, hzS⟩

end Helpers

/-! ### Proposition 5 and Corollary 3 (`short5crev2.tex` L2344–2453) -/

section Converse

/-- **Proposition 5** (`short5crev2.tex` L2344–2443): on a computable metric space
with at least two points, if `Yset` consists of closed zero-dimensional sets with
`δY ≤ closedSetSubtypeRep`, computable singleton adjunction `γ`, and computable local closed-ball
compactness `β`, then computability of `retractSubspaceOp` (`E'`) implies computability of
`zdMinSepOp` (`M`). -/
theorem isComputableProblem_zdMinSepOp_of_retractSubspaceOp
    {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) [Nontrivial X]
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset})
    (hclosed : ∀ Y ∈ Yset, IsClosed Y)
    (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y)
    (hrep : RepLe δY (closedSetSubtypeRep M Yset hclosed))
    (hγ_mem : ∀ (x : X) (Y : {Y : Set X // Y ∈ Yset}), Y.1 ∪ {x} ∈ Yset)
    (hγ_comp : IsComputableMap (M.cauchyRep.prod δY) δY
      (PFun.lift fun p : X × {Y : Set X // Y ∈ Yset} ↦
        (⟨p.2.1 ∪ {p.1}, hγ_mem p.1 p.2⟩ : {Y : Set X // Y ∈ Yset})))
    (hβ_comp : ∀ (x : X) (n : ℕ) (Y : {Y : Set X // Y ∈ Yset}),
      IsCompact (Y.1 ∩ Metric.closedBall x ((2 : ℝ) ^ (-(n : ℤ)))))
    (hβ_map : IsComputableMap
      ((M.cauchyRep.prod Representation.natRep).prod δY) M.minCoverRep
      (PFun.lift fun p : (X × ℕ) × {Y : Set X // Y ∈ Yset} ↦
        (⟨p.2.1 ∩ Metric.closedBall p.1.1 ((2 : ℝ) ^ (-(p.1.2 : ℤ))),
          hβ_comp p.1.1 p.1.2 p.2⟩ : CompactSets X)))
    (hE' : IsComputableProblem (retractSubspaceOp M δY)) :
    IsComputableProblem (zdMinSepOp M δY) := by
  obtain ⟨F₁, hF₁_c, hF₁⟩ := exists_computable_annulus_retract M δY hclosed hdim hγ_mem hγ_comp
    hβ_comp hβ_map hE'
  obtain ⟨F₂, hF₂_c, hF₂⟩ := exists_computable_clopen_sep_pair M δY hclosed hrep
  obtain ⟨Ft4, hFt4_c, hFt4⟩ := isComputableProblem_iff.mp (isComputableProblem_t4Problem M)
  obtain ⟨FopI, hFopI_c, hFopI⟩ := isComputableMap_iff.mp (isComputableMap_openSet_inter M)
  let F_t4' : (ℕ → ℕ) →. (ℕ → ℕ) := fun w ↦
    (F₁ w).bind fun out₁ ↦ (F₂ (interleaveSeq (evenSubseq (evenSubseq w)) out₁)).bind Ft4
  have hF_t4'_c : IsType2Computable F_t4' :=
    t2_bind_interleave (t2_e (t2_e .id)) hF₁_c (hFt4_c.comp hF₂_c)
  let F_out : (ℕ → ℕ) →. (ℕ → ℕ) := fun w ↦
    (F_t4' w).bind fun vw ↦
      (FopI (interleaveSeq (evenSubseq vw) (oddSubseq (evenSubseq w)))).map fun v' ↦
        interleaveSeq v' (oddSubseq vw)
  have hF_out_c : IsType2Computable F_out := by
    simpa only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq] using t2_bind_withInput hF_t4'_c
      (t2_pairMapTotal_right
        (t2_compFn hFopI_c (t2_interleave (t2_e (t2_o .id)) (t2_o (t2_e (t2_e .id)))))
        (t2_o (t2_o .id)))
  refine isComputableProblem_iff.mpr ⟨F_out, hF_out_c, Problem.isPartialRealizer_iff.mpr
    fun w xUY hw hdom ↦ ?_⟩
  rcases xUY with ⟨⟨x, U⟩, Y⟩
  obtain ⟨⟨_, _⟩, hmem⟩ := hdom; obtain ⟨hxU, _⟩ := mem_zdMinSepOp_iff.mp hmem
  obtain ⟨out₁, hout₁_mem, α₀, α₁, h', hα₀_pos, hα01, hcl_sub, ht0, ht1, hh'_rep, hh'_cont,
    hh'_dom, hh'_rng, hh'_fix, hrYx⟩ := hF₁ hw hxU
  have hw' := hw
  rw [zdMinSepOp_ρX, Representation.mem_prod_iff, Representation.mem_prod_iff] at hw'
  obtain ⟨⟨hp, hq⟩, _⟩ := hw'
  obtain ⟨cd, hcd_mem, D, C, hDC_rep, hDC_disj, hxD, hD_sub, hYx_sub⟩ :=
    hF₂ hp hα₀_pos hα01 ht0 ht1 hh'_rep hh'_cont hh'_dom hh'_rng hh'_fix hrYx
  obtain ⟨vw, hvw_mem, ⟨V, W⟩, hVW_rep, hVW_mem⟩ := Problem.isPartialRealizer_iff.mp hFt4
    hDC_rep ((t4Problem_dom M).mpr hDC_disj)
  rw [t4Problem_def, Representation.mem_prod_iff] at hVW_rep; rw [t4Problem_def] at hVW_mem
  obtain ⟨hDV, hCW, hVW_disj⟩ := hVW_mem
  obtain ⟨v', hv'_mem, hV'_rep⟩ := isRealizer_lift_iff.mp hFopI (mem_prod_interleave hVW_rep.1 hq)
  let V' : OpenSets X := ⟨V.1 ∩ U.1, V.2.inter U.2⟩
  refine ⟨interleaveSeq v' (oddSubseq vw), Part.mem_bind_iff.mpr ⟨vw, Part.mem_bind_iff.mpr
    ⟨out₁, hout₁_mem, Part.mem_bind_iff.mpr ⟨cd, hcd_mem, hvw_mem⟩⟩,
    (Part.mem_map_iff _).mpr ⟨v', hv'_mem, rfl⟩⟩, (V', W), ?_, ?_⟩
  · rw [zdMinSepOp_ρY, Representation.mem_prod_iff, evenSubseq_interleaveSeq,
      oddSubseq_interleaveSeq]
    exact ⟨hV'_rep, hVW_rep.2⟩
  · rw [mem_zdMinSepOp_iff]
    refine ⟨hxU, ⟨hDV hxD, hxU⟩, Set.inter_subset_right, fun z hzY ↦ ?_,
      hVW_disj.mono_left Set.inter_subset_left⟩
    rcases hYx_sub (Or.inl hzY) with hzD | hzC
    · exact Or.inl ⟨hDV hzD, hcl_sub (hD_sub hzD)⟩
    · exact Or.inr (hCW hzC)

/-- **Corollary 3** (`short5crev2.tex` L2446–2453): under the assumptions of Proposition 5,
computability of the subspace retract problem `retractSubspaceOp` (`E'`) is
equivalent to uniform effective zero-dimensionality of `(Yset, δY)`. -/
theorem isComputableProblem_retractSubspaceOp_iff_uniformlyEffectivelyZeroDim
    {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset})
    (hclosed : ∀ Y ∈ Yset, IsClosed Y)
    (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y)
    (hrep : RepLe δY (closedSetSubtypeRep M Yset hclosed))
    (hγ_mem : ∀ (x : X) (Y : {Y : Set X // Y ∈ Yset}), Y.1 ∪ {x} ∈ Yset)
    (hγ_comp : IsComputableMap (M.cauchyRep.prod δY) δY
      (PFun.lift fun p : X × {Y : Set X // Y ∈ Yset} ↦
        (⟨p.2.1 ∪ {p.1}, hγ_mem p.1 p.2⟩ : {Y : Set X // Y ∈ Yset})))
    (hβ_comp : ∀ (x : X) (n : ℕ) (Y : {Y : Set X // Y ∈ Yset}),
      IsCompact (Y.1 ∩ Metric.closedBall x ((2 : ℝ) ^ (-(n : ℤ)))))
    (hβ_map : IsComputableMap
      ((M.cauchyRep.prod Representation.natRep).prod δY) M.minCoverRep
      (PFun.lift fun p : (X × ℕ) × {Y : Set X // Y ∈ Yset} ↦
        (⟨p.2.1 ∩ Metric.closedBall p.1.1 ((2 : ℝ) ^ (-(p.1.2 : ℤ))),
          hβ_comp p.1.1 p.1.2 p.2⟩ : CompactSets X))) :
    IsComputableProblem (retractSubspaceOp M δY) ↔ UniformlyEffectivelyZeroDim M δY := by
  have htfae := zeroDimSubsets_computable_tfae M δY hclosed hdim hrep
  refine ⟨fun hE' ↦ (htfae.out 3 7).mp ?_, fun hU ↦
    isComputableProblem_retractSubspaceOp M δY hclosed hdim hrep ((htfae.out 5 7).mpr hU)⟩
  by_cases hnt : Nontrivial X
  · exact isComputableProblem_zdMinSepOp_of_retractSubspaceOp M δY hclosed hdim hrep hγ_mem
      hγ_comp hβ_comp hβ_map hE'
  · have hss : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
    have hzero : IsType2Computable (fun _ : ℕ → ℕ ↦ Part.some (fun _ : ℕ ↦ (0 : ℕ))) :=
      isType2Computable_of_prefixRead (cK 0) (computable₂_mk (cK 0) fun _ _ ↦ rfl) fun _ _ ↦ rfl
    refine isComputableProblem_iff.mpr ⟨_, t2_interleave (t2_o (t2_e .id)) hzero,
      Problem.isPartialRealizer_iff.mpr fun w xUY hw hdom ↦ ?_⟩
    rcases xUY with ⟨⟨x, U⟩, Y⟩
    obtain ⟨⟨_, _⟩, hmem⟩ := hdom; obtain ⟨hxU, _⟩ := mem_zdMinSepOp_iff.mp hmem
    rw [zdMinSepOp_ρX, Representation.mem_prod_iff, Representation.mem_prod_iff] at hw
    have hempty : (⟨∅, isOpen_empty⟩ : OpenSets X) ∈ openSetRep M.stdBallNum (fun _ ↦ 0) :=
      mem_openSetRep_iff.mpr (Set.ext fun z ↦ by simp [mem_openSetOfName_iff])
    refine ⟨_, Part.mem_some _, (U, ⟨∅, isOpen_empty⟩), ?_, ?_⟩
    · rw [zdMinSepOp_ρY, Representation.mem_prod_iff, evenSubseq_interleaveSeq,
        oddSubseq_interleaveSeq]
      exact ⟨hw.1.2, hempty⟩
    · rw [mem_zdMinSepOp_iff]
      exact ⟨hxU, hxU, Set.Subset.rfl, fun y _ ↦ Or.inl ((Subsingleton.elim y x).symm ▸ hxU),
        Set.disjoint_empty _⟩

end Converse

end Papers.arxiv_1801_10280
