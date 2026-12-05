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

public import Papers.arxiv_1801_10280.DugundjiConstruction
public import Papers.arxiv_1801_10280.ZeroDimSubsets

import PaperLib.Computability.Primrec.NormalForm
import Papers.arxiv_1801_10280.CompTools

/-!
# Relative Dugundji Systems and Retracts for Zero-Dimensional Sets

This module formalizes Section 4 (Part 1) of Robert Kenny, *"Dugundji
systems and a retract characterization of effective zero-dimensionality"* (`arXiv:1801.10280v5`):
- Basis-shift commutation `inducedBasisNum_shift`, `IsRelDugundjiSys`, `RelDugundjiSys`,
  `RelDugundjiSysPair`, `ClosedSubpair`, `relDugundjiProj`, `relDugundjiPairRep`,
  `relDugundjiSysRep`.
- Proposition 4: `zdRelDugundjiOp`, `zdRelDugundjiOp_dom`,
  `isComputableProblem_zdRelDugundjiOp`.
- Theorem 1: `retractSubspaceOp`, `retractSubspaceOp_dom`,
  `isComputableProblem_retractSubspaceOp`.

## Source correspondence
- `short5crev2.tex`, Section 4: Definition 4 (L1843–1865);
  Proposition 4 (L1866–1886, proof L1907–1997); Theorem 1 (L2029–2151).
-/

public section

open scoped Topology ENNReal
open Weihrauch Computability TopologicalSpace

namespace Papers.arxiv_1801_10280

/-! ### Internal stream, encoding, and metric approximation helpers -/

section Helpers

private lemma cK {α β : Type*} [Primcodable α] [Primcodable β] (b : β) :
    Computable (fun _ : α ↦ b) := Computable.const b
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
private lemma t2_pairMapTotal {f : (ℕ → ℕ) → ℕ → ℕ} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hf : IsType2Computable (fun p ↦ Part.some (f p))) (hF : IsType2Computable F) :
    IsType2Computable (fun p ↦ (F p).map fun q ↦ interleaveSeq (f p) q) := by
  simpa only [pairStream_eq_interleaveSeq, Part.bind_some] using hf.pair hF
private lemma t2_bind_withInput {F G : (ℕ → ℕ) →. (ℕ → ℕ)} (hF : IsType2Computable F)
    (hG : IsType2Computable G) :
    IsType2Computable (fun w ↦ (F w).bind fun a ↦ G (interleaveSeq w a)) :=
  (funext fun w ↦ Part.bind_map (interleaveSeq w) (F w) G :
    (fun w ↦ ((F w).map (interleaveSeq w)).bind G) = _) ▸ hG.comp (t2_pairMapTotal .id hF)
private lemma list_getD_le_encode : ∀ (l : List ℕ) (r : ℕ), l.getD r 0 ≤ Encodable.encode l
  | [], _ => Nat.zero_le _ | a :: _, 0 => (Nat.left_le_pair a _).trans (Nat.le_succ _)
  | _ :: l, r + 1 => (list_getD_le_encode l r).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))
private lemma epField_le (r j : ℕ) : epField r j ≤ j := by
  rw [epField_apply, decList_apply, Denumerable.decode_eq_ofNat, Option.getD_some]
  simpa [Denumerable.encode_ofNat] using list_getD_le_encode (Denumerable.ofNat (List ℕ) j) r
private lemma listGet_eval {φ : List ℕ → List ℕ} (hφ : IsPrefixMonotone φ) {st q : ℕ → ℕ}
    (hq : q ∈ evalWordMachine φ st) {n l : ℕ} (hl : 1 ≤ listGetNat (φ (prefixWord st n)) l) :
    listGetNat (φ (prefixWord st n)) l = q l := by
  have hlt : l < (φ (prefixWord st n)).length := by
    by_contra hn; rw [listGetNat_apply, List.getElem?_eq_none_iff.mpr (by omega)] at hl; simp at hl
  obtain ⟨n', hn'⟩ := (hφ.mem_evalWordMachine_iff_exists_getElem?.mp hq) l
  rw [listGetNat_apply, List.getElem?_eq_getElem hlt]; exact Option.some.inj ((hφ.getElem?_eq_some
    (prefixWord_isPrefix_iff.mpr (le_max_left n n')) (List.getElem?_eq_getElem hlt)).symm.trans
    (hφ.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_right n n')) hn'))
private lemma two_zpow_neg (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ)⁻¹ ^ k := by
  rw [zpow_neg, zpow_natCast, inv_pow]
private lemma two_zpow_succ_neg (j : ℕ) : (2 : ℝ) ^ (-(j : ℤ) + 1) = (2 : ℝ) / (2 : ℝ) ^ j := by
  rw [show (-(j:ℤ)+1) = 1 + -(j:ℤ) by omega, zpow_add₀ (by norm_num), zpow_one, zpow_neg,
    zpow_natCast, div_eq_mul_inv]
private lemma pow2_lt (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ ℓ : ℕ, c * (2 : ℝ)⁻¹ ^ ℓ < ε :=
  (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity)
    (by norm_num)).const_mul c).eventually (gt_mem_nhds (by simpa using hε))).exists
private lemma pow2_succ_lt {ε : ℝ} (hε : 0 < ε) : ∃ j : ℕ, (2 : ℝ) ^ (-(j : ℤ) + 1) < ε :=
  let ⟨j, hj⟩ := pow2_lt 2 hε; ⟨j, by rwa [two_zpow_succ_neg, div_eq_mul_inv, ← inv_pow]⟩
private lemma ex_dense {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) (x : X)
    {ε : ℝ} (hε : 0 < ε) : ∃ c : ℕ, dist x (M.denseSeq c) < ε :=
  let ⟨_, ⟨c, rfl⟩, h⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq x) ε hε; ⟨c, h⟩
private lemma mem_cRep_succ {Y : Type*} [MetricSpace Y] {MY : ComputableMetricSpace Y}
    {q : ℕ → ℕ} {y : Y} (hb : ∀ i : ℕ, dist y (MY.denseSeq (q i)) < (2 : ℝ) ^ (-((i+1:ℕ):ℤ))) :
    y ∈ MY.cauchyRep q := by
  rw [MY.mem_cauchyRep_iff, MY.isRapidCauchy_def, Metric.tendsto_atTop]
  refine ⟨fun i j ↦ ?_, fun ε hε ↦ ?_⟩
  · have hle k (hk : min i j ≤ k) := (hb k).trans_le (zpow_le_zpow_right₀ (by norm_num)
      (by omega : -((k + 1 : ℕ) : ℤ) ≤ -((min i j + 1 : ℕ) : ℤ)))
    have hadd : (2:ℝ)^(-((min i j+1:ℕ):ℤ)) + (2:ℝ)^(-((min i j+1:ℕ):ℤ)) =
        (2:ℝ)^(-((min i j:ℕ):ℤ)) := by
      rw [← two_mul, show (-((min i j:ℕ):ℤ)) = 1 + -((min i j+1:ℕ):ℤ) by omega,
        zpow_add₀ (by norm_num), zpow_one]
    rw [← Nat.cast_min, ← hadd]; exact (dist_triangle _ y _).trans_lt (add_lt_add
      (by rw [dist_comm]; exact hle i (min_le_left i j)) (hle j (min_le_right i j)))
  · obtain ⟨N, hN⟩ := pow2_lt 1 hε; refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_comm]
    exact (hb n).trans_le ((zpow_le_zpow_right₀ (by norm_num)
      (by omega : -((n + 1 : ℕ) : ℤ) ≤ -(N : ℤ))).trans (by rw [two_zpow_neg]; simpa using hN.le))
private abbrev IsDistApprox {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (μ : ℕ → ℕ → ℚ) : Prop := ∀ i j ℓ : ℕ,
  |dist (M.denseSeq i) (M.denseSeq j) - (μ (Nat.pair i j) ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ))
private theorem ex_distApprox {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    ∃ μ : ℕ → ℕ → ℚ, Computable₂ μ ∧ IsDistApprox M μ :=
  let ⟨μ, hc, ha⟩ := isComputableMap_nat_cauchyRepReal_iff.mp
    (M.computable_dist.comp_total isComputableMap_natRep_unpair)
  ⟨μ, hc, fun i j ℓ ↦ by simpa using ha (Nat.pair i j) ℓ⟩
private def zbChk (μ : ℕ → ℕ → ℚ) (c d ℓ : ℕ) : Bool :=
  decide (μ (Nat.pair c.unpair.1 d.unpair.1) ℓ + (2:ℚ)⁻¹ ^ ℓ + posRatNum c.unpair.2 <
    posRatNum d.unpair.2)
private lemma comp_zbChk {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable fun p : ℕ × (ℕ × ℕ) ↦ zbChk μ p.1 p.2.1 p.2.2 :=
  (computable_rat_lt_decide.comp ((computable_rat_add.comp (computable_rat_add.comp (hμ.comp
    (computable_natPair.comp (computable_unpair1.comp c1) (computable_unpair1.comp (c1.comp c2)))
    (c2.comp c2)) (computable_rat_pow.comp (cK ((2 : ℚ)⁻¹)) (c2.comp c2)))
    (computable_posRatNum.comp (computable_unpair2.comp c1))).pair
    (computable_posRatNum.comp (computable_unpair2.comp (c1.comp c2))))).of_eq fun _ ↦ rfl
private lemma mem_of_zb {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) {c d ℓ : ℕ} (h : zbChk μ c d ℓ = true)
    {x : X} (hx : x ∈ M.stdBallNum c) : x ∈ M.stdBallNum d :=
  (isFormalInclusion_iff.mp M.isFormalInclusion_stdBall) (by
    have hq : ((μ (Nat.pair c.unpair.1 d.unpair.1) ℓ + (2:ℚ)⁻¹ ^ ℓ +
        posRatNum c.unpair.2 : ℚ) : ℝ) < (posRatNum d.unpair.2 : ℝ) := by
      exact_mod_cast (decide_eq_true_iff.mp h)
    push_cast at hq; rw [← two_zpow_neg] at hq; rw [M.stdBallFormalIncl_def]
    linarith [sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hμ c.unpair.1 d.unpair.1 ℓ)).1]) hx
private lemma ex_zb {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) {c d : ℕ} (h : M.stdBallFormalIncl c d) :
    ∃ ℓ : ℕ, zbChk μ c d ℓ = true := by
  rw [M.stdBallFormalIncl_def] at h; obtain ⟨ℓ, hℓ⟩ := pow2_lt 2 (sub_pos.mpr h)
  have := (abs_sub_le_iff.mp (hμ c.unpair.1 d.unpair.1 ℓ)).2
  exact ⟨ℓ, decide_eq_true (by exact_mod_cast (by
    push_cast; rw [← two_zpow_neg] at hℓ ⊢; linarith :
      ((μ (Nat.pair c.unpair.1 d.unpair.1) ℓ + (2:ℚ)⁻¹ ^ ℓ + posRatNum c.unpair.2 : ℚ) : ℝ) <
        (posRatNum d.unpair.2 : ℝ)))⟩

end Helpers

/-! ### Relative Dugundji systems, subpairs, and representations (Definition 4, L1843–1865) -/

section Definitions

/-- Commutation of basis shift and subspace restriction `(α_A)' = (α')_A` (L1863–1864). -/
theorem inducedBasisNum_shift {X : Type*} [TopologicalSpace X] (α : BasisNumbering X)
    (A : Set X) : (inducedBasisNum α A).shift = inducedBasisNum α.shift A :=
  (show ∀ {β₁ β₂ : BasisNumbering A}, β₁.toFun = β₂.toFun → β₁ = β₂ from by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl) <| funext fun
    | 0 => by simp [BasisNumbering.shift_zero, inducedBasisNum_apply, α.shift_zero]
    | _ + 1 => by
      rw [BasisNumbering.shift_succ, inducedBasisNum_apply, inducedBasisNum_apply, α.shift_succ]

/-- Pointwise evaluation of `(inducedBasisNum α A).shift n`. -/
theorem inducedBasisNum_shift_apply {X : Type*} [TopologicalSpace X] (α : BasisNumbering X)
    (A : Set X) (n : ℕ) : (inducedBasisNum α A).shift n = inducedBasisNum α.shift A n :=
  congrArg (fun b : BasisNumbering A ↦ b n) (inducedBasisNum_shift α A)

/-- Open sets decoded by `openSetOfName` under `inducedBasisNum α A` equal
`A ∩ openSetOfName α p`. -/
theorem openSetOfName_inducedBasisNum {X : Type*} [TopologicalSpace X] (α : BasisNumbering X)
    (A : Set X) (p : ℕ → ℕ) :
    openSetOfName (inducedBasisNum α A) p = (Subtype.val : A → X) ⁻¹' openSetOfName α p := by
  ext ⟨x, hx⟩; simp [mem_openSetOfName_iff, inducedBasisNum_apply]

/-- Predicate that `((V_i)_i, (y_i)_i)` is a Dugundji system relative to `A` (L1845–1846). -/
def IsRelDugundjiSys {X : Type*} [MetricSpace X] (A : Set X) (V : ℕ → OpenSets X) (y : ℕ → X) :
    Prop := ∃ hy : ∀ i : ℕ, y i ∈ A,
  IsDugundjiSystem 1 (⋃ i : ℕ, (Subtype.val : A → X) ⁻¹' (V i).1)ᶜ
    (fun i ↦ ⟨(Subtype.val : A → X) ⁻¹' (V i).1, (V i).2.preimage continuous_subtype_val⟩)
    (fun i ↦ ⟨y i, hy i⟩)

/-- Definitional equality for `IsRelDugundjiSys`. -/
theorem isRelDugundjiSys_def {X : Type*} [MetricSpace X] (A : Set X) (V : ℕ → OpenSets X)
    (y : ℕ → X) : IsRelDugundjiSys A V y = (∃ hy : ∀ i : ℕ, y i ∈ A,
      IsDugundjiSystem 1 (⋃ i : ℕ, (Subtype.val : A → X) ⁻¹' (V i).1)ᶜ
        (fun i ↦ ⟨(Subtype.val : A → X) ⁻¹' (V i).1, (V i).2.preimage continuous_subtype_val⟩)
        (fun i ↦ ⟨y i, hy i⟩)) := by rfl

/-- Unfolding equivalence for `IsRelDugundjiSys`. -/
theorem isRelDugundjiSys_iff {X : Type*} [MetricSpace X] {A : Set X} {V : ℕ → OpenSets X}
    {y : ℕ → X} : IsRelDugundjiSys A V y ↔ ∃ hy : ∀ i : ℕ, y i ∈ A,
      IsDugundjiSystem 1 (⋃ i : ℕ, (Subtype.val : A → X) ⁻¹' (V i).1)ᶜ
        (fun i ↦ ⟨(Subtype.val : A → X) ⁻¹' (V i).1, (V i).2.preimage continuous_subtype_val⟩)
        (fun i ↦ ⟨y i, hy i⟩) := Iff.rfl

/-- `D(X, A)`: the space of Dugundji systems relative to `A` (L1845–1846). -/
abbrev RelDugundjiSys (X : Type*) [MetricSpace X] (A : Set X) :=
  {Vy : (ℕ → OpenSets X) × (ℕ → X) // IsRelDugundjiSys A Vy.1 Vy.2}

/-- Every `D : RelDugundjiSys X A` restricts to a locally finite collection on `A`. -/
theorem RelDugundjiSys.isLFInUnion_subspace {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {A : Set X} (D : RelDugundjiSys X A) :
    IsLFInUnion (inducedBasisNum M.stdBallNum A).shift
      (fun i ↦ (Subtype.val : A → X) ⁻¹' (D.1.1 i).1) := by
  rw [isLFInUnion_def]; intro x i hxi
  obtain ⟨U, hUo, hxU, hfin⟩ := D.2.choose_spec.locallyFinite_union x (Set.mem_iUnion.mpr ⟨i, hxi⟩)
  obtain ⟨_, ⟨a, rfl⟩, hxa, haU⟩ := (inducedBasisNum M.stdBallNum A).shift
    |>.isTopologicalBasis_range.exists_subset_of_mem_open hxU hUo
  exact ⟨a, hfin.toFinset, hxa, fun j ⟨z, hzj, hza⟩ ↦ hfin.mem_toFinset.mpr ⟨z, hzj, haU hza⟩⟩

/-- `E := ⋃_{A ∈ Yset} {A} × D(X, A)` (Section 4, L1849–1850). -/
abbrev RelDugundjiSysPair (X : Type*) [MetricSpace X] (Yset : Set (Set X)) :=
  Σ A : {Y : Set X // Y ∈ Yset}, RelDugundjiSys X A.1

/-- `F := {(A, B) ∈ Yset × ClosedSets X | B.Nonempty ∧ B ⊆ A}` (Section 4, L1851). -/
abbrev ClosedSubpair (X : Type*) [TopologicalSpace X] (Yset : Set (Set X)) :=
  {AB : {Y : Set X // Y ∈ Yset} × ClosedSets X // AB.2.1.Nonempty ∧ AB.2.1 ⊆ AB.1.1}

/-- Projection `π' : E → F` mapping `(A; (V_i)_i, (y_i)_i)` to `(A, A \ ⋃_i V_i)` (L1852). -/
def relDugundjiProj {X : Type*} [MetricSpace X] {Yset : Set (Set X)}
    (hclosed : ∀ Y ∈ Yset, IsClosed Y) (D : RelDugundjiSysPair X Yset) : ClosedSubpair X Yset :=
  ⟨(D.1, ⟨D.1.1 \ ⋃ i : ℕ, (D.2.1.1 i).1,
      (hclosed D.1.1 D.1.2).sdiff (isOpen_iUnion fun i ↦ (D.2.1.1 i).2)⟩),
    let ⟨x, hx⟩ := D.2.2.choose_spec.nonempty_A; ⟨x.1, x.2, fun h ↦ hx (by simpa using h)⟩,
    Set.sdiff_subset⟩

/-- Definitional equality for `relDugundjiProj`. -/
theorem relDugundjiProj_def {X : Type*} [MetricSpace X] {Yset : Set (Set X)}
    (hclosed : ∀ Y ∈ Yset, IsClosed Y) (D : RelDugundjiSysPair X Yset) :
    relDugundjiProj hclosed D = ⟨(D.1, ⟨D.1.1 \ ⋃ i : ℕ, (D.2.1.1 i).1,
      (hclosed D.1.1 D.1.2).sdiff (isOpen_iUnion fun i ↦ (D.2.1.1 i).2)⟩),
      let ⟨_, hD⟩ := isRelDugundjiSys_iff.mp D.2.2; let ⟨x, hx⟩ := hD.nonempty_A
      ⟨x.1, x.2, fun h ↦ hx (by simpa using h)⟩, Set.sdiff_subset⟩ := by rfl

/-- Ambient set component of `relDugundjiProj`. -/
@[simp] theorem relDugundjiProj_fst {X : Type*} [MetricSpace X] {Yset : Set (Set X)}
    (hclosed : ∀ Y ∈ Yset, IsClosed Y) (D : RelDugundjiSysPair X Yset) :
    (relDugundjiProj hclosed D).1.1 = D.1 := by rfl

/-- Closed subset component of `relDugundjiProj`. -/
@[simp] theorem relDugundjiProj_snd_val {X : Type*} [MetricSpace X] {Yset : Set (Set X)}
    (hclosed : ∀ Y ∈ Yset, IsClosed Y) (D : RelDugundjiSysPair X Yset) :
    (relDugundjiProj hclosed D).1.2.1 = D.1.1 \ ⋃ i : ℕ, (D.2.1.1 i).1 := by rfl

/-- Representation `δ_5 := [δ_Y, δ_range ⊓ δ_dist^>]|^F` of `ClosedSubpair` (L1854). -/
noncomputable def relDugundjiPairRep {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    Representation (ClosedSubpair X Yset) :=
  (δY.prod M.rangeDistRep).subtype fun AB ↦ AB.2.1.Nonempty ∧ AB.2.1 ⊆ AB.1.1

/-- Definitional equality for `relDugundjiPairRep`. -/
theorem relDugundjiPairRep_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) : relDugundjiPairRep M δY =
      (δY.prod M.rangeDistRep).subtype fun AB ↦ AB.2.1.Nonempty ∧ AB.2.1 ⊆ AB.1.1 := by rfl

/-- Membership characterization for `relDugundjiPairRep`. -/
@[simp] theorem mem_relDugundjiPairRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}} {w : ℕ → ℕ} {AB : ClosedSubpair X Yset} :
    AB ∈ relDugundjiPairRep M δY w ↔
      AB.1.1 ∈ δY (evenSubseq w) ∧ AB.1.2 ∈ M.rangeDistRep (oddSubseq w) := by
  rw [relDugundjiPairRep_def, Representation.mem_subtype_iff, Representation.mem_prod_iff]

/-- Restriction of `(D.2.1.1 i)_i` to `LF' IsOpen (inducedBasisNum M.stdBallNum D.1.1).shift`. -/
def RelDugundjiSysPair.toSubLF {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (D : RelDugundjiSysPair X Yset) :
    LF' IsOpen (inducedBasisNum M.stdBallNum D.1.1).shift :=
  ⟨fun i ↦ ⟨(Subtype.val : D.1.1 → X) ⁻¹' (D.2.1.1 i).1,
      (D.2.1.1 i).2.preimage continuous_subtype_val⟩, D.2.isLFInUnion_subspace M,
    isOpen_iUnion fun i ↦ (D.2.1.1 i).2.preimage continuous_subtype_val⟩

/-- Definitional equality for `RelDugundjiSysPair.toSubLF`. -/
theorem RelDugundjiSysPair.toSubLF_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (D : RelDugundjiSysPair X Yset) : D.toSubLF M =
      ⟨fun i ↦ ⟨(Subtype.val : D.1.1 → X) ⁻¹' (D.2.1.1 i).1,
        (D.2.1.1 i).2.preimage continuous_subtype_val⟩, D.2.isLFInUnion_subspace M,
        isOpen_iUnion fun i ↦ (D.2.1.1 i).2.preimage continuous_subtype_val⟩ := by rfl

private noncomputable def repOfUnique {α : Type*} (P : (ℕ → ℕ) → α → Prop)
    (huniq : ∀ ⦃w a b⦄, P w a → P w b → a = b) (hsurj : ∀ a, ∃ w, P w a) : Representation α where
  toPFun w := ⟨∃ a, P w a, fun h ↦ Classical.choose h⟩
  surjective a := let ⟨w, hw⟩ := hsurj a; ⟨w, ⟨a, hw⟩, huniq (Classical.choose_spec ⟨a, hw⟩) hw⟩
private lemma mem_repOfUnique_iff {α : Type*} {P : (ℕ → ℕ) → α → Prop}
    {huniq : ∀ ⦃w a b⦄, P w a → P w b → a = b} {hsurj : ∀ a, ∃ w, P w a} {w : ℕ → ℕ}
    {a : α} : a ∈ repOfUnique P huniq hsurj w ↔ P w a :=
  ⟨fun ⟨h, he⟩ ↦ he ▸ Classical.choose_spec h,
    fun ha ↦ ⟨⟨a, ha⟩, huniq (Classical.choose_spec _) ha⟩⟩

/-- Representation `δ_6` of `RelDugundjiSysPair` encoding `⟨p, p̃, q̃, r, s, t⟩` (L1855–1865). -/
noncomputable def relDugundjiSysRep {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    Representation (RelDugundjiSysPair X Yset) :=
  repOfUnique (fun w D ↦ D.1 ∈ δY (evenSubseq w) ∧
    D.2.1.1 ∈ (openSetRep M.stdBallNum).seqRep (evenSubseq (oddSubseq w)) ∧
    D.toSubLF M ∈ lfRep2 (openSetRep (inducedBasisNum M.stdBallNum D.1.1))
      (inducedBasisNum M.stdBallNum D.1.1).shift
      (inducedBasisNum M.stdBallNum D.1.1).shift_exists_empty
      (interleaveSeq (evenSubseq (oddSubseq (oddSubseq w))) (interleaveSeq
        (evenSubseq (oddSubseq (oddSubseq (oddSubseq w))))
        (evenSubseq (oddSubseq (oddSubseq (oddSubseq (oddSubseq w))))))) ∧
    D.2.1.2 ∈ M.cauchyRep.seqRep (oddSubseq (oddSubseq (oddSubseq (oddSubseq (oddSubseq w))))))
    (fun _ ⟨_, ⟨⟨_, _⟩, _⟩⟩ ⟨_, ⟨⟨_, _⟩, _⟩⟩ h1 h2 ↦ by
      obtain rfl := Part.mem_unique h1.1 h2.1; obtain rfl := Part.mem_unique h1.2.1 h2.2.1
      obtain rfl := Part.mem_unique h1.2.2.2 h2.2.2.2; rfl)
    (fun D ↦ by
      obtain ⟨p, hp⟩ := δY.exists_mem D.1; obtain ⟨t, ht⟩ := M.cauchyRep.seqRep.exists_mem D.2.1.2
      obtain ⟨pT, hpT⟩ := (openSetRep M.stdBallNum).seqRep.exists_mem D.2.1.1
      obtain ⟨w_lf, hw_lf⟩ := (lfRep2 (openSetRep (inducedBasisNum M.stdBallNum D.1.1))
        (inducedBasisNum M.stdBallNum D.1.1).shift
        (inducedBasisNum M.stdBallNum D.1.1).shift_exists_empty).exists_mem (D.toSubLF M)
      have hii (u : ℕ → ℕ) : interleaveSeq (evenSubseq u) (oddSubseq u) = u := by
        rw [← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq, ← pairStream_eq_interleaveSeq,
          pairStream_fstStream_sndStream]
      exact ⟨interleaveSeq p (interleaveSeq pT (interleaveSeq (evenSubseq w_lf) (interleaveSeq
        (evenSubseq (oddSubseq w_lf)) (interleaveSeq (oddSubseq (oddSubseq w_lf)) t)))), by
        simpa only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq, hii] using
          ⟨hp, hpT, hw_lf, ht⟩⟩)

/-- Definitional equality for `relDugundjiSysRep`. -/
theorem relDugundjiSysRep_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) (w : ℕ → ℕ) :
    relDugundjiSysRep M δY w = ⟨∃ D : RelDugundjiSysPair X Yset, D.1 ∈ δY (evenSubseq w) ∧
      D.2.1.1 ∈ (openSetRep M.stdBallNum).seqRep (evenSubseq (oddSubseq w)) ∧
      D.toSubLF M ∈ lfRep2 (openSetRep (inducedBasisNum M.stdBallNum D.1.1))
        (inducedBasisNum M.stdBallNum D.1.1).shift
        (inducedBasisNum M.stdBallNum D.1.1).shift_exists_empty
        (interleaveSeq (evenSubseq (oddSubseq (oddSubseq w))) (interleaveSeq
          (evenSubseq (oddSubseq (oddSubseq (oddSubseq w))))
          (evenSubseq (oddSubseq (oddSubseq (oddSubseq (oddSubseq w))))))) ∧
      D.2.1.2 ∈ M.cauchyRep.seqRep (oddSubseq (oddSubseq (oddSubseq (oddSubseq (oddSubseq w))))),
      fun h ↦ Classical.choose h⟩ := by rfl

/-- Membership characterization for `relDugundjiSysRep`. -/
@[simp] theorem mem_relDugundjiSysRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}} {w : ℕ → ℕ} {D : RelDugundjiSysPair X Yset} :
    D ∈ relDugundjiSysRep M δY w ↔ D.1 ∈ δY (evenSubseq w) ∧
      D.2.1.1 ∈ (openSetRep M.stdBallNum).seqRep (evenSubseq (oddSubseq w)) ∧
      D.toSubLF M ∈ lfRep2 (openSetRep (inducedBasisNum M.stdBallNum D.1.1))
        (inducedBasisNum M.stdBallNum D.1.1).shift
        (inducedBasisNum M.stdBallNum D.1.1).shift_exists_empty
        (interleaveSeq (evenSubseq (oddSubseq (oddSubseq w))) (interleaveSeq
          (evenSubseq (oddSubseq (oddSubseq (oddSubseq w))))
          (evenSubseq (oddSubseq (oddSubseq (oddSubseq (oddSubseq w))))))) ∧
      D.2.1.2 ∈ M.cauchyRep.seqRep (oddSubseq (oddSubseq (oddSubseq (oddSubseq (oddSubseq w))))) :=
  mem_repOfUnique_iff

end Definitions

/-! ### Proposition 4: Disjoint relative Dugundji systems (L1866–1997) -/

section PrnDugundjiZD

/-- Operation `R' : ClosedSubpair ⇉ RelDugundjiSysPair` producing pairwise disjoint relative
Dugundji systems on `dom R' = {(A, B) ∈ F | B ≠ X}` (Proposition 4, L1876–1885). -/
noncomputable def zdRelDugundjiOp {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset})
    (hclosed : ∀ Y ∈ Yset, IsClosed Y) :
    Problem (ClosedSubpair X Yset) (RelDugundjiSysPair X Yset) where
  ρX := relDugundjiPairRep M δY; ρY := relDugundjiSysRep M δY
  toMultifunction := ⟨fun AB ↦ {D | AB.1.2.1 ≠ Set.univ ∧ relDugundjiProj hclosed D = AB ∧
    Pairwise (fun i j ↦ Disjoint (D.2.1.1 i).1 (D.2.1.1 j).1)}⟩

/-- Definitional equality for `zdRelDugundjiOp`. -/
theorem zdRelDugundjiOp_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset})
    (hclosed : ∀ Y ∈ Yset, IsClosed Y) : zdRelDugundjiOp M δY hclosed =
      ⟨relDugundjiPairRep M δY, relDugundjiSysRep M δY, ⟨fun AB ↦ {D | AB.1.2.1 ≠ Set.univ ∧
        relDugundjiProj hclosed D = AB ∧
        Pairwise (fun i j ↦ Disjoint (D.2.1.1 i).1 (D.2.1.1 j).1)}⟩⟩ := by rfl

/-- Input representation of `zdRelDugundjiOp`. -/
@[simp] theorem zdRelDugundjiOp_ρX {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset})
    (hclosed : ∀ Y ∈ Yset, IsClosed Y) :
    (zdRelDugundjiOp M δY hclosed).ρX = relDugundjiPairRep M δY := by rfl

/-- Output representation of `zdRelDugundjiOp`. -/
@[simp] theorem zdRelDugundjiOp_ρY {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset})
    (hclosed : ∀ Y ∈ Yset, IsClosed Y) :
    (zdRelDugundjiOp M δY hclosed).ρY = relDugundjiSysRep M δY := by rfl

/-- Solution membership characterization for `zdRelDugundjiOp`. -/
@[simp] theorem mem_zdRelDugundjiOp_iff {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {Yset : Set (Set X)} {δY : Representation {Y : Set X // Y ∈ Yset}}
    {hclosed : ∀ Y ∈ Yset, IsClosed Y} {AB : ClosedSubpair X Yset}
    {D : RelDugundjiSysPair X Yset} :
    D ∈ (zdRelDugundjiOp M δY hclosed).toMultifunction AB ↔ AB.1.2.1 ≠ Set.univ ∧
      relDugundjiProj hclosed D = AB ∧
      Pairwise (fun i j ↦ Disjoint (D.2.1.1 i).1 (D.2.1.1 j).1) := Iff.rfl

private lemma infEDist_preimage_eq {X : Type*} [MetricSpace X] {A B : Set X} (hBA : B ⊆ A)
    (x : A) : Metric.infEDist x ((Subtype.val : A → X) ⁻¹' B) = Metric.infEDist x.1 B :=
  le_antisymm (Metric.le_infEDist.mpr fun z hz ↦ (Metric.infEDist_le_edist_of_mem (x := x)
      (s := (Subtype.val : A → X) ⁻¹' B) (y := ⟨z, hBA hz⟩) hz).trans_eq (Subtype.edist_eq _ _))
    (Metric.le_infEDist.mpr fun z hz ↦ (Metric.infEDist_le_edist_of_mem (x := x.1) (s := B)
      (y := z.1) hz).trans_eq (Subtype.edist_eq _ _).symm)
private lemma isRelDugundjiSys_of_shrink {X : Type*} [MetricSpace X] {A B : Set X}
    (hB_ne : B.Nonempty) (hBA : B ⊆ A) {V W : ℕ → OpenSets X} {y : ℕ → X}
    (hDug : IsDugundjiSystem 1 B V y) (hW_sub : ∀ i, (W i).1 ⊆ (V i).1)
    (hW_cov : (⋃ i, (W i).1) ∩ A = (⋃ i, (V i).1) ∩ A) :
    IsRelDugundjiSys A W y ∧ A \ (⋃ i, (W i).1) = B := by
  have hdiff : A \ (⋃ i, (W i).1) = B := Set.ext fun x ↦ by
    have hU := congrArg (x ∈ ·) hDug.iUnion_eq_compl; have hW := congrArg (x ∈ ·) hW_cov
    simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_sdiff] at hU hW ⊢
    exact ⟨fun ⟨hxA, hxW⟩ ↦ not_not.mp (mt hU.mpr fun h ↦ hxW (hW.mpr ⟨h, hxA⟩).1),
      fun hxB ↦ ⟨hBA hxB, fun hxW ↦ (hU.mp (hW.mp ⟨hxW, hBA hxB⟩).1) hxB⟩⟩
  have hcompl : (⋃ i : ℕ, (Subtype.val : A → X) ⁻¹' (W i).1)ᶜ = (Subtype.val : A → X) ⁻¹' B := by
    ext ⟨x, _⟩; rw [← hdiff]; simp
  refine ⟨⟨fun i ↦ hBA (hDug.mem_A i), ⟨(isOpen_iUnion fun i ↦
      (W i).2.preimage continuous_subtype_val).isClosed_compl,
    hcompl ▸ let ⟨b, hb⟩ := hB_ne; ⟨⟨b, hBA hb⟩, hb⟩, one_pos, fun x hx ↦ by
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx; obtain ⟨U, hUo, hxU, hfin⟩ :=
        hDug.locallyFinite_union x.1 (Set.mem_iUnion.mpr ⟨i, hW_sub i hxi⟩)
      exact ⟨_, hUo.preimage continuous_subtype_val, hxU,
        hfin.subset fun j ⟨z, hzj, hzu⟩ ↦ ⟨z.1, hW_sub j hzj, hzu⟩⟩,
    (compl_compl _).symm, fun i ↦ hcompl ▸ hDug.mem_A i, fun i x hx ↦ by
      simpa only [hcompl, Metric.infDist, infEDist_preimage_eq hBA, Subtype.dist_eq]
        using hDug.dist_le i x.1 (hW_sub i hx),
    fun n htend ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hDug.tendsto_diam_zero n (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
        (fun _ ↦ bot_le) fun i ↦ hcompl ▸ le_setEDist fun x hx ↦
          (infEDist_preimage_eq hBA x).symm ▸ setEDist_le_infEDist (hW_sub (n i) hx)))
      (fun _ ↦ bot_le) fun i ↦ Metric.ediam_le fun a ha b hb ↦ (Subtype.edist_eq a b).trans_le
        (Metric.edist_le_ediam_of_mem (hW_sub (n i) ha) (hW_sub (n i) hb))⟩⟩, hdiff⟩

/-- Domain characterization of `zdRelDugundjiOp` when `zdCoverShrinkOp` is total. -/
theorem zdRelDugundjiOp_dom_of_dom {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {Yset : Set (Set X)} {δY : Representation {Y : Set X // Y ∈ Yset}}
    (hclosed : ∀ Y ∈ Yset, IsClosed Y) (hS_dom : (zdCoverShrinkOp M δY).dom = Set.univ)
    {AB : ClosedSubpair X Yset} :
    AB ∈ (zdRelDugundjiOp M δY hclosed).dom ↔ AB.1.2.1 ≠ Set.univ := by
  rw [Problem.dom_eq, Multifunction.dom_def]; refine ⟨fun ⟨_, h⟩ ↦ h.1, fun hB_ne ↦ ?_⟩
  obtain ⟨D₀, hD₀⟩ := (dugundjiSystemOneOp_dom M).symm ▸ Set.mem_univ
    (⟨AB.1.2, AB.2.1, hB_ne⟩ : {B : ClosedSets X // B.1.Nonempty ∧ B.1 ≠ Set.univ})
  have hB_eq : (⋃ i, (D₀.1.1 i).1)ᶜ = AB.1.2.1 := by
    simpa [dugundjiProj_val_val] using congrArg Subtype.val (mem_dugundjiSystemOneOp_iff.mp hD₀)
  obtain ⟨W, hW⟩ := hS_dom.symm ▸ Set.mem_univ (D₀.1.1, AB.1.1)
  obtain ⟨hW_sub, hW_cov, hW_disj⟩ := mem_zdCoverShrinkOp_iff.mp hW
  obtain ⟨hRel, hdiff⟩ := isRelDugundjiSys_of_shrink AB.2.1 AB.2.2 (hB_eq ▸ D₀.2) hW_sub hW_cov
  exact ⟨⟨AB.1.1, ⟨(W, D₀.1.2), hRel⟩⟩, hB_ne, Subtype.ext (Prod.ext rfl (Subtype.ext hdiff)),
    hW_disj⟩

/-- Domain characterization of `zdRelDugundjiOp` under `∀ Y ∈ Yset, ZeroDimensionalSpace Y`. -/
theorem zdRelDugundjiOp_dom {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {Yset : Set (Set X)} {δY : Representation {Y : Set X // Y ∈ Yset}}
    (hclosed : ∀ Y ∈ Yset, IsClosed Y) (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y)
    {AB : ClosedSubpair X Yset} :
    AB ∈ (zdRelDugundjiOp M δY hclosed).dom ↔ AB.1.2.1 ≠ Set.univ :=
  zdRelDugundjiOp_dom_of_dom hclosed (zdCoverShrinkOp_dom_eq_univ hdim)

/-- **Proposition 4** (total-`\tilde{S}` form, L1866–1997): if `\tilde{S}`
(`zdCoverShrinkOp`) is total and computable, then `zdRelDugundjiOp` (`R'`) is computable. -/
theorem isComputableProblem_zdRelDugundjiOp_of_dom {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {Yset : Set (Set X)}
    (δY : Representation {Y : Set X // Y ∈ Yset}) (hclosed : ∀ Y ∈ Yset, IsClosed Y)
    (hS_dom : (zdCoverShrinkOp M δY).dom = Set.univ)
    (hS : IsComputableProblem (zdCoverShrinkOp M δY)) :
    IsComputableProblem (zdRelDugundjiOp M δY hclosed) := by
  obtain ⟨_, hFfc, hFfr⟩ := isComputableProblem_iff.mp (isComputableProblem_dugundjiSystemOneOp M)
  obtain ⟨G, hGc, hGr⟩ := isComputableProblem_iff.mp hS
  have hp := (t2_compFn hGc (isType2Computable_interleave (t2_e (t2_e (t2_o .id)))
    (t2_e (t2_e .id)))).pair (isType2Computable_interleave (t2_e (t2_o (t2_e (t2_o .id))))
    (isType2Computable_interleave (t2_o (t2_o (t2_e (t2_o .id)))) (t2_o (t2_o .id))))
  have h2 := (isType2Computable_interleave (t2_e .id) (isType2Computable_interleave (t2_e .id)
    (t2_o .id))).comp (by simpa only [pairStream_eq_interleaveSeq, Part.map_some] using hp)
  have hStep : IsType2Computable fun wp ↦ (G (interleaveSeq (evenSubseq (evenSubseq (oddSubseq wp)))
      (evenSubseq (evenSubseq wp)))).map fun pT' ↦ interleaveSeq (evenSubseq (evenSubseq wp))
        (interleaveSeq pT' (interleaveSeq pT' (interleaveSeq (evenSubseq (oddSubseq (evenSubseq
          (oddSubseq wp)))) (interleaveSeq (oddSubseq (oddSubseq (evenSubseq (oddSubseq wp))))
            (oddSubseq (oddSubseq wp)))))) := (congrArg IsType2Computable (funext fun p ↦
      Part.ext fun w ↦ by simp [Part.mem_map_iff, Part.mem_bind_iff, eq_comm])).mpr
    (t2_pairMapTotal (t2_e (t2_e .id)) h2)
  refine isComputableProblem_iff.mpr ⟨_, t2_bind_withInput (t2_compFn hFfc (t2_o .id)) hStep,
    Problem.isPartialRealizer_iff.mpr fun w AB hwAB ⟨_, hB_ne, _⟩ ↦ ?_⟩
  rw [zdRelDugundjiOp_ρX, mem_relDugundjiPairRep_iff] at hwAB
  obtain ⟨w_D, hw_D, D, hD_rep, hD_spec⟩ := Problem.isPartialRealizer_iff.mp hFfr (p := oddSubseq w)
    (x := ⟨AB.1.2, AB.2.1, hB_ne⟩) (by simpa [dugundjiSystemOneOp_ρX] using hwAB.2)
    (Set.eq_univ_iff_forall.mp ((Problem.dom_eq _).symm.trans (dugundjiSystemOneOp_dom M)) _)
  rw [dugundjiSystemOneOp_ρY, M.mem_dugundjiSysRep_iff] at hD_rep
  obtain ⟨hD_V, hD_cov, hD_fin⟩ := mem_lfRep2_iff.mp hD_rep.1
  obtain ⟨pT', hpT', W, hW_rep, hW_spec⟩ := Problem.isPartialRealizer_iff.mp hGr
    (p := interleaveSeq (evenSubseq (evenSubseq w_D)) (evenSubseq w)) (x := (D.1.1, AB.1.1))
    (by rw [zdCoverShrinkOp_ρX, Representation.mem_prod_iff, evenSubseq_interleaveSeq,
        oddSubseq_interleaveSeq]; exact ⟨Representation.mem_seqRep_iff.mpr hD_V, hwAB.1⟩)
    (Set.eq_univ_iff_forall.mp ((Problem.dom_eq _).symm.trans hS_dom) _)
  rw [zdCoverShrinkOp_ρY] at hW_rep
  obtain ⟨hW_sub, hW_cov, hW_disj⟩ := mem_zdCoverShrinkOp_iff.mp hW_spec
  have hB_eq : (⋃ i, (D.1.1 i).1)ᶜ = AB.1.2.1 := by
    simpa [dugundjiProj_val_val] using congrArg Subtype.val (mem_dugundjiSystemOneOp_iff.mp hD_spec)
  obtain ⟨hRel, hdiff⟩ := isRelDugundjiSys_of_shrink AB.2.1 AB.2.2 (hB_eq ▸ D.2) hW_sub hW_cov
  refine ⟨_, Part.mem_bind_iff.mpr ⟨w_D, hw_D, (by
      simp only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
      exact (Part.mem_map_iff _).mpr ⟨pT', hpT', rfl⟩)⟩, ⟨AB.1.1, ⟨(W, D.1.2), hRel⟩⟩, ?_,
    hB_ne, Subtype.ext (Prod.ext rfl (Subtype.ext hdiff)), hW_disj⟩
  rw [zdRelDugundjiOp_ρY, mem_relDugundjiSysRep_iff]
  simp only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
  refine ⟨hwAB.1, hW_rep, mem_lfRep2_iff.mpr ?_, hD_rep.2⟩
  simp only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
  refine ⟨fun i ↦ mem_openSetRep_iff.mpr ?_, ?_, fun i j ⟨x, hxj, hxr⟩ ↦ ?_⟩
  · change (Subtype.val : AB.1.1.1 → X) ⁻¹' (W i).1 = _
    rw [openSetOfName_inducedBasisNum,
      mem_openSetRep_iff.mp (Representation.mem_seqRep_iff.mp hW_rep i)]
  · ext ⟨x, hx⟩; have hcov1 : (∃ j, x ∈ (W j).1) ↔ ∃ j, x ∈ (D.1.1 j).1 := by
      simpa [hx] using congrArg (x ∈ ·) hW_cov
    have hcov2 := iff_of_eq (congrArg (x ∈ ·) hD_cov); simp only [Set.mem_iUnion] at hcov2
    simp only [RelDugundjiSysPair.toSubLF, inducedBasisNum_shift_apply, inducedBasisNum_apply,
      Set.mem_iUnion, Set.mem_preimage]; exact hcov1.trans hcov2
  · exact hD_fin i j ⟨x.1, hW_sub j hxj, by simpa [inducedBasisNum_shift_apply] using hxr⟩

/-- **Proposition 4** (L1866–1997): for `Yset` consisting of closed
zero-dimensional subsets, if `zdCoverShrinkOp` (`\tilde{S}`) is computable, then
`zdRelDugundjiOp` (`R'`) is computable. -/
theorem isComputableProblem_zdRelDugundjiOp {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {Yset : Set (Set X)}
    (δY : Representation {Y : Set X // Y ∈ Yset}) (hclosed : ∀ Y ∈ Yset, IsClosed Y)
    (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y)
    (hS : IsComputableProblem (zdCoverShrinkOp M δY)) :
    IsComputableProblem (zdRelDugundjiOp M δY hclosed) :=
  isComputableProblem_zdRelDugundjiOp_of_dom M δY hclosed (zdCoverShrinkOp_dom_eq_univ hdim) hS

end PrnDugundjiZD

/-! ### Theorem 1: Computable retractions onto closed subsets (L2029–2151) -/

section ThmA

/-- Operation `E' :⊆ F ⇉ Cont_{Π⁰₁(X)}(X, X)` producing retractions `f : A → B` on
`dom E' = {(A, B) ∈ F | B ≠ X}` (Theorem 1, L2035–2040). -/
noncomputable def retractSubspaceOp {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    Problem (ClosedSubpair X Yset) (RelCont M.cauchyRep M.cauchyRep IsClosed) where
  ρX := relDugundjiPairRep M δY
  ρY := relContRep M.cauchyRep M.cauchyRep (closedSetRep M.stdBallNum)
  toMultifunction := ⟨fun AB ↦ {f | AB.1.2.1 ≠ Set.univ ∧ f.1.Dom = AB.1.1.1 ∧
    {y : X | ∃ x ∈ AB.1.1.1, y ∈ f.1 x} = AB.1.2.1 ∧ ∀ x ∈ AB.1.2.1, x ∈ f.1 x}⟩

/-- Definitional equality for `retractSubspaceOp`. -/
theorem retractSubspaceOp_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    retractSubspaceOp M δY =
      ⟨relDugundjiPairRep M δY, relContRep M.cauchyRep M.cauchyRep (closedSetRep M.stdBallNum),
        ⟨fun AB ↦ {f | AB.1.2.1 ≠ Set.univ ∧ f.1.Dom = AB.1.1.1 ∧
          {y : X | ∃ x ∈ AB.1.1.1, y ∈ f.1 x} = AB.1.2.1 ∧
          ∀ x ∈ AB.1.2.1, x ∈ f.1 x}⟩⟩ := by rfl

/-- Input representation of `retractSubspaceOp`. -/
@[simp] theorem retractSubspaceOp_ρX {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    (retractSubspaceOp M δY).ρX = relDugundjiPairRep M δY := by rfl

/-- Output representation of `retractSubspaceOp`. -/
@[simp] theorem retractSubspaceOp_ρY {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset}) :
    (retractSubspaceOp M δY).ρY =
      relContRep M.cauchyRep M.cauchyRep (closedSetRep M.stdBallNum) := by rfl

/-- Solution membership characterization for `retractSubspaceOp`. -/
@[simp] theorem mem_retractSubspaceOp_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Yset : Set (Set X)}
    {δY : Representation {Y : Set X // Y ∈ Yset}}
    {AB : ClosedSubpair X Yset} {f : RelCont M.cauchyRep M.cauchyRep IsClosed} :
    f ∈ (retractSubspaceOp M δY).toMultifunction AB ↔ AB.1.2.1 ≠ Set.univ ∧ f.1.Dom = AB.1.1.1 ∧
      {y : X | ∃ x ∈ AB.1.1.1, y ∈ f.1 x} = AB.1.2.1 ∧ ∀ x ∈ AB.1.2.1, x ∈ f.1 x := Iff.rfl

private noncomputable def rFun {X : Type*} [TopologicalSpace X] (A B : Set X)
    (W : ℕ → OpenSets X) (y : ℕ → X) : X →. X :=
  fun x ↦ ⟨x ∈ A, fun _ ↦ @ite _ (x ∈ B) (Classical.propDecidable _) x
    (@dite _ (∃ i, x ∈ (W i).1) (Classical.propDecidable _) (fun h ↦ y h.choose) fun _ ↦ x)⟩
private lemma mem_rFun_B {X : Type*} [TopologicalSpace X] {A B : Set X} (hBA : B ⊆ A)
    (W : ℕ → OpenSets X) (y : ℕ → X) {x : X} (hxB : x ∈ B) : x ∈ rFun A B W y x :=
  ⟨hBA hxB, by dsimp only [rFun]; rw [ite_eq_left hxB]⟩
private lemma mem_rFun_W {X : Type*} [TopologicalSpace X] {A B : Set X} (W : ℕ → OpenSets X)
    (y : ℕ → X) (hdiff : A \ (⋃ i, (W i).1) = B)
    (hdisj : Pairwise fun i j ↦ Disjoint (W i).1 (W j).1) {x : X} {i : ℕ} (hxA : x ∈ A)
    (hxi : x ∈ (W i).1) : y i ∈ rFun A B W y x := by
  refine ⟨hxA, ?_⟩; dsimp only [rFun]
  rw [ite_eq_right fun h ↦ (hdiff ▸ h).2 (Set.mem_iUnion.mpr ⟨i, hxi⟩), dite_eq_left ⟨i, hxi⟩]
  congr 1; by_contra hne; exact Set.disjoint_left.mp (hdisj hne)
    (Classical.choose_spec (⟨i, hxi⟩ : ∃ i, x ∈ (W i).1)) hxi
private lemma relSys_props {X : Type*} [MetricSpace X] {A B : Set X} (hBA : B ⊆ A)
    {W : ℕ → OpenSets X} {y : ℕ → X} (hRel : IsRelDugundjiSys A W y)
    (hdiff : A \ (⋃ i, (W i).1) = B) : (∀ i, y i ∈ B) ∧
    (∀ i z, z ∈ A → z ∈ (W i).1 → dist z (y i) ≤ 2 * Metric.infDist z B) ∧
    {z : X | ∃ x ∈ A, z ∈ rFun A B W y x} = B := by
  obtain ⟨_, hDug⟩ := hRel
  have hc : (⋃ j : ℕ, (Subtype.val : A → X) ⁻¹' (W j).1)ᶜ = (Subtype.val : A → X) ⁻¹' B := by
    ext ⟨x, _⟩; rw [← hdiff]; simp
  have hyB i : y i ∈ B := by have h := hDug.mem_A i; rwa [hc, Set.mem_preimage] at h
  refine ⟨hyB, fun i z hzA hzi ↦ ?_, ?_⟩
  · have hd := hDug.dist_le i ⟨z, hzA⟩ hzi
    rw [hc, Subtype.dist_eq, Metric.infDist, infEDist_preimage_eq hBA] at hd; exact_mod_cast hd
  · classical ext z; refine ⟨?_, fun hz ↦ ⟨z, hBA hz, mem_rFun_B hBA W y hz⟩⟩
    rintro ⟨x, hxA, _, rfl⟩; dsimp only [rFun]; split_ifs with hxB hex
    exacts [hxB, hyB hex.choose, hdiff ▸ ⟨hxA, fun hU ↦ hex (Set.mem_iUnion.mp hU)⟩]
private def p2c (j : ℕ) : ℕ := posRatCode ((2 : ℚ) / (2 : ℚ) ^ j)
private def r1c (j M₀ : ℕ) : ℕ := posRatCode ((2 : ℚ) / (2 : ℚ) ^ j + 2 / ((M₀ : ℚ) + 1))
private lemma comp_p2c : Computable p2c := computable_posRatCode.comp
  (computable_rat_div.comp (cK (2 : ℚ)) (computable_rat_pow.comp (cK (2 : ℚ)) .id))
private lemma posRatNum_p2c (j : ℕ) : (posRatNum (p2c j) : ℝ) = (2 : ℝ) ^ (-(j : ℤ) + 1) := by
  rw [p2c, posRatNum_posRatCode (by positivity), two_zpow_succ_neg]; push_cast; rfl
private lemma posRatNum_r1c (j M₀ : ℕ) : (posRatNum (r1c j M₀) : ℝ) =
    (2 : ℝ) ^ (-(j : ℤ) + 1) + 2 / ((M₀ : ℝ) + 1) := by
  rw [r1c, posRatNum_posRatCode (by positivity), two_zpow_succ_neg]; push_cast; rfl
private lemma mem_p2 {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) (c j : ℕ) (x : X) :
    x ∈ M.stdBallNum (Nat.pair c (p2c j)) ↔ dist x (M.denseSeq c) < (2 : ℝ) ^ (-(j : ℤ) + 1) := by
  rw [M.stdBallNum_apply, Nat.unpair_pair, posRatNum_p2c, Metric.mem_ball]
private lemma ex_zb_p2 {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) {s : ℕ → ℕ} {x : X}
    (hx : ∀ m, dist x (M.denseSeq (s m)) ≤ (2 : ℝ) ^ (-(m : ℤ))) {b : ℕ}
    (hxb : x ∈ M.stdBallNum b) : ∃ m ℓ : ℕ, zbChk μ (Nat.pair (s m) (p2c m)) b ℓ = true := by
  rw [M.stdBallNum_apply, Metric.mem_ball] at hxb
  obtain ⟨m, hm⟩ := pow2_lt 3 (sub_pos.mpr hxb); refine ⟨m, ex_zb hμ ?_⟩
  simp only [M.stdBallFormalIncl_def, Nat.unpair_pair, posRatNum_p2c, two_zpow_succ_neg,
    div_eq_mul_inv, ← inv_pow]; have hxm := hx m; rw [two_zpow_neg, dist_comm] at hxm
  linarith [dist_triangle (M.denseSeq (s m)) x (M.denseSeq b.unpair.1)]
private def uDistBase (μ : ℕ → ℕ → ℚ) (c j ℓ pℓ : ℕ) : Bool :=
  decide (μ (Nat.pair pℓ c) ℓ + 2 * (2 : ℚ)⁻¹ ^ ℓ < (2 : ℚ) / (2 : ℚ) ^ j)
private def uR0Base (μ : ℕ → ℕ → ℚ) (c j m₀ qik tim a k_rad ℓ₁ ℓ₂ : ℕ) : Bool :=
  decide (1 ≤ qik) && zbChk μ (Nat.pair c (p2c j)) (qik - 1) ℓ₁ &&
    zbChk μ (Nat.pair tim (p2c m₀)) (Nat.pair a (p2c (k_rad + 2))) ℓ₂
private def uR1Base (μ : ℕ → ℕ → ℚ) (c j M₀ snl a k_rad ℓ₁ ℓ₂ : ℕ) : Bool :=
  zbChk μ (Nat.pair c (r1c j M₀)) (Nat.pair a (p2c (k_rad + 2))) ℓ₁ &&
    decide (μ (Nat.pair c (snl - 1)) ℓ₂ + 2 * (2 : ℚ)⁻¹ ^ ℓ₂ + (2 : ℚ) / (2 : ℚ) ^ j <
      (1 : ℚ) / ((M₀ : ℚ) + 1))
private lemma uR1_lt_iff (q : ℚ) (ℓ₂ j M₀ : ℕ) :
    ((q + 2 * (2 : ℚ)⁻¹ ^ ℓ₂ + (2 : ℚ) / (2 : ℚ) ^ j : ℚ) : ℝ) <
        ((1 : ℚ) / ((M₀ : ℚ) + 1) : ℚ) ↔
      (q : ℝ) + 2 * (2 : ℝ) ^ (-(ℓ₂ : ℤ)) + (2 : ℝ) ^ (-(j : ℤ) + 1) < ((M₀ : ℝ) + 1)⁻¹ := by
  push_cast; rw [two_zpow_neg, two_zpow_succ_neg, one_div]
private def uStep (μ : ℕ → ℕ → ℚ) (pref : List ℕ) (m : ℕ) : ℕ :=
  let c := epField 0 m; let j := epField 1 m; let ℓ := epField 2 m; let ak := pref.getD 0 0
  let ok0 := uR0Base μ c j (epField 6 m) (pref.getD (8 * Nat.pair (epField 4 m) (epField 5 m)
    + 2) 0) (pref.getD (16 * Nat.pair (epField 4 m) (epField 6 m) + 6) 0) ak.unpair.1
    ak.unpair.2 (epField 7 m) (epField 8 m)
  let ok1 := uR1Base μ c j (epField 4 m) (pref.getD (16 * Nat.pair (epField 5 m) (epField 8 m)
    + 14) 0) ak.unpair.1 ak.unpair.2 (epField 7 m) (epField 8 m)
  if uDistBase μ c j ℓ (pref.getD (2 * ℓ + 1) 0) &&
      (bif decide (epField 3 m = 1) then ok1 else ok0) then Nat.pair c (p2c j) + 1 else 0
private def reqU (m : ℕ) : ℕ := 16 * (2 * m + 1) ^ 2 + 16
private lemma comp_uStep {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) : Computable₂ (uStep μ) := by
  let ef r := (computable_epField r).comp (c2 : Computable fun p : List ℕ × ℕ ↦ p.2)
  let g {f : List ℕ × ℕ → ℕ} (hf : Computable f) := comp_getD 0 c1 hf
  let p2 {n : List ℕ × ℕ → ℕ} (hn : Computable n) := comp_p2c.comp hn
  let qA {f g : List ℕ × ℕ → ℚ} (hf : Computable f) (hg : Computable g) :=
    computable_rat_add.comp hf hg
  let qD {f g : List ℕ × ℕ → ℚ} (hf : Computable f) (hg : Computable g) :=
    computable_rat_div.comp hf hg
  let qP {f : List ℕ × ℕ → ℚ} {g : List ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :=
    computable_rat_pow.comp hf hg
  let qL {f : List ℕ × ℕ → ℚ × ℚ} (hf : Computable f) := computable_rat_lt_decide.comp hf
  let pow2q {n : List ℕ × ℕ → ℕ} (hn : Computable n) := qD (cK (2 : ℚ)) (qP (cK (2 : ℚ)) hn)
  let gl k a b c := g (comp_add (comp_mul (cK k) (comp_npair (ef a) (ef b))) (cK c))
  let hvb := comp_npair (computable_unpair1.comp (g (cK (0 : ℕ))))
    (p2 (comp_add (computable_unpair2.comp (g (cK (0 : ℕ)))) (cK 2)))
  let hqik := gl 8 4 5 2; let hzb := comp_zbChk hμ
  let cr1 := (computable_posRatCode.comp (qA (pow2q (ef 1)) (qD (cK (2 : ℚ))
    (qA (computable_rat_ofNat.comp (ef 4)) (cK (1 : ℚ)))))).of_eq fun p ↦ rfl
  let hdist := qL ((qA (hμ.comp (comp_npair (g (comp_add (comp_mul (cK 2) (ef 2)) (cK 1)))
    (ef 0)) (ef 2)) (computable_rat_mul.comp (cK (2 : ℚ)) (qP (cK ((2 : ℚ)⁻¹)) (ef 2)))).pair
      (pow2q (ef 1)))
  let hr0 := comp_and (comp_and (comp_le (cK 1) hqik) (hzb.comp
    ((comp_npair (ef 0) (p2 (ef 1))).pair ((Primrec.pred.to_comp.comp hqik).pair (ef 7)))))
    (hzb.comp ((comp_npair (gl 16 4 6 6) (p2 (ef 6))).pair (hvb.pair (ef 8))))
  let hr1 := comp_and (hzb.comp ((comp_npair (ef 0) cr1).pair (hvb.pair (ef 7))))
    (qL ((qA (qA (hμ.comp (comp_npair (ef 0) (Primrec.pred.to_comp.comp (gl 16 5 8 14))) (ef 8))
      (computable_rat_mul.comp (cK (2 : ℚ)) (qP (cK ((2 : ℚ)⁻¹)) (ef 8)))) (pow2q (ef 1))).pair
      (qD (cK (1 : ℚ)) (qA (computable_rat_ofNat.comp (ef 4)) (cK (1 : ℚ))))))
  exact computable₂_mk (computable_ite_bool (comp_and hdist (Computable.cond
    (comp_eq (ef 3) (cK 1)) hr1 hr0)) (Computable.succ.comp (comp_npair (ef 0) (p2 (ef 1))))
    (cK 0)) fun _ _ ↦ by
      simp [uStep, uDistBase, uR0Base, uR1Base, r1c, Nat.pred_eq_sub_one, Nat.succ_eq_add_one]
private def uOpenSet {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (μ : ℕ → ℕ → ℚ) (pT t s : ℕ → ℕ) (a kr : ℕ) (x : X) : Set X :=
  ⋃ (c : ℕ) (j : ℕ) (_ : dist x (M.denseSeq c) < (2 : ℝ) ^ (-(j : ℤ) + 1))
    (_ : (∃ i k m₀ ℓ₁ ℓ₂, uR0Base μ c j m₀ (pT (Nat.pair i k)) (t (Nat.pair i m₀))
        a kr ℓ₁ ℓ₂ = true) ∨
      (∃ M₀ n ℓ₁ ℓ₂, uR1Base μ c j M₀ (s (Nat.pair n ℓ₂)) a kr ℓ₁ ℓ₂ = true)),
    M.stdBallNum (Nat.pair c (p2c j))
private lemma reqU_bounds (m : ℕ) : 0 < reqU m ∧ 2 * epField 2 m + 1 < reqU m ∧
    8 * Nat.pair (epField 4 m) (epField 5 m) + 2 < reqU m ∧
    16 * Nat.pair (epField 4 m) (epField 6 m) + 6 < reqU m ∧
    16 * Nat.pair (epField 5 m) (epField 8 m) + 14 < reqU m := by
  have hp {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) : Nat.pair a b < (2 * m + 1) ^ 2 := by
    rw [Nat.pair]; split_ifs <;> nlinarith
  have he r := epField_le r m; have := hp (he 4) (he 5); have := hp (he 4) (he 6)
  have := hp (he 5) (he 8); have := he 2; have : m < (2 * m + 1) ^ 2 := by nlinarith
  dsimp only [reqU]; refine ⟨by positivity, ?_, ?_, ?_, ?_⟩ <;> omega
private lemma uDist_iff_dist_lt {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) {p : ℕ → ℕ} {x : X} (hx : x ∈ M.cauchyRep p)
    (c j : ℕ) : (∃ ℓ : ℕ, uDistBase μ c j ℓ (p ℓ) = true) ↔
      dist x (M.denseSeq c) < (2 : ℝ) ^ (-(j : ℤ) + 1) := by
  have hc ℓ : (μ (Nat.pair (p ℓ) c) ℓ : ℝ) + 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) <
        (2 : ℝ) ^ (-(j : ℤ) + 1) ↔
      ((μ (Nat.pair (p ℓ) c) ℓ + 2 * (2 : ℚ)⁻¹ ^ ℓ : ℚ) : ℝ) < ((2 : ℚ) / (2 : ℚ) ^ j : ℚ) := by
    push_cast; rw [two_zpow_neg, two_zpow_succ_neg]
  simp only [uDistBase, decide_eq_true_iff]; refine ⟨fun ⟨ℓ, hℓ⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · linarith [(hc ℓ).mpr (by exact_mod_cast hℓ), M.dist_denseSeq_le_of_mem_cauchyRep hx ℓ,
      (abs_sub_le_iff.mp (hμ (p ℓ) c ℓ)).1, dist_triangle x (M.denseSeq (p ℓ)) (M.denseSeq c),
      dist_comm x (M.denseSeq (p ℓ))]
  · obtain ⟨ℓ, hℓ⟩ := pow2_lt 4 (sub_pos.mpr hlt)
    refine ⟨ℓ, by exact_mod_cast (hc ℓ).mp (by
      have hm := M.dist_denseSeq_le_of_mem_cauchyRep hx ℓ
      have ha := (abs_sub_le_iff.mp (hμ (p ℓ) c ℓ)).2
      have ht := dist_triangle (M.denseSeq (p ℓ)) x (M.denseSeq c)
      rw [two_zpow_neg] at hm ha ⊢; linarith)⟩
private lemma uOpenSet_eq {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) (pT t s p : ℕ → ℕ) (a kr : ℕ) {x : X}
    (hx : x ∈ M.cauchyRep p) : openSetOfName M.stdBallNum (fun m ↦ uStep μ (prefixWord
      (interleaveSeq (interleaveSeq (fun _ ↦ Nat.pair a kr) (interleaveSeq pT (interleaveSeq t s)))
        p) (reqU m)) m) = uOpenSet M μ pT t s a kr x := by
  set w := interleaveSeq (interleaveSeq (fun _ ↦ Nat.pair a kr)
    (interleaveSeq pT (interleaveSeq t s))) p
  have hw0 : w 0 = Nat.pair a kr := by
    have h0 : (0 : ℕ) = 2 * 0 := rfl; dsimp only [w]
    rw [h0, interleaveSeq_even, h0, interleaveSeq_even]
  have hwp m : w (2 * m + 1) = p m := by simp [w, interleaveSeq_odd]
  have hwpT m : w (8 * m + 2) = pT m := by
    rw [show 8*m+2 = 2*(2*(2*m)+1) by omega]; simp [w, ← pairStream_eq_interleaveSeq]
  have hwt m : w (16 * m + 6) = t m := by
    rw [show 16*m+6 = 2*(2*(2*(2*m)+1)+1) by omega]; simp [w, ← pairStream_eq_interleaveSeq]
  have hws m : w (16 * m + 14) = s m := by
    rw [show 16 * m + 14 = 2 * (2 * (2 * (2 * m + 1) + 1) + 1) by omega]
    simp [w, ← pairStream_eq_interleaveSeq]
  ext z; simp only [mem_openSetOfName_iff, uOpenSet, Set.mem_iUnion]; constructor
  · rintro ⟨m, hge, hzm⟩; obtain ⟨b0, b1, b2, b3, b4⟩ := reqU_bounds m
    dsimp only [uStep] at hge hzm
    rw [getD_prefixWord _ b0, hw0, Nat.unpair_pair, getD_prefixWord _ b1, hwp, getD_prefixWord _ b2,
      hwpT, getD_prefixWord _ b3, hwt, getD_prefixWord _ b4, hws] at hge hzm
    split_ifs at hge hzm with hok
    · simp only [Bool.and_eq_true] at hok; rw [Nat.add_sub_cancel] at hzm
      refine ⟨epField 0 m, epField 1 m, (uDist_iff_dist_lt hμ hx _ _).mp ⟨_, hok.1⟩, ?_, hzm⟩
      cases hb : decide (epField 3 m = 1) <;>
        simp only [hb, Bool.cond_false, Bool.cond_true] at hok
      exacts [Or.inl ⟨_, _, _, _, _, hok.2⟩, Or.inr ⟨_, _, _, _, hok.2⟩]
    · omega
  · rintro ⟨c, j, hdist, hwit, hzc⟩; obtain ⟨ℓ, hℓ⟩ := (uDist_iff_dist_lt hμ hx c j).mpr hdist
    have hgo (b v4 v5 v6 ℓ₁ ℓ₂ : ℕ) (hbr : (bif decide (b = 1) then
        uR1Base μ c j v4 (s (Nat.pair v5 ℓ₂)) a kr ℓ₁ ℓ₂ else
        uR0Base μ c j v6 (pT (Nat.pair v4 v5)) (t (Nat.pair v4 v6)) a kr ℓ₁ ℓ₂) = true) :
        ∃ m, 1 ≤ uStep μ (prefixWord w (reqU m)) m ∧
          z ∈ M.stdBallNum (uStep μ (prefixWord w (reqU m)) m - 1) := by
      let m := Encodable.encode [c, j, ℓ, b, v4, v5, v6, ℓ₁, ℓ₂]
      obtain ⟨b0, b1, b2, b3, b4⟩ := reqU_bounds m
      have hm : uStep μ (prefixWord w (reqU m)) m = Nat.pair c (p2c j) + 1 := by
        dsimp only [uStep]; rw [getD_prefixWord _ b0, hw0, Nat.unpair_pair, getD_prefixWord _ b1,
          hwp, getD_prefixWord _ b2, hwpT, getD_prefixWord _ b3, hwt, getD_prefixWord _ b4, hws]
        simp only [m, epField_apply, decList_encode, List.getD_cons_zero, List.getD_cons_succ,
          hℓ, hbr]; rfl
      exact ⟨m, by rw [hm]; omega, by rw [hm, Nat.add_sub_cancel]; exact hzc⟩
    rcases hwit with ⟨i, k, m₀, ℓ₁, ℓ₂, hok⟩ | ⟨M₀, n, ℓ₁, ℓ₂, hok⟩
    exacts [hgo 0 i k m₀ ℓ₁ ℓ₂ (by simp [hok]), hgo 1 M₀ n 0 ℓ₁ ℓ₂ (by simp [hok])]
private lemma uOpenSet_snd {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) {A B : Set X} {hBc : IsClosed B} (hB_ne : B.Nonempty)
    (hBA : B ⊆ A) {W : ℕ → OpenSets X} {y : ℕ → X} (hRel : IsRelDugundjiSys A W y)
    (hdiff : A \ (⋃ i, (W i).1) = B) (hdisj : Pairwise fun i j ↦ Disjoint (W i).1 (W j).1)
    {pT t s : ℕ → ℕ} (a kr : ℕ) (hpT : W ∈ (openSetRep M.stdBallNum).seqRep pT)
    (ht : y ∈ M.cauchyRep.seqRep t) (hs : (⟨B, hBc⟩ : ClosedSets X) ∈ M.rangeRep s) :
    (⋃ x : X, uOpenSet M μ pT t s a kr x) ∩ A ⊆
      {z : X | ∃ y' ∈ rFun A B W y z, y' ∈ M.stdBallNum (Nat.pair a (p2c (kr + 2)))} := by
  have ⟨_, hdistW, _⟩ := relSys_props hBA hRel hdiff
  rw [Representation.mem_seqRep_iff] at hpT ht; rw [M.mem_rangeRep_iff, M.isRangeName_def] at hs
  obtain ⟨_, hs_all, _⟩ := hs.2.resolve_left fun ⟨hBe, _⟩ ↦ hB_ne.ne_empty hBe
  rintro z ⟨hzU, hzA⟩; simp only [uOpenSet, Set.mem_iUnion] at hzU
  obtain ⟨x, c, j, _, hwit, hzc⟩ := hzU
  rcases hwit with ⟨i, k, m₀, ℓ₁, ℓ₂, hpay⟩ | ⟨M₀, n, ℓ₁, ℓ₂, hpay⟩
  · simp only [uR0Base, Bool.and_eq_true, decide_eq_true_eq] at hpay
    obtain ⟨⟨hqik, hinc1⟩, hinc2⟩ := hpay
    refine ⟨y i, mem_rFun_W W y hdiff hdisj hzA ((mem_openSetRep_iff.mp (hpT i)).symm ▸
      mem_openSetOfName_iff.mpr ⟨k, by simpa [unpairSeq_apply] using hqik,
        by simpa [unpairSeq_apply] using mem_of_zb hμ hinc1 hzc⟩), mem_of_zb hμ hinc2 ?_⟩
    rw [mem_p2, dist_comm]; have hle := M.dist_denseSeq_le_of_mem_cauchyRep (ht i) m₀
    rw [unpairSeq_apply] at hle; exact hle.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by omega))
  · simp only [uR1Base, Bool.and_eq_true, decide_eq_true_eq] at hpay
    obtain ⟨hinc1, hq_lt⟩ := hpay; obtain ⟨_, zn, hznB, hzn_r⟩ := hs_all n
    have hzn_d := M.dist_denseSeq_le_of_mem_cauchyRep hzn_r ℓ₂
    rw [decStream_apply, unpairSeq_apply] at hzn_d; set α : ℝ := ((M₀ : ℝ) + 1)⁻¹
    have hinf_z : Metric.infDist z B < α := (Metric.infDist_le_dist_of_mem hznB).trans_lt (by
      linarith [(uR1_lt_iff _ ℓ₂ j M₀).mp (by exact_mod_cast hq_lt),
        (abs_sub_le_iff.mp (hμ c (s (Nat.pair n ℓ₂) - 1) ℓ₂)).1, (mem_p2 M c j z).mp hzc,
        dist_triangle z (M.denseSeq c) zn,
        dist_triangle (M.denseSeq c) (M.denseSeq (s (Nat.pair n ℓ₂) - 1)) zn])
    have hz_in (w : X) (hw : dist w z < 2 * α) := mem_of_zb (x := w) hμ hinc1 (by
      simp only [M.stdBallNum_apply, Nat.unpair_pair, posRatNum_r1c, Metric.mem_ball,
        div_eq_mul_inv]; linarith [(mem_p2 M c j z).mp hzc, dist_triangle w z (M.denseSeq c)])
    by_cases hzB : z ∈ B
    · exact ⟨z, mem_rFun_B hBA W y hzB, hz_in z (by rw [dist_self]; positivity)⟩
    · obtain ⟨i, hzi⟩ : ∃ i, z ∈ (W i).1 :=
        by_contra fun hno ↦ hzB (hdiff ▸ ⟨hzA, fun hu ↦ hno (Set.mem_iUnion.mp hu)⟩)
      exact ⟨y i, mem_rFun_W W y hdiff hdisj hzA hzi,
        hz_in (y i) (by rw [dist_comm]; linarith [hdistW i z hzA hzi])⟩
private lemma uOpenSet_comp {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) {A B : Set X} {hBc : IsClosed B} (hBA : B ⊆ A)
    {W : ℕ → OpenSets X} {y : ℕ → X} (hdiff : A \ (⋃ i, (W i).1) = B)
    (hdisj : Pairwise fun i j ↦ Disjoint (W i).1 (W j).1) {pT t s : ℕ → ℕ} (a kr : ℕ)
    (hpT : W ∈ (openSetRep M.stdBallNum).seqRep pT) (ht : y ∈ M.cauchyRep.seqRep t)
    (hs : (⟨B, hBc⟩ : ClosedSets X) ∈ M.rangeRep s) :
    {x : X | ∃ y' ∈ rFun A B W y x, y' ∈ M.stdBallNum (Nat.pair a (p2c (kr + 2)))} ⊆
      ⋃ z : X, uOpenSet M μ pT t s a kr z := by
  rw [Representation.mem_seqRep_iff] at hpT ht; rw [M.mem_rangeRep_iff, M.isRangeName_def] at hs
  rintro x ⟨y', hy'_m, hy'V⟩; have hxA : x ∈ A := hy'_m.1; by_cases hxB : x ∈ B
  · obtain rfl : y' = x := Part.mem_unique hy'_m (mem_rFun_B hBA W y hxB); rw [mem_p2] at hy'V
    obtain ⟨_, _, hsd⟩ := hs.2.resolve_left fun ⟨hBe, _⟩ ↦ Set.notMem_empty y'
      ((show B = ∅ from hBe) ▸ hxB)
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hy'V) (by norm_num : (0:ℝ)<4))
    set α : ℝ := ((M₀ : ℝ) + 1)⁻¹
    have h4α : 4 * α < (2 : ℝ) ^ (-((kr + 2 : ℕ) : ℤ) + 1) - dist y' (M.denseSeq a) := by
      rw [one_div] at hM₀; linarith
    obtain ⟨j, h2j⟩ := pow2_succ_lt (show (0 : ℝ) < α / 4 by positivity)
    obtain ⟨c, hxc⟩ := ex_dense M y' (ε := (2 : ℝ) ^ (-(j : ℤ) + 1)) (zpow_pos (by norm_num) _)
    obtain ⟨ℓ₁, hℓ₁⟩ := ex_zb hμ (show M.stdBallFormalIncl (Nat.pair c (r1c j M₀))
        (Nat.pair a (p2c (kr + 2))) by
      simp only [M.stdBallFormalIncl_def, Nat.unpair_pair, posRatNum_r1c, posRatNum_p2c,
        div_eq_mul_inv]; have := dist_triangle (M.denseSeq c) y' (M.denseSeq a)
      rw [dist_comm] at hxc; linarith)
    obtain ⟨n, zn, _, hzn_r, hzn_b⟩ :=
      hsd y' hxB (Metric.ball y' (α / 4)) Metric.isOpen_ball (Metric.mem_ball_self (by positivity))
    obtain ⟨ℓ₂, hℓ₂⟩ := pow2_lt 4 (show (0 : ℝ) < α / 4 by positivity)
    have hzn_d := M.dist_denseSeq_le_of_mem_cauchyRep hzn_r ℓ₂
    rw [decStream_apply, unpairSeq_apply, dist_comm, two_zpow_neg] at hzn_d
    refine Set.mem_iUnion.mpr ⟨y', ?_⟩; simp only [uOpenSet, Set.mem_iUnion]
    refine ⟨c, j, hxc, Or.inr ⟨M₀, n, ℓ₁, ℓ₂, ?_⟩, (mem_p2 M c j y').mpr hxc⟩
    rw [uR1Base, hℓ₁, Bool.true_and, decide_eq_true_eq]
    exact_mod_cast (uR1_lt_iff _ ℓ₂ j M₀).mpr (by
      linarith [(two_zpow_neg ℓ₂) ▸ (abs_sub_le_iff.mp (hμ c (s (Nat.pair n ℓ₂) - 1) ℓ₂)).2,
        Metric.mem_ball.mp hzn_b, dist_comm y' zn, two_zpow_neg ℓ₂,
        dist_comm y' (M.denseSeq c), dist_triangle (M.denseSeq c) y' zn,
        dist_triangle (M.denseSeq c) zn (M.denseSeq (s (Nat.pair n ℓ₂) - 1))])
  · obtain ⟨i, hxi⟩ : ∃ i, x ∈ (W i).1 :=
      by_contra fun hno ↦ hxB (hdiff ▸ ⟨hxA, fun hu ↦ hno (Set.mem_iUnion.mp hu)⟩)
    obtain rfl : y' = y i := Part.mem_unique hy'_m (mem_rFun_W W y hdiff hdisj hxA hxi)
    rw [mem_openSetRep_iff.mp (hpT i), mem_openSetOfName_iff] at hxi
    obtain ⟨k, hqik, hxk⟩ := hxi; rw [unpairSeq_apply] at hqik hxk
    obtain ⟨m₀, ℓ₂, hℓ₂⟩ := ex_zb_p2 hμ (fun m ↦ by
      rw [dist_comm]; simpa [unpairSeq_apply] using M.dist_denseSeq_le_of_mem_cauchyRep (ht i) m)
      hy'V
    rw [M.stdBallNum_apply, Metric.mem_ball] at hxk
    obtain ⟨j, h2j⟩ := pow2_succ_lt (half_pos (sub_pos.mpr hxk))
    obtain ⟨c, hxc⟩ := ex_dense M x (ε := (2 : ℝ) ^ (-(j : ℤ) + 1)) (zpow_pos (by norm_num) _)
    obtain ⟨ℓ₁, hℓ₁⟩ := ex_zb hμ (show M.stdBallFormalIncl (Nat.pair c (p2c j))
        (pT (Nat.pair i k) - 1) by
      simp only [M.stdBallFormalIncl_def, Nat.unpair_pair, posRatNum_p2c]
      have := dist_triangle (M.denseSeq c) x (M.denseSeq (pT (Nat.pair i k) - 1).unpair.1)
      rw [dist_comm] at hxc; linarith)
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩; simp only [uOpenSet, Set.mem_iUnion]
    refine ⟨c, j, hxc, Or.inl ⟨i, k, m₀, ℓ₁, ℓ₂, ?_⟩, (mem_p2 M c j x).mpr hxc⟩
    simp only [uR0Base, hqik, hℓ₁, Bool.true_and, decide_true]; exact hℓ₂
private abbrev IsGPre {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (φ : List ℕ → List ℕ) (A B : Set X) (W : ℕ → OpenSets X) (y : ℕ → X) (hBc : IsClosed B) :
    Prop := ∀ (a kr : ℕ) {pT t s : ℕ → ℕ}, W ∈ (openSetRep M.stdBallNum).seqRep pT →
  y ∈ M.cauchyRep.seqRep t → (⟨B, hBc⟩ : ClosedSets X) ∈ M.rangeRep s →
  ∃ u ∈ evalWordMachine φ (interleaveSeq (fun _ ↦ Nat.pair a kr) (interleaveSeq pT
      (interleaveSeq t s))), openSetOfName M.stdBallNum u ∩ A =
    {x : X | ∃ y' ∈ rFun A B W y x, y' ∈ M.stdBallNum (Nat.pair a (p2c (kr + 2)))}
private lemma ex_gPre {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) (μ : ℕ → ℕ → ℚ)
    (hμ : IsDistApprox M μ) (hμ_c : Computable₂ μ) :
    ∃ φ : List ℕ → List ℕ, Computable φ ∧ IsPrefixMonotone φ ∧
      ∀ ⦃A B : Set X⦄ ⦃W : ℕ → OpenSets X⦄ ⦃y : ℕ → X⦄ {hBc : IsClosed B}, B.Nonempty → B ⊆ A →
        IsRelDugundjiSys A W y → A \ (⋃ i, (W i).1) = B →
        Pairwise (fun i j ↦ Disjoint (W i).1 (W j).1) → IsGPre M φ A B W y hBc := by
  let Fu : (ℕ → ℕ) → ℕ → ℕ := fun w m ↦ uStep μ (prefixWord w (reqU m)) m
  have hFuc : IsType2Computable (fun w ↦ Part.some (Fu w)) :=
    isType2Computable_of_prefixRead ((comp_add (comp_mul (cK 16) (comp_mul (comp_add (comp_mul
      (cK 2) .id) (cK 1)) (comp_add (comp_mul (cK 2) .id) (cK 1)))) (cK 16)).of_eq fun _ ↦ by
        simp [reqU, sq]) (comp_uStep hμ_c) fun _ _ ↦ rfl
  obtain ⟨Su, hSuc, hSu⟩ :=
    exists_smn_eta ⟨_, isBaireContGDelta_iff_isType2Continuous.mpr hFuc.isType2Continuous⟩ hFuc
  obtain ⟨_, hFc', hFur⟩ := isComputableMap_iff.mp (isComputableMap_totCont_iUnion M M)
  obtain ⟨φ, hφc, hφm, hφeq⟩ := isType2Computable_iff.mp (t2_compFn hFc'
    (isType2Computable_interleave hSuc (isType2Computable_of_fixed_req (cK 0)
      (computable₂_mk (cK 0) fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) fun _ _ ↦ rfl)))
  refine ⟨φ, hφc, hφm, fun A B W y hBc hB_ne hBA hRel hdiff hdisj a kr pT t s hpT ht hs ↦ ?_⟩
  let wf := interleaveSeq (fun _ ↦ Nat.pair a kr) (interleaveSeq pT (interleaveSeq t s))
  let uF : X → OpenSets X := fun x ↦ ⟨uOpenSet M μ pT t s a kr x, isOpen_iUnion fun _ ↦
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ M.stdBallNum.isOpen_apply _⟩
  have hu : IsRealizer M.cauchyRep (openSetRep M.stdBallNum) (uF : X →. OpenSets X)
      (eta (Su wf)).1 := isRealizer_lift_iff.mpr fun p x hx ↦ ⟨Fu (interleaveSeq wf p),
    hSu wf p ▸ Part.mem_some _, mem_openSetRep_iff.mpr (uOpenSet_eq hμ pT t s p a kr hx).symm⟩
  obtain ⟨u, _, hUr⟩ := isRealizer_lift_iff.mp hFur (show TotCont.ofTotal uF
      (isContinuousMap_iff.mpr ⟨_, isBaireContGDelta_iff_isType2Continuous.mp (eta (Su wf)).2, hu⟩)
      ∈ totContRep M.cauchyRep (openSetRep M.stdBallNum) (interleaveSeq (Su wf) (fun _ ↦ 0)) by
    rw [mem_totContRep_iff, evenSubseq_interleaveSeq, TotCont.ofTotal_val]; exact hu)
  exact ⟨u, by change u ∈ evalWordMachine φ wf; rwa [← hφeq], (by
    rw [← mem_openSetRep_iff.mp hUr]; ext z; simp [uF] :
      openSetOfName M.stdBallNum u = ⋃ z : X, uOpenSet M μ pT t s a kr z) ▸
    Set.Subset.antisymm (uOpenSet_snd hμ hB_ne hBA hRel hdiff hdisj a kr hpT ht hs)
      fun x hx ↦ ⟨uOpenSet_comp hμ hBA hdiff hdisj a kr hpT ht hs hx, hx.choose_spec.1.1⟩⟩
private def preList (u : List ℕ) (ak N : ℕ) : List ℕ :=
  (List.range N).map fun i ↦ bif i.bodd then u.getD (2 * i.div2) 0 else ak
private lemma primrec_preList : Primrec fun q : (List ℕ × ℕ) × ℕ ↦ preList q.1.1 q.1.2 q.2 :=
  Primrec.list_map (Primrec.list_range.comp Primrec.snd) (Primrec.cond (Primrec.nat_bodd.comp
    Primrec.snd) ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_div2.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to₂
private lemma preList_pw (pT t s p : ℕ → ℕ) (a k N L : ℕ) (hL : N ≤ L) :
    preList (prefixWord (interleaveSeq (interleaveSeq pT (interleaveSeq t s)) p) L)
        (Nat.pair a k) N = prefixWord (interleaveSeq (fun _ ↦ Nat.pair a k)
          (interleaveSeq pT (interleaveSeq t s))) N := by
  refine List.ext_getElem (by simp [preList]) fun i hi _ ↦ ?_
  simp only [preList, List.length_map, List.length_range, List.getElem_map, List.getElem_range,
    getElem_prefixWord, ← pairStream_eq_interleaveSeq, pairStream_apply] at hi ⊢
  have h1 := Nat.bodd_add_div2 i; cases hb : i.bodd; · simp
  rw [hb, Bool.toNat_true] at h1; simp only [Bool.cond_true]
  rw [getD_prefixWord _ (by omega) 0, pairStream_two_mul]; simp only [pairStream_apply]
private def retPred (φ : List ℕ → List ℕ) (μ : ℕ → ℕ → ℚ) (uk : List ℕ × ℕ) (c : ℕ) : Bool :=
  let ul := listGetNat (φ (preList uk.1 (Nat.pair (epField 0 c) uk.2) (epField 4 c))) (epField 1 c)
  decide (2 * c + 2 ≤ uk.1.length) && decide (1 ≤ ul) && zbChk μ
    (Nat.pair (uk.1.getD (2 * epField 2 c + 1) 0) (p2c (epField 2 c))) (ul - 1) (epField 3 c)
private def retStep (φ : List ℕ → List ℕ) (μ : ℕ → ℕ → ℚ) (u : List ℕ) (k : ℕ) : Option ℕ :=
  (firstHit (retPred φ μ) (u, k) u.length).map (epField 0)
private lemma comp_retStep {φ : List ℕ → List ℕ} (hφ : Computable φ) {μ : ℕ → ℕ → ℚ}
    (hμ : Computable₂ μ) : Computable₂ (retStep φ μ) := by
  let hu : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1.1 := c1.comp c1
  let ef r : Computable fun p : (List ℕ × ℕ) × ℕ ↦ epField r p.2 := (computable_epField r).comp c2
  let hul := primrec_listGetNat.to_comp.comp (hφ.comp (primrec_preList.to_comp.comp
    ((hu.pair (comp_npair (ef 0) (c2.comp c1))).pair (ef 4)))) (ef 1)
  have hp : Computable₂ (retPred φ μ) := computable₂_mk (comp_and (comp_and (comp_le
    (comp_add (comp_mul (cK 2) c2) (cK 2)) (Computable.list_length.comp hu)) (comp_le (cK 1) hul))
    ((comp_zbChk hμ).comp ((comp_npair (comp_getD 0 hu (comp_add (comp_mul (cK 2) (ef 2))
      (cK 1))) (comp_p2c.comp (ef 2))).pair ((Primrec.pred.to_comp.comp hul).pair (ef 3)))))
    fun _ _ ↦ by simp only [retPred, Nat.pred_eq_sub_one]
  exact computable₂_mk (Computable.option_map (computable_firstHit hp
    (Computable.list_length.comp c1)) ((computable_epField 0).comp c2).to₂) fun _ _ ↦ rfl
private lemma isPrefCons_retStep (φ : List ℕ → List ℕ) (μ : ℕ → ℕ → ℚ) :
    IsPrefixConsistent (retStep φ μ) := by
  rw [isPrefixConsistent_iff]; intro u v huv k a ha; dsimp only [retStep] at ha ⊢
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨hlt, ht, hmin⟩ := (firstHit_spec (retPred φ μ) (u, k) u.length).2 c |>.mp hc
  have hlen : 2 * c + 2 ≤ u.length := by
    simp only [retPred, Bool.and_eq_true, decide_eq_true_eq] at ht; exact ht.1.1
  have hagree j (hj : j ≤ c) : retPred φ μ (v, k) j = retPred φ μ (u, k) j := by
    have hjl : 2 * j + 2 ≤ u.length := by omega
    have := epField_le 2 j; have := epField_le 4 j; dsimp only [retPred]
    have hp : preList v (Nat.pair (epField 0 j) k) (epField 4 j) =
        preList u (Nat.pair (epField 0 j) k) (epField 4 j) := List.map_congr_left fun i hi ↦ by
      rw [List.mem_range] at hi; cases hb : i.bodd; · rfl
      have := Nat.bodd_add_div2 i; rw [hb, Bool.toNat_true] at this
      simp only [Bool.cond_true]; exact getD_prefixWord_of_lt_le huv (by omega)
    rw [decide_eq_true (hjl.trans huv.length_le), decide_eq_true hjl,
      getD_prefixWord_of_lt_le huv (by omega), hp]
  exact Option.map_eq_some_iff.mpr ⟨c, (firstHit_spec (retPred φ μ) (v, k) v.length).2 c |>.mpr
    ⟨lt_of_lt_of_le hlt huv.length_le, (hagree c le_rfl).trans ht,
      fun j hj ↦ (hagree j hj.le).trans (hmin j hj)⟩, rfl⟩
private lemma retStep_ok {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) {φ : List ℕ → List ℕ} (hφ : IsPrefixMonotone φ)
    {A B : Set X} {W : ℕ → OpenSets X} {y : ℕ → X} {hBc : IsClosed B}
    (hg : IsGPre M φ A B W y hBc) {pT t s p : ℕ → ℕ} {x y' : X} (hx : x ∈ M.cauchyRep p)
    (hy' : y' ∈ rFun A B W y x) (hpT : W ∈ (openSetRep M.stdBallNum).seqRep pT)
    (ht : y ∈ M.cauchyRep.seqRep t) (hs : (⟨B, hBc⟩ : ClosedSets X) ∈ M.rangeRep s) (k : ℕ) :
    (∀ {n a' : ℕ}, retStep φ μ (prefixWord (interleaveSeq (interleaveSeq pT
        (interleaveSeq t s)) p) n) k = some a' →
      dist y' (M.denseSeq a') < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ∧
    ∃ n : ℕ, (retStep φ μ (prefixWord (interleaveSeq (interleaveSeq pT
      (interleaveSeq t s)) p) n) k).isSome := by
  let w := interleaveSeq (interleaveSeq pT (interleaveSeq t s)) p
  have hz : (-((k + 2 : ℕ) : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) := by omega
  refine ⟨fun {n a'} ha' ↦ ?_, ?_⟩
  · dsimp only [retStep] at ha'; obtain ⟨c, hc, ha_eq⟩ := Option.map_eq_some_iff.mp ha'
    have hct := ((firstHit_spec (retPred φ μ) (prefixWord w n, k)
      (prefixWord w n).length).2 c |>.mp hc).2.1
    simp only [retPred, Bool.and_eq_true, decide_eq_true_eq, length_prefixWord] at hct
    obtain ⟨⟨hlen, hul⟩, hzb⟩ := hct; rw [ha_eq] at hul hzb
    set l := epField 1 c; set m := epField 2 c; set N := epField 4 c
    have := epField_le 2 c; have := epField_le 4 c
    have hpm : (prefixWord w n).getD (2 * m + 1) 0 = p m := by
      dsimp only [w]; rw [getD_prefixWord _ (by omega) 0, interleaveSeq_odd]
    have hul' : 1 ≤ listGetNat (φ (prefixWord (interleaveSeq (fun _ ↦ Nat.pair a' k)
        (interleaveSeq pT (interleaveSeq t s))) N)) l := by
      rwa [← preList_pw pT t s p a' k N n (by omega)]
    rw [hpm, preList_pw pT t s p a' k N n (by omega)] at hzb
    obtain ⟨u, hum, hUe⟩ := hg a' k hpT ht hs
    have hlu := listGet_eval hφ hum hul'; rw [hlu] at hul' hzb
    have hxd : dist x (M.denseSeq (p m)) < (2 : ℝ) ^ (-(m : ℤ) + 1) := by
      rw [dist_comm]; exact (M.dist_denseSeq_le_of_mem_cauchyRep hx m).trans_lt
        (zpow_lt_zpow_right₀ (by norm_num) (by omega))
    obtain ⟨y'', hy'', hV⟩ := Set.mem_ofPred_eq.mp ((congrArg (x ∈ ·) hUe).mp
      ⟨mem_openSetOfName_iff.mpr ⟨l, hul', mem_of_zb hμ hzb ((mem_p2 M _ _ _).mpr hxd)⟩, hy'.1⟩)
    rwa [Part.mem_unique hy'' hy', mem_p2, hz] at hV
  · obtain ⟨a, _⟩ := ex_dense M y' (ε := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (zpow_pos (by norm_num) _)
    obtain ⟨u, hum, hUe⟩ := hg a k hpT ht hs
    obtain ⟨l, hl, hxl⟩ := mem_openSetOfName_iff.mp ((hUe.symm ▸ (Set.mem_ofPred_eq ▸
      ⟨y', hy', (mem_p2 M a (k + 2) y').mpr (by rwa [hz])⟩) :
        x ∈ openSetOfName M.stdBallNum u ∩ A)).1
    obtain ⟨m, ℓ, hℓ⟩ := ex_zb_p2 hμ
      (fun j ↦ by rw [dist_comm]; exact M.dist_denseSeq_le_of_mem_cauchyRep hx j) hxl
    obtain ⟨N, hN⟩ := (hφ.mem_evalWordMachine_iff_exists_getElem?.mp hum) l
    let c := Encodable.encode [a, l, m, ℓ, N]; let n := 2 * c + 2
    have hep q : epField q c = [a, l, m, ℓ, N].getD q 0 := by rw [epField_apply, decList_encode]
    have hmc : m ≤ c := by simpa [hep 2] using epField_le 2 c
    have hNc : N ≤ c := by simpa [hep 4] using epField_le 4 c
    have hpt : retPred φ μ (prefixWord w n, k) c = true := by
      dsimp only [retPred, w]
      simp only [hep, List.getD_cons_zero, List.getD_cons_succ, length_prefixWord]
      rw [getD_prefixWord _ (by omega) 0, preList_pw pT t s p a k N n (by omega),
        interleaveSeq_odd, listGetNat_apply, hN]; simp [n, hl, hℓ]
    rcases hfh : firstHit (retPred φ μ) (prefixWord w n, k) n with _ | c'
    · exact absurd (((firstHit_spec _ _ _).1.mp hfh c (by omega)).symm.trans hpt)
        Bool.false_ne_true
    · exact ⟨n, by dsimp only [retStep]; rw [length_prefixWord, hfh]; rfl⟩
private lemma ex_retract_realizer {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    ∃ S_f : (ℕ → ℕ) → (ℕ → ℕ), IsType2Computable (S_f : (ℕ → ℕ) →. (ℕ → ℕ)) ∧
      ∀ ⦃A B : Set X⦄ ⦃W : ℕ → OpenSets X⦄ ⦃y : ℕ → X⦄ {hBc : IsClosed B}, B.Nonempty → B ⊆ A →
        IsRelDugundjiSys A W y → A \ (⋃ i, (W i).1) = B →
        Pairwise (fun i j ↦ Disjoint (W i).1 (W j).1) → ∀ {pT t s : ℕ → ℕ},
        W ∈ (openSetRep M.stdBallNum).seqRep pT → y ∈ M.cauchyRep.seqRep t →
        (⟨B, hBc⟩ : ClosedSets X) ∈ M.rangeRep s → IsRealizer M.cauchyRep M.cauchyRep
          (rFun A B W y) (eta (S_f (interleaveSeq pT (interleaveSeq t s)))).1 := by
  obtain ⟨μ, hμ_c, hμ⟩ := ex_distApprox M; obtain ⟨φ, hφ_c, hφ_m, hg⟩ := ex_gPre M μ hμ hμ_c
  have hc := isPrefCons_retStep φ μ
  have hFc : IsType2Computable (evalWordMachine (wordMachineOfStep (retStep φ μ))) :=
    IsType2Computable.of_step (comp_retStep hφ_c hμ_c) hc
      fun _ _ ↦ hc.mem_evalWordMachine_wordMachineOfStep_iff
  obtain ⟨S_f, hSfc, hSf⟩ :=
    exists_smn_eta ⟨_, isBaireContGDelta_iff_isType2Continuous.mpr hFc.isType2Continuous⟩ hFc
  refine ⟨S_f, hSfc, fun A B W y hBc hB_ne hBA hRel hdiff hdisj pT t s hpT ht hs ↦ ?_⟩
  rw [isRealizer_iff]; intro p x y' hx hy'; let wc := interleaveSeq pT (interleaveSeq t s)
  have hok k := retStep_ok hμ hφ_m (hg hB_ne hBA hRel hdiff hdisj) hx hy' hpT ht hs k
  choose nFn hnFn using fun k ↦ (hok k).2
  exact ⟨fun k ↦ (retStep φ μ (prefixWord (interleaveSeq wc p) (nFn k)) k).get (hnFn k),
    hSf wc p ▸ hc.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun k ↦ ⟨nFn k, Option.get_mem _⟩,
    mem_cRep_succ fun k ↦ (hok k).1 (Option.get_mem _)⟩
private lemma rFun_mem_op {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {Yset : Set (Set X)} (δY : Representation {Y : Set X // Y ∈ Yset})
    (hc : ∀ Y ∈ Yset, IsClosed Y) {AB : ClosedSubpair X Yset} {W : ℕ → OpenSets X} {y : ℕ → X}
    (hRel : IsRelDugundjiSys AB.1.1.1 W y) (hdiff : AB.1.1.1 \ ⋃ i, (W i).1 = AB.1.2.1)
    {S : ℕ → ℕ} (hr : IsRealizer M.cauchyRep M.cauchyRep (rFun AB.1.1.1 AB.1.2.1 W y) (eta S).1)
    (hB : AB.1.2.1 ≠ Set.univ) : (⟨rFun AB.1.1.1 AB.1.2.1 W y, isContinuousMap_iff.mpr ⟨_,
      isBaireContGDelta_iff_isType2Continuous.mp (eta S).2, hr⟩, hc _ AB.1.1.2⟩ :
        RelCont M.cauchyRep M.cauchyRep IsClosed) ∈ (retractSubspaceOp M δY).toMultifunction AB :=
  ⟨hB, rfl, (relSys_props AB.2.2 hRel hdiff).2.2, fun _ hx ↦ mem_rFun_B AB.2.2 W y hx⟩

/-- Domain characterization of `retractSubspaceOp` (`dom E' = {(A, B) ∈ F | B ≠ X}`). -/
theorem retractSubspaceOp_dom {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {Yset : Set (Set X)} {δY : Representation {Y : Set X // Y ∈ Yset}}
    (hclosed : ∀ Y ∈ Yset, IsClosed Y) (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y)
    {AB : ClosedSubpair X Yset} : AB ∈ (retractSubspaceOp M δY).dom ↔ AB.1.2.1 ≠ Set.univ := by
  rw [Problem.dom_eq, Multifunction.dom_def]; refine ⟨fun ⟨_, h⟩ ↦ h.1, fun hB_ne ↦ ?_⟩
  obtain ⟨⟨A', ⟨⟨W, y⟩, hRel⟩⟩, _, hproj, hdisj⟩ :=
    (zdRelDugundjiOp_dom (M := M) (δY := δY) hclosed hdim).mpr hB_ne
  obtain rfl : A' = AB.1.1 := congrArg (fun p : ClosedSubpair X Yset ↦ p.1.1) hproj
  have hdiff : AB.1.1.1 \ ⋃ i, (W i).1 = AB.1.2.1 := by
    simpa [relDugundjiProj_snd_val] using congrArg (fun p : ClosedSubpair X Yset ↦ p.1.2.1) hproj
  obtain ⟨_, _, hSf⟩ := ex_retract_realizer M
  obtain ⟨_, hpT⟩ := (openSetRep M.stdBallNum).seqRep.exists_mem W
  obtain ⟨_, ht⟩ := M.cauchyRep.seqRep.exists_mem y
  obtain ⟨_, hs⟩ := M.rangeRep.exists_mem AB.1.2
  exact ⟨_, rFun_mem_op M δY hclosed hRel hdiff (hSf AB.2.1 AB.2.2 hRel hdiff hdisj hpT ht hs)
    hB_ne⟩

/-- **Theorem 1** (L2029–2151): if `Yset` consists of closed zero-dimensional subsets with
`δY ≤ δ_{Π⁰₁}|^Yset` and `\tilde{S}` (`zdCoverShrinkOp`) is computable, then `retractSubspaceOp`
(`E'`) is `(δ_5; [δ_X → δ_X]_{Π⁰₁(X)})`-computable. -/
theorem isComputableProblem_retractSubspaceOp {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {Yset : Set (Set X)}
    (δY : Representation {Y : Set X // Y ∈ Yset}) (hclosed : ∀ Y ∈ Yset, IsClosed Y)
    (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y)
    (hδY : RepLe δY (closedSetSubtypeRep M Yset hclosed))
    (hS : IsComputableProblem (zdCoverShrinkOp M δY)) :
    IsComputableProblem (retractSubspaceOp M δY) := by
  obtain ⟨F_R', hFR'_c, hFR'_r⟩ := isComputableProblem_iff.mp
    (isComputableProblem_zdRelDugundjiOp M δY hclosed hdim hS)
  obtain ⟨F_A, hFA_c, hFA_r⟩ := isComputableMap_iff.mp
    ((repLe_closedSetSubtypeRep_iff hclosed).mp hδY)
  obtain ⟨S_f, hSf_c, hSf_r⟩ := ex_retract_realizer M
  have hSf_comp : IsType2Computable fun wp ↦ Part.some (S_f (interleaveSeq
      (evenSubseq (oddSubseq (oddSubseq wp))) (interleaveSeq (oddSubseq (oddSubseq (oddSubseq
        (oddSubseq (oddSubseq (oddSubseq wp)))))) (evenSubseq (oddSubseq (evenSubseq wp)))))) :=
    (funext fun p ↦ (Part.bind_some _ _).symm) ▸ hSf_c.comp (isType2Computable_interleave
      (t2_e (t2_o (t2_o .id))) (isType2Computable_interleave
        (t2_o (t2_o (t2_o (t2_o (t2_o (t2_o .id)))))) (t2_e (t2_o (t2_e .id)))))
  refine isComputableProblem_iff.mpr ⟨_, t2_bind_withInput hFR'_c
    (t2_pairMapTotal hSf_comp (t2_compFn hFA_c (t2_e (t2_e .id)))),
    Problem.isPartialRealizer_iff.mpr fun w₀ AB hw₀ ⟨_, hB_ne, _⟩ ↦ ?_⟩
  obtain ⟨w_R', hwR', ⟨A', ⟨⟨W, y⟩, hRel⟩⟩, hDr, _, hproj, hdisj⟩ :=
    Problem.isPartialRealizer_iff.mp hFR'_r (retractSubspaceOp_ρX M δY ▸ hw₀)
      ((zdRelDugundjiOp_dom hclosed hdim).mpr hB_ne)
  rw [zdRelDugundjiOp_ρY, mem_relDugundjiSysRep_iff] at hDr
  obtain rfl : A' = AB.1.1 := congrArg (fun p : ClosedSubpair X Yset ↦ p.1.1) hproj
  have hdiff : AB.1.1.1 \ ⋃ i, (W i).1 = AB.1.2.1 := by
    simpa [relDugundjiProj_snd_val] using congrArg (fun p : ClosedSubpair X Yset ↦ p.1.2.1) hproj
  rw [retractSubspaceOp_ρX, mem_relDugundjiPairRep_iff] at hw₀
  obtain ⟨w_A, hwA, hA_rep⟩ := isRealizer_lift_iff.mp hFA_r hw₀.1
  have hr := hSf_r AB.2.1 AB.2.2 hRel hdiff hdisj hDr.2.1 hDr.2.2.2
    (M.mem_rangeDistRep_iff.mp hw₀.2).1
  refine ⟨_, Part.mem_bind_iff.mpr ⟨w_R', hwR', by
      simp only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
      exact (Part.mem_map_iff _).mpr ⟨w_A, hwA, rfl⟩⟩, _, ?_,
    rFun_mem_op M δY hclosed hRel hdiff hr hB_ne⟩
  rw [retractSubspaceOp_ρY, mem_relContRep_iff]
  simp only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]; exact ⟨hr, hA_rep⟩

end ThmA

end Papers.arxiv_1801_10280
