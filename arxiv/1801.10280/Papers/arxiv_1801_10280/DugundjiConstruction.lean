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

public import Papers.arxiv_1801_10280.DugundjiSystem
public import Papers.arxiv_1801_10280.DugundjiBallComp
public import Papers.arxiv_1801_10280.LFShrink
public import PaperLib.Computability.ComputableAnalysis.CauchyReal

import PaperLib.Computability.Primrec.NormalForm
import Papers.arxiv_1801_10280.CompTools
import Papers.arxiv_1801_10280.PreimageOps

/-!
# Computable Construction of Dugundji Systems (Proposition 2 and Remark 1 / Eq. (3))

Formalizes Section 3 of Robert Kenny, *"Dugundji systems and a retract characterization of
effective zero-dimensionality"* (`arXiv:1801.10280v5`): `repLe_distGreaterRep_closedSetRep`,
`repLe_rangeDistRep_closedSetRep`, `PosRat`, `ratRep`, `AnyDugundjiSys`, `DugundjiUpperBoundZ0`
(`Z_0`, `δ_7`), `dugundjiHelperOp` (`Q'`), `dugundjiConstFnOp` (`C`), `dugundjiSystemOp` (`Q`,
Proposition 2), `eq_dugundji_bound` (Remark 1, Eq. (3)), and `dugundjiSystemOneOp`.
-/

public section
open scoped Topology ENNReal
open Weihrauch Computability
namespace Papers.arxiv_1801_10280

section Helpers
private lemma cK {α β : Type*} [Primcodable α] [Primcodable β] (b : β) :
    Computable fun _ : α ↦ b := Computable.const b
private lemma c1 {α β : Type*} [Primcodable α] [Primcodable β] :
    Computable fun p : α × β ↦ p.1 := Computable.fst
private lemma c2 {α β : Type*} [Primcodable α] [Primcodable β] :
    Computable fun p : α × β ↦ p.2 := Computable.snd
private lemma t2_even : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (evenSubseq p)) := by
  simpa only [← fstStream_eq_evenSubseq] using isType2Computable_fstStream
private lemma t2_odd : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (oddSubseq p)) := by
  simpa only [← sndStream_eq_oddSubseq] using isType2Computable_sndStream
private lemma t2_pairMap {F₁ F₂ : (ℕ → ℕ) →. (ℕ → ℕ)} (h₁ : IsType2Computable F₁)
    (h₂ : IsType2Computable F₂) : IsType2Computable (fun p ↦ (F₁ p).bind fun q₁ ↦
      (F₂ p).map fun q₂ ↦ interleaveSeq q₁ q₂) := by
  simpa only [pairStream_eq_interleaveSeq] using h₁.pair h₂
private lemma mem_pairMap {P₁ P₂ : Part (ℕ → ℕ)} {q₁ q₂ : ℕ → ℕ} (h₁ : q₁ ∈ P₁) (h₂ : q₂ ∈ P₂) :
    interleaveSeq q₁ q₂ ∈ P₁.bind fun a ↦ P₂.map fun b ↦ interleaveSeq a b :=
  Part.mem_bind_iff.mpr ⟨q₁, h₁, (Part.mem_map_iff _).mpr ⟨q₂, h₂, rfl⟩⟩
private lemma t2_compFn {G : (ℕ → ℕ) →. (ℕ → ℕ)} {f : (ℕ → ℕ) → ℕ → ℕ} (hG : IsType2Computable G)
    (hf : IsType2Computable (fun p ↦ Part.some (f p))) : IsType2Computable (fun p ↦ G (f p)) := by
  rw [show (fun p ↦ G (f p)) = _ from funext fun p ↦ (Part.bind_some _ _).symm]; exact hG.comp hf
private lemma t2_compTotal {f g : (ℕ → ℕ) → ℕ → ℕ}
    (hf : IsType2Computable (fun p ↦ Part.some (f p))) (hg : IsType2Computable
      (fun p ↦ Part.some (g p))) : IsType2Computable (fun p ↦ Part.some (f (g p))) := by
  simpa only [Part.bind_some] using hf.comp hg
private lemma t2_withInput {F : (ℕ → ℕ) →. (ℕ → ℕ)} (hF : IsType2Computable F) :
    IsType2Computable (fun w ↦ (F w).map fun a ↦ interleaveSeq w a) := by
  simpa only [PFun.id_apply, Part.bind_some] using t2_pairMap .id hF
private lemma t2_pairMapTotal {f : (ℕ → ℕ) → ℕ → ℕ} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hf : IsType2Computable (fun p ↦ Part.some (f p))) (hF : IsType2Computable F) :
    IsType2Computable (fun p ↦ (F p).map fun q ↦ interleaveSeq (f p) q) := by
  simpa only [Part.bind_some] using t2_pairMap hf hF
private lemma natPair_lt_add_sq (a b : ℕ) : Nat.pair a b < (a + b + 1) ^ 2 := by
  rw [Nat.pair]; split_ifs <;> nlinarith
private lemma listGetNat_eq_of_mem_evalWordMachine {φ : List ℕ → List ℕ} (hφ : IsPrefixMonotone φ)
    {st q : ℕ → ℕ} (hq : q ∈ evalWordMachine φ st) {n l : ℕ}
    (hl : 1 ≤ listGetNat (φ (prefixWord st n)) l) : listGetNat (φ (prefixWord st n)) l = q l := by
  have hlt : l < (φ (prefixWord st n)).length := by
    by_contra hn; rw [listGetNat_apply, List.getElem?_eq_none_iff.mpr (by omega)] at hl; simp at hl
  obtain ⟨n', hn'⟩ := (hφ.mem_evalWordMachine_iff_exists_getElem?.mp hq) l
  rw [listGetNat_apply, List.getElem?_eq_getElem hlt]; exact Option.some.inj ((hφ.getElem?_eq_some
    (prefixWord_isPrefix_iff.mpr (le_max_left n n')) (List.getElem?_eq_getElem hlt)).symm.trans
    (hφ.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_right n n')) hn'))
private def icPref (stride off : ℕ) (pref : List ℕ) (s a : ℕ) : List ℕ :=
  (List.range (2 * s)).map fun t ↦ bif t.bodd then a else pref.getD (stride * t.div2 + off) 0
private lemma icPref_prefixWord (stride off : ℕ) (p : ℕ → ℕ) (s a : ℕ) {N : ℕ}
    (hN : ∀ t < s, stride * t + off < N) : icPref stride off (prefixWord p N) s a =
      prefixWord (interleaveSeq (fun k ↦ p (stride * k + off)) (fun _ ↦ a)) (2 * s) := by
  refine List.ext_getElem (by simp [icPref]) fun t ht _ ↦ ?_
  simp only [icPref, List.length_map, List.length_range] at ht; simp only [icPref, List.getElem_map,
    List.getElem_range, getElem_prefixWord, ← pairStream_eq_interleaveSeq, pairStream_apply]
  cases t.bodd
  · simp only [Bool.cond_false]; exact getD_prefixWord p (hN _ (by rw [Nat.div2_val]; omega)) 0
  · simp
private lemma icPref_eq_of_prefix {stride off : ℕ} {u v : List ℕ} (huv : u <+: v) {s a : ℕ}
    (hs : ∀ t < s, stride * t + off < u.length) :
    icPref stride off v s a = icPref stride off u s a := List.map_congr_left fun t ht ↦ by
  cases t.bodd <;> [exact getD_prefixWord_of_lt_le huv
    (hs _ (by rw [List.mem_range] at ht; rw [Nat.div2_val]; omega)); rfl]
private lemma computable_icPref (stride off : ℕ) :
    Computable fun q : (List ℕ × ℕ) × ℕ ↦ icPref stride off q.1.1 q.1.2 q.2 :=
  (Computable.list_map (Primrec.list_range.to_comp.comp (comp_mul (cK 2) (c2.comp c1)))
    (Computable.cond (Primrec.nat_bodd.to_comp.comp c2) (c2.comp c1) (comp_getD 0
      (c1.comp (c1.comp c1)) (comp_add (comp_mul (cK stride)
      (Primrec.nat_div2.to_comp.comp c2)) (cK off)))).to₂).of_eq fun _ ↦ rfl
end Helpers

section ClosedSetReduction
private def distStep (φu : List ℕ → List ℕ) (wPref : List ℕ) (m : ℕ) : ℕ :=
  let b := m.unpair.1
  let cd := listGetNat (φu (icPref 1 0 wPref m.unpair.2.unpair.2 b.unpair.1)) m.unpair.2.unpair.1
  if 1 ≤ cd ∧ posRatNum b.unpair.2 < Denumerable.ofNat ℚ cd.pred then b + 1 else 0
private lemma computable_distStep {φu : List ℕ → List ℕ} (hφu : Computable φu) :
    Computable₂ (distStep φu) := by
  have hb := computable_unpair1.comp (c2 : Computable fun x : List ℕ × ℕ ↦ x.2)
  have hcd := primrec_listGetNat.to_comp.comp (hφu.comp ((computable_icPref 1 0).comp
    ((c1.pair (computable_unpair22.comp c2)).pair (computable_unpair1.comp hb))))
    (computable_unpair21.comp c2)
  exact computable₂_mk (computable_ite_bool (comp_and (comp_le (cK 1) hcd)
    (computable_rat_lt_decide.comp ((computable_posRatNum.comp (computable_unpair2.comp hb)).pair
      ((Computable.ofNat ℚ).comp (Primrec.pred.to_comp.comp hcd)))))
    (Computable.succ.comp hb) (cK 0)) fun _ _ ↦ by simp [distStep, decide_eq_true_eq]
/-- Effective reduction from `distGreaterRep` to `closedSetRep`. -/
theorem repLe_distGreaterRep_closedSetRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : RepLe M.distGreaterRep (closedSetRep M.stdBallNum) := by
  obtain ⟨u, hu_comp, hu_eq⟩ := exists_utm_eta
  obtain ⟨φu, hφu_comp, hφu_mono, hu_eval⟩ := isType2Computable_iff.mp hu_comp
  let F p m := distStep φu (prefixWord p m.unpair.2.unpair.2) m
  refine repLe_iff.mpr (isComputableMap_iff.mpr ⟨_, isType2Computable_of_prefixRead
    computable_unpair22 (computable_distStep hφu_comp) (fun _ _ ↦ rfl), isRealizer_lift_iff.mpr
    fun p A hp ↦ ?_⟩); rw [M.mem_distGreaterRep_iff] at hp; refine ⟨F p, Part.mem_some _,
    mem_closedSetRep_iff.mpr (Set.ext fun x ↦ ?_)⟩; change x ∈ A.1 ↔ x ∉ openSetOfName
    M.stdBallNum (F p); rw [← not_iff_not, not_not, mem_openSetOfName_iff]
  have hsd a : ∃ sd ∈ evalWordMachine φu (interleaveSeq p (fun _ ↦ a)),
      setDistEReal A.1 (M.denseSeq a) ∈ erealLowerRep sd := by
    obtain ⟨sd, h1, h2⟩ := isRealizer_lift_iff.mp hp (M.mem_cauchyRep_const a)
    exact ⟨sd, by rwa [← hu_eval, hu_eq], h2⟩
  have hpw s a : icPref 1 0 (prefixWord p s) s a = prefixWord (interleaveSeq p (fun _ ↦ a))
      (2 * s) := by simpa using icPref_prefixWord 1 0 p s a fun _ _ ↦ by omega
  have hball {a} {q_r q_d : ℚ} (hqr : 0 < q_r) (hqd : q_r < q_d) (hqd_er : ((q_d : ℝ) : EReal) <
      setDistEReal A.1 (M.denseSeq a)) (hxa : dist x (M.denseSeq a) < (q_r : ℝ)) :
      ∃ m : ℕ, 1 ≤ F p m ∧ x ∈ M.stdBallNum (F p m - 1) := by
    obtain ⟨sd, hsd_ev, hsd_r⟩ := hsd a; obtain ⟨l, hl_ge, hl_eq⟩ := (mem_erealLowerRep_iff.mp
      hsd_r _).mp (by rwa [ofNat_encodeRat]); obtain ⟨N, hN⟩ :=
      (hφu_mono.mem_evalWordMachine_iff_exists_getElem?.mp hsd_ev) l
    let b := Nat.pair a (posRatCode q_r); let m := Nat.pair b (Nat.pair l ((N + 1) / 2))
    have hget : listGetNat (φu (icPref 1 0 (prefixWord p ((N + 1) / 2)) ((N + 1) / 2) a)) l =
        sd l := by rw [hpw, listGetNat_apply,
      hφu_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (by omega)) hN]; rfl
    have hfm : F p m = b + 1 := by
      dsimp only [F, distStep]
      simp only [m, b, Nat.unpair_pair, hget, Nat.pred_eq_sub_one]
      rw [show Denumerable.ofNat ℚ (sd l - 1) = q_d from hl_eq ▸ ofNat_encodeRat q_d,
        posRatNum_posRatCode hqr, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hl_ge, hqd⟩ h]
    have hmem : x ∈ M.stdBallNum (F p m - 1) := by
      rw [hfm, Nat.add_sub_cancel, M.stdBallNum_apply]
      simpa [b, posRatNum_posRatCode hqr, Metric.mem_ball] using hxa
    exact ⟨m, by rw [hfm]; omega, hmem⟩
  constructor
  · intro hxA; by_cases hAne : A.1.Nonempty
    · have hx_pos := (A.2.notMem_iff_infDist_pos hAne).mp hxA; obtain ⟨q_r, hqr_p, _⟩ :=
        exists_rat_btwn (by linarith : (0 : ℝ) < Metric.infDist x A.1 / 4)
      obtain ⟨_, ⟨a, rfl⟩, hxa⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq x)
        ((q_r : ℝ) / 2) (by linarith); have := Metric.infDist_le_infDist_add_dist (x := x)
        (y := M.denseSeq a) (s := A.1); obtain ⟨q_d, hqd_lo, hqd_hi⟩ := exists_rat_btwn
        (by linarith : (q_r : ℝ) < Metric.infDist (M.denseSeq a) A.1)
      exact hball (by exact_mod_cast hqr_p) (by exact_mod_cast hqd_lo) (by
        rw [setDistEReal_of_nonempty hAne]; exact EReal.coe_lt_coe_iff.mpr hqd_hi) (by linarith)
    · rw [Set.not_nonempty_iff_eq_empty] at hAne; obtain ⟨_, ⟨a, rfl⟩, hxa⟩ :=
        Metric.mem_closure_iff.mp (M.denseRange_denseSeq x) 1 one_pos
      exact hball one_pos (by norm_num : (1 : ℚ) < 2) (by
        rw [hAne, setDistEReal_empty]; exact EReal.coe_lt_top _) (by simpa using hxa)
  · rintro ⟨m, hm, hxm⟩; dsimp only [F, distStep] at hm hxm; split_ifs at hm hxm with hok
    · rw [Nat.add_sub_cancel, M.stdBallNum_apply, Metric.mem_ball] at hxm
      by_cases hAne : A.1.Nonempty
      · set b := m.unpair.1; set l := m.unpair.2.unpair.1; set a := b.unpair.1
        obtain ⟨sd, hsd_ev, hsd_r⟩ := hsd a; rw [hpw, listGetNat_eq_of_mem_evalWordMachine hφu_mono
          hsd_ev hok.1] at hok; have he := (mem_erealLowerRep_iff.mp hsd_r _).mpr ⟨l, hok.1, rfl⟩
        rw [setDistEReal_of_nonempty hAne, EReal.coe_lt_coe_iff] at he; have hqr_lt :
          (posRatNum b.unpair.2 : ℝ) < (Denumerable.ofNat ℚ (sd l - 1) : ℝ) := by
            rw [← Nat.pred_eq_sub_one]; exact_mod_cast hok.2
        have := Metric.infDist_le_infDist_add_dist (x := M.denseSeq a) (y := x) (s := A.1)
        rw [dist_comm] at hxm; exact (A.2.notMem_iff_infDist_pos hAne).mpr (by linarith)
      · rw [Set.not_nonempty_iff_eq_empty] at hAne; simp [hAne]
    · omega
/-- Effective reduction from `rangeDistRep` to `closedSetRep`. -/
theorem repLe_rangeDistRep_closedSetRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : RepLe M.rangeDistRep (closedSetRep M.stdBallNum) :=
  (repLe_iff.mpr (isComputableMap_iff.mpr ⟨_, t2_odd, isRealizer_lift_iff.mpr fun w _ hw ↦
    ⟨oddSubseq w, Part.mem_some _, (M.mem_rangeDistRep_iff.mp hw).2⟩⟩)).trans
    (repLe_distGreaterRep_closedSetRep M)
end ClosedSetReduction

section DugundjiReps
/-- Positive rational numbers `{q : ℚ // 0 < q}`. -/
abbrev PosRat := {q : ℚ // 0 < q}
/-- Standard representation of `PosRat` decoding `p 0` via `posRatNum`. -/
def posRatRep : Representation PosRat :=
  Representation.ofTotal (fun p ↦ ⟨posRatNum (p 0), posRatNum_pos (p 0)⟩) fun q ↦
    ⟨fun _ ↦ posRatCode q.1, Subtype.ext (posRatNum_posRatCode q.2)⟩
/-- Definitional equality for `posRatRep`. -/
theorem posRatRep_def : posRatRep =
    Representation.ofTotal (fun p ↦ ⟨posRatNum (p 0), posRatNum_pos (p 0)⟩) fun q ↦
      ⟨fun _ ↦ posRatCode q.1, Subtype.ext (posRatNum_posRatCode q.2)⟩ := by rfl
/-- Membership characterization for `posRatRep`. -/
@[simp] theorem mem_posRatRep_iff {p : ℕ → ℕ} {q : PosRat} :
    q ∈ posRatRep p ↔ q.1 = posRatNum (p 0) :=
  (Representation.isName_ofTotal_iff _ _).trans (eq_comm.trans Subtype.ext_iff)
/-- Standard representation of `ℚ` decoding `p 0` via `Denumerable.ofNat ℚ`. -/
def ratRep : Representation ℚ := Representation.ofDenumerable ℚ
/-- Definitional equality for `ratRep`. -/
theorem ratRep_def : ratRep = Representation.ofDenumerable ℚ := by rfl
/-- Membership characterization for `ratRep`. -/
@[simp] theorem mem_ratRep_iff {p : ℕ → ℕ} {q : ℚ} :
    q ∈ ratRep p ↔ q = Denumerable.ofNat ℚ (p 0) := Representation.mem_ofDenumerable_iff
/-- Dugundji systems with arbitrary positive coefficient `1 + ε` (`ε > 0`). -/
abbrev AnyDugundjiSys (X : Type*) [MetricSpace X] :=
  {D : (ℕ → OpenSets X) × (ℕ → X) // ∃ ε > 0, IsDugundjiSystem ε (⋃ i, (D.1 i).1)ᶜ D.1 D.2}
/-- Embed a unit-coefficient `DugundjiSys` into `AnyDugundjiSys`. -/
def DugundjiSys.toAnyDugundjiSys {X : Type*} [MetricSpace X] (D : DugundjiSys X) :
    AnyDugundjiSys X := ⟨D.1, 1, one_pos, D.2⟩
/-- Definitional equality for `DugundjiSys.toAnyDugundjiSys`. -/
theorem DugundjiSys.toAnyDugundjiSys_def {X : Type*} [MetricSpace X] (D : DugundjiSys X) :
    D.toAnyDugundjiSys = ⟨D.1, 1, one_pos, D.2⟩ := by rfl
/-- Every `D : AnyDugundjiSys X` belongs to the locally finite union family over shifted balls. -/
theorem AnyDugundjiSys.isLFInUnion {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (D : AnyDugundjiSys X) : IsLFInUnion M.stdBallNum.shift (fun i ↦ (D.1.1 i).1) := by
  rw [isLFInUnion_def]; intro x i hxi; obtain ⟨_, _, hD⟩ := D.2
  obtain ⟨U, hU, hxU, hfin⟩ := hD.locallyFinite_union x (Set.mem_iUnion.mpr ⟨i, hxi⟩)
  obtain ⟨_, ⟨a, rfl⟩, hxa, haU⟩ :=
    M.stdBallNum.shift.isTopologicalBasis_range.exists_subset_of_mem_open hxU hU
  exact ⟨a, hfin.toFinset, hxa, fun j ⟨z, hzj, hza⟩ ↦ hfin.mem_toFinset.mpr ⟨z, hzj, haU hza⟩⟩
private noncomputable def repOfUnique {α : Type*} (P : (ℕ → ℕ) → α → Prop)
    (huniq : ∀ ⦃w a b⦄, P w a → P w b → a = b) (hsurj : ∀ a, ∃ w, P w a) : Representation α where
  toPFun w := ⟨∃ a, P w a, fun h ↦ Classical.choose h⟩
  surjective a := let ⟨w, hw⟩ := hsurj a; ⟨w, ⟨a, hw⟩, huniq (Classical.choose_spec ⟨a, hw⟩) hw⟩
private lemma mem_repOfUnique_iff {α : Type*} {P : (ℕ → ℕ) → α → Prop}
    {huniq : ∀ ⦃w a b⦄, P w a → P w b → a = b} {hsurj : ∀ a, ∃ w, P w a} {w : ℕ → ℕ} {a : α} :
    a ∈ repOfUnique P huniq hsurj w ↔ P w a :=
  ⟨fun ⟨h, he⟩ ↦ he ▸ Classical.choose_spec h,
    fun ha ↦ ⟨⟨a, ha⟩, huniq (Classical.choose_spec _) ha⟩⟩
/-- Representation on `AnyDugundjiSys X`. -/
noncomputable def ComputableMetricSpace.anyDugundjiSysRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : Representation (AnyDugundjiSys X) :=
  repOfUnique (fun w D ↦ (⟨D.1.1, D.isLFInUnion M, isOpen_iUnion fun i ↦ (D.1.1 i).2⟩ :
      LF' IsOpen M.stdBallNum.shift) ∈ lfRep2 (openSetRep M.stdBallNum) M.stdBallNum.shift
        M.stdBallNum.shift_exists_empty (evenSubseq w) ∧ D.1.2 ∈ M.cauchyRep.seqRep (oddSubseq w))
    (fun _ _ _ ha hb ↦ Subtype.ext (Prod.ext (congrArg Subtype.val (Part.mem_unique ha.1 hb.1))
      (Part.mem_unique ha.2 hb.2))) (fun D ↦ let ⟨p, hp⟩ := (lfRep2 (openSetRep M.stdBallNum)
      M.stdBallNum.shift M.stdBallNum.shift_exists_empty).exists_mem ⟨D.1.1, D.isLFInUnion M,
        isOpen_iUnion fun i ↦ (D.1.1 i).2⟩; let ⟨q, hq⟩ := M.cauchyRep.seqRep.exists_mem D.1.2
      ⟨interleaveSeq p q, by simpa using hp, by simpa using hq⟩)
/-- Membership characterization for `M.anyDugundjiSysRep`. -/
@[simp] theorem ComputableMetricSpace.mem_anyDugundjiSysRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {w : ℕ → ℕ} {D : AnyDugundjiSys X} :
    D ∈ M.anyDugundjiSysRep w ↔ (⟨D.1.1, D.isLFInUnion M, isOpen_iUnion fun i ↦ (D.1.1 i).2⟩ :
      LF' IsOpen M.stdBallNum.shift) ∈ lfRep2 (openSetRep M.stdBallNum) M.stdBallNum.shift
        M.stdBallNum.shift_exists_empty (evenSubseq w) ∧
      D.1.2 ∈ M.cauchyRep.seqRep (oddSubseq w) := mem_repOfUnique_iff
/-- Parameter space `Z_0` of pairs `(f, r)` with `f` bounded above by `r` on `ν⁻¹(dom f)`. -/
abbrev DugundjiUpperBoundZ0 {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :=
  {fr : RelCont M.cauchyRep realLowerRep IsOpen × ℚ //
    ∀ i : ℕ, M.denseSeq i.unpair.1 ∈ fr.1.1.Dom →
      ∀ v ∈ fr.1.1 (M.denseSeq i.unpair.1), v < (fr.2 : ℝ)}
/-- Representation on `DugundjiUpperBoundZ0 M`. -/
noncomputable def dugundjiUpperBoundRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : Representation (DugundjiUpperBoundZ0 M) :=
  repOfUnique (fun w fr ↦ fr.1.2 ∈ ratRep (evenSubseq w) ∧
      fr.1.1 ∈ relContRep M.cauchyRep realLowerRep (openSetRep M.stdBallNum)
        (evenSubseq (oddSubseq w)) ∧ (⟨(fr.1.1.1.Dom)ᶜ,
          fr.1.1.2.2.isClosed_compl⟩ : ClosedSets X) ∈ M.rangeDistRep (oddSubseq (oddSubseq w)))
    (fun _ _ _ ha hb ↦ Subtype.ext (Prod.ext (Part.mem_unique ha.2.1 hb.2.1)
      (Part.mem_unique ha.1 hb.1))) (fun fr ↦
      let ⟨a, ha⟩ := ratRep.exists_mem fr.1.2
      let ⟨p, hp⟩ := (relContRep M.cauchyRep realLowerRep (openSetRep M.stdBallNum)).exists_mem
        fr.1.1
      let ⟨q, hq⟩ := M.rangeDistRep.exists_mem
        (⟨(fr.1.1.1.Dom)ᶜ, fr.1.1.2.2.isClosed_compl⟩ : ClosedSets X)
      ⟨interleaveSeq a (interleaveSeq p q), by simpa using ha,
        by simpa using hp, by simpa using hq⟩)
/-- Membership characterization for `dugundjiUpperBoundRep`. -/
@[simp] theorem mem_dugundjiUpperBoundRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {w : ℕ → ℕ} {fr : DugundjiUpperBoundZ0 M} :
    fr ∈ dugundjiUpperBoundRep M w ↔ fr.1.2 ∈ ratRep (evenSubseq w) ∧
      fr.1.1 ∈ relContRep M.cauchyRep realLowerRep (openSetRep M.stdBallNum)
        (evenSubseq (oddSubseq w)) ∧ (⟨(fr.1.1.1.Dom)ᶜ,
          fr.1.1.2.2.isClosed_compl⟩ : ClosedSets X) ∈ M.rangeDistRep (oddSubseq (oddSubseq w)) :=
  mem_repOfUnique_iff
end DugundjiReps

section PipelineHelpers
private noncomputable def constRelContFn {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (q : ℚ) (A : ClosedSets X) :
    RelCont M.cauchyRep realLowerRep IsOpen :=
  ⟨fun x ↦ ⟨x ∉ A.1, fun _ ↦ (q : ℝ)⟩, isContinuousMap_iff.mpr (by
    obtain ⟨F, hFc, hFr⟩ := isContinuousMap_iff.mp (IsContinuousMap.const M.cauchyRep
      realLowerRep (q : ℝ))
    exact ⟨F, hFc, isRealizer_iff.mpr fun _ _ _ hxp hy ↦ (Part.mem_mk_iff.mp hy).2 ▸
      isRealizer_iff.mp hFr hxp (Part.mem_some _)⟩), A.2.isOpen_compl⟩
private lemma mem_constRelContFn_iff {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {q : ℚ} {A : ClosedSets X} {x : X} {v : ℝ} :
    v ∈ (constRelContFn M q A).1 x ↔ x ∉ A.1 ∧ v = (q : ℝ) :=
  Part.mem_mk_iff.trans ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂.symm⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂.symm⟩⟩
private lemma exists_realizer_constRelCont {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧ ∀ ⦃p_q w_A : ℕ → ℕ⦄ ⦃q : ℚ⦄
      ⦃A : ClosedSets X⦄, q ∈ ratRep p_q → A ∈ M.rangeDistRep w_A → ∃ w_f ∈ F
        (interleaveSeq p_q w_A), constRelContFn M q A ∈
          relContRep M.cauchyRep realLowerRep (openSetRep M.stdBallNum) w_f := by
  let ψ (a n : ℕ) := if Denumerable.ofNat ℚ n < Denumerable.ofNat ℚ a then n + 1 else 0
  have hψ : Computable₂ ψ := computable₂_mk (computable_ite_bool (computable_rat_lt_decide.comp
    (((Computable.ofNat ℚ).comp c2).pair ((Computable.ofNat ℚ).comp c1)))
    (Computable.succ.comp c2) (cK 0)) fun _ _ ↦ by simp only [ψ, decide_eq_true_eq]
  have hH := isType2Computable_apply_zero hψ
  obtain ⟨S, hS_comp, hS_eq⟩ := exists_smn_eta
    ⟨_, isBaireContGDelta_iff_isType2Continuous.mpr hH.isType2Continuous⟩ hH
  obtain ⟨G, hG_comp, hG_real⟩ :=
    isComputableMap_iff.mp (repLe_iff.mp (repLe_rangeDistRep_closedSetRep M))
  refine ⟨fun w ↦ (Part.some (S (evenSubseq w))).bind fun q₁ ↦ (G (oddSubseq w)).map
    (interleaveSeq q₁), t2_pairMap (t2_compTotal hS_comp t2_even) (t2_compFn hG_comp t2_odd),
    fun p_q w_A q A hq hA ↦ ?_⟩
  obtain ⟨q_open, hq_mem, hA_closed⟩ := isRealizer_iff.mp hG_real hA (Part.mem_some A)
  rw [mem_closedSetRep_iff] at hA_closed
  refine ⟨interleaveSeq (S p_q) q_open, mem_pairMap (by simp) (by simpa using hq_mem),
    mem_relContRep_iff.mpr ⟨isRealizer_iff.mpr fun p_x _ _ _ hy ↦ ?_, ?_⟩⟩
  · obtain ⟨_, rfl⟩ := mem_constRelContFn_iff.mp hy
    refine ⟨ψ (p_q 0), ?_, mem_realLowerRep_iff.mpr (mem_erealLowerRep_iff.mpr fun n ↦ ?_)⟩
    · rw [evenSubseq_interleaveSeq, hS_eq]; simp [← pairStream_eq_interleaveSeq, pairStream_apply]
    rw [mem_ratRep_iff.mp hq, EReal.coe_lt_coe_iff]; dsimp only [ψ]
    refine ⟨fun hlt ↦ ⟨n, ?_⟩, fun ⟨i, hi, heq⟩ ↦ ?_⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by exact_mod_cast hlt) h]; exact ⟨by omega, rfl⟩
    · split_ifs at hi heq with hlt
      exacts [by rw [show i = n by omega] at hlt; exact_mod_cast hlt, by omega]
  · rw [oddSubseq_interleaveSeq, mem_openSetRep_iff]
    change A.1ᶜ = openSetOfName M.stdBallNum q_open; rw [hA_closed, compl_compl]
private lemma exists_realizer_reindexSeq :
    ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧ ∀ wB e : ℕ → ℕ,
      (pairSeq fun i k ↦ unpairSeq wB (e i) k) ∈ F (interleaveSeq wB e) := by
  let u1 := computable_unpair1; let u2 := computable_unpair2
  refine ⟨_, isType2Computable_of_twoStageRead (comp_add (comp_mul (cK 2) u1) (cK 1))
    (comp_add (comp_mul (cK 2) (comp_npair c1 (u2.comp c2))) (cK 1)).to₂ (comp_getD 0 c1
    (comp_mul (cK 2) (comp_npair (comp_getD 0 c1 (comp_add (comp_mul (cK 2) (u1.comp c2))
    (cK 1))) (u2.comp c2)))).to₂ (fun _ _ ↦ rfl),
    fun wB e ↦ Part.mem_some_iff.mpr (funext fun m ↦ ?_)⟩
  change _ = (prefixWord (interleaveSeq wB e) _).getD
    (2 * Nat.pair ((prefixWord (interleaveSeq wB e) _).getD (2 * m.unpair.1 + 1) 0) m.unpair.2) 0
  rw [getD_prefixWord _ (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) 0,
    getD_prefixWord _ (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) 0,
    show (interleaveSeq wB e) (2 * m.unpair.1 + 1) = e m.unpair.1 by
      rw [← pairStream_eq_interleaveSeq, pairStream_two_mul_add_one],
    ← pairStream_eq_interleaveSeq, pairStream_two_mul, pairSeq_apply, unpairSeq_apply]
private def pickBound (i c : ℕ) : ℕ := max (c + 1) (max (2 * i + 2) (8 * (2 * c + 1) ^ 2 + 8))
private lemma pickBound_unpack {i c N : ℕ} (hN : pickBound i c ≤ N) :
    0 < N ∧ 2 * i + 1 < N ∧ 8 * c.unpair.2.unpair.2.unpair.2 + 7 ≤ N ∧
      8 * Nat.pair c.unpair.1 c.unpair.2.unpair.2.unpair.1 + 2 < N := by
  have := Nat.unpair_left_le c
  have := (Nat.unpair_left_le _).trans ((Nat.unpair_right_le _).trans (Nat.unpair_right_le c))
  have := (Nat.unpair_right_le _).trans ((Nat.unpair_right_le _).trans (Nat.unpair_right_le c))
  have := (natPair_lt_add_sq c.unpair.1 c.unpair.2.unpair.2.unpair.1).trans_le (Nat.pow_le_pow_left
    (show c.unpair.1 + c.unpair.2.unpair.2.unpair.1 + 1 ≤ 2 * c + 1 by omega) 2)
  have : c.unpair.2.unpair.2.unpair.2 ≤ (2 * c + 1) ^ 2 := by nlinarith
  dsimp only [pickBound] at hN; omega
private lemma pickBound_mono {i a b : ℕ} (h : a ≤ b) : pickBound i a ≤ pickBound i b := by
  have : (2 * a + 1) ^ 2 ≤ (2 * b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  dsimp only [pickBound]; exact max_le_max (Nat.add_le_add_right h 1) (max_le_max le_rfl (by omega))
private def pickOk (φu : List ℕ → List ℕ) (μ : ℕ → ℕ → ℚ) (pref : List ℕ) (i c : ℕ) : Bool :=
  let a := (pref.getD (2 * i + 1) 0).unpair.1; let m := c.unpair.2.unpair.2.unpair.1
  let cd := listGetNat (φu (icPref 8 6 pref c.unpair.2.unpair.2.unpair.2 a)) c.unpair.2.unpair.1
  let q_d := Denumerable.ofNat ℚ cd.pred
  let c_jm := (pref.getD (8 * Nat.pair c.unpair.1 m + 2) 0).pred
  decide (1 ≤ cd) && decide ((0 : ℚ) < q_d) &&
    decide (μ (Nat.pair a c_jm) m + 2 * (2 : ℚ)⁻¹ ^ m <
      Denumerable.ofNat ℚ (pref.getD 0 0) * q_d)
private def pickPred (φu : List ℕ → List ℕ) (μ : ℕ → ℕ → ℚ) (pn : List ℕ × ℕ) (c : ℕ) : Bool :=
  decide (pickBound pn.2.unpair.1 c ≤ pn.1.length) && pickOk φu μ pn.1 pn.2.unpair.1 c
private def pickStep (φu : List ℕ → List ℕ) (μ : ℕ → ℕ → ℚ) (pref : List ℕ) (n : ℕ) : Option ℕ :=
  (firstHit (pickPred φu μ) (pref, n) pref.length).bind fun code ↦
    bif decide (8 * Nat.pair code.unpair.1 n.unpair.2 + 2 < pref.length) then
      some (pref.getD (8 * Nat.pair code.unpair.1 n.unpair.2 + 2) 0).pred else none
private lemma computable_pickStep {φu : List ℕ → List ℕ} {μ : ℕ → ℕ → ℚ}
    (hφu : Computable φu) (hμ : Computable₂ μ) : Computable₂ (pickStep φu μ) := by
  let u1 := computable_unpair1; let u2 := computable_unpair2; let pPred := Primrec.pred.to_comp
  let ofQ := Computable.ofNat ℚ; let hp : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1.1 := c1.comp c1
  let hc : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.2 := c2
  let g0 {i : (List ℕ × ℕ) × ℕ → ℕ} (hi : Computable i) := comp_getD 0 hp hi
  have ha := u1.comp (g0 (comp_add (comp_mul (cK 2) (c2.comp c1)) (cK 1)))
  have hcd := primrec_listGetNat.to_comp.comp (hφu.comp ((computable_icPref 8 6).comp
    ((hp.pair (computable_unpair222.comp hc)).pair ha))) (computable_unpair21.comp hc)
  have hqd := ofQ.comp (pPred.comp hcd); have hm := computable_unpair221.comp hc
  have hcjm := pPred.comp (g0 (comp_add (comp_mul (cK 8) (comp_npair (u1.comp hc) hm)) (cK 2)))
  have hok : Computable fun p : (List ℕ × ℕ) × ℕ ↦ pickOk φu μ p.1.1 p.1.2 p.2 := (comp_and
    (comp_and (comp_le (cK 1) hcd) (computable_rat_lt_decide.comp ((cK (0 : ℚ)).pair hqd)))
    (computable_rat_lt_decide.comp ((computable_rat_add.comp (hμ.comp (comp_npair ha hcjm) hm)
      (computable_rat_mul.comp (cK (2 : ℚ)) (computable_rat_pow.comp (cK ((2 : ℚ)⁻¹)) hm))).pair
      (computable_rat_mul.comp (ofQ.comp (g0 (cK 0))) hqd)))).of_eq fun _ ↦ rfl
  have hlin := comp_add (comp_mul (cK 2) (c2 : Computable fun p : ℕ × ℕ ↦ p.2)) (cK 1)
  have hbnd : Computable₂ pickBound := (Primrec.nat_max.to_comp.comp (Computable.succ.comp
    (c2 : Computable fun p : ℕ × ℕ ↦ p.2)) (Primrec.nat_max.to_comp.comp (comp_add (comp_mul
    (cK 2) (c1 : Computable fun p : ℕ × ℕ ↦ p.1)) (cK 2)) (comp_add (comp_mul (cK 8)
    (comp_mul hlin hlin)) (cK 8)))).to₂.of_eq fun p ↦ by simp [pickBound, sq]
  have hpred : Computable₂ (pickPred φu μ) := (comp_and (comp_le (hbnd.comp
    (u1.comp (c2.comp c1)) hc) (Computable.list_length.comp hp))
    (hok.comp ((hp.pair (u1.comp (c2.comp c1))).pair hc))).to₂
  have hidx := comp_add (comp_mul (cK 8) (comp_npair (u1.comp hc) (u2.comp (c2.comp c1)))) (cK 2)
  exact (Computable.option_bind (computable_firstHit hpred (Computable.list_length.comp c1))
    (Computable.cond (comp_lt hidx (Computable.list_length.comp hp))
      (Computable.option_some.comp (pPred.comp (comp_getD 0 hp hidx))) (cK none)).to₂).to₂
private lemma isPrefixConsistent_pickStep (φu : List ℕ → List ℕ) (μ : ℕ → ℕ → ℚ) :
    IsPrefixConsistent (pickStep φu μ) := by
  have heq : ∀ {u v : List ℕ} {i c : ℕ}, u <+: v → pickBound i c ≤ u.length →
      pickOk φu μ v i c = pickOk φu μ u i c := fun huv hlen ↦ by
    obtain ⟨h0, hi, hs, hcjm⟩ := pickBound_unpack hlen; dsimp only [pickOk]
    rw [getD_prefixWord_of_lt_le huv h0, getD_prefixWord_of_lt_le huv hi,
      getD_prefixWord_of_lt_le huv hcjm, icPref_eq_of_prefix huv (fun t ht ↦ by omega)]
  rw [isPrefixConsistent_iff]; intro u v huv n b hb; dsimp only [pickStep] at hb ⊢
  cases hfh : firstHit (pickPred φu μ) (u, n) u.length with
  | none => rw [hfh] at hb; cases hb
  | some code =>
    rw [hfh, Option.bind_some] at hb
    cases hj : decide (8 * Nat.pair code.unpair.1 n.unpair.2 + 2 < u.length)
    · simp only [hj, Bool.cond_false] at hb; cases hb
    · simp only [hj, Bool.cond_true] at hb; have hj' := of_decide_eq_true hj
      obtain ⟨hcu, hpu, hminu⟩ := ((firstHit_spec (pickPred φu μ) (u, n) u.length).2 code).mp hfh
      simp only [pickPred, Bool.and_eq_true, decide_eq_true_eq] at hpu
      have hpu' : pickPred φu μ (v, n) code = true := by
        simp only [pickPred, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hpu.1.trans huv.length_le, (heq huv hpu.1).trans hpu.2⟩
      have hfhv : firstHit (pickPred φu μ) (v, n) v.length = some code := ((firstHit_spec
        (pickPred φu μ) (v, n) v.length).2 code).mpr ⟨lt_of_lt_of_le hcu huv.length_le, hpu',
        fun c hc ↦ by
          have hnc := (pickBound_mono (i := n.unpair.1) hc.le).trans hpu.1; have huc := hminu c hc
          simp only [pickPred, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at huc ⊢
          exact huc.elim (fun h ↦ absurd hnc (not_le.mpr h)) fun f ↦
            Or.inr ((heq huv hnc).trans f)⟩
      rw [hfhv, Option.bind_some, decide_eq_true (lt_of_lt_of_le hj' huv.length_le),
        Bool.cond_true, getD_prefixWord_of_lt_le huv hj']; exact hb
private lemma exists_realizer_pickApproxInSet {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧ ∀ ⦃p_r w_A e : ℕ → ℕ⦄ ⦃r_tilde : ℚ⦄
      ⦃A : ClosedSets X⦄, r_tilde ∈ ratRep p_r → A ∈ M.rangeDistRep w_A → (1 : ℝ) < (r_tilde : ℝ) →
        A.1.Nonempty → (∀ i : ℕ, M.denseSeq (e i).unpair.1 ∉ A.1) → ∃ w_y ∈ F (interleaveSeq
          (interleaveSeq p_r w_A) e), ∃ y : ℕ → X, y ∈ M.cauchyRep.seqRep w_y ∧ ∀ i : ℕ, y i ∈ A.1 ∧
            dist (M.denseSeq (e i).unpair.1) (y i) < (r_tilde : ℝ) *
              Metric.infDist (M.denseSeq (e i).unpair.1) A.1 := by
  obtain ⟨u, hu_comp, hu_eq⟩ := exists_utm_eta
  obtain ⟨φu, hφu_comp, hφu_mono, hu_eval⟩ := isType2Computable_iff.mp hu_comp
  obtain ⟨μ, hμ_comp, hμ_approx⟩ := isComputableMap_nat_cauchyRepReal_iff.mp
    (M.computable_dist.comp_total isComputableMap_natRep_unpair)
  have hcons := isPrefixConsistent_pickStep φu μ
  refine ⟨evalWordMachine (wordMachineOfStep (pickStep φu μ)), IsType2Computable.of_step
    (computable_pickStep hφu_comp hμ_comp) hcons
    (fun _ _ ↦ hcons.mem_evalWordMachine_wordMachineOfStep_iff), fun p_r w_A e r_t A hrt hA h1lt
    hAne he_nA ↦ ?_⟩; let w := interleaveSeq (interleaveSeq p_r w_A) e
  let cjm : ℕ → ℕ → ℕ := fun j m ↦ (unpairSeq (evenSubseq w_A) j m).pred
  have ⟨hAr, hAd⟩ := M.mem_rangeDistRep_iff.mp hA; rw [M.mem_rangeRep_iff, M.isRangeName_def]
    at hAr; rw [M.mem_distGreaterRep_iff] at hAd
  rcases hAr.2 with ⟨hAe, _⟩ | ⟨_, hR_all, hR_dense⟩
  · exact False.elim (Set.not_nonempty_empty (hAe ▸ hAne))
  have he_idx i : w (2 * i + 1) = e i := by
    simp only [w, ← pairStream_eq_interleaveSeq, pairStream_two_mul_add_one]
  have hwA_sub k : w (4 * k + 2) = w_A k := by simp only [w, ← pairStream_eq_interleaveSeq,
    show 4 * k + 2 = 2 * (2 * k + 1) by omega, pairStream_two_mul, pairStream_two_mul_add_one]
  have hwA_r idx : w (8 * idx + 2) = evenSubseq w_A idx := by
    rw [evenSubseq_apply, show 8 * idx + 2 = 4 * (2 * idx) + 2 by omega]; exact hwA_sub _
  have hwA_d k : w (8 * k + 6) = oddSubseq w_A k := by
    rw [oddSubseq_apply, show 8 * k + 6 = 4 * (2 * k + 1) + 2 by omega]; exact hwA_sub _
  have hpw_d {s a N} (hN : 8 * s + 7 ≤ N) : icPref 8 6 (prefixWord w N) s a = prefixWord
      (interleaveSeq (oddSubseq w_A) (fun _ ↦ a)) (2 * s) := by
    simpa only [hwA_d] using icPref_prefixWord 8 6 w _ _ fun t ht ↦ by omega
  have hw_zero : w 0 = p_r 0 := by simp [w, ← pairStream_eq_interleaveSeq, pairStream_apply]
  have herr (a j m : ℕ) (y : X) (hy : y ∈ M.cauchyRep (decStream (unpairSeq (evenSubseq w_A) j))) :
      |dist (M.denseSeq a) y - (μ (Nat.pair a (cjm j m)) m : ℝ)| ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
    have h1 := M.dist_denseSeq_le_of_mem_cauchyRep hy m
    rw [decStream_apply, ← Nat.pred_eq_sub_one] at h1
    have h2 : |dist (M.denseSeq a) (M.denseSeq (cjm j m)) -
        (μ (Nat.pair a (cjm j m)) m : ℝ)| ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
      simpa [cjm, Nat.unpair_pair] using hμ_approx (Nat.pair a (cjm j m)) m
    have := dist_triangle (M.denseSeq a) y (M.denseSeq (cjm j m)); have := dist_triangle
      (M.denseSeq a) (M.denseSeq (cjm j m)) y; rw [dist_comm y _] at *
    rcases abs_le.mp h2 with ⟨h2l, h2r⟩; exact abs_le.mpr ⟨by linarith, by linarith⟩
  let okInf (i code : ℕ) : Prop := let a := (e i).unpair.1; let m := code.unpair.2.unpair.2.unpair.1
    let cd := listGetNat (φu (prefixWord (interleaveSeq (oddSubseq w_A) (fun _ ↦ a))
      (2 * code.unpair.2.unpair.2.unpair.2))) code.unpair.2.unpair.1
    1 ≤ cd ∧ (0 : ℚ) < Denumerable.ofNat ℚ cd.pred ∧
      μ (Nat.pair a (cjm code.unpair.1 m)) m + 2 * (2 : ℚ)⁻¹ ^ m < r_t * Denumerable.ofNat ℚ cd.pred
  have hokInf_iff i code N (hN : pickBound i code ≤ N) :
      pickOk φu μ (prefixWord w N) i code = true ↔ okInf i code := by
    obtain ⟨h0, hi, hs, hcjm⟩ := pickBound_unpack hN
    dsimp only [pickOk, okInf, cjm]
    rw [getD_prefixWord w h0 0, getD_prefixWord w hi 0, getD_prefixWord w hcjm 0,
      hw_zero, ← mem_ratRep_iff.mp hrt, he_idx i, hpw_d hs, hwA_r, unpairSeq_apply]
    simp [and_assoc]
  have hsd_get (a : ℕ) : ∃ sd ∈ evalWordMachine φu (interleaveSeq (oddSubseq w_A) (fun _ ↦ a)),
      setDistEReal A.1 (M.denseSeq a) ∈ erealLowerRep sd := by
    obtain ⟨sd, _, h2⟩ := isRealizer_lift_iff.mp hAd (M.mem_cauchyRep_const a)
    exact ⟨sd, by rwa [← hu_eval, hu_eq], h2⟩
  have hex_code (i : ℕ) : ∃ code : ℕ, okInf i code := by
    let a := (e i).unpair.1; have ha_pos := (A.2.notMem_iff_infDist_pos hAne).mp (he_nA i)
    obtain ⟨z, hzA, hdz⟩ := (Metric.infDist_lt_iff hAne).mp (lt_mul_of_one_lt_left ha_pos h1lt)
    obtain ⟨j, yj, _, hyj_rep, hyj_ball⟩ := hR_dense z hzA (Metric.ball z (((r_t : ℝ) *
      Metric.infDist (M.denseSeq a) A.1 - dist (M.denseSeq a) z) / 2)) Metric.isOpen_ball
      (Metric.mem_ball_self (by positivity))
    rw [Metric.mem_ball, dist_comm] at hyj_ball; have := dist_triangle (M.denseSeq a) z yj
    obtain ⟨q_d, hqd_lo, hqd_hi⟩ := exists_rat_btwn (max_lt ((div_lt_iff₀
      (by linarith : (0 : ℝ) < r_t)).mpr (by rw [mul_comm]; linarith)) ha_pos)
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < r_t)).mp (lt_of_le_of_lt (le_max_left _ _) hqd_lo)
    obtain ⟨sd, hsd_ev, hsd_r⟩ := hsd_get a
    obtain ⟨l, hl_ge, hl_eq⟩ := (mem_erealLowerRep_iff.mp
      (by rwa [setDistEReal_of_nonempty hAne] at hsd_r) (encodeRat q_d)).mp
      (by rw [ofNat_encodeRat]; exact EReal.coe_lt_coe_iff.mpr hqd_hi)
    obtain ⟨N, hN⟩ := (hφu_mono.mem_evalWordMachine_iff_exists_getElem?.mp hsd_ev) l
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) <
      ((r_t : ℝ) * q_d - dist (M.denseSeq a) yj) / 4 by linarith) (show (2 : ℝ)⁻¹ < 1 by norm_num)
    refine ⟨Nat.pair j (Nat.pair l (Nat.pair m ((N + 1) / 2))), ?_⟩; dsimp only [okInf]
    have hget : listGetNat (φu (prefixWord (interleaveSeq (oddSubseq w_A) (fun _ ↦ a))
        (2 * ((N + 1) / 2)))) l = sd l := by
      rw [listGetNat_apply, hφu_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (by omega)) hN]
      rfl
    simp only [Nat.unpair_pair]; rw [hget, Nat.pred_eq_sub_one, hl_eq, ofNat_encodeRat]
    refine ⟨hl_ge, by exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hqd_lo, ?_⟩
    obtain ⟨_, zj, _, hzj_rep⟩ := hR_all j; have h_e := (abs_le.mp (herr a j m yj
      ((Part.mem_unique hyj_rep hzj_rep) ▸ hzj_rep))).1; rw [zpow_neg, zpow_natCast, ← inv_pow]
      at h_e; exact_mod_cast (show ((μ (Nat.pair a (cjm j m)) m + 2 * (2 : ℚ)⁻¹ ^ m : ℚ) : ℝ) <
      ((r_t * q_d : ℚ) : ℝ) by push_cast; linarith)
  classical
  let cStar i := Nat.find (hex_code i); let jStar i := (cStar i).unpair.1
  let w_y := pairSeq fun i k ↦ cjm (jStar i) k; let y i := (hR_all (jStar i)).2.choose
  refine ⟨w_y, hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun n ↦ ?_, y,
    Representation.mem_seqRep_iff.mpr fun i ↦ ?_, fun i ↦ ?_⟩
  · let i := n.unpair.1
    let N := max (pickBound i (cStar i)) (8 * Nat.pair (jStar i) n.unpair.2 + 3)
    have hlt : cStar i < (prefixWord w N).length := by
      rw [length_prefixWord]
      exact lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans (le_max_left _ _))
    have hpu : pickPred φu μ (prefixWord w N, n) (cStar i) = true := by
      simp only [pickPred, Bool.and_eq_true, decide_eq_true_eq, length_prefixWord]
      exact ⟨le_max_left _ _,
        (hokInf_iff i (cStar i) N (le_max_left _ _)).mpr (Nat.find_spec (hex_code i))⟩
    have hfh : firstHit (pickPred φu μ) (prefixWord w N, n) (prefixWord w N).length =
        some (cStar i) := ((firstHit_spec _ _ _).2 (cStar i)).mpr ⟨hlt, hpu, fun c hc ↦ by
      simp only [pickPred, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le,
        length_prefixWord]; exact Or.inr (Bool.eq_false_iff.mpr fun hok ↦ Nat.find_min
        (hex_code i) hc ((hokInf_iff i c N ((pickBound_mono hc.le).trans (le_max_left _ _))).mp
        hok))⟩
    have hj_lt : 8 * Nat.pair (jStar i) n.unpair.2 + 2 < (prefixWord w N).length := by
      rw [length_prefixWord]; exact lt_of_lt_of_le (by omega) (le_max_right _ _)
    refine ⟨N, ?_⟩; dsimp only [pickStep]; rw [hfh, Option.bind_some, decide_eq_true hj_lt,
      Bool.cond_true, getD_prefixWord w (by rwa [length_prefixWord] at hj_lt) 0, hwA_r]
    simp only [w_y, pairSeq_apply, jStar, i, cjm, unpairSeq_apply]
  · exact (show decStream (unpairSeq (evenSubseq w_A) (jStar i)) = unpairSeq w_y i by
      ext k; simp [decStream_apply, unpairSeq_apply, w_y, cjm, Nat.pred_eq_sub_one]) ▸
      (hR_all (jStar i)).2.choose_spec.2
  · refine ⟨(hR_all (jStar i)).2.choose_spec.1, ?_⟩; have hok := Nat.find_spec (hex_code i)
    dsimp only [okInf] at hok; set l := (cStar i).unpair.2.unpair.1
    set m := (cStar i).unpair.2.unpair.2.unpair.1; set a := (e i).unpair.1
    obtain ⟨sd, hsd_ev, hsd_r⟩ := hsd_get a; rw [listGetNat_eq_of_mem_evalWordMachine hφu_mono
      hsd_ev hok.1] at hok; have hqd_lt := (mem_erealLowerRep_iff.mp hsd_r (sd l).pred).mpr
      ⟨l, hok.1, Nat.pred_eq_sub_one.symm⟩; rw [setDistEReal_of_nonempty hAne,
      EReal.coe_lt_coe_iff] at hqd_lt; have h_e := (abs_le.mp (herr a (jStar i) m (y i)
      (hR_all (jStar i)).2.choose_spec.2)).2; have hrat : ((μ (Nat.pair a (cjm (jStar i) m)) m +
      2 * (2 : ℚ)⁻¹ ^ m : ℚ) : ℝ) < ((r_t * Denumerable.ofNat ℚ (sd l).pred : ℚ) : ℝ) := by
        exact_mod_cast hok.2.2
    push_cast at hrat; rw [inv_pow, ← zpow_natCast, ← zpow_neg] at hrat; have :=
      mul_lt_mul_of_pos_left hqd_lt (by linarith : (0 : ℝ) < r_t)
    change dist (M.denseSeq a) (y i) < (r_t : ℝ) * Metric.infDist (M.denseSeq a) A.1; linarith
private def ratMapStream (g : ℚ → ℚ) (p : ℕ → ℕ) (_ : ℕ) : ℕ :=
  encodeRat (g (Denumerable.ofNat ℚ (p 0)))
private lemma t2_ratMap {g : ℚ → ℚ} (hg : Computable g) : IsType2Computable
    (fun p : ℕ → ℕ ↦ Part.some (ratMapStream g p)) := isType2Computable_apply_zero
  (Computable.encode.comp (hg.comp ((Computable.ofNat ℚ).comp c1))).to₂
private lemma mem_ratMap {g : ℚ → ℚ} {p : ℕ → ℕ} {q : ℚ} (hq : q ∈ ratRep p) :
    g q ∈ ratRep (ratMapStream g p) := by
  rw [mem_ratRep_iff]; dsimp only [ratMapStream]; rw [ofNat_encodeRat, ← mem_ratRep_iff.mp hq]
private lemma nonempty_lfShrinkOp {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (U : ℕ → OpenSets X) : ((lfShrinkOp M).toMultifunction U).Nonempty := by
  obtain ⟨sq, αHat, -, -, hForm, hAx3, hzero, hsub_hat, hhat_sub⟩ := exists_shiftBallData M
  obtain ⟨⟨G, F, e⟩, hGF_sol⟩ := effParacProblem_nonempty M.stdBallNum.shift 0
    M.stdBallNum.shift_zero sq hForm hAx3 αHat hzero hsub_hat hhat_sub U
  rw [effParacProblem_def] at hGF_sol; obtain ⟨hGF, hG_eq⟩ := hGF_sol; dsimp only at hGF hG_eq
  let V : ℕ → OpenSets X := fun j ↦
    ⟨⋃ (i : ℕ) (_ : e i = j), (G i).1, isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (G i).2⟩
  have hVU j : (V j).1 ⊆ (U j).1 := fun _ hx ↦
    let ⟨i, hei, hxi⟩ := Set.mem_iUnion₂.mp hx; hei ▸ (hGF i).2 ((hGF i).1 hxi)
  have hV_eq : (⋃ j, (V j).1) = ⋃ i, (U i).1 := Set.Subset.antisymm (Set.iUnion_subset fun j ↦
    (hVU j).trans (Set.subset_iUnion (fun i ↦ (U i).1) j)) (hG_eq ▸ Set.iUnion_subset fun i ↦
    Set.subset_iUnion_of_subset (e i) (Set.subset_iUnion₂ (s := fun t (_ : e t = e i) ↦
    (G t).1) i rfl))
  refine ⟨⟨V, ?_, hV_eq ▸ isOpen_iUnion fun i ↦ (U i).2⟩, (mem_lfShrinkOp_iff).mpr ⟨hVU, hV_eq⟩⟩
  rw [isLFInUnion_def]; intro x j hxj; obtain ⟨i, _, hxi⟩ := Set.mem_iUnion₂.mp hxj
  obtain ⟨a, S, hxa, hS⟩ := (isLFInUnion_def _ _).mp F.2.1 x i ((hGF i).1 hxi)
  refine ⟨a, S.image e, hxa, fun m ⟨z, hzm, hza⟩ ↦ ?_⟩; obtain ⟨t, het, hzt⟩ :=
    Set.mem_iUnion₂.mp hzm; exact Finset.mem_image.mpr ⟨t, hS t ⟨z, (hGF t).1 hzt, hza⟩, het⟩
private lemma exists_realizer_dugundjiCore {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧
      ∀ ⦃p_ε w_A : ℕ → ℕ⦄ ⦃ε : ℚ⦄ ⦃A : ClosedSets X⦄, ε ∈ ratRep p_ε → A ∈ M.rangeDistRep w_A →
        0 < ε → A.1.Nonempty → A.1 ≠ Set.univ →
        ∃ w_D ∈ F (interleaveSeq p_ε w_A), ∃ D : AnyDugundjiSys X,
          D ∈ M.anyDugundjiSysRep w_D ∧ IsDugundjiSystem (ε : ℝ) A.1 D.1.1 D.1.2 := by
  let g_half : ℚ → ℚ := fun ε ↦ (ε / (2 + ε)) / 2; let g_rt : ℚ → ℚ := fun ε ↦ 1 + ε / 2
  have hg_half : Computable g_half := computable_rat_div.comp
    (computable_rat_div.comp .id (computable_rat_add.comp (cK 2) .id)) (cK 2)
  have hg_rt : Computable g_rt :=
    computable_rat_add.comp (cK 1) (computable_rat_div.comp .id (cK 2))
  obtain ⟨F_const, hFc_comp, hFc_real⟩ := exists_realizer_constRelCont M
  obtain ⟨F_ball, hFb_comp, hFb_real⟩ := isComputableMap_iff.mp (isComputableMap_dugundjiBallSeq M)
  obtain ⟨F_reord, hFe_comp, hFe_real⟩ :=
    isComputableProblem_iff.mp (isComputableProblem_reorderOp M)
  obtain ⟨F_reidx, hFr_comp, hFr_real⟩ := exists_realizer_reindexSeq
  obtain ⟨F_shrink, hFs_comp, hFs_real⟩ :=
    isComputableProblem_iff.mp (isComputableProblem_lfShrinkOp M)
  obtain ⟨F_pick, hFp_comp, hFp_real⟩ := exists_realizer_pickApproxInSet M
  let il := interleaveSeq; let ev := evenSubseq; let od := oddSubseq
  let H₁ w := (F_const (il (ratMapStream g_half (ev w)) (od w))).map (il w)
  let H₂ w := (H₁ w).bind fun s₀ ↦ (F_ball (il (od (od (ev s₀))) (od s₀))).map (il (ev s₀))
  let H₃ w := (H₂ w).bind fun s₁ ↦ (F_reord (od s₁)).map (il s₁)
  let GW s₂ := (F_reidx (il (od (ev s₂)) (od s₂))).bind F_shrink
  let Gy s₂ := F_pick (il (il (ratMapStream g_rt (ev (ev (ev s₂)))) (od (ev (ev s₂)))) (od s₂))
  let F w := (H₃ w).bind fun s₂ ↦ (GW s₂).bind fun q₁ ↦ (Gy s₂).map (il q₁)
  have hH₁ := t2_withInput (t2_compFn hFc_comp
    (isType2Computable_interleave (t2_compTotal (t2_ratMap hg_half) t2_even) t2_odd))
  have hH₂ := (t2_pairMapTotal t2_even (t2_compFn hFb_comp (isType2Computable_interleave
    (t2_compTotal t2_odd (t2_compTotal t2_odd t2_even)) t2_odd))).comp hH₁
  have hH₃ := (t2_withInput (t2_compFn hFe_comp t2_odd)).comp hH₂
  have hGW := hFs_comp.comp
    (t2_compFn hFr_comp (isType2Computable_interleave (t2_compTotal t2_odd t2_even) t2_odd))
  have hGy := t2_compFn hFp_comp (isType2Computable_interleave (isType2Computable_interleave
    (t2_compTotal (t2_ratMap hg_rt) (t2_compTotal t2_even (t2_compTotal t2_even t2_even)))
    (t2_compTotal t2_odd (t2_compTotal t2_even t2_even))) t2_odd)
  refine ⟨F, (t2_pairMap hGW hGy).comp hH₃, fun p_ε w_A ε A hε hA hε_pos hAne hAu ↦ ?_⟩
  let q_half := g_half ε; let r_t := g_rt ε; have hε_r : (0 : ℝ) < ε := Rat.cast_pos.mpr hε_pos
  have hqh_pos : (0 : ℝ) < q_half := Rat.cast_pos.mpr (by dsimp [q_half, g_half]; positivity)
  have hqh_lt_half : (q_half : ℝ) < 1 / 2 := by
    rw [show (q_half : ℝ) = ε / (2 + ε) / 2 by dsimp [q_half, g_half]; push_cast; rfl]
    linarith [(div_lt_one (by linarith)).mpr (by linarith : (ε : ℝ) < 2 + ε)]
  let f := constRelContFn M q_half A
  obtain ⟨w_f, hw_f_mem, hw_f_rep⟩ := hFc_real (mem_ratMap (g := g_half) hε) hA
  let B : ℕ → OpenSets X := fun i ↦ dugundjiBallFn A.1 f.1 (M.denseSeq i.unpair.1)
  have hB_mem : B ∈ dugundjiBallSeq M (A, f) := (mem_dugundjiBallSeq_iff).mpr ⟨⟨hAne, hAu, .rfl,
    fun _ _ _ hv ↦ let ⟨_, e⟩ := mem_constRelContFn_iff.mp hv; e ▸ ⟨hqh_pos.le, by linarith⟩⟩, rfl⟩
  have hw_Bf_rep : (A, f) ∈ (M.distGreaterRep.prod (relContRep M.cauchyRep realLowerRep
      (openSetRep M.stdBallNum))) (interleaveSeq (oddSubseq w_A) w_f) := by
    rw [Representation.mem_prod_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
    exact ⟨(M.mem_rangeDistRep_iff.mp hA).2, hw_f_rep⟩
  obtain ⟨w_B, hw_B_mem, hw_B_rep⟩ := isRealizer_iff.mp hFb_real hw_Bf_rep hB_mem
  have hB_inf : Set.Infinite {i | (B i).1.Nonempty} := by
    obtain ⟨z, hz⟩ := Set.nonempty_compl.mpr hAu; obtain ⟨_, ⟨k, rfl⟩, _⟩ :=
      Metric.mem_closure_iff.mp (M.denseRange_denseSeq z) (Metric.infDist z A.1)
      ((A.2.notMem_iff_infDist_pos hAne).mp hz)
    have hk_nA : M.denseSeq k ∉ A.1 :=
      fun hk ↦ by have := Metric.infDist_le_dist_of_mem (x := z) hk; linarith
    refine (Set.infinite_range_of_injective (f := Nat.pair k) fun _ _ h ↦
      by simpa using congrArg (fun n ↦ n.unpair.2) h).mono ?_
    rintro _ ⟨l, rfl⟩; have hdk : (f.1 (M.denseSeq k)).Dom :=
      Part.dom_iff_mem.mpr ⟨_, mem_constRelContFn_iff.mpr ⟨hk_nA, rfl⟩⟩
    refine ⟨M.denseSeq k, ?_⟩; dsimp only [B, f]; rw [Nat.unpair_pair,
      dugundjiBallFn_of_notMem hk_nA hdk, Metric.mem_ball, dist_self,
      (mem_constRelContFn_iff.mp (Part.get_mem hdk)).2]
    exact mul_pos hqh_pos ((A.2.notMem_iff_infDist_pos hAne).mp hk_nA)
  obtain ⟨e, he_mem, e', he'_rep, he'_spec⟩ := Problem.isPartialRealizer_iff.mp hFe_real
    (by rwa [reorderOp_ρX]) ((reorderOp_dom M).mpr hB_inf)
  rw [reorderOp_ρY, Representation.mem_idBaire_iff] at he'_rep; subst he'_rep
  obtain ⟨-, he_rng⟩ := (mem_reorderOp_iff).mp he'_spec
  let U : ℕ → OpenSets X := fun i ↦ B (e' i); let w_U := pairSeq fun i k ↦ unpairSeq w_B (e' i) k
  have hw_U_rep : U ∈ (openSetRep M.stdBallNum).seqRep w_U := by
    rw [Representation.mem_seqRep_iff] at hw_B_rep ⊢; intro i
    have hdec : unpairSeq w_U i = unpairSeq w_B (e' i) := by ext k; simp [w_U]
    simpa [U, hdec] using hw_B_rep (e' i)
  obtain ⟨w_W, hw_W_mem, W, hw_W_rep, hW⟩ := Problem.isPartialRealizer_iff.mp hFs_real
    (by rwa [lfShrinkOp_ρX]) (nonempty_lfShrinkOp M U)
  rw [lfShrinkOp_ρY] at hw_W_rep; obtain ⟨hW_sub, hW_eq⟩ := (mem_lfShrinkOp_iff).mp hW
  have he_nA (i : ℕ) : M.denseSeq (e' i).unpair.1 ∉ A.1 := fun hm ↦ by
    have hne : (B (e' i)).1.Nonempty := (Set.ext_iff.mp he_rng (e' i)).mp ⟨i, rfl⟩
    dsimp only [B] at hne; rw [dugundjiBallFn_of_mem hm] at hne; exact hne.ne_empty rfl
  obtain ⟨w_y, hw_y_mem, y, hy_rep, hy_spec⟩ := hFp_real (mem_ratMap (g := g_rt) hε) hA
    (by dsimp [r_t, g_rt]; push_cast; linarith) hAne he_nA
  let w := il p_ε w_A; let s₀ := il w w_f; let s₁ := il w w_B; let s₂ := il s₁ e'
  have hs₁ : s₁ ∈ H₂ w := Part.mem_bind_iff.mpr ⟨s₀, (Part.mem_map_iff _).mpr ⟨w_f,
    by simpa [il, ev, od, w] using hw_f_mem, rfl⟩, (Part.mem_map_iff _).mpr
    ⟨w_B, by simpa [il, ev, od, s₀, w] using hw_B_mem, by simp [il, ev, s₀, s₁]⟩⟩
  have hwU : w_U ∈ F_reidx (il (od (ev s₂)) (od s₂)) := by
    simpa [il, ev, od, s₂, s₁, w_U] using hFr_real w_B e'
  have hwD_mem : interleaveSeq w_W w_y ∈ F w := Part.mem_bind_iff.mpr ⟨s₂, Part.mem_bind_iff.mpr
    ⟨s₁, hs₁, (Part.mem_map_iff _).mpr ⟨e', by simpa [il, ev, od, s₁] using he_mem, rfl⟩⟩,
    mem_pairMap (Part.mem_bind_iff.mpr ⟨w_U, hwU, hw_W_mem⟩)
      (by simpa [Gy, il, ev, od, s₂, s₁, w] using hw_y_mem)⟩
  have hB_union : (⋃ i, (W.1 i).1) = A.1ᶜ := by
    have hU_eq : (⋃ i, (U i).1) = ⋃ j, (B j).1 := Set.Subset.antisymm
      (Set.iUnion_subset fun i ↦ Set.subset_iUnion (fun j ↦ (B j).1) (e' i)) (Set.iUnion_subset
      fun j _ hx ↦ let ⟨i, hi⟩ := (Set.ext_iff.mp he_rng j).mpr ⟨_, hx⟩
      Set.mem_iUnion.mpr ⟨i, by dsimp [U]; rwa [hi]⟩)
    have hB_eq : (⋃ j, (B j).1) = ⋃ k, (dugundjiBallFn A.1 f.1 (M.denseSeq k)).1 :=
      Set.Subset.antisymm (Set.iUnion_subset fun j ↦ Set.subset_iUnion
        (fun k ↦ (dugundjiBallFn A.1 f.1 (M.denseSeq k)).1) j.unpair.1) (Set.iUnion_subset fun k ↦
        by simpa [B] using Set.subset_iUnion (fun j ↦ (B j).1) (Nat.pair k 0))
    rw [hW_eq, hU_eq, hB_eq, iUnion_apply_denseSeq_eq_iUnion M M
      (isContinuousMap_dugundjiBallFn M A.2 hAne f.2.1 .rfl)]
    ext z; simp only [Set.mem_iUnion, mem_dugundjiBallFn_iff]; constructor
    · rintro ⟨x, _, hxf, hzx⟩ hzA; rw [(mem_constRelContFn_iff.mp (Part.get_mem hxf)).2] at hzx
      have := Metric.infDist_le_dist_of_mem (x := x) hzA; rw [dist_comm z x] at hzx
      have := mul_le_mul_of_nonneg_right hqh_lt_half.le (Metric.infDist_nonneg (x := x) (s := A.1))
      linarith [Metric.infDist_nonneg (x := x) (s := A.1)]
    · intro hz; have hfz : (f.1 z).Dom := Part.dom_iff_mem.mpr ⟨_, mem_constRelContFn_iff.mpr
        ⟨hz, rfl⟩⟩; refine ⟨z, hz, hfz, ?_⟩
      rw [dist_self, (mem_constRelContFn_iff.mp (Part.get_mem hfz)).2]
      exact mul_pos hqh_pos ((A.2.notMem_iff_infDist_pos hAne).mp hz)
  have hLF x (hx : x ∈ ⋃ i, (W.1 i).1) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      {j | ((W.1 j).1 ∩ V).Nonempty}.Finite :=
    let ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    let ⟨a, S, hxa, hS⟩ := (isLFInUnion_def _ _).mp W.2.1 x i hxi
    ⟨M.stdBallNum.shift a, M.stdBallNum.shift.isOpen_apply a, hxa,
      S.finite_toSet.subset fun j hj ↦ Finset.mem_coe.mpr (hS j hj)⟩
  have hW_ball i x (hxW : x ∈ (W.1 i).1) : dist x (M.denseSeq (e' i).unpair.1) <
      (q_half : ℝ) * Metric.infDist (M.denseSeq (e' i).unpair.1) A.1 := by
    have hdk : (f.1 (M.denseSeq (e' i).unpair.1)).Dom :=
      Part.dom_iff_mem.mpr ⟨_, mem_constRelContFn_iff.mpr ⟨he_nA i, rfl⟩⟩
    have hxB := hW_sub i hxW; dsimp only [U, B, f] at hxB ⊢
    rwa [dugundjiBallFn_of_notMem (he_nA i) hdk, Metric.mem_ball,
      (mem_constRelContFn_iff.mp (Part.get_mem hdk)).2] at hxB
  have hdist i x (hxW : x ∈ (W.1 i).1) : dist x (y i) ≤ (1 + (ε : ℝ)) * Metric.infDist x A.1 := by
    let xi := M.denseSeq (e' i).unpair.1
    have : dist x xi < (q_half : ℝ) * Metric.infDist xi A.1 := hW_ball i x hxW
    have := dist_triangle x xi (y i)
    have := Metric.infDist_le_infDist_add_dist (x := xi) (y := x) (s := A.1)
    rw [dist_comm xi x] at *
    have hrt_eq : (r_t : ℝ) = 1 + ε - (2 + ε) * q_half := by
      dsimp [r_t, g_rt, q_half, g_half]; push_cast; field_simp; ring
    have := hrt_eq ▸ (hy_spec i).2; nlinarith
  have hdiam (n : ℕ → ℕ)
      (htend : Filter.Tendsto (fun i ↦ setEDist (W.1 (n i)).1 A.1) Filter.atTop (𝓝 0)) :
      Filter.Tendsto (fun i ↦ Metric.ediam (W.1 (n i)).1) Filter.atTop (𝓝 0) := by
    let c : ℝ := 2 * q_half / (1 - q_half)
    have hc_pos : 0 < c := div_pos (by positivity) (by linarith)
    have hle i : Metric.ediam (W.1 (n i)).1 ≤ ENNReal.ofReal c * setEDist (W.1 (n i)).1 A.1 := by
      let xn := M.denseSeq (e' (n i)).unpair.1
      have hdiam_le : Metric.ediam (W.1 (n i)).1 ≤
          ENNReal.ofReal (2 * (q_half : ℝ) * Metric.infDist xn A.1) :=
        Metric.ediam_le_of_forall_dist_le fun u hu v hv ↦ by
          have := hW_ball (n i) u hu; have := hW_ball (n i) v hv
          have := dist_triangle u xn v; rw [dist_comm xn v] at *; linarith
      refine hdiam_le.trans ?_
      rw [show 2 * (q_half : ℝ) * Metric.infDist xn A.1 = c * ((1 - (q_half : ℝ)) *
          Metric.infDist xn A.1) by dsimp [c]; field_simp [show (1 : ℝ) - q_half ≠ 0 by linarith],
        ENNReal.ofReal_mul hc_pos.le]
      refine mul_le_mul' le_rfl (le_setEDist fun p hp ↦ ?_); have := hW_ball (n i) p hp
      have := Metric.infDist_le_infDist_add_dist (x := xn) (y := p) (s := A.1)
      rw [dist_comm xn p, ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hAne)] at *
      exact ENNReal.ofReal_le_ofReal (by change _ ≤ Metric.infDist p A.1; linarith)
    have ht_mul :=
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c) htend (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht_mul
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_mul (fun _ ↦ bot_le) hle
  have hD : IsDugundjiSystem (ε : ℝ) A.1 W.1 y :=
    ⟨A.2, hAne, hε_r, hLF, hB_union, fun i ↦ (hy_spec i).1, hdist, hdiam⟩
  refine ⟨interleaveSeq w_W w_y, hwD_mem,
    ⟨(W.1, y), (ε : ℝ), hε_r, (compl_compl A.1 ▸ congrArg compl hB_union) ▸ hD⟩, ?_, hD⟩
  rw [M.mem_anyDugundjiSysRep_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
  exact ⟨hw_W_rep, hy_rep⟩
private lemma exists_anyDugundjiSys {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {ε : ℚ} {A : ClosedSets X} (hε : 0 < ε) (hAne : A.1.Nonempty) (hAu : A.1 ≠ Set.univ) :
    ∃ D : AnyDugundjiSys X, IsDugundjiSystem (ε : ℝ) A.1 D.1.1 D.1.2 :=
  let ⟨_, _, hr⟩ := exists_realizer_dugundjiCore M; let ⟨_, hp⟩ := ratRep.exists_mem ε
  let ⟨_, hw⟩ := M.rangeDistRep.exists_mem A; let ⟨_, _, D, _, hD⟩ := hr hp hw hε hAne hAu; ⟨D, hD⟩
end PipelineHelpers

section MainOperations
private lemma compl_ne_univ_of_nonempty {X : Type*} {s : Set X} (h : s.Nonempty) :
    sᶜ ≠ Set.univ := fun hc ↦ h.ne_empty (compl_compl s ▸ hc ▸ Set.compl_univ)
private lemma constHalf_ok {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {ε : ℚ} (hε : 0 < ε) (A : ClosedSets X) :
    (∀ i : ℕ, M.denseSeq i.unpair.1 ∈ (constRelContFn M ((ε / (2 + ε)) / 2) A).1.Dom →
      ∀ v ∈ (constRelContFn M ((ε / (2 + ε)) / 2) A).1 (M.denseSeq i.unpair.1),
        v < ((ε / (2 + ε) : ℚ) : ℝ)) ∧ (∀ x ∈ (constRelContFn M ((ε / (2 + ε)) / 2) A).1.Dom,
      ∀ v ∈ (constRelContFn M ((ε / (2 + ε)) / 2) A).1 x, 0 < v ∧ v ≤ 1) := by
  have hδp : 0 < ε / (2 + ε) := div_pos hε (by linarith)
  have hδl : ε / (2 + ε) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨fun _ _ _ hv ↦ ?_, fun _ _ _ hv ↦ ?_⟩ <;> obtain ⟨_, rfl⟩ := mem_constRelContFn_iff.mp hv
  exacts [by exact_mod_cast half_lt_self hδp,
    ⟨by exact_mod_cast half_pos hδp, by exact_mod_cast (half_lt_self hδp).le.trans hδl.le⟩]
/-- Helper problem producing a Dugundji system for `X \ dom f` with coefficient `1 + ε`. -/
noncomputable def dugundjiHelperOp {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    Problem (ℚ × DugundjiUpperBoundZ0 M) (AnyDugundjiSys X) where
  ρX := ratRep.prod (dugundjiUpperBoundRep M); ρY := M.anyDugundjiSysRep
  toMultifunction := ⟨fun efr ↦ {D : AnyDugundjiSys X | 0 < efr.1 ∧ efr.2.1.1.1.Dom.Nonempty ∧
    efr.2.1.1.1.Dom ≠ Set.univ ∧ (∀ x ∈ efr.2.1.1.1.Dom, ∀ v ∈ efr.2.1.1.1 x, 0 < v ∧ v ≤ 1) ∧
    efr.2.1.2 = efr.1 / (2 + efr.1) ∧ IsDugundjiSystem (efr.1 : ℝ) (efr.2.1.1.1.Dom)ᶜ D.1.1 D.1.2}⟩
/-- Definitional equality for `dugundjiHelperOp`. -/
theorem dugundjiHelperOp_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    dugundjiHelperOp M = ⟨ratRep.prod (dugundjiUpperBoundRep M), M.anyDugundjiSysRep, ⟨fun efr ↦
      {D : AnyDugundjiSys X | 0 < efr.1 ∧ efr.2.1.1.1.Dom.Nonempty ∧ efr.2.1.1.1.Dom ≠ Set.univ ∧
        (∀ x ∈ efr.2.1.1.1.Dom, ∀ v ∈ efr.2.1.1.1 x, 0 < v ∧ v ≤ 1) ∧ efr.2.1.2 =
        efr.1 / (2 + efr.1) ∧ IsDugundjiSystem (efr.1 : ℝ) (efr.2.1.1.1.Dom)ᶜ D.1.1 D.1.2}⟩⟩ :=
  by rfl
/-- Input representation of `dugundjiHelperOp`. -/
@[simp] theorem dugundjiHelperOp_ρX {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    (dugundjiHelperOp M).ρX = ratRep.prod (dugundjiUpperBoundRep M) := by rfl
/-- Output representation of `dugundjiHelperOp`. -/
@[simp] theorem dugundjiHelperOp_ρY {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    (dugundjiHelperOp M).ρY = M.anyDugundjiSysRep := by rfl
/-- Solution membership characterization for `dugundjiHelperOp`. -/
@[simp] theorem mem_dugundjiHelperOp_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {efr : ℚ × DugundjiUpperBoundZ0 M} {D : AnyDugundjiSys X} :
    D ∈ (dugundjiHelperOp M).toMultifunction efr ↔ 0 < efr.1 ∧ efr.2.1.1.1.Dom.Nonempty ∧
      efr.2.1.1.1.Dom ≠ Set.univ ∧ (∀ x ∈ efr.2.1.1.1.Dom, ∀ v ∈ efr.2.1.1.1 x, 0 < v ∧ v ≤ 1) ∧
      efr.2.1.2 = efr.1 / (2 + efr.1) ∧
      IsDugundjiSystem (efr.1 : ℝ) (efr.2.1.1.1.Dom)ᶜ D.1.1 D.1.2 := Iff.rfl
/-- Domain characterization for `dugundjiHelperOp`. -/
theorem dugundjiHelperOp_dom {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {efr : ℚ × DugundjiUpperBoundZ0 M} : efr ∈ (dugundjiHelperOp M).dom ↔
      0 < efr.1 ∧ efr.2.1.1.1.Dom.Nonempty ∧ efr.2.1.1.1.Dom ≠ Set.univ ∧
      (∀ x ∈ efr.2.1.1.1.Dom, ∀ v ∈ efr.2.1.1.1 x, 0 < v ∧ v ≤ 1) ∧
      efr.2.1.2 = efr.1 / (2 + efr.1) := by
  rw [Problem.dom_eq, Multifunction.dom_def]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, fun h ↦ ?_⟩
  obtain ⟨D, hD⟩ := exists_anyDugundjiSys M (A := ⟨_, efr.2.1.1.2.2.isClosed_compl⟩) h.1
    (Set.nonempty_compl.mpr h.2.2.1) (compl_ne_univ_of_nonempty h.2.1)
  exact ⟨D, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hD⟩
/-- Computability of `dugundjiHelperOp`. -/
theorem isComputableProblem_dugundjiHelperOp {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : IsComputableProblem (dugundjiHelperOp M) := by
  obtain ⟨F, hFc, hFr⟩ := exists_realizer_dugundjiCore M
  refine isComputableProblem_iff.mpr ⟨_, t2_compFn hFc (isType2Computable_interleave t2_even
    (t2_compTotal t2_odd (t2_compTotal t2_odd t2_odd))), Problem.isPartialRealizer_iff.mpr
    fun w efr hw _ ↦ ?_⟩
  obtain ⟨hε, hne, huniv, h01, hδ⟩ :=
    (dugundjiHelperOp_dom M (efr := efr)).mp (by rwa [Problem.dom_eq, Multifunction.dom_def])
  rw [dugundjiHelperOp_ρX, Representation.mem_prod_iff, mem_dugundjiUpperBoundRep_iff] at hw
  obtain ⟨w_D, hwD, D, hDr, hD⟩ :=
    hFr hw.1 hw.2.2.2 hε (Set.nonempty_compl.mpr huniv) (compl_ne_univ_of_nonempty hne)
  exact ⟨w_D, hwD, D, hDr, hε, hne, huniv, h01, hδ, hD⟩
/-- Constant-function parameter selection sending `(ε, A)` to `(ε; f, ε / (2 + ε))`. -/
noncomputable def dugundjiConstFnOp {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    Problem (ℚ × ClosedSets X) (ℚ × DugundjiUpperBoundZ0 M) where
  ρX := ratRep.prod M.rangeDistRep; ρY := ratRep.prod (dugundjiUpperBoundRep M)
  toMultifunction := ⟨fun eA ↦ {efr : ℚ × DugundjiUpperBoundZ0 M | 0 < eA.1 ∧ eA.2.1.Nonempty ∧
    eA.2.1 ≠ Set.univ ∧ efr.1 = eA.1 ∧ efr.2.1.1.1.Dom = eA.2.1ᶜ ∧
    (∀ x ∈ efr.2.1.1.1.Dom, ∀ v ∈ efr.2.1.1.1 x, 0 < v ∧ v ≤ 1) ∧ efr.2.1.2 = eA.1 / (2 + eA.1)}⟩
/-- Definitional equality for `dugundjiConstFnOp`. -/
theorem dugundjiConstFnOp_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    dugundjiConstFnOp M = ⟨ratRep.prod M.rangeDistRep, ratRep.prod (dugundjiUpperBoundRep M),
      ⟨fun eA ↦ {efr : ℚ × DugundjiUpperBoundZ0 M | 0 < eA.1 ∧ eA.2.1.Nonempty ∧
        eA.2.1 ≠ Set.univ ∧ efr.1 = eA.1 ∧ efr.2.1.1.1.Dom = eA.2.1ᶜ ∧
        (∀ x ∈ efr.2.1.1.1.Dom, ∀ v ∈ efr.2.1.1.1 x, 0 < v ∧ v ≤ 1) ∧
        efr.2.1.2 = eA.1 / (2 + eA.1)}⟩⟩ := by rfl
/-- Input representation of `dugundjiConstFnOp`. -/
@[simp] theorem dugundjiConstFnOp_ρX {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    (dugundjiConstFnOp M).ρX = ratRep.prod M.rangeDistRep := by rfl
/-- Output representation of `dugundjiConstFnOp`. -/
@[simp] theorem dugundjiConstFnOp_ρY {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    (dugundjiConstFnOp M).ρY = ratRep.prod (dugundjiUpperBoundRep M) := by rfl
/-- Solution membership characterization for `dugundjiConstFnOp`. -/
@[simp] theorem mem_dugundjiConstFnOp_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {eA : ℚ × ClosedSets X} {efr : ℚ × DugundjiUpperBoundZ0 M} :
    efr ∈ (dugundjiConstFnOp M).toMultifunction eA ↔ 0 < eA.1 ∧ eA.2.1.Nonempty ∧
      eA.2.1 ≠ Set.univ ∧ efr.1 = eA.1 ∧ efr.2.1.1.1.Dom = eA.2.1ᶜ ∧
      (∀ x ∈ efr.2.1.1.1.Dom, ∀ v ∈ efr.2.1.1.1 x, 0 < v ∧ v ≤ 1) ∧
      efr.2.1.2 = eA.1 / (2 + eA.1) := Iff.rfl
/-- Domain characterization for `dugundjiConstFnOp`. -/
theorem dugundjiConstFnOp_dom {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {eA : ℚ × ClosedSets X} :
    eA ∈ (dugundjiConstFnOp M).dom ↔ 0 < eA.1 ∧ eA.2.1.Nonempty ∧ eA.2.1 ≠ Set.univ := by
  rw [Problem.dom_eq, Multifunction.dom_def]; refine ⟨fun ⟨_, h⟩ ↦ ⟨h.1, h.2.1, h.2.2.1⟩,
    fun ⟨hε, hne, huniv⟩ ↦ let hok := constHalf_ok M hε eA.2; ⟨(eA.1,
      ⟨(constRelContFn M ((eA.1 / (2 + eA.1)) / 2) eA.2, eA.1 / (2 + eA.1)), hok.1⟩),
      hε, hne, huniv, rfl, rfl, hok.2, rfl⟩⟩
/-- Computability of `dugundjiConstFnOp`. -/
theorem isComputableProblem_dugundjiConstFnOp {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : IsComputableProblem (dugundjiConstFnOp M) := by
  let g_δ : ℚ → ℚ := fun ε ↦ ε / (2 + ε); have hg_δ : Computable g_δ :=
    computable_rat_div.comp .id (computable_rat_add.comp (cK 2) .id)
  obtain ⟨Fc, hFc_comp, hFc_real⟩ := exists_realizer_constRelCont M
  have hCf := t2_compFn hFc_comp (isType2Computable_interleave
    (t2_compTotal (t2_ratMap (computable_rat_div.comp hg_δ (cK 2))) t2_even) t2_odd)
  refine isComputableProblem_iff.mpr ⟨_, t2_pairMap t2_even (t2_pairMap (t2_compTotal
    (t2_ratMap hg_δ) t2_even) (t2_pairMap hCf t2_odd)), Problem.isPartialRealizer_iff.mpr
    fun w eA hwA _ ↦ ?_⟩
  obtain ⟨hε, hne, huniv⟩ :=
    (dugundjiConstFnOp_dom M (eA := eA)).mp (by rwa [Problem.dom_eq, Multifunction.dom_def])
  rw [dugundjiConstFnOp_ρX, Representation.mem_prod_iff] at hwA
  obtain ⟨wf, hwf_m, hwf_r⟩ := hFc_real (mem_ratMap (g := fun ε ↦ g_δ ε / 2) hwA.1) hwA.2
  have hok := constHalf_ok M hε eA.2
  let fr : DugundjiUpperBoundZ0 M := ⟨(constRelContFn M (g_δ eA.1 / 2) eA.2, g_δ eA.1), hok.1⟩
  refine ⟨interleaveSeq (evenSubseq w) (interleaveSeq (ratMapStream g_δ (evenSubseq w))
    (interleaveSeq wf (oddSubseq w))), mem_pairMap (Part.mem_some _) (mem_pairMap (Part.mem_some _)
    (mem_pairMap hwf_m (Part.mem_some _))), (eA.1, fr), ?_, hε, hne, huniv, rfl, rfl, hok.2, rfl⟩
  rw [dugundjiConstFnOp_ρY, Representation.mem_prod_iff, mem_dugundjiUpperBoundRep_iff,
    evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
  have hAe : (⟨(fr.1.1.1.Dom)ᶜ, fr.1.1.2.2.isClosed_compl⟩ : ClosedSets X) = eA.2 :=
    Subtype.ext (by ext x; simp [fr, constRelContFn])
  exact ⟨by simpa using hwA.1, by simpa using mem_ratMap (g := g_δ) hwA.1,
    by simpa [fr] using hwf_r, by simpa [hAe] using hwA.2⟩
/-- Dugundji system construction problem sending `(ε, A)` to a `1 + ε` Dugundji system. -/
noncomputable def dugundjiSystemOp {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    Problem (ℚ × ClosedSets X) (AnyDugundjiSys X) where
  ρX := ratRep.prod M.rangeDistRep; ρY := M.anyDugundjiSysRep
  toMultifunction := ⟨fun eA ↦ {D : AnyDugundjiSys X | 0 < eA.1 ∧ eA.2.1.Nonempty ∧
    eA.2.1 ≠ Set.univ ∧ IsDugundjiSystem (eA.1 : ℝ) eA.2.1 D.1.1 D.1.2}⟩
/-- Definitional equality for `dugundjiSystemOp`. -/
theorem dugundjiSystemOp_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    dugundjiSystemOp M = ⟨ratRep.prod M.rangeDistRep, M.anyDugundjiSysRep, ⟨fun eA ↦
      {D : AnyDugundjiSys X | 0 < eA.1 ∧ eA.2.1.Nonempty ∧ eA.2.1 ≠ Set.univ ∧
        IsDugundjiSystem (eA.1 : ℝ) eA.2.1 D.1.1 D.1.2}⟩⟩ := by rfl
/-- Input representation of `dugundjiSystemOp`. -/
@[simp] theorem dugundjiSystemOp_ρX {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    (dugundjiSystemOp M).ρX = ratRep.prod M.rangeDistRep := by rfl
/-- Output representation of `dugundjiSystemOp`. -/
@[simp] theorem dugundjiSystemOp_ρY {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    (dugundjiSystemOp M).ρY = M.anyDugundjiSysRep := by rfl
/-- Solution membership characterization for `dugundjiSystemOp`. -/
@[simp] theorem mem_dugundjiSystemOp_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {eA : ℚ × ClosedSets X} {D : AnyDugundjiSys X} :
    D ∈ (dugundjiSystemOp M).toMultifunction eA ↔ 0 < eA.1 ∧ eA.2.1.Nonempty ∧
      eA.2.1 ≠ Set.univ ∧ IsDugundjiSystem (eA.1 : ℝ) eA.2.1 D.1.1 D.1.2 := Iff.rfl
/-- Domain characterization for `dugundjiSystemOp`. -/
theorem dugundjiSystemOp_dom {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {eA : ℚ × ClosedSets X} :
    eA ∈ (dugundjiSystemOp M).dom ↔ 0 < eA.1 ∧ eA.2.1.Nonempty ∧ eA.2.1 ≠ Set.univ := by
  rw [Problem.dom_eq, Multifunction.dom_def]; refine ⟨fun ⟨_, h⟩ ↦ ⟨h.1, h.2.1, h.2.2.1⟩,
    fun ⟨hε, hne, huniv⟩ ↦ let ⟨D, hD⟩ := exists_anyDugundjiSys M hε hne huniv
      ⟨D, hε, hne, huniv, hD⟩⟩
/-- Computability of `dugundjiSystemOp`. -/
theorem isComputableProblem_dugundjiSystemOp {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : IsComputableProblem (dugundjiSystemOp M) := by
  obtain ⟨F, hFc, hFr⟩ := exists_realizer_dugundjiCore M
  refine isComputableProblem_iff.mpr ⟨F, hFc, Problem.isPartialRealizer_iff.mpr fun w eA hw _ ↦ ?_⟩
  obtain ⟨hε, hne, huniv⟩ :=
    (dugundjiSystemOp_dom M (eA := eA)).mp (by rwa [Problem.dom_eq, Multifunction.dom_def])
  rw [dugundjiSystemOp_ρX, Representation.mem_prod_iff] at hw
  have hweq : interleaveSeq (evenSubseq w) (oddSubseq w) = w := by
    ext n; rw [← pairStream_eq_interleaveSeq, pairStream_apply]; have h := Nat.bodd_add_div2 n
    cases hb : n.bodd <;> simp only [hb, Bool.cond_true, Bool.cond_false, evenSubseq_apply,
      oddSubseq_apply, Bool.toNat_true, Bool.toNat_false] at h ⊢ <;> exact congrArg w (by omega)
  obtain ⟨w_D, hwD, D, hDr, hD⟩ := hFr hw.1 hw.2 hε hne huniv
  rw [hweq] at hwD; exact ⟨w_D, hwD, D, hDr, hε, hne, huniv, hD⟩
/-- Unit-coefficient distance bound for the specialized Dugundji construction. -/
theorem eq_dugundji_bound {X : Type*} [MetricSpace X] {A : Set X} {x x₀ y : X}
    (hx : x ∈ Metric.ball x₀ ((1 / 4 : ℝ) * Metric.infDist x₀ A))
    (hy : dist x₀ y ≤ (5 / 4 : ℝ) * Metric.infDist x₀ A) : dist x y ≤ (3 / 2 : ℝ) *
      Metric.infDist x₀ A ∧ (3 / 2 : ℝ) * Metric.infDist x₀ A ≤ 2 * Metric.infDist x A := by
  rw [Metric.mem_ball] at hx; have := dist_triangle x x₀ y
  have := Metric.infDist_le_infDist_add_dist (x := x₀) (y := x) (s := A)
  rw [dist_comm x₀ x] at *; exact ⟨by linarith, by linarith⟩
/-- Restricted inverse projection sending a proper nonempty closed set `A` to `DugundjiSys X`. -/
noncomputable def dugundjiSystemOneOp {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    Problem {A : ClosedSets X // A.1.Nonempty ∧ A.1 ≠ Set.univ} (DugundjiSys X) where
  ρX := M.rangeDistRep.subtype fun A ↦ A.1.Nonempty ∧ A.1 ≠ Set.univ; ρY := M.dugundjiSysRep
  toMultifunction := ⟨fun A ↦ {D : DugundjiSys X | (dugundjiProj D).1 = A.1}⟩
/-- Definitional equality for `dugundjiSystemOneOp`. -/
theorem dugundjiSystemOneOp_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    dugundjiSystemOneOp M = ⟨M.rangeDistRep.subtype fun A ↦ A.1.Nonempty ∧ A.1 ≠ Set.univ,
      M.dugundjiSysRep, ⟨fun A ↦ {D : DugundjiSys X | (dugundjiProj D).1 = A.1}⟩⟩ := by rfl
/-- Input representation of `dugundjiSystemOneOp`. -/
@[simp] theorem dugundjiSystemOneOp_ρX {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    (dugundjiSystemOneOp M).ρX = M.rangeDistRep.subtype fun A ↦ A.1.Nonempty ∧ A.1 ≠ Set.univ :=
  by rfl
/-- Output representation of `dugundjiSystemOneOp`. -/
@[simp] theorem dugundjiSystemOneOp_ρY {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    (dugundjiSystemOneOp M).ρY = M.dugundjiSysRep := by rfl
/-- Solution membership characterization for `dugundjiSystemOneOp`. -/
@[simp] theorem mem_dugundjiSystemOneOp_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {A : {A : ClosedSets X // A.1.Nonempty ∧ A.1 ≠ Set.univ}}
    {D : DugundjiSys X} :
    D ∈ (dugundjiSystemOneOp M).toMultifunction A ↔ (dugundjiProj D).1 = A.1 := Iff.rfl
/-- Domain characterization for `dugundjiSystemOneOp`. -/
theorem dugundjiSystemOneOp_dom {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : (dugundjiSystemOneOp M).dom = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun A ↦ let ⟨D, hD⟩ := exists_anyDugundjiSys M one_pos A.2.1 A.2.2
    let hDe : (⋃ i, (D.1.1 i).1)ᶜ = A.1.1 := compl_compl A.1.1 ▸ congrArg compl hD.iUnion_eq_compl
    ⟨⟨D.1, hDe ▸ (by simpa using hD)⟩, Subtype.ext (by simp [hDe])⟩
/-- Computability of `dugundjiSystemOneOp`. -/
theorem isComputableProblem_dugundjiSystemOneOp {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : IsComputableProblem (dugundjiSystemOneOp M) := by
  obtain ⟨F, hFc, hFr⟩ := exists_realizer_dugundjiCore M
  refine isComputableProblem_iff.mpr ⟨_, t2_compFn hFc (isType2Computable_interleave
    (IsType2Computable.const (Computable.const (encodeRat 1))) IsType2Computable.id),
    Problem.isPartialRealizer_iff.mpr fun w_A A hwA _ ↦ ?_⟩
  rw [dugundjiSystemOneOp_ρX, Representation.mem_subtype_iff] at hwA
  have h1 : (1 : ℚ) ∈ ratRep (fun _ ↦ encodeRat 1) := (mem_ratRep_iff).mpr (ofNat_encodeRat 1).symm
  obtain ⟨w_D, hwD, D, hDr, hD⟩ := hFr h1 hwA one_pos A.2.1 A.2.2
  have hDe : (⋃ i, (D.1.1 i).1)ᶜ = A.1.1 := compl_compl A.1.1 ▸ congrArg compl hD.iUnion_eq_compl
  rw [M.mem_anyDugundjiSysRep_iff] at hDr
  refine ⟨w_D, hwD, ⟨D.1, hDe ▸ (by simpa using hD)⟩, ?_, Subtype.ext (by simp [hDe])⟩
  rw [dugundjiSystemOneOp_ρY, M.mem_dugundjiSysRep_iff]; exact hDr
end MainOperations
end Papers.arxiv_1801_10280
