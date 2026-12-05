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
import TauCeti.Computability.RE

/-!
# Clopen Disjoint Unions, Emptiness Indicators, and Effective Covering

Formalizes the three Section 4 remarks (Remarks 4, 5, and 6) of Robert Kenny, *"Dugundji
systems and a retract characterization of effective zero-dimensionality"*
(`arXiv:1801.10280v5`): clopen disjoint union `V` and clopen Dugundji
systems, disjoint open shrinking with emptiness indicator `V'` covering all nonempty closed sets
including `A = X`, and computability of `V'` under the effective covering property `H`.
-/

public section

open scoped Topology ENNReal
open Weihrauch Computability TopologicalSpace

namespace Papers.arxiv_1801_10280
/-! ### Internal stream, prefix-search, clopen-difference, and locally-finite helpers -/
section Helpers
private abbrev cU1 := computable_unpair1
private abbrev cU2 := computable_unpair2
private abbrev cU21 := computable_unpair21
private abbrev cU22 := computable_unpair22
private abbrev cPred := Primrec.pred.to_comp
private abbrev cSucc := Computable.succ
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
private lemma t2_compFn {G : (ℕ → ℕ) →. (ℕ → ℕ)} {f : (ℕ → ℕ) → ℕ → ℕ}
    (hG : IsType2Computable G) (hf : IsType2Computable (fun p ↦ Part.some (f p))) :
    IsType2Computable (fun p ↦ G (f p)) :=
  (funext fun p ↦ (Part.bind_some (f p) G).symm) ▸ hG.comp hf
private lemma t2_compTotal {f g : (ℕ → ℕ) → ℕ → ℕ}
    (hf : IsType2Computable (fun p ↦ Part.some (f p)))
    (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ Part.some (f (g p))) := by
  simpa only [Part.bind_some] using hf.comp hg
private lemma t2_pairMap {F₁ F₂ : (ℕ → ℕ) →. (ℕ → ℕ)} (h₁ : IsType2Computable F₁)
    (h₂ : IsType2Computable F₂) : IsType2Computable (fun p ↦ (F₁ p).bind fun q₁ ↦
      (F₂ p).map fun q₂ ↦ interleaveSeq q₁ q₂) := by
  simpa only [pairStream_eq_interleaveSeq] using h₁.pair h₂
private lemma mem_pairMap {P₁ P₂ : Part (ℕ → ℕ)} {q₁ q₂ : ℕ → ℕ} (h₁ : q₁ ∈ P₁) (h₂ : q₂ ∈ P₂) :
    interleaveSeq q₁ q₂ ∈ P₁.bind fun a ↦ P₂.map fun b ↦ interleaveSeq a b :=
  Part.mem_bind_iff.mpr ⟨q₁, h₁, (Part.mem_map_iff _).mpr ⟨q₂, h₂, rfl⟩⟩
private lemma t2_bind_withInput {F G : (ℕ → ℕ) →. (ℕ → ℕ)} (hF : IsType2Computable F)
    (hG : IsType2Computable G) :
    IsType2Computable (fun w ↦ (F w).bind fun a ↦ G (interleaveSeq w a)) :=
  (funext fun w ↦ Part.bind_map (interleaveSeq w) (F w) G :
    (fun w ↦ ((F w).map (interleaveSeq w)).bind G) = _) ▸ hG.comp (by
      simpa only [PFun.id_apply, Part.bind_some] using t2_pairMap .id hF)
private noncomputable def repOfUnique {α : Type*} (P : (ℕ → ℕ) → α → Prop)
    (huniq : ∀ ⦃w a b⦄, P w a → P w b → a = b) (hsurj : ∀ a, ∃ w, P w a) : Representation α where
  toPFun w := ⟨∃ a, P w a, fun h ↦ Classical.choose h⟩
  surjective a := let ⟨w, hw⟩ := hsurj a; ⟨w, ⟨a, hw⟩, huniq (Classical.choose_spec ⟨a, hw⟩) hw⟩
private lemma mem_repOfUnique_iff {α : Type*} {P : (ℕ → ℕ) → α → Prop}
    {huniq : ∀ ⦃w a b⦄, P w a → P w b → a = b} {hsurj : ∀ a, ∃ w, P w a} {w : ℕ → ℕ} {a : α} :
    a ∈ repOfUnique P huniq hsurj w ↔ P w a :=
  ⟨fun ⟨h, he⟩ ↦ he ▸ Classical.choose_spec h,
    fun ha ↦ ⟨⟨a, ha⟩, huniq (Classical.choose_spec _) ha⟩⟩
private lemma natPair_lt_add_sq (a b : ℕ) : Nat.pair a b < (a + b + 1) ^ 2 := by
  rw [Nat.pair]; split_ifs <;> nlinarith
private lemma exists_firstHit_of_true {P : List ℕ × ℕ → ℕ → Bool} {wk : List ℕ × ℕ} {n t₀ : ℕ}
    (ht₀ : t₀ < n) (hp : P wk t₀ = true) :
    ∃ t ≤ t₀, firstHit P wk n = some t ∧ P wk t = true := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp fun hnone ↦ Bool.false_ne_true
    (((firstHit_spec P wk n).1.mp hnone t₀ ht₀).symm.trans hp)
  obtain ⟨_, hpt, hmin⟩ := ((firstHit_spec P wk n).2 t).mp ht
  exact ⟨t, not_lt.mp fun h ↦ Bool.false_ne_true ((hmin t₀ h).symm.trans hp), ht, hpt⟩
private lemma firstHit_eq_some_of_agree {P : List ℕ × ℕ → ℕ → Bool} {wk₁ wk₂ : List ℕ × ℕ}
    {n₁ n₂ t : ℕ} (hfh : firstHit P wk₁ n₁ = some t) (hle : n₁ ≤ n₂)
    (hag : ∀ r ≤ t, P wk₂ r = P wk₁ r) : firstHit P wk₂ n₂ = some t := by
  obtain ⟨ht, hp, hmin⟩ := ((firstHit_spec P wk₁ n₁).2 t).mp hfh
  exact ((firstHit_spec P wk₂ n₂).2 t).mpr ⟨lt_of_lt_of_le ht hle, (hag t le_rfl).trans hp,
    fun r hr ↦ (hag r hr.le).trans (hmin r hr)⟩
private lemma listGetNat_eq_of_mem_evalWordMachine {φ : List ℕ → List ℕ} (hφ : IsPrefixMonotone φ)
    {st q : ℕ → ℕ} (hq : q ∈ evalWordMachine φ st) {n l : ℕ}
    (hl : 1 ≤ listGetNat (φ (prefixWord st n)) l) : listGetNat (φ (prefixWord st n)) l = q l := by
  have hlt : l < (φ (prefixWord st n)).length := by
    by_contra hn; rw [listGetNat_apply, List.getElem?_eq_none_iff.mpr (by omega)] at hl; simp at hl
  obtain ⟨n', hn'⟩ := (hφ.mem_evalWordMachine_iff_exists_getElem?.mp hq) l
  rw [listGetNat_apply, List.getElem?_eq_getElem hlt]
  exact Option.some.inj ((hφ.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_left n n'))
    (List.getElem?_eq_getElem hlt)).symm.trans
    (hφ.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_right n n')) hn'))
private def icPref (stride off : ℕ) (pref : List ℕ) (s a : ℕ) : List ℕ :=
  (List.range (2 * s)).map fun t ↦ bif t.bodd then a else pref.getD (stride * t.div2 + off) 0
private lemma icPref_prefixWord (stride off : ℕ) (p : ℕ → ℕ) (s a : ℕ) {N : ℕ}
    (hN : ∀ t < s, stride * t + off < N) : icPref stride off (prefixWord p N) s a =
      prefixWord (interleaveSeq (fun k ↦ p (stride * k + off)) (fun _ ↦ a)) (2 * s) :=
  List.ext_getElem (by simp [icPref]) fun t ht _ ↦ by
    simp only [icPref, List.length_map, List.length_range] at ht
    simp only [icPref, List.getElem_map, List.getElem_range, getElem_prefixWord,
      ← pairStream_eq_interleaveSeq, pairStream_apply]
    cases t.bodd <;> [simpa using getD_prefixWord p (hN _ (by rw [Nat.div2_val]; omega)) 0; simp]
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
private lemma fsNat_two_pow (k : ℕ) : fsNat (2 ^ k) = {k} := by
  have h : Finset.equivBitIndices.symm ({k} : Finset ℕ) = 2 ^ k := by simp
  rw [fsNat_def, ← h, Finset.equivBitIndices.apply_symm_apply]
private lemma disjoint_sdiff_lt {X : Type*} (W₀ : ℕ → Set X) :
    Pairwise (fun i j ↦ Disjoint (W₀ i \ ⋃ t < i, W₀ t) (W₀ j \ ⋃ t < j, W₀ t)) ∧
      (⋃ i, W₀ i \ ⋃ t < i, W₀ t) = ⋃ i, W₀ i := by
  classical
  refine ⟨fun i j hij ↦ (lt_or_gt_of_ne hij).elim
      (fun h ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hj.2 (Set.mem_iUnion₂.mpr ⟨i, h, hi.1⟩))
      (fun h ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hi.2 (Set.mem_iUnion₂.mpr ⟨j, h, hj.1⟩)),
    Set.Subset.antisymm (Set.iUnion_subset fun i ↦ Set.sdiff_subset.trans (Set.subset_iUnion W₀ i))
      fun x hx ↦ let hex : ∃ i, x ∈ W₀ i := Set.mem_iUnion.mp hx
        Set.mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, fun h ↦
          let ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp h; Nat.find_min hex hj hxj⟩⟩
section MetricHelpers
variable {X : Type*} [MetricSpace X]
private lemma exists_ball_formalIncl_finset (M : ComputableMetricSpace X) (S : Finset ℕ) {x : X}
    (hx : ∀ b ∈ S, x ∈ M.stdBallNum b) :
    ∃ e : ℕ, x ∈ M.stdBallNum e ∧ ∀ b ∈ S, M.stdBallFormalIncl e b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨_, ⟨a, rfl⟩, hxa⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq x) 1 one_pos
    exact ⟨Nat.pair a (posRatCode 1), by simpa [M.stdBallNum_apply, posRatNum_posRatCode one_pos,
      Metric.mem_ball, dist_comm] using hxa, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert b s _ ih =>
    obtain ⟨e₁, hxe₁, hs₁⟩ := ih fun c hc ↦ hx c (Finset.mem_insert_of_mem hc)
    obtain ⟨e, hxe, heb, hee₁⟩ := (formalInclAx3_iff.mp M.formalInclAx3_stdBall) b e₁ x
      ⟨hx b (Finset.mem_insert_self b s), hxe₁⟩
    refine ⟨e, hxe, fun c hc ↦ (Finset.mem_insert.mp hc).elim (· ▸ heb) fun hcs ↦ ?_⟩
    have h1 := hee₁; have h2 := hs₁ c hcs; rw [M.stdBallFormalIncl_def] at h1 h2 ⊢
    linarith [dist_triangle (M.denseSeq e.unpair.1) (M.denseSeq e₁.unpair.1)
      (M.denseSeq c.unpair.1)]
private lemma openSetOfName_nonempty_iff (M : ComputableMetricSpace X) (q : ℕ → ℕ) :
    (openSetOfName M.stdBallNum q).Nonempty ↔ ∃ k : ℕ, 1 ≤ q k :=
  ⟨fun ⟨_, hx⟩ ↦ let ⟨k, hk, _⟩ := mem_openSetOfName_iff.mp hx; ⟨k, hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨M.denseSeq (q k - 1).unpair.1, mem_openSetOfName_iff.mpr ⟨k, hk, by
      rw [M.stdBallNum_apply, Metric.mem_ball, dist_self]
      exact_mod_cast posRatNum_pos (q k - 1).unpair.2⟩⟩⟩
private lemma openSetOfName_clopen_bit (M : ComputableMetricSpace X) {b : ℕ → ClopenSets X}
    {ψ : ℕ → ℕ → ℕ} (hψ : ∀ m, b m ∈ clopenSetRep M.stdBallNum (ψ m)) (ok : Bool) (m : ℕ) :
    openSetOfName M.stdBallNum (fun k ↦ if ok then ψ m (2 * k) else 0) =
      (if ok then (b m).1 else ∅) ∧
    openSetOfName M.stdBallNum (fun k ↦ if ok then ψ m (2 * k + 1) else k + 1) =
      (if ok then (b m).1 else ∅)ᶜ := by
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte, Set.compl_empty]
    refine ⟨by ext x; simp [mem_openSetOfName_iff], Set.eq_univ_of_forall fun x ↦ ?_⟩
    obtain ⟨_, ⟨a, rfl⟩, hxa⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq x) 1 one_pos
    exact mem_openSetOfName_iff.mpr ⟨Nat.pair a (posRatCode 1), by omega, by
      simpa [M.stdBallNum_apply, posRatNum_posRatCode one_pos, Metric.mem_ball,
        dist_comm] using hxa⟩
  · simp only [↓reduceIte]
    have hc := congrArg compl (mem_clopenSetRep_iff.mp (hψ m)).2; rw [compl_compl] at hc
    exact ⟨(congrArg (openSetOfName M.stdBallNum)
        (funext fun k ↦ (evenSubseq_apply _ k).symm)).trans
      (mem_clopenSetRep_iff.mp (hψ m)).1.symm, (congrArg (openSetOfName M.stdBallNum)
      (funext fun k ↦ (oddSubseq_apply _ k).symm)).trans hc.symm⟩
private lemma exists_disjoint_clopen_of_refined (M : ComputableMetricSpace X)
    (b : ℕ → ClopenSets X) (sq' : ℕ → ℕ → Prop)
    (hsq'_ref : IsRefinedInclusion (fun a ↦ (b a).1) M.stdBallNum sq') (U : OpenSets X) :
    ∃ W : ℕ → ClopenSets X,
      Pairwise (fun i j ↦ Disjoint (W i).1 (W j).1) ∧ (⋃ i, (W i).1) = U.1 := by
  classical
  obtain ⟨hform, hax1⟩ := isRefinedInclusion_iff.mp hsq'_ref
  obtain ⟨p, hp⟩ := (openSetRep M.stdBallNum).exists_mem U; rw [mem_openSetRep_iff] at hp
  let W₀ (i : ℕ) : Set X :=
    if 1 ≤ p i.unpair.2 ∧ sq' i.unpair.1 (p i.unpair.2 - 1) then (b i.unpair.1).1 else ∅
  have hW₀c i : IsClopen (W₀ i) := by dsimp only [W₀]; split_ifs; exacts [(b _).2, isClopen_empty]
  obtain ⟨hdisj, hunion⟩ := disjoint_sdiff_lt W₀
  refine ⟨fun i ↦ ⟨W₀ i \ ⋃ j < i, W₀ j, (hW₀c i).diff ((Set.finite_lt_nat i).isClopen_biUnion
    fun j _ ↦ hW₀c j)⟩, hdisj, hunion.trans (Set.Subset.antisymm (Set.iUnion_subset fun i x hx ↦ ?_)
    fun x hxU ↦ ?_)⟩
  · dsimp only [W₀] at hx; split_ifs at hx with hok
    · exact hp ▸ mem_openSetOfName_iff.mpr
        ⟨i.unpair.2, hok.1, (isFormalInclusion_iff.mp hform) hok.2 hx⟩
    · exact False.elim hx
  · obtain ⟨n, hn, hxn⟩ := mem_openSetOfName_iff.mp (hp ▸ hxU)
    obtain ⟨m, hxm, hsq⟩ := (formalInclAx1_iff.mp hax1) (p n - 1) x hxn
    exact Set.mem_iUnion.mpr ⟨Nat.pair m n,
      by simpa only [W₀, Nat.unpair_pair, hn, hsq, and_self, ↓reduceIte] using hxm⟩
private def diffOpen (ok : List ℕ → ℕ → Bool) (mIdx : ℕ → ℕ)
    (stepB : ℕ → ℕ → ℕ → Bool) (ψ : ℕ → ℕ → ℕ) (u : List ℕ) (n k : ℕ) : ℕ :=
  if allLt (n + 1) fun t ↦
      let e := epField t k.unpair.2
      let bc := if t = n then if ok u n then ψ (mIdx n) (2 * e.unpair.1) else 0
        else if ok u t then ψ (mIdx t) (2 * e.unpair.1 + 1) else e.unpair.1 + 1
      decide (1 ≤ bc) && stepB k.unpair.1 (bc - 1) e.unpair.2 then k.unpair.1 + 1 else 0
private lemma diffOpen_congr {ok : List ℕ → ℕ → Bool} {mIdx : ℕ → ℕ} {stepB : ℕ → ℕ → ℕ → Bool}
    {ψ : ℕ → ℕ → ℕ} {u v : List ℕ} {n k : ℕ} (h : ∀ t ≤ n, ok v t = ok u t) :
    diffOpen ok mIdx stepB ψ v n k = diffOpen ok mIdx stepB ψ u n k := by
  dsimp only [diffOpen]; rw [allLt_congr fun t ht ↦ by rw [h n le_rfl, h t (Nat.lt_succ_iff.mp ht)]]
private lemma computable_diffOpen {ok : List ℕ → ℕ → Bool} {mIdx : ℕ → ℕ}
    {stepB : ℕ → ℕ → ℕ → Bool} {ψ : ℕ → ℕ → ℕ} (hok : Computable₂ ok) (hmIdx : Computable mIdx)
    (hstepB : Computable fun t : (ℕ × ℕ) × ℕ ↦ stepB t.1.1 t.1.2 t.2) (hψ : Computable₂ ψ) :
    Computable fun q : (List ℕ × ℕ) × ℕ ↦ diffOpen ok mIdx stepB ψ q.1.1 q.1.2 q.2 := by
  let pu : Computable fun x : ((List ℕ × ℕ) × ℕ) × ℕ ↦ x.1.1.1 := c1.comp (c1.comp c1)
  let pn : Computable fun x : ((List ℕ × ℕ) × ℕ) × ℕ ↦ x.1.1.2 := c2.comp (c1.comp c1)
  let pk : Computable fun x : ((List ℕ × ℕ) × ℕ) × ℕ ↦ x.1.2 := c2.comp c1
  have he : Computable fun x : ((List ℕ × ℕ) × ℕ) × ℕ ↦ epField x.2 x.1.2.unpair.2 :=
    ((Primrec.list_getD 0).to_comp.comp (computable_decList.comp (cU2.comp pk)) c2).of_eq
      fun _ ↦ (epField_apply _ _).symm
  have hbc := computable_ite_bool (comp_eq c2 pn)
    (computable_ite_bool (hok.comp pu pn) (hψ.comp (hmIdx.comp pn)
      (comp_mul (cK 2) (cU1.comp he))) (cK 0))
    (computable_ite_bool (hok.comp pu c2) (hψ.comp (hmIdx.comp c2)
      (comp_add (comp_mul (cK 2) (cU1.comp he)) (cK 1))) (cSucc.comp (cU1.comp he)))
  have ht : Computable₂ fun (q : (List ℕ × ℕ) × ℕ) (t : ℕ) ↦
      let e := epField t q.2.unpair.2
      let bc := if t = q.1.2 then if ok q.1.1 q.1.2 then ψ (mIdx q.1.2) (2 * e.unpair.1) else 0
        else if ok q.1.1 t then ψ (mIdx t) (2 * e.unpair.1 + 1) else e.unpair.1 + 1
      decide (1 ≤ bc) && stepB q.2.unpair.1 (bc - 1) e.unpair.2 :=
    (comp_and (comp_le (cK 1) hbc) (hstepB.comp
      (((cU1.comp pk).pair (cPred.comp hbc)).pair (cU2.comp he)))).to₂.of_eq fun _ ↦ by
        simp only [decide_eq_true_eq, Nat.pred_eq_sub_one]
  exact (computable_ite_bool (computable_allLt (cSucc.comp (c2.comp c1)) ht)
    (cSucc.comp (cU1.comp c2)) (cK 0)).of_eq fun _ ↦ rfl
private lemma openSetOfName_diffOpen_eq (M : ComputableMetricSpace X) {b : ℕ → ClopenSets X}
    {ψ : ℕ → ℕ → ℕ} (hψ : ∀ m, b m ∈ clopenSetRep M.stdBallNum (ψ m))
    {stepB : ℕ → ℕ → ℕ → Bool} (hB : ∀ a c, M.stdBallFormalIncl a c ↔ ∃ s, stepB a c s = true)
    (ok : List ℕ → ℕ → Bool) (mIdx : ℕ → ℕ) (u : List ℕ) (n : ℕ) :
    openSetOfName M.stdBallNum (diffOpen ok mIdx stepB ψ u n) =
      (if ok u n = true then (b (mIdx n)).1 else ∅) \
        ⋃ t < n, if ok u t = true then (b (mIdx t)).1 else ∅ := by
  let W₀ (t : ℕ) : Set X := if ok u t = true then (b (mIdx t)).1 else ∅
  let oS (t idx : ℕ) : ℕ := if ok u t = true then ψ (mIdx t) (2 * idx) else 0
  let cS (t idx : ℕ) : ℕ := if ok u t = true then ψ (mIdx t) (2 * idx + 1) else idx + 1
  have hO t : openSetOfName M.stdBallNum (oS t) = W₀ t :=
    (openSetOfName_clopen_bit M hψ (ok u t) (mIdx t)).1
  have hC t : openSetOfName M.stdBallNum (cS t) = (W₀ t)ᶜ :=
    (openSetOfName_clopen_bit M hψ (ok u t) (mIdx t)).2
  ext x; change x ∈ openSetOfName M.stdBallNum _ ↔ x ∈ W₀ n \ ⋃ t < n, W₀ t
  simp only [Set.mem_sdiff, Set.mem_iUnion, mem_openSetOfName_iff]; constructor
  · rintro ⟨k, hk_ge, hxk⟩; dsimp only [diffOpen] at hk_ge hxk
    by_cases hall : (allLt (n + 1) fun t ↦ let e := epField t k.unpair.2
        let bc := if t = n then oS n e.unpair.1 else cS t e.unpair.1
        decide (1 ≤ bc) && stepB k.unpair.1 (bc - 1) e.unpair.2) = true
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h] at hk_ge hxk
      rw [Nat.add_sub_cancel] at hxk; rw [allLt_eq_true_iff] at hall
      refine ⟨?_, fun ⟨t, htn, hxt⟩ ↦ ?_⟩
      · have hn := hall n (Nat.lt_succ_self n)
        simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hn
        exact hO n ▸ mem_openSetOfName_iff.mpr ⟨_, hn.1,
          isFormalInclusion_iff.mp M.isFormalInclusion_stdBall ((hB _ _).mpr ⟨_, hn.2⟩) hxk⟩
      · have ht := hall t (Nat.lt_succ_of_lt htn)
        simp only [Nat.ne_of_lt htn, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at ht
        exact (hC t ▸ mem_openSetOfName_iff.mpr ⟨_, ht.1,
          isFormalInclusion_iff.mp M.isFormalInclusion_stdBall ((hB _ _).mpr ⟨_, ht.2⟩) hxk⟩) hxt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall] at hk_ge; omega
  · rintro ⟨hxn, hxlt⟩
    obtain ⟨idx_n, hgn, hbn⟩ := mem_openSetOfName_iff.mp ((hO n).symm ▸ hxn)
    choose idxF hidxF using fun t : Fin n ↦ mem_openSetOfName_iff.mp
      ((hC t.1).symm ▸ (show x ∈ (W₀ t.1)ᶜ from fun hm ↦ hxlt ⟨t.1, t.2, hm⟩))
    let pI (t : Fin (n + 1)) : ℕ := if h : t.1 < n then idxF ⟨t.1, h⟩ else idx_n
    let bc (t : Fin (n + 1)) : ℕ := if t.1 = n then oS n (pI t) else cS t.1 (pI t)
    obtain ⟨c, hxc, hc_incl⟩ := exists_ball_formalIncl_finset M
        (Finset.univ.image fun t : Fin (n + 1) ↦ bc t - 1) fun d hd ↦ by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hd; dsimp only [bc, pI]
      rcases Nat.lt_succ_iff_lt_or_eq.mp t.2 with hlt | heq
      · simp only [Nat.ne_of_lt hlt, ↓reduceIte, hlt, ↓reduceDIte]; exact (hidxF ⟨t.1, hlt⟩).2
      · simp only [heq, ↓reduceIte, lt_irrefl, ↓reduceDIte]; exact hbn
    choose stF hstF using fun t : Fin (n + 1) ↦
      (hB c (bc t - 1)).mp (hc_incl _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))
    let xs := List.ofFn fun t : Fin (n + 1) ↦ Nat.pair (pI t) (stF t)
    have hok_k : diffOpen ok mIdx stepB ψ u n (Nat.pair c (Encodable.encode xs)) = c + 1 := by
      dsimp only [diffOpen]; simp only [Nat.unpair_pair]
      rw [ite_eq_left_iff]; intro hnot; exfalso; apply hnot; rw [allLt_eq_true_iff]; intro t ht
      have hep : epField t (Encodable.encode xs) = Nat.pair (pI ⟨t, ht⟩) (stF ⟨t, ht⟩) := by
        rw [epField_apply, decList_encode, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          dite_eq_left ht]; rfl
      simp only [hep, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, hstF ⟨t, ht⟩⟩; dsimp only [pI]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · simp only [Nat.ne_of_lt hlt, ↓reduceIte, hlt, ↓reduceDIte]; exact (hidxF ⟨t, hlt⟩).1
      · simp only [↓reduceIte, lt_irrefl, ↓reduceDIte]; exact hgn
    exact ⟨Nat.pair c (Encodable.encode xs), by rw [hok_k]; omega,
      by rwa [hok_k, Nat.add_sub_cancel]⟩
private lemma exists_realizer_disjoint_to_lfRep2 (M : ComputableMetricSpace X) (clopen : Bool) :
    ∃ F : (ℕ → ℕ) → ℕ → ℕ, IsType2Computable (fun p ↦ Part.some (F p)) ∧
      ∀ p : ℕ → ℕ, evenSubseq (F p) = p ∧
        ∀ (W : ℕ → Set X),
          (∀ k, W k = openSetOfName M.stdBallNum
            (if clopen then evenSubseq (unpairSeq p k) else unpairSeq p k)) →
          Pairwise (fun i j ↦ Disjoint (W i) (W j)) →
          (⋃ j, W j) = (⋃ i, M.stdBallNum.shift (evenSubseq (oddSubseq (F p)) i)) ∧
          ∀ i j, (W j ∩ M.stdBallNum.shift (evenSubseq (oddSubseq (F p)) i)).Nonempty →
            j ∈ fsNat (oddSubseq (oddSubseq (F p)) i) := by
  obtain ⟨stepB, hstepB_comp, hstepB_iff⟩ :=
    exists_computable_stage_of_isCERel M.isCERel_stdBallFormalIncl
  let idxOf (k l : ℕ) : ℕ := Nat.pair k (if clopen then 2 * l else l)
  let getI (i : ℕ) : ℕ := idxOf i.unpair.2.unpair.1 i.unpair.2.unpair.2.unpair.1
  let cond (u : List ℕ) (i : ℕ) : Bool :=
    let v := u.getD (getI i) 0
    decide (1 ≤ v) && stepB i.unpair.1 (v - 1) i.unpair.2.unpair.2.unpair.2
  let qFn p i := if cond (prefixWord p (getI i + 1)) i then i.unpair.1 + 1 else 0
  let rFn p i := if cond (prefixWord p (getI i + 1)) i then 2 ^ i.unpair.2.unpair.1 else 0
  have hidx_c : Computable getI := by
    dsimp only [getI, idxOf]; cases clopen
    · exact comp_npair cU21 computable_unpair221
    · exact comp_npair cU21 (comp_mul (cK 2) computable_unpair221)
  have hv_c := comp_getD 0 (c1 : Computable fun wi : List ℕ × ℕ ↦ wi.1) (hidx_c.comp c2)
  have hc_c := comp_and (comp_le (cK 1) hv_c) (hstepB_comp.comp
    (((cU1.comp c2).pair (cPred.comp hv_c)).pair (computable_unpair222.comp c2)))
  have hq_t2 := isType2Computable_of_prefixRead (F := qFn) (cSucc.comp hidx_c)
    (computable_ite_bool hc_c (cSucc.comp (cU1.comp c2)) (cK 0)).to₂ fun _ _ ↦ rfl
  have hr_t2 := isType2Computable_of_prefixRead (F := rFn) (cSucc.comp hidx_c)
    (computable_ite_bool hc_c (Primrec.nat_pow.to_comp.comp (cK 2) (cU21.comp c2)) (cK 0)).to₂
    fun _ _ ↦ rfl
  refine ⟨fun p ↦ interleaveSeq p (interleaveSeq (qFn p) (rFn p)),
    isType2Computable_interleave .id (isType2Computable_interleave hq_t2 hr_t2),
    fun p ↦ ⟨by simp, fun W hW hdisj ↦ ?_⟩⟩
  have hv_eq k l : p (idxOf k l) =
      (if clopen then evenSubseq (unpairSeq p k) else unpairSeq p k) l := by
    cases clopen <;> simp [idxOf, unpairSeq_apply, evenSubseq_apply]
  have hcond i : cond (prefixWord p (getI i + 1)) i = true ↔
      1 ≤ p (getI i) ∧ stepB i.unpair.1 (p (getI i) - 1) i.unpair.2.unpair.2.unpair.2 = true := by
    simp only [cond, getD_prefixWord p (Nat.lt_succ_self _) 0, Bool.and_eq_true, decide_eq_true_eq]
  have hmem {i : ℕ} {z : X} (hok : cond (prefixWord p (getI i + 1)) i = true)
      (hz : z ∈ M.stdBallNum i.unpair.1) : z ∈ W i.unpair.2.unpair.1 := by
    rw [hcond] at hok; rw [hW, mem_openSetOfName_iff]
    exact ⟨i.unpair.2.unpair.2.unpair.1, hv_eq _ _ ▸ hok.1, hv_eq _ _ ▸
      isFormalInclusion_iff.mp M.isFormalInclusion_stdBall ((hstepB_iff _ _).mpr ⟨_, hok.2⟩) hz⟩
  simp only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
  refine ⟨Set.ext fun x ↦ ?_, fun i j ⟨z, hzj, hza⟩ ↦ ?_⟩
  · simp only [Set.mem_iUnion]; constructor
    · rintro ⟨k, hxk⟩; obtain ⟨l, hge, hxb⟩ := mem_openSetOfName_iff.mp (hW k ▸ hxk)
      obtain ⟨a, hxa, hab⟩ := formalInclAx1_iff.mp M.formalInclAx3_stdBall.ax1 _ x hxb
      obtain ⟨s, hs⟩ := (hstepB_iff a _).mp hab
      let i := Nat.pair a (Nat.pair k (Nat.pair l s))
      have hok : cond (prefixWord p (getI i + 1)) i = true := (hcond i).mpr
        (by simpa only [i, getI, Nat.unpair_pair, hv_eq k l] using And.intro hge hs)
      exact ⟨i, by simpa only [qFn, i, Nat.unpair_pair, hok, ↓reduceIte,
        BasisNumbering.shift_succ] using hxa⟩
    · rintro ⟨i, hxi⟩; dsimp only [qFn] at hxi; split_ifs at hxi with hok
      · rw [BasisNumbering.shift_succ] at hxi; exact ⟨_, hmem hok hxi⟩
      · exact False.elim (by rwa [BasisNumbering.shift_zero] at hxi)
  · dsimp only [qFn] at hza; dsimp only [rFn]; split_ifs at hza with hok
    · rw [BasisNumbering.shift_succ] at hza
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hok h, fsNat_two_pow, Finset.mem_singleton]
      exact by_contra fun hne ↦ Set.disjoint_left.mp (hdisj hne) hzj (hmem hok hza)
    · exact False.elim (by rwa [BasisNumbering.shift_zero] at hza)
end MetricHelpers

private def sliceSeq (u : List ℕ) (i s : ℕ) : List ℕ :=
  (List.range s).map fun r ↦ u.getD (Nat.pair i r) 0
private lemma exists_realizer_mapSeqFlat {F : (ℕ → ℕ) →. (ℕ → ℕ)} (hF : IsType2Computable F) :
    ∃ G : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable G ∧
      ∀ (w : ℕ → ℕ) (qs : ℕ → ℕ → ℕ), (∀ i, qs i ∈ F (unpairSeq w i)) →
        (pairSeq fun k t ↦ unpairSeq (qs k.unpair.1) k.unpair.2 t) ∈ G w := by
  obtain ⟨φ, hφ_comp, hφ_mono, rfl⟩ := isType2Computable_iff.mp hF
  have hpw w i s N (hN : (i + s + 1) ^ 2 ≤ N) :
      sliceSeq (prefixWord w N) i s = prefixWord (unpairSeq w i) s :=
    List.ext_getElem (by simp [sliceSeq]) fun r hr _ ↦ by
      simp only [sliceSeq, List.length_map, List.length_range] at hr
      simp only [sliceSeq, List.getElem_map, List.getElem_range, getElem_prefixWord]
      exact (getD_prefixWord w ((natPair_lt_add_sq i r).trans_le
        ((Nat.pow_le_pow_left (by omega) 2).trans hN)) 0).trans (unpairSeq_apply w i r).symm
  have heq_p {u v : List ℕ} (huv : u <+: v) {i s : ℕ} (hs : (i + s + 1) ^ 2 ≤ u.length) :
      sliceSeq v i s = sliceSeq u i s := List.map_congr_left fun r hr ↦
    getD_prefixWord_of_lt_le huv ((natPair_lt_add_sq i r).trans_le
      ((Nat.pow_le_pow_left (by rw [List.mem_range] at hr; omega) 2).trans hs))
  have hmono_s {u : List ℕ} {i s₁ s₂ : ℕ} (h : s₁ ≤ s₂) : sliceSeq u i s₁ <+: sliceSeq u i s₂ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sliceSeq, sliceSeq, List.range_add, List.map_append]; exact List.prefix_append _ _
  let pred : List ℕ × ℕ → ℕ → Bool := fun wi s ↦
    decide ((wi.2.unpair.1.unpair.1 + s + 1) ^ 2 ≤ wi.1.length) &&
      decide (Nat.pair wi.2.unpair.1.unpair.2 wi.2.unpair.2 <
        (φ (sliceSeq wi.1 wi.2.unpair.1.unpair.1 s)).length)
  let step u idx := (firstHit pred (u, idx) u.length).map fun s ↦
    (φ (sliceSeq u idx.unpair.1.unpair.1 s)).getD (Nat.pair idx.unpair.1.unpair.2 idx.unpair.2) 0
  have hslice : Computable fun p : (List ℕ × ℕ) × ℕ ↦ sliceSeq p.1.1 p.1.2.unpair.1.unpair.1 p.2 :=
    (Computable.list_map (Primrec.list_range.to_comp.comp c2) (comp_getD 0 (c1.comp (c1.comp c1))
      (comp_npair (cU1.comp (cU1.comp (c2.comp (c1.comp c1)))) c2)).to₂).of_eq fun _ ↦ rfl
  let pI : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1.2 := c2.comp c1
  have hpos := comp_npair (cU2.comp (cU1.comp pI)) (cU2.comp pI)
  have hsum := comp_add (comp_add (cU1.comp (cU1.comp pI)) c2) (cK 1)
  have hpred : Computable₂ pred :=
    (comp_and (comp_le (comp_mul hsum hsum) (Computable.list_length.comp (c1.comp c1)))
      (comp_lt hpos (Computable.list_length.comp (hφ_comp.comp hslice)))).to₂.of_eq fun _ ↦ by
        simp [pred, sq]
  have hstep_c : Computable₂ step :=
    (Computable.option_map (computable_firstHit hpred (Computable.list_length.comp c1))
      (comp_getD 0 (hφ_comp.comp hslice) hpos).to₂).to₂
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv idx b hb ↦ by
    dsimp only [step] at hb ⊢; obtain ⟨s, hs_fh, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨hsu, hpu, _⟩ := ((firstHit_spec pred (u, idx) u.length).2 s).mp hs_fh
    simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hpu
    have hpv : pred (v, idx) s = true := by
      simp only [pred, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hpu.1.trans huv.length_le, heq_p huv hpu.1 ▸ hpu.2⟩
    obtain ⟨s', hs'_le, hs', hps'⟩ := exists_firstHit_of_true (lt_of_lt_of_le hsu huv.length_le) hpv
    simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hps'
    rw [hs', Option.map_some]; congr 1
    have hget := hφ_mono.getElem?_eq_some
      (heq_p huv hpu.1 ▸ hmono_s hs'_le) (List.getElem?_eq_getElem hps'.2)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hps'.2, hget]
  refine ⟨evalWordMachine (wordMachineOfStep step), IsType2Computable.of_step hstep_c hcons
    (fun _ _ ↦ hcons.mem_evalWordMachine_wordMachineOfStep_iff), fun w qs hqs ↦ ?_⟩
  rw [hcons.mem_evalWordMachine_wordMachineOfStep_iff]; intro idx
  let i := idx.unpair.1.unpair.1; let pos := Nat.pair idx.unpair.1.unpair.2 idx.unpair.2
  obtain ⟨s₀, hs₀⟩ := (hφ_mono.mem_evalWordMachine_iff_exists_getElem?.mp (hqs i)) pos
  let N := max (s₀ + 1) ((i + s₀ + 1) ^ 2); have hsl := hpw w i s₀ N (le_max_right _ _)
  obtain ⟨s, hs_le, hs, hps⟩ := exists_firstHit_of_true (P := pred) (wk := (prefixWord w N, idx))
    (n := (prefixWord w N).length) (t₀ := s₀) (by rw [length_prefixWord]; omega)
    (by simp only [pred, Bool.and_eq_true, decide_eq_true_eq, length_prefixWord, i, hsl]
        exact ⟨le_max_right _ _, (List.getElem?_eq_some_iff.mp hs₀).1⟩)
  simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hps
  refine ⟨N, ?_⟩; dsimp only [step]; rw [hs, Option.map_some]; congr 1
  have hget := hφ_mono.getElem?_eq_some (hsl ▸ hmono_s hs_le) (List.getElem?_eq_getElem hps.2)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hps.2, Option.getD_some]
  simpa [pairSeq_apply, unpairSeq_apply, i, pos] using Option.some.inj (hget.symm.trans hs₀)
end Helpers
/-! ### Clopen disjoint union `V` and clopen Dugundji systems (Remark 4, L2154–2236) -/
section RemarkZddgone
variable {X : Type*} [MetricSpace X]
/-- Whole-space disjoint open reduction operator on sequences of open sets. -/
def openCoverShrinkOp (M : ComputableMetricSpace X) :
    Problem (ℕ → OpenSets X) (ℕ → OpenSets X) where
  ρX := (openSetRep M.stdBallNum).seqRep; ρY := (openSetRep M.stdBallNum).seqRep
  toMultifunction := ⟨fun U ↦ {W | Pairwise (fun i j ↦ Disjoint (W i).1 (W j).1) ∧
    (∀ i, (W i).1 ⊆ (U i).1) ∧ (⋃ i, (W i).1) = ⋃ i, (U i).1}⟩
/-- Definitional equality for `openCoverShrinkOp`. -/
theorem openCoverShrinkOp_def (M : ComputableMetricSpace X) :
    openCoverShrinkOp M = ⟨(openSetRep M.stdBallNum).seqRep, (openSetRep M.stdBallNum).seqRep,
      ⟨fun U ↦ {W | Pairwise (fun i j ↦ Disjoint (W i).1 (W j).1) ∧
        (∀ i, (W i).1 ⊆ (U i).1) ∧ (⋃ i, (W i).1) = ⋃ i, (U i).1}⟩⟩ := by rfl
/-- Input representation of `openCoverShrinkOp`. -/
@[simp] theorem openCoverShrinkOp_ρX (M : ComputableMetricSpace X) :
    (openCoverShrinkOp M).ρX = (openSetRep M.stdBallNum).seqRep := by rfl
/-- Output representation of `openCoverShrinkOp`. -/
@[simp] theorem openCoverShrinkOp_ρY (M : ComputableMetricSpace X) :
    (openCoverShrinkOp M).ρY = (openSetRep M.stdBallNum).seqRep := by rfl
/-- Solution membership characterization for `openCoverShrinkOp`. -/
@[simp] theorem mem_openCoverShrinkOp_iff {M : ComputableMetricSpace X} {U W : ℕ → OpenSets X} :
    W ∈ (openCoverShrinkOp M).toMultifunction U ↔ Pairwise (fun i j ↦ Disjoint (W i).1 (W j).1) ∧
      (∀ i, (W i).1 ⊆ (U i).1) ∧ (⋃ i, (W i).1) = ⋃ i, (U i).1 := Iff.rfl
/-- Clopen disjoint union operator splitting an open set into pairwise disjoint clopen sets. -/
def clopenDisjointUnionOp (M : ComputableMetricSpace X) :
    Problem (OpenSets X) (ℕ → ClopenSets X) where
  ρX := openSetRep M.stdBallNum; ρY := (clopenSetRep M.stdBallNum).seqRep
  toMultifunction := ⟨fun U ↦
    {W | Pairwise (fun i j ↦ Disjoint (W i).1 (W j).1) ∧ (⋃ i, (W i).1) = U.1}⟩
/-- Definitional equality for `clopenDisjointUnionOp`. -/
theorem clopenDisjointUnionOp_def (M : ComputableMetricSpace X) :
    clopenDisjointUnionOp M = ⟨openSetRep M.stdBallNum, (clopenSetRep M.stdBallNum).seqRep,
      ⟨fun U ↦ {W | Pairwise (fun i j ↦ Disjoint (W i).1 (W j).1) ∧ (⋃ i, (W i).1) = U.1}⟩⟩ :=
  by rfl
/-- Input representation of `clopenDisjointUnionOp`. -/
@[simp] theorem clopenDisjointUnionOp_ρX (M : ComputableMetricSpace X) :
    (clopenDisjointUnionOp M).ρX = openSetRep M.stdBallNum := by rfl
/-- Output representation of `clopenDisjointUnionOp`. -/
@[simp] theorem clopenDisjointUnionOp_ρY (M : ComputableMetricSpace X) :
    (clopenDisjointUnionOp M).ρY = (clopenSetRep M.stdBallNum).seqRep := by rfl
/-- Solution membership characterization for `clopenDisjointUnionOp`. -/
@[simp] theorem mem_clopenDisjointUnionOp_iff {M : ComputableMetricSpace X} {U : OpenSets X}
    {W : ℕ → ClopenSets X} : W ∈ (clopenDisjointUnionOp M).toMultifunction U ↔
      Pairwise (fun i j ↦ Disjoint (W i).1 (W j).1) ∧ (⋃ i, (W i).1) = U.1 := Iff.rfl
/-- Domain totality of `clopenDisjointUnionOp` under a refined clopen basis inclusion. -/
theorem clopenDisjointUnionOp_dom_eq_univ {M : ComputableMetricSpace X} (b : ℕ → ClopenSets X)
    (sq' : ℕ → ℕ → Prop) (hsq'_ref : IsRefinedInclusion (fun a ↦ (b a).1) M.stdBallNum sq') :
    (clopenDisjointUnionOp M).dom = Set.univ := by
  rw [Problem.dom_eq, Set.eq_univ_iff_forall]
  exact exists_disjoint_clopen_of_refined M b sq' hsq'_ref
private def vValid (step' : ℕ → ℕ → ℕ → Bool) (u : List ℕ) (i : ℕ) : Bool :=
  let v := u.getD i.unpair.2.unpair.2 0
  decide (1 ≤ v) && step' i.unpair.2.unpair.1 (v - 1) i.unpair.1
private def vDiffCompl (step' : ℕ → ℕ → ℕ → Bool) (ψ : ℕ → ℕ → ℕ) (u : List ℕ) (i k : ℕ) : ℕ :=
  let r := k.unpair.1; let t := k.unpair.2
  if r = 0 then if vValid step' u i then ψ i.unpair.2.unpair.1 (2 * t + 1) else t + 1
  else if r - 1 < i then if vValid step' u (r - 1) then ψ (r - 1).unpair.2.unpair.1 (2 * t) else 0
  else 0
private def vStepOut (step' stepB : ℕ → ℕ → ℕ → Bool) (ψ : ℕ → ℕ → ℕ) (u : List ℕ) (idx : ℕ) : ℕ :=
  if idx.unpair.2.bodd then vDiffCompl step' ψ u idx.unpair.1 idx.unpair.2.div2
  else diffOpen (vValid step') (fun i ↦ i.unpair.2.unpair.1) stepB ψ u
    idx.unpair.1 idx.unpair.2.div2
/-- Computability of the clopen disjoint union operator from a computable clopen basis with a
computably enumerable refined inclusion. -/
theorem isComputableProblem_clopenDisjointUnionOp (M : ComputableMetricSpace X)
    (b : ℕ → ClopenSets X)
    (hb_comp : IsComputableMap Representation.natRep (clopenSetRep M.stdBallNum) b)
    (sq' : ℕ → ℕ → Prop) (hsq'_ce : IsCERel sq')
    (hsq'_ref : IsRefinedInclusion (fun a ↦ (b a).1) M.stdBallNum sq') :
    IsComputableProblem (clopenDisjointUnionOp M) := by
  obtain ⟨hform, hax1⟩ := isRefinedInclusion_iff.mp hsq'_ref
  obtain ⟨ψ, hψ_comp, hψ_rep⟩ := isComputableMap_natRep_iff.mp hb_comp
  obtain ⟨step', hstep'_comp, hstep'_iff⟩ := exists_computable_stage_of_isCERel hsq'_ce
  obtain ⟨stepB, hstepB_comp, hstepB_iff⟩ :=
    exists_computable_stage_of_isCERel M.isCERel_stdBallFormalIncl
  have hv_c : Computable₂ (vValid step') := by
    have hval := comp_getD 0 c1 (cU22.comp (c2 : Computable fun p : List ℕ × ℕ ↦ p.2))
    exact (comp_and (comp_le (cK 1) hval) (hstep'_comp.comp
      (((cU21.comp c2).pair (cPred.comp hval)).pair (cU1.comp c2)))).to₂.of_eq fun _ ↦ rfl
  have hstep_c : Computable₂ (vStepOut step' stepB ψ) := by
    have hDO := computable_diffOpen hv_c cU21 hstepB_comp hψ_comp
    have hDC : Computable fun q : (List ℕ × ℕ) × ℕ ↦ vDiffCompl step' ψ q.1.1 q.1.2 q.2 := by
      let hr : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.2.unpair.1 := cU1.comp c2
      let ht : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.2.unpair.2 := cU2.comp c2
      let hr1 := cPred.comp hr
      exact (computable_ite_bool (comp_eq hr (cK 0))
        (computable_ite_bool (hv_c.comp (c1.comp c1) (c2.comp c1))
          (hψ_comp.comp (cU21.comp (c2.comp c1)) (comp_add (comp_mul (cK 2) ht) (cK 1)))
          (cSucc.comp ht))
        (computable_ite_bool (comp_lt hr1 (c2.comp c1)) (computable_ite_bool
          (hv_c.comp (c1.comp c1) hr1) (hψ_comp.comp (cU21.comp hr1) (comp_mul (cK 2) ht)) (cK 0))
          (cK 0))).of_eq fun _ ↦ by simp only [vDiffCompl, decide_eq_true_eq, Nat.pred_eq_sub_one]
    let hi : Computable fun p : List ℕ × ℕ ↦ p.2.unpair.1 := cU1.comp c2
    let hm : Computable fun p : List ℕ × ℕ ↦ p.2.unpair.2 := cU2.comp c2
    exact (computable_ite_bool (Primrec.nat_bodd.to_comp.comp hm)
      (hDC.comp ((c1.pair hi).pair (Primrec.nat_div2.to_comp.comp hm)))
      (hDO.comp ((c1.pair hi).pair (Primrec.nat_div2.to_comp.comp hm)))).to₂.of_eq fun _ ↦ by
        simp [vStepOut]
  let F p idx := vStepOut step' stepB ψ (prefixWord p (idx.unpair.1 + 1)) idx
  refine isComputableProblem_iff.mpr ⟨fun p ↦ Part.some (F p),
    isType2Computable_of_prefixRead (cSucc.comp cU1) hstep_c (fun _ _ ↦ rfl),
    Problem.isPartialRealizer_iff.mpr fun p U hp _ ↦ ?_⟩
  rw [clopenDisjointUnionOp_ρX, mem_openSetRep_iff] at hp
  let ok (i : ℕ) : Bool := decide (1 ≤ p i.unpair.2.unpair.2) &&
    step' i.unpair.2.unpair.1 (p i.unpair.2.unpair.2 - 1) i.unpair.1
  let W₀ (i : ℕ) : Set X := if ok i = true then (b i.unpair.2.unpair.1).1 else ∅
  have hW₀c i : IsClopen (W₀ i) := by dsimp only [W₀]; split_ifs; exacts [(b _).2, isClopen_empty]
  let W : ℕ → ClopenSets X := fun i ↦
    ⟨W₀ i \ ⋃ j < i, W₀ j, (hW₀c i).diff ((Set.finite_lt_nat i).isClopen_biUnion fun j _ ↦ hW₀c j)⟩
  have hv_eq i j (hji : j ≤ i) : vValid step' (prefixWord p (i + 1)) j = ok j := by
    have hlt : j.unpair.2.unpair.2 < i + 1 :=
      Nat.lt_succ_of_le (((Nat.unpair_right_le _).trans (Nat.unpair_right_le j)).trans hji)
    simp only [vValid, ok, getD_prefixWord p hlt 0]
  obtain ⟨hdisj, hunion⟩ := disjoint_sdiff_lt W₀
  refine ⟨F p, Part.mem_some _, W, ?_, hdisj, hunion.trans (Set.Subset.antisymm
    (Set.iUnion_subset fun i x hx ↦ ?_) fun x hxU ↦ ?_)⟩
  · rw [clopenDisjointUnionOp_ρY, Representation.mem_seqRep_iff]; intro i; rw [mem_clopenSetRep_iff]
    have hEv : evenSubseq (unpairSeq (F p) i) =
        diffOpen (vValid step') (fun j ↦ j.unpair.2.unpair.1) stepB ψ (prefixWord p (i + 1)) i := by
      ext k; simp [F, evenSubseq_apply, unpairSeq_apply, vStepOut, Nat.bodd_mul, Nat.div2_val]
    have hOd : oddSubseq (unpairSeq (F p) i) = vDiffCompl step' ψ (prefixWord p (i + 1)) i := by
      ext k; simp [F, oddSubseq_apply, unpairSeq_apply, vStepOut, Nat.bodd_mul]
    rw [hEv, hOd]; constructor
    · rw [openSetOfName_diffOpen_eq M hψ_rep hstepB_iff]; simp only [W, W₀, hv_eq i i le_rfl]
      congr 1; ext x; simp only [Set.mem_iUnion]
      exact exists_congr fun j ↦ exists_congr fun hji ↦ by rw [hv_eq i j hji.le]
    · refine (compl_inj_iff.mp ?_).symm; rw [compl_compl]
      have hO j (hji : j ≤ i) : openSetOfName M.stdBallNum (fun t ↦ if vValid step'
          (prefixWord p (i + 1)) j = true then ψ j.unpair.2.unpair.1 (2 * t) else 0) = W₀ j :=
        hv_eq i j hji ▸ (openSetOfName_clopen_bit M hψ_rep _ j.unpair.2.unpair.1).1
      have hC : openSetOfName M.stdBallNum (fun t ↦ if vValid step' (prefixWord p (i + 1)) i = true
          then ψ i.unpair.2.unpair.1 (2 * t + 1) else t + 1) = (W₀ i)ᶜ :=
        hv_eq i i le_rfl ▸ (openSetOfName_clopen_bit M hψ_rep _ i.unpair.2.unpair.1).2
      ext x; simp only [W, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_iUnion, not_and, not_not,
        mem_openSetOfName_iff]; constructor
      · rintro ⟨k, hk_ge, hxk⟩; dsimp only [vDiffCompl] at hk_ge hxk
        by_cases hr0 : k.unpair.1 = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr0 h] at hk_ge hxk
          exact fun hxi ↦ False.elim
            ((hC ▸ mem_openSetOfName_iff.mpr ⟨k.unpair.2, hk_ge, hxk⟩) hxi)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr0] at hk_ge hxk
          by_cases hri : k.unpair.1 - 1 < i
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hri h] at hk_ge hxk
            exact fun _ ↦ ⟨k.unpair.1 - 1, hri,
              hO (k.unpair.1 - 1) hri.le ▸ mem_openSetOfName_iff.mpr ⟨k.unpair.2, hk_ge, hxk⟩⟩
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hri] at hk_ge; omega
      · intro hnot; by_cases hxi : x ∈ W₀ i
        · obtain ⟨j, hji, hxj⟩ := hnot hxi
          obtain ⟨t, ht_ge, hxt⟩ := mem_openSetOfName_iff.mp ((hO j hji.le).symm ▸ hxj)
          refine ⟨Nat.pair (j + 1) t, ?_, ?_⟩ <;> simpa only [vDiffCompl, Nat.unpair_pair,
            Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, hji] using ‹_›
        · obtain ⟨t, ht_ge, hxt⟩ := mem_openSetOfName_iff.mp (hC.symm ▸ (show x ∈ (W₀ i)ᶜ from hxi))
          refine ⟨Nat.pair 0 t, ?_, ?_⟩ <;> simpa only [vDiffCompl, Nat.unpair_pair, ↓reduceIte]
  · dsimp only [W₀] at hx; split_ifs at hx with hok
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hp ▸ mem_openSetOfName_iff.mpr ⟨i.unpair.2.unpair.2, hok.1,
        (isFormalInclusion_iff.mp hform) ((hstep'_iff _ _).mpr ⟨_, hok.2⟩) hx⟩
    · exact False.elim hx
  · obtain ⟨n, hn, hxn⟩ := mem_openSetOfName_iff.mp (hp ▸ hxU)
    obtain ⟨m, hxm, hsq⟩ := (formalInclAx1_iff.mp hax1) (p n - 1) x hxn
    obtain ⟨l, hl⟩ := (hstep'_iff m (p n - 1)).mp hsq
    exact Set.mem_iUnion.mpr ⟨Nat.pair l (Nat.pair m n), by simpa only [W₀, ok, Nat.unpair_pair,
      Bool.and_eq_true, decide_eq_true_eq, hn, hl, and_self, ↓reduceIte] using hxm⟩

end RemarkZddgone

/-- Clopen Dugundji systems with coefficient `2` (`ε = 1`). -/
abbrev ClopenDugundjiSys (X : Type*) [MetricSpace X] :=
  {D : (ℕ → ClopenSets X) × (ℕ → X) //
    IsDugundjiSystem 1 (⋃ i, (D.1 i).1)ᶜ (fun i ↦ ⟨(D.1 i).1, (D.1 i).2.isOpen⟩) D.2}

section RemarkZddgone
variable {X : Type*} [MetricSpace X]

/-- Every clopen Dugundji system is locally finite in its union with respect to shifted balls. -/
theorem ClopenDugundjiSys.isLFInUnion (M : ComputableMetricSpace X) (D : ClopenDugundjiSys X) :
    IsLFInUnion M.stdBallNum.shift (fun i ↦ (D.1.1 i).1) := by
  rw [isLFInUnion_def]; intro x i hxi
  obtain ⟨U, hU, hxU, hfin⟩ := D.2.locallyFinite_union x (Set.mem_iUnion.mpr ⟨i, hxi⟩)
  obtain ⟨_, ⟨a, rfl⟩, hxa, haU⟩ :=
    M.stdBallNum.shift.isTopologicalBasis_range.exists_subset_of_mem_open hxU hU
  exact ⟨a, hfin.toFinset, hxa, fun j ⟨z, hzj, hza⟩ ↦ hfin.mem_toFinset.mpr ⟨z, hzj, haU hza⟩⟩
/-- Locally finite clopen representation of `ClopenDugundjiSys X`. -/
noncomputable def ComputableMetricSpace.clopenDugundjiSysRep (M : ComputableMetricSpace X) :
    Representation (ClopenDugundjiSys X) :=
  repOfUnique (fun w D ↦ (⟨D.1.1, D.isLFInUnion M, isOpen_iUnion fun i ↦ (D.1.1 i).2.isOpen⟩ :
      LF' IsClopen M.stdBallNum.shift) ∈ lfRep2 (clopenSetRep M.stdBallNum) M.stdBallNum.shift
        M.stdBallNum.shift_exists_empty (evenSubseq w) ∧ D.1.2 ∈ M.cauchyRep.seqRep (oddSubseq w))
    (fun _ _ _ ha hb ↦ Subtype.ext (Prod.ext (congrArg Subtype.val (Part.mem_unique ha.1 hb.1))
      (Part.mem_unique ha.2 hb.2)))
    (fun D ↦ by
      obtain ⟨p, hp⟩ := (lfRep2 (clopenSetRep M.stdBallNum) M.stdBallNum.shift
        M.stdBallNum.shift_exists_empty).exists_mem
        ⟨D.1.1, D.isLFInUnion M, isOpen_iUnion fun i ↦ (D.1.1 i).2.isOpen⟩
      obtain ⟨q, hq⟩ := M.cauchyRep.seqRep.exists_mem D.1.2
      exact ⟨interleaveSeq p q, by simpa using hp, by simpa using hq⟩)
/-- Membership characterization for `M.clopenDugundjiSysRep`. -/
@[simp] theorem ComputableMetricSpace.mem_clopenDugundjiSysRep_iff {M : ComputableMetricSpace X}
    {w : ℕ → ℕ} {D : ClopenDugundjiSys X} : D ∈ M.clopenDugundjiSysRep w ↔
      (⟨D.1.1, D.isLFInUnion M, isOpen_iUnion fun i ↦ (D.1.1 i).2.isOpen⟩ :
        LF' IsClopen M.stdBallNum.shift) ∈ lfRep2 (clopenSetRep M.stdBallNum) M.stdBallNum.shift
          M.stdBallNum.shift_exists_empty (evenSubseq w) ∧
      D.1.2 ∈ M.cauchyRep.seqRep (oddSubseq w) := mem_repOfUnique_iff

/-- Clopen Dugundji system selection problem for proper nonempty closed sets. -/
noncomputable def clopenDugundjiSystemOneOp (M : ComputableMetricSpace X) :
    Problem {A : ClosedSets X // A.1.Nonempty ∧ A.1 ≠ Set.univ} (ClopenDugundjiSys X) where
  ρX := M.rangeDistRep.subtype fun A ↦ A.1.Nonempty ∧ A.1 ≠ Set.univ; ρY := M.clopenDugundjiSysRep
  toMultifunction := ⟨fun A ↦ {D | (⋃ i, (D.1.1 i).1)ᶜ = A.1.1 ∧
    Pairwise (fun i j ↦ Disjoint (D.1.1 i).1 (D.1.1 j).1)}⟩
/-- Definitional equality for `clopenDugundjiSystemOneOp`. -/
theorem clopenDugundjiSystemOneOp_def (M : ComputableMetricSpace X) :
    clopenDugundjiSystemOneOp M = ⟨M.rangeDistRep.subtype fun A ↦ A.1.Nonempty ∧ A.1 ≠ Set.univ,
      M.clopenDugundjiSysRep, ⟨fun A ↦ {D | (⋃ i, (D.1.1 i).1)ᶜ = A.1.1 ∧
        Pairwise (fun i j ↦ Disjoint (D.1.1 i).1 (D.1.1 j).1)}⟩⟩ := by rfl
/-- Input representation of `clopenDugundjiSystemOneOp`. -/
@[simp] theorem clopenDugundjiSystemOneOp_ρX (M : ComputableMetricSpace X) :
    (clopenDugundjiSystemOneOp M).ρX =
      M.rangeDistRep.subtype fun A ↦ A.1.Nonempty ∧ A.1 ≠ Set.univ := by rfl
/-- Output representation of `clopenDugundjiSystemOneOp`. -/
@[simp] theorem clopenDugundjiSystemOneOp_ρY (M : ComputableMetricSpace X) :
    (clopenDugundjiSystemOneOp M).ρY = M.clopenDugundjiSysRep := by rfl
/-- Solution membership characterization for `clopenDugundjiSystemOneOp`. -/
@[simp] theorem mem_clopenDugundjiSystemOneOp_iff {M : ComputableMetricSpace X}
    {A : {A : ClosedSets X // A.1.Nonempty ∧ A.1 ≠ Set.univ}} {D : ClopenDugundjiSys X} :
    D ∈ (clopenDugundjiSystemOneOp M).toMultifunction A ↔
      (⋃ i, (D.1.1 i).1)ᶜ = A.1.1 ∧ Pairwise (fun i j ↦ Disjoint (D.1.1 i).1 (D.1.1 j).1) := Iff.rfl

/-- Computability of pairwise disjoint clopen Dugundji systems from computable whole-space open
reduction and clopen disjoint union operators. -/
theorem isComputableProblem_clopenDugundjiSystemOneOp (M : ComputableMetricSpace X)
    (hS_dom : (openCoverShrinkOp M).dom = Set.univ) (hS : IsComputableProblem (openCoverShrinkOp M))
    (hV_dom : (clopenDisjointUnionOp M).dom = Set.univ)
    (hV : IsComputableProblem (clopenDisjointUnionOp M)) :
    IsComputableProblem (clopenDugundjiSystemOneOp M) := by
  obtain ⟨F_D, hFD_comp, hFD_real⟩ :=
    isComputableProblem_iff.mp (isComputableProblem_dugundjiSystemOneOp M)
  obtain ⟨F_S, hFS_comp, hFS_real⟩ := isComputableProblem_iff.mp hS
  obtain ⟨F_V, hFV_comp, hFV_real⟩ := isComputableProblem_iff.mp hV
  obtain ⟨G_V, hGV_comp, hGV_spec⟩ := exists_realizer_mapSeqFlat hFV_comp
  obtain ⟨L_cl, hL_comp, hL_spec⟩ := exists_realizer_disjoint_to_lfRep2 M true
  let dupY (w : ℕ → ℕ) := pairSeq fun k t ↦ unpairSeq w k.unpair.1 t
  have hdupY : IsType2Computable (fun w ↦ Part.some (dupY w)) :=
    isType2Computable_of_prefixRead (cSucc.comp (comp_npair (cU1.comp cU1) cU2))
      (comp_getD 0 c1 (comp_npair (cU1.comp (cU1.comp c2)) (cU2.comp c2))).to₂ fun _ _ ↦ by
        simp [dupY, pairSeq_apply, unpairSeq_apply]
  refine isComputableProblem_iff.mpr ⟨_, (t2_pairMap ((hL_comp.comp hGV_comp).comp
      (t2_compFn hFS_comp (t2_e (t2_e .id)))) (t2_compTotal hdupY (t2_o .id))).comp hFD_comp,
    Problem.isPartialRealizer_iff.mpr fun w_A A hwA _ ↦ ?_⟩
  rw [clopenDugundjiSystemOneOp_ρX, Representation.mem_subtype_iff] at hwA
  obtain ⟨w_D, hwD, D, hD_rep, hD_spec⟩ := Problem.isPartialRealizer_iff.mp hFD_real
    (p := w_A) (x := A) (by simpa [dugundjiSystemOneOp_ρX] using hwA)
    (Set.eq_univ_iff_forall.mp ((Problem.dom_eq _).symm.trans (dugundjiSystemOneOp_dom M)) _)
  rw [dugundjiSystemOneOp_ρY, M.mem_dugundjiSysRep_iff] at hD_rep
  obtain ⟨hD_V, _, _⟩ := mem_lfRep2_iff.mp hD_rep.1
  have hA_eq : (⋃ i, (D.1.1 i).1)ᶜ = A.1.1 := by
    simpa [dugundjiProj_val_val] using congrArg Subtype.val (mem_dugundjiSystemOneOp_iff.mp hD_spec)
  obtain ⟨w_W, hwW, W, hW_rep, hW_spec⟩ := Problem.isPartialRealizer_iff.mp hFS_real
    (p := evenSubseq (evenSubseq w_D)) (x := D.1.1)
    (by rw [openCoverShrinkOp_ρX, Representation.mem_seqRep_iff]; exact hD_V)
    (Set.eq_univ_iff_forall.mp ((Problem.dom_eq _).symm.trans hS_dom) _)
  rw [openCoverShrinkOp_ρY, Representation.mem_seqRep_iff] at hW_rep
  obtain ⟨hW_disj, hW_sub, hW_eq⟩ := mem_openCoverShrinkOp_iff.mp hW_spec
  choose qs hqs_mem Cs hCs_rep hCs_spec using fun i : ℕ ↦
    Problem.isPartialRealizer_iff.mp hFV_real (hW_rep i)
      (Set.eq_univ_iff_forall.mp ((Problem.dom_eq _).symm.trans hV_dom) (W i))
  let Wc (k : ℕ) : ClopenSets X := Cs k.unpair.1 k.unpair.2
  let yc (k : ℕ) : X := D.1.2 k.unpair.1
  let p_Wc := pairSeq fun k t ↦ unpairSeq (qs k.unpair.1) k.unpair.2 t
  have hWc_subW k : (Wc k).1 ⊆ (W k.unpair.1).1 :=
    (mem_clopenDisjointUnionOp_iff.mp (hCs_spec k.unpair.1)).2 ▸
      Set.subset_iUnion (fun j ↦ (Cs k.unpair.1 j).1) k.unpair.2
  have hWc_disj : Pairwise fun k₁ k₂ ↦ Disjoint (Wc k₁).1 (Wc k₂).1 := fun k₁ k₂ hne ↦ by
    by_cases hi : k₁.unpair.1 = k₂.unpair.1
    · have hj : k₁.unpair.2 ≠ k₂.unpair.2 := fun hj ↦ hne
        (by rw [← Nat.pair_unpair k₁, ← Nat.pair_unpair k₂, hi, hj])
      dsimp only [Wc]; rw [hi]; exact (mem_clopenDisjointUnionOp_iff.mp (hCs_spec _)).1 hj
    · exact (hW_disj hi).mono (hWc_subW k₁) (hWc_subW k₂)
  have hWc_sub k : (Wc k).1 ⊆ (D.1.1 k.unpair.1).1 := (hWc_subW k).trans (hW_sub k.unpair.1)
  have hWc_union : (⋃ k, (Wc k).1) = (⋃ i, (D.1.1 i).1) :=
    Set.Subset.antisymm (Set.iUnion_subset fun k ↦ (hWc_sub k).trans
      (Set.subset_iUnion (fun i ↦ (D.1.1 i).1) k.unpair.1)) (hW_eq ▸ Set.iUnion_subset fun i ↦
      (mem_clopenDisjointUnionOp_iff.mp (hCs_spec i)).2 ▸ Set.iUnion_subset fun j ↦ by
        simpa [Wc] using (Set.subset_iUnion (fun k ↦ (Wc k).1) (Nat.pair i j)))
  have hDug : IsDugundjiSystem 1 (⋃ k, (Wc k).1)ᶜ (fun k ↦ ⟨(Wc k).1, (Wc k).2.isOpen⟩) yc := by
    rw [hWc_union]
    refine ⟨D.2.isClosed_A, D.2.nonempty_A, one_pos, fun x hx ↦ let ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
        ⟨(Wc k).1, (Wc k).2.isOpen, hxk, (Set.finite_singleton k).subset fun j ⟨_, hzj, hzk⟩ ↦
          Set.mem_singleton_iff.mpr
            (by_contra fun hne ↦ Set.disjoint_left.mp (hWc_disj hne) hzj hzk)⟩,
      hWc_union.trans D.2.iUnion_eq_compl, fun k ↦ D.2.mem_A k.unpair.1,
      fun k x hx ↦ D.2.dist_le k.unpair.1 x (hWc_sub k hx), fun n htend ↦
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (D.2.tendsto_diam_zero (fun r ↦ (n r).unpair.1)
            (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend (fun _ ↦ bot_le)
              fun r ↦ setEDist_anti_left (hWc_sub (n r))))
          (fun _ ↦ bot_le) fun r ↦ Metric.ediam_mono (hWc_sub (n r))⟩
  have hWc_rep k : Wc k ∈ clopenSetRep M.stdBallNum (unpairSeq p_Wc k) :=
    (show unpairSeq p_Wc k = unpairSeq (qs k.unpair.1) k.unpair.2 by
      ext t; simp [p_Wc, unpairSeq_apply, pairSeq_apply]) ▸
      Representation.mem_seqRep_iff.mp (hCs_rep k.unpair.1) k.unpair.2
  have hL := (hL_spec p_Wc).2 (fun k ↦ (Wc k).1)
    (fun k ↦ by simpa using (mem_clopenSetRep_iff.mp (hWc_rep k)).1) hWc_disj
  refine ⟨interleaveSeq (L_cl p_Wc) (dupY (oddSubseq w_D)),
    Part.mem_bind_iff.mpr ⟨w_D, hwD, mem_pairMap (Part.mem_bind_iff.mpr ⟨w_W, hwW,
      Part.mem_bind_iff.mpr ⟨p_Wc, hGV_spec w_W qs hqs_mem, Part.mem_some _⟩⟩) (Part.mem_some _)⟩,
    ⟨(Wc, yc), hDug⟩, ?_, hWc_union.symm ▸ hA_eq, hWc_disj⟩
  rw [clopenDugundjiSystemOneOp_ρY, M.mem_clopenDugundjiSysRep_iff, evenSubseq_interleaveSeq,
    oddSubseq_interleaveSeq]
  exact ⟨mem_lfRep2_iff.mpr ⟨fun k ↦ by rw [(hL_spec p_Wc).1]; exact hWc_rep k, hL.1, hL.2⟩,
    Representation.mem_seqRep_iff.mpr fun k ↦ (show unpairSeq (dupY (oddSubseq w_D)) k =
      unpairSeq (oddSubseq w_D) k.unpair.1 by ext t; simp [dupY, unpairSeq_apply, pairSeq_apply]) ▸
      Representation.mem_seqRep_iff.mp hD_rep.2 k.unpair.1⟩

/-- Computability of clopen Dugundji systems from computable whole-space open reduction and a
computable clopen basis with a computably enumerable refined inclusion. -/
theorem isComputableProblem_clopenDugundjiSystemOneOp_of_basis (M : ComputableMetricSpace X)
    (hS_dom : (openCoverShrinkOp M).dom = Set.univ) (hS : IsComputableProblem (openCoverShrinkOp M))
    (b : ℕ → ClopenSets X)
    (hb_comp : IsComputableMap Representation.natRep (clopenSetRep M.stdBallNum) b)
    (sq' : ℕ → ℕ → Prop) (hsq'_ce : IsCERel sq')
    (hsq'_ref : IsRefinedInclusion (fun a ↦ (b a).1) M.stdBallNum sq') :
    IsComputableProblem (clopenDugundjiSystemOneOp M) :=
  isComputableProblem_clopenDugundjiSystemOneOp M hS_dom hS
    (clopenDisjointUnionOp_dom_eq_univ b sq' hsq'_ref)
    (isComputableProblem_clopenDisjointUnionOp M b hb_comp sq' hsq'_ce hsq'_ref)
end RemarkZddgone
/-! ### Disjoint open shrinking with emptiness indicator `V'` (Remark 5, L2238–2294) -/
section RemarkZddgtwo
variable {X : Type*} [MetricSpace X]
/-- Disjoint open shrinking operator paired with an emptiness indicator bit-stream. -/
def openDisjointShrinkEmptyOp (M : ComputableMetricSpace X) :
    Problem (ℕ → OpenSets X) ((ℕ → OpenSets X) × (ℕ → Bool)) where
  ρX := (openSetRep M.stdBallNum).seqRep
  ρY := (openSetRep M.stdBallNum).seqRep.prod Representation.cantor
  toMultifunction := ⟨fun U ↦ {Ws | Pairwise (fun k₁ k₂ ↦ Disjoint (Ws.1 k₁).1 (Ws.1 k₂).1) ∧
    (∀ i j, (Ws.1 (Nat.pair i j)).1 ⊆ (U i).1) ∧ (∀ k, (Ws.1 k).1 = ∅ ↔ Ws.2 k = false) ∧
    (⋃ k, (Ws.1 k).1) = ⋃ i, (U i).1}⟩
/-- Definitional equality for `openDisjointShrinkEmptyOp`. -/
theorem openDisjointShrinkEmptyOp_def (M : ComputableMetricSpace X) :
    openDisjointShrinkEmptyOp M = ⟨(openSetRep M.stdBallNum).seqRep,
      (openSetRep M.stdBallNum).seqRep.prod Representation.cantor,
      ⟨fun U ↦ {Ws | Pairwise (fun k₁ k₂ ↦ Disjoint (Ws.1 k₁).1 (Ws.1 k₂).1) ∧
        (∀ i j, (Ws.1 (Nat.pair i j)).1 ⊆ (U i).1) ∧ (∀ k, (Ws.1 k).1 = ∅ ↔ Ws.2 k = false) ∧
        (⋃ k, (Ws.1 k).1) = ⋃ i, (U i).1}⟩⟩ := by rfl
/-- Input representation of `openDisjointShrinkEmptyOp`. -/
@[simp] theorem openDisjointShrinkEmptyOp_ρX (M : ComputableMetricSpace X) :
    (openDisjointShrinkEmptyOp M).ρX = (openSetRep M.stdBallNum).seqRep := by rfl
/-- Output representation of `openDisjointShrinkEmptyOp`. -/
@[simp] theorem openDisjointShrinkEmptyOp_ρY (M : ComputableMetricSpace X) :
    (openDisjointShrinkEmptyOp M).ρY =
      (openSetRep M.stdBallNum).seqRep.prod Representation.cantor := by rfl
/-- Solution membership characterization for `openDisjointShrinkEmptyOp`. -/
@[simp] theorem mem_openDisjointShrinkEmptyOp_iff {M : ComputableMetricSpace X}
    {U : ℕ → OpenSets X} {Ws : (ℕ → OpenSets X) × (ℕ → Bool)} :
    Ws ∈ (openDisjointShrinkEmptyOp M).toMultifunction U ↔
      Pairwise (fun k₁ k₂ ↦ Disjoint (Ws.1 k₁).1 (Ws.1 k₂).1) ∧
      (∀ i j, (Ws.1 (Nat.pair i j)).1 ⊆ (U i).1) ∧ (∀ k, (Ws.1 k).1 = ∅ ↔ Ws.2 k = false) ∧
      (⋃ k, (Ws.1 k).1) = ⋃ i, (U i).1 := Iff.rfl
/-- Full-domain Dugundji system inverse on all nonempty closed sets including the whole space. -/
noncomputable def dugundjiSystemFullOp (M : ComputableMetricSpace X) :
    Problem {A : ClosedSets X // A.1.Nonempty} (DugundjiSys X) where
  ρX := M.rangeDistRep.subtype fun A ↦ A.1.Nonempty; ρY := M.dugundjiSysRep
  toMultifunction := ⟨fun A ↦ {D | (dugundjiProj D).1 = A.1}⟩
/-- Definitional equality for `dugundjiSystemFullOp`. -/
theorem dugundjiSystemFullOp_def (M : ComputableMetricSpace X) :
    dugundjiSystemFullOp M = ⟨M.rangeDistRep.subtype fun A ↦ A.1.Nonempty, M.dugundjiSysRep,
      ⟨fun A ↦ {D | (dugundjiProj D).1 = A.1}⟩⟩ := by rfl
/-- Input representation of `dugundjiSystemFullOp`. -/
@[simp] theorem dugundjiSystemFullOp_ρX (M : ComputableMetricSpace X) :
    (dugundjiSystemFullOp M).ρX = M.rangeDistRep.subtype fun A ↦ A.1.Nonempty := by rfl
/-- Output representation of `dugundjiSystemFullOp`. -/
@[simp] theorem dugundjiSystemFullOp_ρY (M : ComputableMetricSpace X) :
    (dugundjiSystemFullOp M).ρY = M.dugundjiSysRep := by rfl
/-- Solution membership characterization for `dugundjiSystemFullOp`. -/
@[simp] theorem mem_dugundjiSystemFullOp_iff {M : ComputableMetricSpace X}
    {A : {A : ClosedSets X // A.1.Nonempty}} {D : DugundjiSys X} :
    D ∈ (dugundjiSystemFullOp M).toMultifunction A ↔ (dugundjiProj D).1 = A.1 := Iff.rfl
/-- Totality of `dugundjiSystemFullOp` on all nonempty closed sets. -/
theorem dugundjiSystemFullOp_dom (M : ComputableMetricSpace X) :
    (dugundjiSystemFullOp M).dom = Set.univ := by
  rw [Problem.dom_eq, Set.eq_univ_iff_forall]; intro A
  by_cases hAu : A.1.1 = Set.univ
  · obtain ⟨a₀, ha₀⟩ := A.2; let W : ℕ → OpenSets X := fun _ ↦ ⟨∅, isOpen_empty⟩
    have hU : (⋃ i : ℕ, (W i).1)ᶜ = A.1.1 := by simp [W, hAu]
    exact ⟨⟨(W, fun _ ↦ a₀), ⟨hU.symm ▸ A.1.2, hU.symm ▸ A.2, one_pos, fun _ h ↦ by simp [W] at h,
      by simp [W], fun _ ↦ hU.symm ▸ ha₀, fun _ _ h ↦ False.elim h, fun _ _ ↦ by simp [W]⟩⟩,
      Subtype.ext (by simp [dugundjiProj_val_val, hU])⟩
  · obtain ⟨D, hD⟩ := (dugundjiSystemOneOp_dom M).symm ▸
      Set.mem_univ (⟨A.1, A.2, hAu⟩ : {B : ClosedSets X // B.1.Nonempty ∧ B.1 ≠ Set.univ})
    exact ⟨D, mem_dugundjiSystemOneOp_iff.mp hD⟩
private lemma exists_realizer_quarterBallSeq (M : ComputableMetricSpace X) :
    ∃ F : (ℕ → ℕ) → ℕ → ℕ, IsType2Computable (fun p ↦ Part.some (F p)) ∧
      ∀ ⦃p : ℕ → ℕ⦄ ⦃A : ClosedSets X⦄, A ∈ M.distGreaterRep p → A.1.Nonempty →
        (fun i : ℕ ↦ (⟨Metric.ball (M.denseSeq i) ((1 / 4 : ℝ) * Metric.infDist (M.denseSeq i) A.1),
          Metric.isOpen_ball⟩ : OpenSets X)) ∈ (openSetRep M.stdBallNum).seqRep (F p) := by
  obtain ⟨u, hu_comp, hu_eq⟩ := exists_utm_eta
  obtain ⟨φu, hφu_comp, hφu_mono, hu_eval⟩ := isType2Computable_iff.mp hu_comp
  let step (pref : List ℕ) (km : ℕ) : ℕ :=
    let i := km.unpair.1; let m := km.unpair.2
    let cd := listGetNat (φu (icPref 1 0 pref m.unpair.2.unpair.2 i)) m.unpair.2.unpair.1
    let qd := Denumerable.ofNat ℚ (cd - 1)
    if 1 ≤ cd ∧ (0 : ℚ) < qd ∧ posRatNum m.unpair.1 < (1 / 4 : ℚ) * qd then
      Nat.pair i m.unpair.1 + 1 else 0
  have hstep : Computable₂ step := by
    let hi : Computable fun p : List ℕ × ℕ ↦ p.2.unpair.1 := cU1.comp c2
    let hm : Computable fun p : List ℕ × ℕ ↦ p.2.unpair.2 := cU2.comp c2
    have hcd := primrec_listGetNat.to_comp.comp (hφu_comp.comp ((computable_icPref 1 0).comp
      ((c1.pair (cU22.comp hm)).pair hi))) (cU21.comp hm)
    have hqd := (Computable.ofNat ℚ).comp (cPred.comp hcd)
    exact computable₂_mk (computable_ite_bool (comp_and (comp_le (cK 1) hcd) (comp_and
      (computable_rat_lt_decide.comp ((cK (0 : ℚ)).pair hqd)) (computable_rat_lt_decide.comp
        ((computable_posRatNum.comp (cU1.comp hm)).pair
          (computable_rat_mul.comp (cK ((1 / 4 : ℚ))) hqd)))))
      (cSucc.comp (comp_npair hi (cU1.comp hm))) (cK 0))
      fun _ _ ↦ by simp [step, Bool.and_eq_true, decide_eq_true_eq]
  let F p km := step (prefixWord p km.unpair.2.unpair.2.unpair.2) km
  refine ⟨F, isType2Computable_of_prefixRead (cU22.comp cU2) hstep (fun _ _ ↦ rfl),
    fun p A hp hAne ↦ ?_⟩
  rw [M.mem_distGreaterRep_iff] at hp; rw [Representation.mem_seqRep_iff]; intro i
  rw [mem_openSetRep_iff]
  have hsd : ∃ sd ∈ evalWordMachine φu (interleaveSeq p (fun _ ↦ i)),
      setDistEReal A.1 (M.denseSeq i) ∈ erealLowerRep sd :=
    let ⟨sd, h1, h2⟩ := isRealizer_lift_iff.mp hp (M.mem_cauchyRep_const i)
    ⟨sd, by rwa [← hu_eval, hu_eq], h2⟩
  have hpw s : icPref 1 0 (prefixWord p s) s i = prefixWord (interleaveSeq p (fun _ ↦ i)) (2 * s) :=
    by simpa using icPref_prefixWord 1 0 p s i fun _ _ ↦ by omega
  ext x; simp only [Metric.mem_ball, mem_openSetOfName_iff, unpairSeq_apply]; constructor
  · intro hlt
    obtain ⟨qr, hqr_lo, hqr_hi⟩ := exists_rat_btwn (max_lt (lt_of_le_of_lt dist_nonneg hlt) hlt)
    have hqr_pos : (0 : ℚ) < qr := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hqr_lo
    obtain ⟨qd, hqd_lo, hqd_hi⟩ := exists_rat_btwn
      (show 4 * (qr : ℝ) < Metric.infDist (M.denseSeq i) A.1 by linarith)
    obtain ⟨sd, hsd_ev, hsd_r⟩ := hsd; rw [setDistEReal_of_nonempty hAne] at hsd_r
    obtain ⟨ld, hld_ge, hld_eq⟩ := (mem_erealLowerRep_iff.mp hsd_r (encodeRat qd)).mp
      (by rw [ofNat_encodeRat]; exact EReal.coe_lt_coe_iff.mpr hqd_hi)
    obtain ⟨N, hN⟩ := (hφu_mono.mem_evalWordMachine_iff_exists_getElem?.mp hsd_ev) ld
    let j := posRatCode qr; let s := (N + 1) / 2; let m := Nat.pair j (Nat.pair ld s)
    have hget : listGetNat (φu (icPref 1 0 (prefixWord p s) s i)) ld = sd ld := by
      rw [hpw, listGetNat_apply,
        hφu_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (by omega)) hN]; rfl
    have hfm : F p (Nat.pair i m) = Nat.pair i j + 1 := by
      dsimp only [F, step]; simp only [m, Nat.unpair_pair, hget, hld_eq, ofNat_encodeRat, j,
        posRatNum_posRatCode hqr_pos]
      have : (0 : ℝ) < (qr : ℝ) := Rat.cast_pos.mpr hqr_pos
      have hqd_pos : (0 : ℚ) < qd := by exact_mod_cast (by linarith : (0 : ℝ) < (qd : ℝ))
      have hqr_lt : qr < (1 / 4 : ℚ) * qd := by
        exact_mod_cast (show ((qr : ℚ) : ℝ) < (((1 / 4 : ℚ) * qd : ℚ) : ℝ) by push_cast; linarith)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hld_ge, hqd_pos, hqr_lt⟩ h]
    exact ⟨m, by rw [hfm]; omega, by
      simpa only [hfm, Nat.add_sub_cancel, M.stdBallNum_apply, Nat.unpair_pair, j,
        posRatNum_posRatCode hqr_pos, Metric.mem_ball] using lt_of_le_of_lt (le_max_right _ _)
          hqr_lo⟩
  · rintro ⟨m, hm_ge, hxm⟩; dsimp only [F, step] at hm_ge hxm
    simp only [Nat.unpair_pair] at hm_ge hxm
    split_ifs at hm_ge hxm with hok
    · rw [Nat.add_sub_cancel, M.stdBallNum_apply, Nat.unpair_pair, Metric.mem_ball] at hxm
      obtain ⟨sd, hsd_ev, hsd_r⟩ := hsd
      rw [hpw, listGetNat_eq_of_mem_evalWordMachine hφu_mono hsd_ev hok.1] at hok
      have hqd_lt := (mem_erealLowerRep_iff.mp hsd_r (sd m.unpair.2.unpair.1 - 1)).mpr
        ⟨m.unpair.2.unpair.1, hok.1, rfl⟩
      rw [setDistEReal_of_nonempty hAne, EReal.coe_lt_coe_iff] at hqd_lt
      have hrat : ((posRatNum m.unpair.1 : ℚ) : ℝ) <
          (((1 / 4 : ℚ) * Denumerable.ofNat ℚ (sd m.unpair.2.unpair.1 - 1) : ℚ) : ℝ) := by
        exact_mod_cast hok.2.2
      push_cast at hrat; linarith
    · omega
private def condIdxBound (k c : ℕ) : ℕ := max (c + 1) (max (2 * k + 2) (4 * (2 * c + 1) ^ 2 + 8))
private def condIdxOk (φu : List ℕ → List ℕ) (μ : ℕ → ℕ → ℚ) (pref : List ℕ) (i c : ℕ) : Bool :=
  let m := c.unpair.2.unpair.2.unpair.1
  let cd := listGetNat (φu (icPref 4 2 pref c.unpair.2.unpair.2.unpair.2 i)) c.unpair.2.unpair.1
  let q_d := Denumerable.ofNat ℚ cd.pred
  decide (1 ≤ cd) && decide ((0 : ℚ) < q_d) &&
    decide (μ (Nat.pair i (pref.getD (4 * Nat.pair c.unpair.1 m) 0).pred) m + 2 * (2 : ℚ)⁻¹ ^ m <
      (5 / 4 : ℚ) * q_d)
private def condIdxPred (φu : List ℕ → List ℕ) (μ : ℕ → ℕ → ℚ) (pk : List ℕ × ℕ) (c : ℕ) : Bool :=
  decide (condIdxBound pk.2 c ≤ pk.1.length) && condIdxOk φu μ pk.1 pk.2.unpair.1 c
private def condIdxStep (φu : List ℕ → List ℕ) (μ : ℕ → ℕ → ℚ) (pref : List ℕ) (k : ℕ) : Option ℕ :=
  if decide (2 * k + 1 < pref.length) then if pref.getD (2 * k + 1) 0 = 0 then some 0
    else (firstHit (condIdxPred φu μ) (pref, k) pref.length).map fun c ↦ c.unpair.1
  else none
private lemma exists_realizer_pickCondInSet (M : ComputableMetricSpace X) :
    ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧
      ∀ ⦃w_A s : ℕ → ℕ⦄ ⦃A : ClosedSets X⦄, A ∈ M.rangeDistRep w_A → A.1.Nonempty →
        (∀ k : ℕ, s k ≠ 0 → M.denseSeq k.unpair.1 ∉ A.1) →
        ∃ w_y ∈ F (interleaveSeq w_A s), ∃ y : ℕ → X, y ∈ M.cauchyRep.seqRep w_y ∧
          ∀ k : ℕ, y k ∈ A.1 ∧ (s k ≠ 0 → dist (M.denseSeq k.unpair.1) (y k) <
            (5 / 4 : ℝ) * Metric.infDist (M.denseSeq k.unpair.1) A.1) := by
  obtain ⟨u, hu_comp, hu_eq⟩ := exists_utm_eta
  obtain ⟨φu, hφu_comp, hφu_mono, hu_eval⟩ := isType2Computable_iff.mp hu_comp
  obtain ⟨μ, hμ_comp, hμ_approx⟩ := isComputableMap_nat_cauchyRepReal_iff.mp
    (M.computable_dist.comp_total isComputableMap_natRep_unpair)
  have hunp {k c N : ℕ} (hN : condIdxBound k c ≤ N) : 2 * k + 1 < N ∧
      4 * c.unpair.2.unpair.2.unpair.2 + 3 ≤ N ∧
      4 * Nat.pair c.unpair.1 c.unpair.2.unpair.2.unpair.1 < N := by
    have := Nat.unpair_left_le c
    have := (Nat.unpair_left_le _).trans ((Nat.unpair_right_le _).trans (Nat.unpair_right_le c))
    have := (Nat.unpair_right_le _).trans ((Nat.unpair_right_le _).trans (Nat.unpair_right_le c))
    have := (natPair_lt_add_sq c.unpair.1 c.unpair.2.unpair.2.unpair.1).trans_le
      (Nat.pow_le_pow_left
        (show c.unpair.1 + c.unpair.2.unpair.2.unpair.1 + 1 ≤ 2 * c + 1 by omega) 2)
    have : c.unpair.2.unpair.2.unpair.2 ≤ (2 * c + 1) ^ 2 := by nlinarith
    dsimp only [condIdxBound] at hN; omega
  have hmono {k a b : ℕ} (h : a ≤ b) : condIdxBound k a ≤ condIdxBound k b :=
    max_le_max (Nat.add_le_add_right h 1) (max_le_max le_rfl (by
      have := Nat.pow_le_pow_left (show 2 * a + 1 ≤ 2 * b + 1 by omega) 2; omega))
  have hstep_c : Computable₂ (condIdxStep φu μ) := by
    let hp : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1.1 := c1.comp c1
    let hi : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1.2 := c2.comp c1
    let hm : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.2.unpair.2.unpair.2.unpair.1 :=
      computable_unpair221.comp c2
    have hcd := primrec_listGetNat.to_comp.comp (hφu_comp.comp ((computable_icPref 4 2).comp
      ((hp.pair (computable_unpair222.comp c2)).pair hi))) (cU21.comp c2)
    have hqd := (Computable.ofNat ℚ).comp (cPred.comp hcd)
    have hcjm := cPred.comp (comp_getD 0 hp (comp_mul (cK 4) (comp_npair (cU1.comp c2) hm)))
    have hok : Computable fun p : (List ℕ × ℕ) × ℕ ↦ condIdxOk φu μ p.1.1 p.1.2 p.2 := (comp_and
      (comp_and (comp_le (cK 1) hcd) (computable_rat_lt_decide.comp ((cK (0 : ℚ)).pair hqd)))
      (computable_rat_lt_decide.comp ((computable_rat_add.comp (hμ_comp.comp (comp_npair hi hcjm)
        hm) (computable_rat_mul.comp (cK (2 : ℚ)) (computable_rat_pow.comp (cK ((2 : ℚ)⁻¹))
        hm))).pair (computable_rat_mul.comp (cK ((5 / 4 : ℚ))) hqd)))).of_eq fun _ ↦ rfl
    have hlin := comp_add (comp_mul (cK 2) (c2 : Computable fun p : ℕ × ℕ ↦ p.2)) (cK 1)
    have hbnd : Computable₂ condIdxBound := (Primrec.nat_max.to_comp.comp (cSucc.comp c2)
      (Primrec.nat_max.to_comp.comp (comp_add (comp_mul (cK 2) c1) (cK 2))
        (comp_add (comp_mul (cK 4) (comp_mul hlin hlin)) (cK 8)))).to₂.of_eq fun _ ↦ by
          simp [condIdxBound, sq]
    have hpred : Computable₂ (condIdxPred φu μ) := (comp_and (comp_le (hbnd.comp (c2.comp c1) c2)
      (Computable.list_length.comp hp)) (hok.comp ((hp.pair (cU1.comp (c2.comp c1))).pair c2))).to₂
    have hlen := Computable.list_length.comp (c1 : Computable fun p : List ℕ × ℕ ↦ p.1)
    have h2k1 := comp_add (comp_mul (cK 2) (c2 : Computable fun p : List ℕ × ℕ ↦ p.2)) (cK 1)
    exact (computable_ite_bool (comp_lt h2k1 hlen) (computable_ite_bool
      (comp_eq (comp_getD 0 c1 h2k1) (cK 0)) (cK (some 0)) (Computable.option_map
      (computable_firstHit hpred hlen) (cU1.comp c2).to₂)) (cK none)).to₂.of_eq fun _ ↦ by
        simp [condIdxStep]
  have hcons : IsPrefixConsistent (condIdxStep φu μ) := isPrefixConsistent_iff.mpr fun u v huv k b
      hb ↦ by
    have heq {c : ℕ} (hlen : condIdxBound k c ≤ u.length) :
        condIdxOk φu μ v k.unpair.1 c = condIdxOk φu μ u k.unpair.1 c := by
      obtain ⟨_, hs, hcjm⟩ := hunp hlen; dsimp only [condIdxOk]
      rw [getD_prefixWord_of_lt_le huv hcjm, icPref_eq_of_prefix huv fun _ _ ↦ by omega]
    dsimp only [condIdxStep] at hb ⊢; cases hsk : decide (2 * k + 1 < u.length)
    · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hb; cases hb
    · simp only [hsk, ↓reduceIte] at hb; have hsk' := of_decide_eq_true hsk
      rw [decide_eq_true (lt_of_lt_of_le hsk' huv.length_le), ite_eq_left rfl,
        getD_prefixWord_of_lt_le huv hsk']
      by_cases hs0 : u.getD (2 * k + 1) 0 = 0
      · simp only [hs0, ↓reduceIte] at hb ⊢; exact hb
      · simp only [hs0, ↓reduceIte] at hb ⊢; obtain ⟨c, hfh, rfl⟩ := Option.map_eq_some_iff.mp hb
        have hpu := (((firstHit_spec (condIdxPred φu μ) (u, k) u.length).2 c).mp hfh).2.1
        simp only [condIdxPred, Bool.and_eq_true, decide_eq_true_eq] at hpu
        rw [firstHit_eq_some_of_agree hfh huv.length_le fun c' hc' ↦ by
          have hnc := (hmono (k := k) hc').trans hpu.1
          simp only [condIdxPred, decide_eq_true hnc, decide_eq_true (hnc.trans huv.length_le),
            Bool.true_and, heq hnc], Option.map_some]
  let extr (z : ℕ → ℕ) := pairSeq fun k r ↦ (z (8 * Nat.pair (z (2 * k + 1)) r)).pred
  have hextr : IsType2Computable (fun z ↦ Part.some (extr z)) :=
    isType2Computable_of_twoStageRead (comp_add (comp_mul (cK 2) cU1) (cK 1))
      (comp_add (comp_mul (cK 8) (comp_npair c1 (cU2.comp c2))) (cK 1)).to₂
      (cPred.comp (comp_getD 0 c1 (comp_mul (cK 8) (comp_npair (comp_getD 0 c1
        (comp_add (comp_mul (cK 2) (cU1.comp c2)) (cK 1))) (cU2.comp c2))))).to₂ fun z m ↦ by
      simp only [extr, pairSeq_apply]
      rw [getD_prefixWord z (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) 0,
        getD_prefixWord z (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) 0]
  refine ⟨_, t2_bind_withInput (IsType2Computable.of_step hstep_c hcons
    (fun _ _ ↦ hcons.mem_evalWordMachine_wordMachineOfStep_iff)) hextr,
    fun w_A s A hA hAne hs_nA ↦ ?_⟩
  let w := interleaveSeq w_A s; let cjm (j m : ℕ) := (unpairSeq (evenSubseq w_A) j m).pred
  obtain ⟨hAr, hAd⟩ := M.mem_rangeDistRep_iff.mp hA
  rw [M.mem_rangeRep_iff, M.isRangeName_def] at hAr; rw [M.mem_distGreaterRep_iff] at hAd
  rcases hAr.2 with ⟨hAe, _⟩ | ⟨_, hR_all, hR_dense⟩
  · exact False.elim (Set.not_nonempty_empty (hAe ▸ hAne))
  have hs_idx k : w (2 * k + 1) = s k := by simp [w, ← pairStream_eq_interleaveSeq]
  have hwA_r idx : w (4 * idx) = evenSubseq w_A idx := by
    simp [w, evenSubseq_apply, ← pairStream_eq_interleaveSeq, show 4 * idx = 2 * (2 * idx) by omega]
  have hwA_d k : w (4 * k + 2) = oddSubseq w_A k := by
    simp [w, oddSubseq_apply, ← pairStream_eq_interleaveSeq,
      show 4 * k + 2 = 2 * (2 * k + 1) by omega]
  have herr a j m (y : X) (hy : y ∈ M.cauchyRep (decStream (unpairSeq (evenSubseq w_A) j))) :
      |dist (M.denseSeq a) y - (μ (Nat.pair a (cjm j m)) m : ℝ)| ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
    have h1 := M.dist_denseSeq_le_of_mem_cauchyRep hy m
    rw [decStream_apply, ← Nat.pred_eq_sub_one] at h1
    have h2 := abs_le.mp (show |dist (M.denseSeq a) (M.denseSeq (cjm j m)) -
        (μ (Nat.pair a (cjm j m)) m : ℝ)| ≤ (2 : ℝ) ^ (-(m : ℤ)) by
      simpa [cjm, Nat.unpair_pair] using hμ_approx (Nat.pair a (cjm j m)) m)
    have := dist_triangle (M.denseSeq a) y (M.denseSeq (cjm j m))
    have := dist_triangle (M.denseSeq a) (M.denseSeq (cjm j m)) y; rw [dist_comm y _] at *
    exact abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
  let okInf (i c : ℕ) : Prop :=
    let m := c.unpair.2.unpair.2.unpair.1
    let cd := listGetNat (φu (prefixWord (interleaveSeq (oddSubseq w_A) (fun _ ↦ i))
      (2 * c.unpair.2.unpair.2.unpair.2))) c.unpair.2.unpair.1
    1 ≤ cd ∧ (0 : ℚ) < Denumerable.ofNat ℚ cd.pred ∧
      μ (Nat.pair i (cjm c.unpair.1 m)) m + 2 * (2 : ℚ)⁻¹ ^ m <
        (5 / 4 : ℚ) * Denumerable.ofNat ℚ cd.pred
  have hokInf_iff k c N (hN : condIdxBound k c ≤ N) :
      condIdxOk φu μ (prefixWord w N) k.unpair.1 c = true ↔ okInf k.unpair.1 c := by
    obtain ⟨_, hs, hcjm⟩ := hunp hN; dsimp only [condIdxOk, okInf, cjm]
    rw [getD_prefixWord w hcjm 0, show icPref 4 2 (prefixWord w N) _ _ =
      prefixWord (interleaveSeq (oddSubseq w_A) (fun _ ↦ k.unpair.1)) _ by
      simpa only [hwA_d] using icPref_prefixWord 4 2 w _ _ fun t ht ↦ by omega, hwA_r,
      unpairSeq_apply]; simp [and_assoc]
  have hsd_get a : ∃ sd ∈ evalWordMachine φu (interleaveSeq (oddSubseq w_A) (fun _ ↦ a)),
      setDistEReal A.1 (M.denseSeq a) ∈ erealLowerRep sd :=
    let ⟨sd, h1, h2⟩ := isRealizer_lift_iff.mp hAd (M.mem_cauchyRep_const a)
    ⟨sd, by rwa [← hu_eval, hu_eq], h2⟩
  have hex_c k (hsk : s k ≠ 0) : ∃ c : ℕ, okInf k.unpair.1 c := by
    set a := k.unpair.1; have ha_pos := (A.2.notMem_iff_infDist_pos hAne).mp (hs_nA k hsk)
    obtain ⟨z, hzA, hdz⟩ := (Metric.infDist_lt_iff hAne).mp
      (lt_mul_of_one_lt_left ha_pos (by norm_num : (1 : ℝ) < 5 / 4))
    obtain ⟨j, yj, _, hyj_rep, hyj_ball⟩ := hR_dense z hzA (Metric.ball z (((5 / 4 : ℝ) *
      Metric.infDist (M.denseSeq a) A.1 - dist (M.denseSeq a) z) / 2)) Metric.isOpen_ball
      (Metric.mem_ball_self (by positivity))
    rw [Metric.mem_ball, dist_comm] at hyj_ball; have := dist_triangle (M.denseSeq a) z yj
    have hlt_dy : dist (M.denseSeq a) yj / (5 / 4 : ℝ) < Metric.infDist (M.denseSeq a) A.1 :=
      (div_lt_iff₀ (by norm_num : (0 : ℝ) < 5 / 4)).mpr (by linarith)
    obtain ⟨q_d, hqd_lo, hqd_hi⟩ := exists_rat_btwn (max_lt hlt_dy ha_pos)
    have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 5 / 4)).mp
      (lt_of_le_of_lt (le_max_left _ _) hqd_lo)
    obtain ⟨sd, hsd_ev, hsd_r⟩ := hsd_get a
    obtain ⟨l, hl_ge, hl_eq⟩ := (mem_erealLowerRep_iff.mp
      (by rwa [setDistEReal_of_nonempty hAne] at hsd_r) (encodeRat q_d)).mp
      (by rw [ofNat_encodeRat]; exact EReal.coe_lt_coe_iff.mpr hqd_hi)
    obtain ⟨N, hN⟩ := (hφu_mono.mem_evalWordMachine_iff_exists_getElem?.mp hsd_ev) l
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) <
      ((5 / 4 : ℝ) * q_d - dist (M.denseSeq a) yj) / 4 by linarith) (show (2 : ℝ)⁻¹ < 1 by norm_num)
    refine ⟨Nat.pair j (Nat.pair l (Nat.pair m ((N + 1) / 2))), ?_⟩; dsimp only [okInf]
    have hget : listGetNat (φu (prefixWord (interleaveSeq (oddSubseq w_A) (fun _ ↦ a))
        (2 * ((N + 1) / 2)))) l = sd l := by
      rw [listGetNat_apply, hφu_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (by omega)) hN]
      rfl
    simp only [Nat.unpair_pair]; rw [hget, Nat.pred_eq_sub_one, hl_eq, ofNat_encodeRat]
    refine ⟨hl_ge, by exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hqd_lo, ?_⟩
    obtain ⟨_, zj, _, hzj_rep⟩ := hR_all j
    have h_e := (abs_le.mp (herr a j m yj ((Part.mem_unique hyj_rep hzj_rep) ▸ hzj_rep))).1
    rw [zpow_neg, zpow_natCast, ← inv_pow] at h_e
    exact_mod_cast (show ((μ (Nat.pair a (cjm j m)) m + 2 * (2 : ℚ)⁻¹ ^ m : ℚ) : ℝ) <
      (((5 / 4 : ℚ) * q_d : ℚ) : ℝ) by push_cast; linarith)
  classical
  let jStar k := if h : s k = 0 then 0 else (Nat.find (hex_c k h)).unpair.1
  have hjStar_mem : jStar ∈ evalWordMachine (wordMachineOfStep (condIdxStep φu μ)) w := by
    rw [hcons.mem_evalWordMachine_wordMachineOfStep_iff]; intro k
    by_cases hsk : s k = 0
    · refine ⟨2 * k + 2, ?_⟩; dsimp only [condIdxStep]
      rw [decide_eq_true (by rw [length_prefixWord]; omega), ite_eq_left rfl,
        getD_prefixWord w (by omega) 0, hs_idx k, ite_eq_left_iff.mpr fun h ↦ absurd hsk h]
      simp [jStar, hsk]
    · let cStar := Nat.find (hex_c k hsk); let N := condIdxBound k cStar
      have h1 : 2 * k + 1 < (prefixWord w N).length := by
        rw [length_prefixWord]; exact (hunp le_rfl).1
      have hfh := ((firstHit_spec (condIdxPred φu μ) (prefixWord w N, k)
          (prefixWord w N).length).2 cStar).mpr
        ⟨by rw [length_prefixWord]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
          by simp only [condIdxPred, Bool.and_eq_true, decide_eq_true_eq, length_prefixWord]
             exact ⟨le_rfl, (hokInf_iff k cStar N le_rfl).mpr (Nat.find_spec (hex_c k hsk))⟩,
          fun c hc ↦ by
            simp only [condIdxPred, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le,
              length_prefixWord]
            exact Or.inr (Bool.eq_false_iff.mpr fun hok ↦ Nat.find_min (hex_c k hsk) hc
              ((hokInf_iff k c N (hmono hc.le)).mp hok))⟩
      refine ⟨N, ?_⟩; dsimp only [condIdxStep]
      rw [decide_eq_true h1, ite_eq_left rfl, getD_prefixWord w (by rwa [length_prefixWord] at h1)
        0, hs_idx k, ite_eq_right_iff.mpr fun h ↦ absurd h hsk, hfh, Option.map_some]
      simp [jStar, hsk, cStar]
  let w_y := extr (interleaveSeq w jStar); let y k := (hR_all (jStar k)).2.choose
  have hwy_eq k r : unpairSeq w_y k r = cjm (jStar k) r := by
    simp only [w_y, extr, unpairSeq_apply, pairSeq_apply, Nat.unpair_pair,
      ← pairStream_eq_interleaveSeq, pairStream_two_mul_add_one]
    rw [show 8 * Nat.pair (jStar k) r = 2 * (4 * Nat.pair (jStar k) r) by omega,
      pairStream_two_mul, hwA_r]; rfl
  refine ⟨w_y, Part.mem_bind_iff.mpr ⟨jStar, hjStar_mem, Part.mem_some _⟩, y,
    Representation.mem_seqRep_iff.mpr fun k ↦ (show decStream (unpairSeq (evenSubseq w_A) (jStar k))
      = unpairSeq w_y k by ext r; rw [hwy_eq]; simp [decStream_apply, cjm, Nat.pred_eq_sub_one]) ▸
      (hR_all (jStar k)).2.choose_spec.2,
    fun k ↦ ⟨(hR_all (jStar k)).2.choose_spec.1, fun hsk ↦ ?_⟩⟩
  have hj_eq : jStar k = (Nat.find (hex_c k hsk)).unpair.1 := dite_eq_right hsk
  set cStar := Nat.find (hex_c k hsk); have hok := Nat.find_spec (hex_c k hsk)
  dsimp only [okInf] at hok
  set l := cStar.unpair.2.unpair.1; set m := cStar.unpair.2.unpair.2.unpair.1; set a := k.unpair.1
  obtain ⟨sd, hsd_ev, hsd_r⟩ := hsd_get a
  rw [listGetNat_eq_of_mem_evalWordMachine hφu_mono hsd_ev hok.1] at hok
  have hqd_lt := (mem_erealLowerRep_iff.mp hsd_r (sd l).pred).mpr
    ⟨l, hok.1, Nat.pred_eq_sub_one.symm⟩
  rw [setDistEReal_of_nonempty hAne, EReal.coe_lt_coe_iff] at hqd_lt
  have h_e := (abs_le.mp (herr a (jStar k) m (y k) (hR_all (jStar k)).2.choose_spec.2)).2
  have hrat : ((μ (Nat.pair a (cjm (jStar k) m)) m + 2 * (2 : ℚ)⁻¹ ^ m : ℚ) : ℝ) <
      (((5 / 4 : ℚ) * Denumerable.ofNat ℚ (sd l).pred : ℚ) : ℝ) := by
    rw [hj_eq]; exact_mod_cast hok.2.2
  push_cast at hrat; rw [inv_pow, ← zpow_natCast, ← zpow_neg] at hrat
  change dist (M.denseSeq a) (y k) < (5 / 4 : ℝ) * Metric.infDist (M.denseSeq a) A.1; linarith

/-- Computability of Dugundji systems on all nonempty closed sets (including the whole space) from
a total computable disjoint open shrinking operator with emptiness indicator. -/
theorem isComputableProblem_dugundjiSystemFullOp_of_shrinkEmpty (M : ComputableMetricSpace X)
    (hV'_dom : (openDisjointShrinkEmptyOp M).dom = Set.univ)
    (hV' : IsComputableProblem (openDisjointShrinkEmptyOp M)) :
    IsComputableProblem (dugundjiSystemFullOp M) := by
  obtain ⟨F_U, hFU_comp, hFU_spec⟩ := exists_realizer_quarterBallSeq M
  obtain ⟨F_V', hFV'_comp, hFV'_real⟩ := isComputableProblem_iff.mp hV'
  obtain ⟨L_op, hL_comp, hL_spec⟩ := exists_realizer_disjoint_to_lfRep2 M false
  obtain ⟨F_y, hFy_comp, hFy_spec⟩ := exists_realizer_pickCondInSet M
  refine isComputableProblem_iff.mpr ⟨_, t2_bind_withInput
      (t2_compFn hFV'_comp (t2_compTotal hFU_comp (t2_o .id)))
      (t2_pairMap (t2_compTotal hL_comp (t2_e (t2_o .id)))
        (t2_compFn hFy_comp (isType2Computable_interleave (t2_e .id) (t2_o (t2_o .id))))),
    Problem.isPartialRealizer_iff.mpr fun w_A A hwA _ ↦ ?_⟩
  rw [dugundjiSystemFullOp_ρX, Representation.mem_subtype_iff] at hwA
  let U (i : ℕ) : OpenSets X :=
    ⟨Metric.ball (M.denseSeq i) ((1 / 4 : ℝ) * Metric.infDist (M.denseSeq i) A.1.1),
      Metric.isOpen_ball⟩
  obtain ⟨w_V', hwV', ⟨W, s⟩, hWs_rep, hWs_spec⟩ := Problem.isPartialRealizer_iff.mp hFV'_real
    (p := F_U (oddSubseq w_A)) (x := U)
    (by rw [openDisjointShrinkEmptyOp_ρX]; exact hFU_spec (M.mem_rangeDistRep_iff.mp hwA).2 A.2)
    (Set.eq_univ_iff_forall.mp ((Problem.dom_eq _).symm.trans hV'_dom) _)
  rw [openDisjointShrinkEmptyOp_ρY, Representation.mem_prod_iff] at hWs_rep
  obtain ⟨hW_rep, hs_rep⟩ := hWs_rep; dsimp only at hW_rep hs_rep
  obtain ⟨hs_le1, hs_eq⟩ := Representation.mem_cantor_iff.mp hs_rep
  obtain ⟨hW_disj, hW_sub, hW_emp, hW_union⟩ := mem_openDisjointShrinkEmptyOp_iff.mp hWs_spec
  dsimp only at hW_disj hW_sub hW_emp hW_union
  have hU_union : (⋃ i, (U i).1) = A.1.1ᶜ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_compl_iff, U, Metric.mem_ball]; constructor
    · rintro ⟨i, hxi⟩ hxA; have h1 := Metric.infDist_le_dist_of_mem (x := M.denseSeq i) hxA
      rw [dist_comm] at h1; linarith [Metric.infDist_nonneg (x := M.denseSeq i) (s := A.1.1)]
    · intro hxA; have hd_pos := (A.1.2.notMem_iff_infDist_pos A.2).mp hxA
      obtain ⟨_, ⟨i, rfl⟩, hxi⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq x)
        ((1 / 5 : ℝ) * Metric.infDist x A.1.1) (by positivity)
      have htri := Metric.infDist_le_infDist_add_dist (x := x) (y := M.denseSeq i) (s := A.1.1)
      exact ⟨i, by linarith⟩
  have hs_nA k (hsk : oddSubseq w_V' k ≠ 0) : M.denseSeq k.unpair.1 ∉ A.1.1 := fun hxA ↦ by
    have hs1 : s k = true := by rw [hs_eq]; exact decide_eq_true (by have := hs_le1 k; omega)
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr fun he ↦
      Bool.false_ne_true (((hW_emp k).mp he).symm.trans hs1)
    have hzU := hW_sub k.unpair.1 k.unpair.2 (by rwa [Nat.pair_unpair])
    dsimp only [U] at hzU; rwa [Metric.infDist_zero_of_mem hxA, mul_zero, Metric.ball_zero] at hzU
  obtain ⟨w_y, hwy_mem, y, hy_rep, hy_spec⟩ := hFy_spec hwA A.2 hs_nA
  have hW_compl : (⋃ k, (W k).1)ᶜ = A.1.1 := by rw [hW_union, hU_union, compl_compl]
  have hDug : IsDugundjiSystem 1 (⋃ k, (W k).1)ᶜ W y := by
    rw [hW_compl]
    refine ⟨A.1.2, A.2, one_pos, fun x hx ↦ let ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
        ⟨(W k).1, (W k).2, hxk, (Set.finite_singleton k).subset fun j ⟨_, hzj, hzk⟩ ↦
          Set.mem_singleton_iff.mpr
            (by_contra fun hne ↦ Set.disjoint_left.mp (hW_disj hne) hzj hzk)⟩,
      hW_union.trans hU_union, fun k ↦ (hy_spec k).1, fun k x hxk ↦ ?_, fun n htend ↦ ?_⟩
    · have hsk : oddSubseq w_V' k ≠ 0 := fun h0 ↦ (Set.nonempty_iff_ne_empty.mp ⟨x, hxk⟩)
        ((hW_emp k).mpr (by rw [hs_eq]; dsimp only; rw [h0]; rfl))
      have hb := eq_dugundji_bound (hW_sub k.unpair.1 k.unpair.2 (by rwa [Nat.pair_unpair]))
        ((hy_spec k).2 hsk).le
      linarith [hb.1, hb.2]
    · have hle r : Metric.ediam (W (n r)).1 ≤
          ENNReal.ofReal (2 / 3) * setEDist (W (n r)).1 A.1.1 := by
        let i := (n r).unpair.1
        have hsub : (W (n r)).1 ⊆ Metric.ball (M.denseSeq i)
            ((1 / 4 : ℝ) * Metric.infDist (M.denseSeq i) A.1.1) :=
          fun p hp ↦ hW_sub i (n r).unpair.2 (by rwa [Nat.pair_unpair])
        refine (Metric.ediam_le_of_forall_dist_le fun u hu v hv ↦ by
          have := Metric.mem_ball.mp (hsub hu); have := Metric.mem_ball.mp (hsub hv)
          have := dist_triangle u (M.denseSeq i) v; rw [dist_comm (M.denseSeq i) v] at *; linarith
          : Metric.ediam (W (n r)).1 ≤ ENNReal.ofReal ((1 / 2 : ℝ) *
              Metric.infDist (M.denseSeq i) A.1.1)).trans ?_
        rw [show (1 / 2 : ℝ) * Metric.infDist (M.denseSeq i) A.1.1 =
            (2 / 3 : ℝ) * ((3 / 4 : ℝ) * Metric.infDist (M.denseSeq i) A.1.1) by ring,
          ENNReal.ofReal_mul (by norm_num)]
        refine mul_le_mul' le_rfl (le_setEDist fun p hp ↦ ?_)
        have := Metric.mem_ball.mp (hsub hp)
        have htri := Metric.infDist_le_infDist_add_dist (x := M.denseSeq i) (y := p) (s := A.1.1)
        rw [dist_comm (M.denseSeq i) p] at htri
        rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top A.2)]
        exact ENNReal.ofReal_le_ofReal (by change _ ≤ Metric.infDist p A.1.1; linarith)
      have htm := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 / 3)) htend
        (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at htm
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htm (fun _ ↦ bot_le) hle
  have hL := (hL_spec (evenSubseq w_V')).2 (fun k ↦ (W k).1)
    (fun k ↦ by simpa using mem_openSetRep_iff.mp (Representation.mem_seqRep_iff.mp hW_rep k))
    hW_disj
  refine ⟨interleaveSeq (L_op (evenSubseq w_V')) w_y, Part.mem_bind_iff.mpr ⟨w_V', hwV', by
      simpa only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq] using
        mem_pairMap (Part.mem_some _) hwy_mem⟩, ⟨(W, y), hDug⟩, ?_,
    Subtype.ext (by simp [dugundjiProj_val_val, hW_compl])⟩
  rw [dugundjiSystemFullOp_ρY, M.mem_dugundjiSysRep_iff, evenSubseq_interleaveSeq,
    oddSubseq_interleaveSeq]
  exact ⟨mem_lfRep2_iff.mpr ⟨fun k ↦ by
    rw [(hL_spec (evenSubseq w_V')).1]; exact Representation.mem_seqRep_iff.mp hW_rep k,
    hL.1, hL.2⟩, hy_rep⟩
end RemarkZddgtwo
/-! ### Effective Covering Property Remark -/
section EffectiveCovering
/-- The effective covering index set of finite clopen coverings for a clopen basis numbering. -/
def effectiveCoveringSet {X : Type*} [TopologicalSpace X] (b : ℕ → ClopenSets X) : Set ℕ :=
  {n : ℕ | (b n.unpair.1).1 ⊆ ⋃ a ∈ (Encodable.decode n.unpair.2 : Option (List ℕ)).getD [],
    (b a).1}
/-- Definitional equality for `effectiveCoveringSet`. -/
theorem effectiveCoveringSet_def {X : Type*} [TopologicalSpace X] (b : ℕ → ClopenSets X) :
    effectiveCoveringSet b = {n : ℕ | (b n.unpair.1).1 ⊆
      ⋃ a ∈ (Encodable.decode n.unpair.2 : Option (List ℕ)).getD [], (b a).1} := by rfl
/-- Membership characterization for `effectiveCoveringSet`. -/
@[simp] theorem mem_effectiveCoveringSet_iff {X : Type*} [TopologicalSpace X]
    {b : ℕ → ClopenSets X} {a : ℕ} {w : List ℕ} :
    Nat.pair a (Encodable.encode w) ∈ effectiveCoveringSet b ↔ (b a).1 ⊆ ⋃ c ∈ w, (b c).1 := by
  simp [effectiveCoveringSet]
/-- If `effectiveCoveringSet b` is computably enumerable, then emptiness of `b a` is c.e. -/
theorem rePred_empty_of_effectiveCovering {X : Type*} [TopologicalSpace X]
    {b : ℕ → ClopenSets X} (hH : REPred (· ∈ effectiveCoveringSet b)) :
    REPred fun a : ℕ ↦ (b a).1 = ∅ :=
  (Partrec.comp hH (comp_npair Computable.id (cK (Encodable.encode ([] : List ℕ))))).of_eq fun _ ↦
    Part.ext fun _ ↦ by
      simp only [Part.mem_assert_iff, Part.mem_some_iff, id_eq, mem_effectiveCoveringSet_iff,
        List.not_mem_nil, Set.iUnion_false, Set.iUnion_empty, Set.subset_empty_iff]
section Metric
variable {X : Type*} [MetricSpace X]
/-- Domain totality of `openDisjointShrinkEmptyOp` under a refined clopen basis inclusion. -/
theorem openDisjointShrinkEmptyOp_dom_eq_univ {M : ComputableMetricSpace X} (b : ℕ → ClopenSets X)
    (sq' : ℕ → ℕ → Prop) (hsq'_ref : IsRefinedInclusion (fun a ↦ (b a).1) M.stdBallNum sq') :
    (openDisjointShrinkEmptyOp M).dom = Set.univ := by
  classical
  rw [Problem.dom_eq, Set.eq_univ_iff_forall]; intro U
  choose C hC using fun i ↦ exists_disjoint_clopen_of_refined M b sq' hsq'_ref (U i)
  let W₀ (n : ℕ) : Set X := (C n.unpair.1 n.unpair.2).1
  let W : ℕ → OpenSets X := fun n ↦ ⟨W₀ n \ ⋃ t < n, W₀ t, ((C _ _).2.diff
    ((Set.finite_lt_nat n).isClopen_biUnion fun t _ ↦ (C _ _).2)).isOpen⟩
  obtain ⟨hdisj, hunion⟩ := disjoint_sdiff_lt W₀
  refine ⟨(W, fun n ↦ decide ((W n).1 ≠ ∅)), hdisj,
    fun i j x hx ↦ (hC i).2 ▸ Set.mem_iUnion.mpr ⟨j, by simpa [W₀] using hx.1⟩, fun n ↦ by simp,
    hunion.trans (Set.Subset.antisymm (Set.iUnion_subset fun n ↦ Set.subset_iUnion_of_subset
      n.unpair.1 ((hC n.unpair.1).2 ▸ Set.subset_iUnion (fun j ↦ (C n.unpair.1 j).1) n.unpair.2))
      (Set.iUnion_subset fun i ↦ (hC i).2 ▸ Set.iUnion_subset fun j ↦ by
        simpa [W₀] using (Set.subset_iUnion W₀ (Nat.pair i j))))⟩
private def vpValid (step' : ℕ → ℕ → ℕ → Bool) (u : List ℕ) (n : ℕ) : Bool :=
  let j := n.unpair.2; let v := u.getD (Nat.pair n.unpair.1 j.unpair.2.unpair.2) 0
  decide (1 ≤ v) && step' j.unpair.2.unpair.1 (v - 1) j.unpair.1
private def vpValidList (step' : ℕ → ℕ → ℕ → Bool) (u : List ℕ) : ℕ → List ℕ
  | 0 => []
  | t + 1 => if vpValid step' u t then vpValidList step' u t ++ [t.unpair.2.unpair.2.unpair.1]
      else vpValidList step' u t
private lemma mem_vpValidList_iff (step' : ℕ → ℕ → ℕ → Bool) (u : List ℕ) (n a : ℕ) :
    a ∈ vpValidList step' u n ↔
      ∃ t < n, vpValid step' u t = true ∧ t.unpair.2.unpair.2.unpair.1 = a := by
  induction n with
  | zero => simp [vpValidList]
  | succ n ih =>
    dsimp only [vpValidList]; split_ifs with hv
    · simp only [List.mem_append, List.mem_singleton, ih, Nat.lt_succ_iff_lt_or_eq]
      exact ⟨fun h ↦ h.elim (fun ⟨t, ht, h1, h2⟩ ↦ ⟨t, Or.inl ht, h1, h2⟩)
          fun e ↦ ⟨n, Or.inr rfl, hv, e.symm⟩,
        fun ⟨t, ht, h1, h2⟩ ↦ ht.elim (fun h ↦ Or.inl ⟨t, h, h1, h2⟩) fun e ↦ Or.inr (e ▸ h2.symm)⟩
    · simp only [ih, Nat.lt_succ_iff_lt_or_eq]
      exact ⟨fun ⟨t, ht, h1, h2⟩ ↦ ⟨t, Or.inl ht, h1, h2⟩,
        fun ⟨t, ht, h1, h2⟩ ↦ ht.elim (fun h ↦ ⟨t, h, h1, h2⟩) fun e ↦ absurd (e ▸ h1) hv⟩
private lemma vpValid_eq_of_prefix (step' : ℕ → ℕ → ℕ → Bool) {u v : List ℕ} (huv : u <+: v)
    {n t : ℕ} (ht : t ≤ n) (hlen : (2 * n + 1) ^ 2 ≤ u.length) :
    vpValid step' v t = vpValid step' u t := by
  have := (Nat.unpair_left_le t).trans ht
  have := ((Nat.unpair_right_le _).trans ((Nat.unpair_right_le _).trans
    (Nat.unpair_right_le t))).trans ht
  dsimp only [vpValid]; rw [getD_prefixWord_of_lt_le huv ((natPair_lt_add_sq _ _).trans_le
    ((Nat.pow_le_pow_left (by omega) 2).trans hlen))]
private lemma vpValidList_eq_of_prefix (step' : ℕ → ℕ → ℕ → Bool) {u v : List ℕ} (huv : u <+: v)
    {n : ℕ} (hlen : (2 * n + 1) ^ 2 ≤ u.length) :
    vpValidList step' v n = vpValidList step' u n := by
  suffices ∀ m ≤ n, vpValidList step' v m = vpValidList step' u m from this n le_rfl
  intro m hm; induction m with | zero => rfl | succ m ih =>
    dsimp only [vpValidList]
    rw [ih (Nat.le_of_succ_le hm), vpValid_eq_of_prefix step' huv (Nat.le_of_succ_le hm) hlen]

/-- Computability of disjoint open shrinking with emptiness indicator under the effective
covering property for a computable clopen basis with c.e. refined inclusion. -/
theorem isComputableProblem_openDisjointShrinkEmptyOp_of_effectiveCovering
    (M : ComputableMetricSpace X) (b : ℕ → ClopenSets X)
    (hb_comp : IsComputableMap Representation.natRep (clopenSetRep M.stdBallNum) b)
    (sq' : ℕ → ℕ → Prop) (hsq'_ce : IsCERel sq')
    (hsq'_ref : IsRefinedInclusion (fun a ↦ (b a).1) M.stdBallNum sq')
    (hH : REPred (· ∈ effectiveCoveringSet b)) :
    IsComputableProblem (openDisjointShrinkEmptyOp M) := by
  obtain ⟨hform, hax1⟩ := isRefinedInclusion_iff.mp hsq'_ref
  obtain ⟨ψ, hψ_comp, hψ_rep⟩ := isComputableMap_natRep_iff.mp hb_comp
  obtain ⟨step', hstep'_comp, hstep'_iff⟩ := exists_computable_stage_of_isCERel hsq'_ce
  obtain ⟨stepB, hstepB_comp, hstepB_iff⟩ :=
    exists_computable_stage_of_isCERel M.isCERel_stdBallFormalIncl
  obtain ⟨stepH, hstepH_prim, hstepH_iff⟩ := rePred_iff_exists_primrec₂_bool.mp hH
  let mIdx (n : ℕ) := n.unpair.2.unpair.2.unpair.1
  have hmIdx_c : Computable mIdx := cU21.comp cU2
  have hvp_c : Computable₂ (vpValid step') := by
    let hj : Computable fun p : List ℕ × ℕ ↦ p.2.unpair.2 := cU2.comp c2
    have hv := comp_getD 0 c1 (comp_npair (cU1.comp c2) (cU22.comp hj))
    exact (comp_and (comp_le (cK 1) hv) (hstep'_comp.comp
      (((cU21.comp hj).pair (cPred.comp hv)).pair (cU1.comp hj)))).to₂.of_eq fun _ ↦ rfl
  have hDO_c := computable_diffOpen hvp_c hmIdx_c hstepB_comp hψ_comp
  have hVL_c : Computable₂ (vpValidList step') :=
    (Computable.nat_rec (c2 : Computable fun p : List ℕ × ℕ ↦ p.2) (cK ([] : List ℕ))
      (computable_ite_bool (hvp_c.comp (c1.comp c1) (c1.comp c2))
        (Computable.list_concat.comp (c2.comp c2) (hmIdx_c.comp (c1.comp c2)))
        (c2.comp c2)).to₂).to₂.of_eq fun p ↦ by
      induction p.2 with | zero => rfl | succ n ih => dsimp only [vpValidList]; rw [← ih]
  let reqW (idx : ℕ) := (2 * idx.unpair.1 + 1) ^ 2
  let FW p idx :=
    diffOpen (vpValid step') mIdx stepB ψ (prefixWord p (reqW idx)) idx.unpair.1 idx.unpair.2
  have hFW_t2 := isType2Computable_of_prefixRead (F := FW)
    ((comp_mul (comp_add (comp_mul (cK 2) cU1) (cK 1))
      (comp_add (comp_mul (cK 2) cU1) (cK 1))).of_eq fun _ ↦ by simp [reqW, sq])
    (hDO_c.comp ((c1.pair (cU1.comp c2)).pair (cU2.comp c2))).to₂ fun _ _ ↦ rfl
  let sPred (un : List ℕ × ℕ) (t : ℕ) : Bool :=
    stepH (Nat.pair (mIdx un.2) (Encodable.encode (vpValidList step' un.1 un.2))) t ||
      decide (1 ≤ diffOpen (vpValid step') mIdx stepB ψ un.1 un.2 t)
  let sStep (u : List ℕ) (n : ℕ) : Option ℕ :=
    if decide ((2 * n + 1) ^ 2 ≤ u.length) then
      if vpValid step' u n then (firstHit sPred (u, n) u.length).map fun t ↦
        if stepH (Nat.pair (mIdx n) (Encodable.encode (vpValidList step' u n))) t then 0 else 1
      else some 0
    else none
  let p1 : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1 := c1
  have hcodeH_c := comp_npair (hmIdx_c.comp (c2.comp p1))
    (Computable.encode.comp (hVL_c.comp (c1.comp p1) (c2.comp p1)))
  have hsPred_c : Computable₂ sPred :=
    (comp_or (hstepH_prim.to_comp.comp hcodeH_c c2) (comp_le (cK 1) hDO_c)).to₂
  have hsStep_c : Computable₂ sStep := by
    have hlin := comp_add (comp_mul (cK 2) (c2 : Computable fun p : List ℕ × ℕ ↦ p.2)) (cK 1)
    have hmap := Computable.option_map (computable_firstHit hsPred_c (Computable.list_length.comp
      c1)) (computable_ite_bool (hstepH_prim.to_comp.comp hcodeH_c c2) (cK 0) (cK 1)).to₂
    exact (computable_ite_bool (comp_le (comp_mul hlin hlin) (Computable.list_length.comp c1))
      (computable_ite_bool (hvp_c.comp c1 c2) hmap (cK (some 0))) (cK none)).to₂.of_eq
      fun _ ↦ by simp [sStep, sq]
  have hsCons : IsPrefixConsistent sStep := isPrefixConsistent_iff.mpr fun u v huv n b hb ↦ by
    dsimp only [sStep] at hb ⊢; cases hlen : decide ((2 * n + 1) ^ 2 ≤ u.length)
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hb; cases hb
    · simp only [hlen, ↓reduceIte] at hb; have hlen' := of_decide_eq_true hlen
      rw [decide_eq_true (hlen'.trans huv.length_le), ite_eq_left rfl,
        vpValid_eq_of_prefix step' huv le_rfl hlen']
      cases hv : vpValid step' u n
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hb ⊢; exact hb
      · simp only [hv, ↓reduceIte] at hb ⊢; obtain ⟨t, ht_fh, rfl⟩ := Option.map_eq_some_iff.mp hb
        rw [firstHit_eq_some_of_agree ht_fh huv.length_le fun r _ ↦ by
          dsimp only [sPred]; rw [vpValidList_eq_of_prefix step' huv hlen',
            diffOpen_congr fun t' ht' ↦ vpValid_eq_of_prefix step' huv ht' hlen'],
          Option.map_some, vpValidList_eq_of_prefix step' huv hlen']
  refine isComputableProblem_iff.mpr ⟨_,
    t2_pairMap hFW_t2 (IsType2Computable.of_step hsStep_c hsCons
      (fun _ _ ↦ hsCons.mem_evalWordMachine_wordMachineOfStep_iff)),
    Problem.isPartialRealizer_iff.mpr fun p U hp _ ↦ ?_⟩
  rw [openDisjointShrinkEmptyOp_ρX, Representation.mem_seqRep_iff] at hp
  let ok (n : ℕ) : Bool := let j := n.unpair.2
    decide (1 ≤ unpairSeq p n.unpair.1 j.unpair.2.unpair.2) &&
      step' j.unpair.2.unpair.1 (unpairSeq p n.unpair.1 j.unpair.2.unpair.2 - 1) j.unpair.1
  let W₀ (n : ℕ) : Set X := if ok n = true then (b (mIdx n)).1 else ∅
  have hW₀c n : IsClopen (W₀ n) := by dsimp only [W₀]; split_ifs; exacts [(b _).2, isClopen_empty]
  let W : ℕ → OpenSets X := fun n ↦ ⟨W₀ n \ ⋃ t < n, W₀ t,
    ((hW₀c n).diff ((Set.finite_lt_nat n).isClopen_biUnion fun t _ ↦ hW₀c t)).isOpen⟩
  have hv_eq n t N (ht : t ≤ n) (hN : (2 * n + 1) ^ 2 ≤ N) :
      vpValid step' (prefixWord p N) t = ok t := by
    have := (Nat.unpair_left_le t).trans ht
    have := ((Nat.unpair_right_le _).trans ((Nat.unpair_right_le _).trans
      (Nat.unpair_right_le t))).trans ht
    dsimp only [vpValid, ok]; rw [getD_prefixWord p ((natPair_lt_add_sq _ _).trans_le
      ((Nat.pow_le_pow_left (by omega) 2).trans hN)) 0, unpairSeq_apply]
  have hFW_unp n : unpairSeq (FW p) n =
      diffOpen (vpValid step') mIdx stepB ψ (prefixWord p ((2 * n + 1) ^ 2)) n := by
    ext k; simp [FW, unpairSeq_apply, reqW]
  have hW_rep : W ∈ (openSetRep M.stdBallNum).seqRep (FW p) := by
    rw [Representation.mem_seqRep_iff]; intro n
    rw [mem_openSetRep_iff, hFW_unp, openSetOfName_diffOpen_eq M hψ_rep hstepB_iff]
    simp only [W, W₀, hv_eq n n _ le_rfl le_rfl]; congr 1; ext x; simp only [Set.mem_iUnion]
    exact exists_congr fun t ↦ exists_congr fun htn ↦ by rw [hv_eq n t _ htn.le le_rfl]
  classical
  let s_st n := if (W n).1 = ∅ then 0 else 1
  have hs_mem : s_st ∈ evalWordMachine (wordMachineOfStep sStep) p := by
    rw [hsCons.mem_evalWordMachine_wordMachineOfStep_iff]; intro n
    by_cases hok : ok n = true
    · let p₀ := prefixWord p ((2 * n + 1) ^ 2)
      let wL := vpValidList step' p₀ n; let codeH := Nat.pair (mIdx n) (Encodable.encode wL)
      have hH_iff : (W n).1 = ∅ ↔ codeH ∈ effectiveCoveringSet b := by
        rw [mem_effectiveCoveringSet_iff]; dsimp only [W, W₀]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hok h, Set.sdiff_eq_empty]
        suffices (⋃ t < n, W₀ t) = ⋃ c ∈ wL, (b c).1 by rw [this]
        ext x; simp only [Set.mem_iUnion, wL, mem_vpValidList_iff]; constructor
        · rintro ⟨t, htn, hxt⟩; dsimp only [W₀] at hxt; split_ifs at hxt with hvt
          · exact ⟨mIdx t, ⟨t, htn, (hv_eq n t _ htn.le le_rfl).trans hvt, rfl⟩, hxt⟩
          · exact False.elim hxt
        · rintro ⟨c, ⟨t, htn, hvt, rfl⟩, hxc⟩; refine ⟨t, htn, ?_⟩; dsimp only [W₀]
          rwa [ite_eq_left_iff.mpr fun h ↦ absurd ((hv_eq n t _ htn.le le_rfl).symm.trans hvt) h]
      have hne_iff : (W n).1.Nonempty ↔ ∃ t, 1 ≤ diffOpen (vpValid step') mIdx stepB ψ p₀ n t := by
        rw [mem_openSetRep_iff.mp (Representation.mem_seqRep_iff.mp hW_rep n), hFW_unp,
          openSetOfName_nonempty_iff]
      obtain ⟨t₀, ht₀⟩ : ∃ t, sPred (p₀, n) t = true := by
        by_cases he : (W n).1 = ∅
        · obtain ⟨t, ht⟩ := (hstepH_iff codeH).mp (hH_iff.mp he)
          exact ⟨t, by simp [sPred, codeH, wL, ht]⟩
        · obtain ⟨t, ht⟩ := hne_iff.mp (Set.nonempty_iff_ne_empty.mpr he)
          exact ⟨t, by simp [sPred, ht]⟩
      let N := max ((2 * n + 1) ^ 2) (t₀ + 1)
      have hpref : p₀ <+: prefixWord p N := prefixWord_isPrefix_iff.mpr (le_max_left _ _)
      have hplen : (2 * n + 1) ^ 2 ≤ p₀.length := (length_prefixWord p _).ge
      have hpredN r : sPred (prefixWord p N, n) r = sPred (p₀, n) r := by
        dsimp only [sPred]; rw [vpValidList_eq_of_prefix step' hpref hplen,
          diffOpen_congr fun t' ht' ↦ vpValid_eq_of_prefix step' hpref ht' hplen]
      obtain ⟨t, _, ht_fh, hpt⟩ := exists_firstHit_of_true (P := sPred) (wk := (prefixWord p N, n))
        (n := (prefixWord p N).length) (t₀ := t₀) (by rw [length_prefixWord]; omega)
        ((hpredN t₀).trans ht₀)
      rw [hpredN t] at hpt; refine ⟨N, ?_⟩; dsimp only [sStep]
      rw [decide_eq_true (by rw [length_prefixWord]; exact le_max_left _ _), ite_eq_left rfl,
        hv_eq n n N le_rfl (le_max_left _ _), ite_eq_left_iff.mpr fun h ↦ absurd hok h,
        ht_fh, Option.map_some, vpValidList_eq_of_prefix step' hpref hplen]
      congr 1; by_cases hst : stepH codeH t = true
      · simp [codeH, wL, hst, s_st, hH_iff.mpr ((hstepH_iff codeH).mpr ⟨t, hst⟩)]
      · simp only [sPred, Bool.or_eq_true, decide_eq_true_eq] at hpt
        simp [codeH, wL, hst, s_st,
          Set.nonempty_iff_ne_empty.mp (hne_iff.mpr ⟨t, hpt.resolve_left hst⟩)]
    · have he : (W n).1 = ∅ := by
        dsimp only [W, W₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hok]; simp
      refine ⟨(2 * n + 1) ^ 2, ?_⟩; dsimp only [sStep]
      rw [decide_eq_true (by rw [length_prefixWord]), ite_eq_left rfl, hv_eq n n _ le_rfl le_rfl,
        ite_eq_right_iff.mpr fun h ↦ absurd h hok]; simp [s_st, he]
  have hW₀_sub n x (hx : x ∈ W₀ n) : x ∈ (U n.unpair.1).1 := by
    dsimp only [W₀] at hx; split_ifs at hx with hok
    · simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact (mem_openSetRep_iff.mp (hp _)) ▸ mem_openSetOfName_iff.mpr
        ⟨n.unpair.2.unpair.2.unpair.2, hok.1,
          (isFormalInclusion_iff.mp hform) ((hstep'_iff _ _).mpr ⟨_, hok.2⟩) hx⟩
    · exact False.elim hx
  obtain ⟨hdisj, hunion⟩ := disjoint_sdiff_lt W₀
  refine ⟨interleaveSeq (FW p) s_st, mem_pairMap (Part.mem_some _) hs_mem,
    (W, fun n ↦ decide (s_st n = 1)), ?_, hdisj,
    fun i j x hx ↦ by simpa only [Nat.unpair_pair] using hW₀_sub (Nat.pair i j) x hx.1,
    fun n ↦ by dsimp only [s_st]; by_cases he : (W n).1 = ∅ <;> simp [he],
    hunion.trans (Set.Subset.antisymm (Set.iUnion_subset fun n x hx ↦
      Set.mem_iUnion.mpr ⟨n.unpair.1, hW₀_sub n x hx⟩) fun x hx ↦ ?_)⟩
  · rw [openDisjointShrinkEmptyOp_ρY, Representation.mem_prod_iff, evenSubseq_interleaveSeq,
      oddSubseq_interleaveSeq]
    exact ⟨hW_rep, Representation.mem_cantor_iff.mpr ⟨fun n ↦ by dsimp [s_st]; split_ifs <;> omega,
      rfl⟩⟩
  · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨k, hk, hxk⟩ := mem_openSetOfName_iff.mp (mem_openSetRep_iff.mp (hp i) ▸ hxi)
    obtain ⟨m, hxm, hsq⟩ := (formalInclAx1_iff.mp hax1) (unpairSeq p i k - 1) x hxk
    obtain ⟨l, hl⟩ := (hstep'_iff m (unpairSeq p i k - 1)).mp hsq
    exact Set.mem_iUnion.mpr ⟨Nat.pair i (Nat.pair l (Nat.pair m k)), by simpa only [W₀, ok, mIdx,
      Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq, hk, hl, and_self, ↓reduceIte] using hxm⟩

/-- Computability of full-domain Dugundji systems under the effective covering property. -/
theorem isComputableProblem_dugundjiSystemFullOp_of_effectiveCovering (M : ComputableMetricSpace X)
    (b : ℕ → ClopenSets X)
    (hb_comp : IsComputableMap Representation.natRep (clopenSetRep M.stdBallNum) b)
    (sq' : ℕ → ℕ → Prop) (hsq'_ce : IsCERel sq')
    (hsq'_ref : IsRefinedInclusion (fun a ↦ (b a).1) M.stdBallNum sq')
    (hH : REPred (· ∈ effectiveCoveringSet b)) : IsComputableProblem (dugundjiSystemFullOp M) :=
  isComputableProblem_dugundjiSystemFullOp_of_shrinkEmpty M
    (openDisjointShrinkEmptyOp_dom_eq_univ b sq' hsq'_ref)
    (isComputableProblem_openDisjointShrinkEmptyOp_of_effectiveCovering M b hb_comp sq' hsq'_ce
      hsq'_ref hH)
end Metric
end EffectiveCovering
end Papers.arxiv_1801_10280
