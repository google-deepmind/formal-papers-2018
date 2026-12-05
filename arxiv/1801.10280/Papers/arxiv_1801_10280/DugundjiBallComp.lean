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

public import Papers.arxiv_1801_10280.MetricSubspace
public import Papers.arxiv_1801_10280.RelContSpace

import PaperLib.Computability.Primrec.NormalForm
import Papers.arxiv_1801_10280.CompTools

/-!
# Dugundji Ball Maps and Computability (Remark 2, Lemma 9)

This module formalizes Remark 2 (Sierpinski openness and representation continuity
of the Dugundji open-ball map `b_{A, f}`) and Lemma 9 (uniform computability of the
sequence `i ↦ b_{A, f}(ν i)` from `(A, f)`) from Section 3 of Robert Kenny, *"Dugundji systems and
a retract characterization of effective zero-dimensionality"* (`arXiv:1801.10280v5`):

- `dugundjiBallFn`, `dugundjiBallFn_def`, `dugundjiBallFn_of_mem`, `dugundjiBallFn_of_notMem`,
  `dugundjiBallFn_lift_of_notMem`, `mem_dugundjiBallFn_iff`.
- `isOpen_compact_subset_dugundjiBallFn` and `isContinuousMap_dugundjiBallFn` (Remark 2).
- `dugundjiBallSeq`, `dugundjiBallSeq_def`, `dom_dugundjiBallSeq_iff`, `mem_dugundjiBallSeq_iff`,
  and `isComputableMap_dugundjiBallSeq` (Lemma 9).

## Source correspondence

- `short5crev2.tex`, Section 3:
  - Remark 2 (L1516–1520 & L1729–1756): `dugundjiBallFn`,
    `isOpen_compact_subset_dugundjiBallFn`, `isContinuousMap_dugundjiBallFn`.
  - Lemma 9 (L1757–1786): `dugundjiBallSeq`, `isComputableMap_dugundjiBallSeq`.
-/

public section

open scoped Topology
open Weihrauch Computability

namespace Papers.arxiv_1801_10280

/-! ### Remark 2 and Lemma 9: Dugundji ball computability (L1729–1787) -/

section DugundjiBallComp

/-- The Dugundji open-ball map `b_{A, f}(x)` equal to `Metric.ball x (f(x) * d_A(x))` for
`x ∈ dom f \ A` and `∅` otherwise (Section 3, L1516–1520 & L1762–1765). -/
noncomputable def dugundjiBallFn {X : Type*} [MetricSpace X] (A : Set X) (f : X →. ℝ)
    (x : X) : OpenSets X := by
  classical
  exact if h : x ∉ A ∧ (f x).Dom then
    ⟨Metric.ball x ((f x).get h.2 * Metric.infDist x A), Metric.isOpen_ball⟩
  else ⟨∅, isOpen_empty⟩

/-- Definitional equality for `dugundjiBallFn`. -/
theorem dugundjiBallFn_def {X : Type*} [MetricSpace X] (A : Set X) (f : X →. ℝ) (x : X) :
    dugundjiBallFn A f x = by
      classical
      exact if h : x ∉ A ∧ (f x).Dom then
        ⟨Metric.ball x ((f x).get h.2 * Metric.infDist x A), Metric.isOpen_ball⟩
      else ⟨∅, isOpen_empty⟩ := by rfl

/-- On `x ∈ A`, `dugundjiBallFn A f x` is empty. -/
@[simp] theorem dugundjiBallFn_of_mem {X : Type*} [MetricSpace X] {A : Set X} {f : X →. ℝ}
    {x : X} (hx : x ∈ A) : (dugundjiBallFn A f x).1 = ∅ := by
  classical
  simp [dugundjiBallFn, hx]

/-- On `x ∉ A` with `(f x).Dom`, `dugundjiBallFn A f x` is `Metric.ball x (f(x) * d_A(x))`. -/
@[simp] theorem dugundjiBallFn_of_notMem {X : Type*} [MetricSpace X] {A : Set X} {f : X →. ℝ}
    {x : X} (hx : x ∉ A) (hf : (f x).Dom) :
    (dugundjiBallFn A f x).1 = Metric.ball x ((f x).get hf * Metric.infDist x A) := by
  classical
  simp [dugundjiBallFn, hx, hf]

/-- Specialization of `dugundjiBallFn_of_notMem` to total functions `(f : X → ℝ)`. -/
theorem dugundjiBallFn_lift_of_notMem {X : Type*} [MetricSpace X] {A : Set X} {f : X → ℝ}
    {x : X} (hx : x ∉ A) :
    (dugundjiBallFn A (f : X →. ℝ) x).1 = Metric.ball x (f x * Metric.infDist x A) := by
  rw [dugundjiBallFn_of_notMem hx (Part.dom_iff_mem.mpr ⟨f x, Part.mem_some _⟩)]; rfl

/-- Membership characterization for `dugundjiBallFn`. -/
@[simp] theorem mem_dugundjiBallFn_iff {X : Type*} [MetricSpace X] {A : Set X} {f : X →. ℝ}
    {x y : X} :
    y ∈ (dugundjiBallFn A f x).1 ↔
      ∃ (_hx : x ∉ A) (hf : (f x).Dom), dist y x < (f x).get hf * Metric.infDist x A := by
  classical
  by_cases hx : x ∈ A
  · simp [hx]
  · by_cases hf : (f x).Dom
    · simp [hx, hf, Metric.mem_ball]
    · simp [dugundjiBallFn, hx, hf]

/-- **Remark 2 (Sierpinski openness)** (Section 3, L1737–1754): for closed nonempty
`A`, lower semicontinuous positive `f` on `Aᶜ`, and compact `K`, `{x | K ⊆ b_{A,f}(x)}` is open. -/
theorem isOpen_compact_subset_dugundjiBallFn {X : Type*} [MetricSpace X] {A : Set X}
    (hAc : IsClosed A) (hAne : A.Nonempty) {f : X → ℝ}
    (hf_lsc : LowerSemicontinuousOn f Aᶜ) (hf_pos : ∀ x ∈ Aᶜ, 0 < f x)
    {K : Set X} (hK : IsCompact K) :
    IsOpen {x : X | K ⊆ (dugundjiBallFn A (f : X →. ℝ) x).1} := by
  by_cases hKne : K.Nonempty
  · rw [isOpen_iff_mem_nhds]; intro x₀ hx₀
    have hx₀_nA : x₀ ∉ A := fun hmem ↦ by
      obtain ⟨y, hy⟩ := hKne
      have hy' := hx₀ hy
      rw [dugundjiBallFn_of_mem hmem] at hy'
      exact hy'
    have hd₀ : 0 < Metric.infDist x₀ A := (hAc.notMem_iff_infDist_pos hAne).mp hx₀_nA
    obtain ⟨y₀, hy₀K, hy₀_max⟩ :=
      hK.exists_isMaxOn hKne (continuous_const.dist continuous_id).continuousOn
    set M₀ := dist x₀ y₀
    have hM₀_lt : M₀ < f x₀ * Metric.infDist x₀ A := by
      have hy := hx₀ hy₀K
      rwa [dugundjiBallFn_lift_of_notMem hx₀_nA, Metric.mem_ball, dist_comm] at hy
    let c := (M₀ / Metric.infDist x₀ A + f x₀) / 2
    have hc_lt : c < f x₀ := by
      dsimp only [c]
      have hdiv : M₀ / Metric.infDist x₀ A < f x₀ := (div_lt_iff₀ hd₀).mpr hM₀_lt
      linarith
    have hc_pos : 0 < c := by
      dsimp only [c]
      have hnonneg : 0 ≤ M₀ / Metric.infDist x₀ A := div_nonneg dist_nonneg hd₀.le
      linarith [hf_pos x₀ hx₀_nA]
    have hMc : M₀ < c * Metric.infDist x₀ A := by
      have hdiv : M₀ / Metric.infDist x₀ A < c := by
        dsimp only [c]
        have := (div_lt_iff₀ hd₀).mpr hM₀_lt; linarith
      exact (div_lt_iff₀ hd₀).mp hdiv
    let ε := (c * Metric.infDist x₀ A - M₀) / (1 + c)
    have hε : 0 < ε := div_pos (sub_pos.mpr hMc) (by linarith)
    have hnhds_f : {x ∈ Aᶜ | c < f x} ∈ 𝓝 x₀ := by
      have hsub := hf_lsc x₀ hx₀_nA c hc_lt
      rw [nhdsWithin_eq_nhds.mpr (hAc.isOpen_compl.mem_nhds hx₀_nA)] at hsub
      exact Filter.inter_mem (hAc.isOpen_compl.mem_nhds hx₀_nA) hsub
    refine Filter.mem_of_superset (Filter.inter_mem (Metric.ball_mem_nhds x₀ hε) hnhds_f) ?_
    rintro x ⟨hx_ball, hx_nA, hcx⟩ y hyK
    rw [Metric.mem_ball] at hx_ball
    have hx_pos : 0 < Metric.infDist x A := (hAc.notMem_iff_infDist_pos hAne).mp hx_nA
    have htri1 : dist y x ≤ dist y₀ x₀ + dist x x₀ := by
      have h1 : dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle _ _ _
      have h2 : dist x₀ y ≤ dist x₀ y₀ := hy₀_max hyK
      rw [dist_comm y x, dist_comm y₀ x₀]; linarith
    have htri2 : Metric.infDist x₀ A ≤ Metric.infDist x A + dist x₀ x :=
      Metric.infDist_le_infDist_add_dist (x := x₀) (y := x) (s := A)
    have h1c : (1 + c) * ε = c * Metric.infDist x₀ A - M₀ :=
      mul_div_cancel₀ _ (by linarith)
    have hdist_lt : dist y x < c * Metric.infDist x A := by
      rw [dist_comm x₀ x] at htri2
      have hce : c * (Metric.infDist x₀ A - ε) < c * Metric.infDist x A :=
        mul_lt_mul_of_pos_left (by linarith) hc_pos
      have hm₀ : M₀ + ε = c * (Metric.infDist x₀ A - ε) := by linarith
      dsimp only [M₀] at htri1 hm₀; rw [dist_comm y₀ x₀] at htri1; linarith
    rw [dugundjiBallFn_lift_of_notMem hx_nA, Metric.mem_ball]
    exact hdist_lt.trans (mul_lt_mul_of_pos_right hcx hx_pos)
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne]; simp [isOpen_univ]

/-- **Remark 2 (representation continuity)** (Section 3, L1755–1756): if `A` is closed
and nonempty and `f` is `(M.cauchyRep, realLowerRep)`-continuous with `Aᶜ ⊆ f.Dom`, then
`x ↦ dugundjiBallFn A f x` is `(M.cauchyRep, openSetRep M.stdBallNum)`-continuous. -/
theorem isContinuousMap_dugundjiBallFn {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {A : Set X} (hAc : IsClosed A) (hAne : A.Nonempty)
    {f : X →. ℝ} (hf_cont : IsContinuousMap M.cauchyRep realLowerRep f) (hf_dom : Aᶜ ⊆ f.Dom) :
    IsContinuousMap M.cauchyRep (openSetRep M.stdBallNum)
      ((fun x : X ↦ dugundjiBallFn A f x) : X →. OpenSets X) := by
  classical
  obtain ⟨Ff, hFf_cont, hFf_real⟩ := isContinuousMap_iff.mp hf_cont
  obtain ⟨φf, hφf_mono, rfl⟩ := isType2Continuous_iff.mp hFf_cont
  let condCheck : ℕ → ℕ → ℕ → ℕ → Prop := fun c k b code ↦
    1 ≤ code ∧ (0 : ℚ) < Denumerable.ofNat ℚ (code - 1) ∧
    (2 : ℝ) ^ (-(k : ℤ)) < Metric.infDist (M.denseSeq c) A ∧
    dist (M.denseSeq b.unpair.1) (M.denseSeq c) + (posRatNum b.unpair.2 : ℝ) +
      (2 : ℝ) ^ (-(k : ℤ)) <
      (Denumerable.ofNat ℚ (code - 1) : ℝ) *
        (Metric.infDist (M.denseSeq c) A - (2 : ℝ) ^ (-(k : ℤ)))
  let step : List ℕ → ℕ → Option ℕ := fun pPref m ↦
    let k := m.unpair.1; let b := m.unpair.2.unpair.1; let l := m.unpair.2.unpair.2
    if hk : k < pPref.length then
      let c := pPref.getD k 0
      if Metric.infDist (M.denseSeq c) A ≤ (2 : ℝ) ^ (-(k : ℤ)) then some 0
      else if hl : l < (φf pPref).length then
        some (if condCheck c k b ((φf pPref)[l]'hl) then b + 1 else 0)
      else none
    else none
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv m y hy ↦ by
    dsimp only [step] at hy ⊢; split_ifs at hy with hk hle hl hcond
    · have hkv := lt_of_lt_of_le hk huv.length_le
      have hc : v.getD m.unpair.1 0 = u.getD m.unpair.1 0 := getD_prefixWord_of_lt_le huv hk
      rw [dite_eq_left hkv, hc, ite_eq_left_iff.mpr fun h ↦ absurd hle h]; exact hy
    · have hkv := lt_of_lt_of_le hk huv.length_le
      have hc : v.getD m.unpair.1 0 = u.getD m.unpair.1 0 := getD_prefixWord_of_lt_le huv hk
      obtain ⟨hlv, hget⟩ := List.getElem?_eq_some_iff.mp
        (hφf_mono.getElem?_eq_some huv (List.getElem?_eq_getElem hl))
      rw [dite_eq_left hkv, hc, ite_eq_right_iff.mpr fun h ↦ absurd h hle,
        dite_eq_left hlv, hget, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]; exact hy
    · have hkv := lt_of_lt_of_le hk huv.length_le
      have hc : v.getD m.unpair.1 0 = u.getD m.unpair.1 0 := getD_prefixWord_of_lt_le huv hk
      obtain ⟨hlv, hget⟩ := List.getElem?_eq_some_iff.mp
        (hφf_mono.getElem?_eq_some huv (List.getElem?_eq_getElem hl))
      rw [dite_eq_left hkv, hc, ite_eq_right_iff.mpr fun h ↦ absurd h hle,
        dite_eq_left hlv, hget, ite_eq_right_iff.mpr fun h ↦ absurd h hcond]; exact hy
  refine isContinuousMap_iff.mpr ⟨evalWordMachine (wordMachineOfStep step),
    IsType2Continuous.of_step hcons (fun _ _ ↦ hcons.mem_evalWordMachine_wordMachineOfStep_iff),
    isRealizer_lift_iff.mpr fun p x hxp ↦ ?_⟩
  by_cases hxA : x ∈ A
  · have hq : (fun _ : ℕ ↦ 0) ∈ evalWordMachine (wordMachineOfStep step) p := by
      rw [hcons.mem_evalWordMachine_wordMachineOfStep_iff]; intro m
      refine ⟨m.unpair.1 + 1, ?_⟩
      dsimp only [step]; rw [dite_eq_left (by simp), getD_prefixWord p (Nat.lt_succ_self _) 0]
      have hinf : Metric.infDist (M.denseSeq (p m.unpair.1)) A ≤ (2 : ℝ) ^ (-(m.unpair.1 : ℤ)) :=
        (Metric.infDist_le_dist_of_mem hxA).trans (M.dist_denseSeq_le_of_mem_cauchyRep hxp _)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hinf h]
    refine ⟨fun _ ↦ 0, hq, mem_openSetRep_iff.mpr ?_⟩
    rw [dugundjiBallFn_of_mem hxA]; ext y; simp
  · have hxf : (f x).Dom := hf_dom hxA
    obtain ⟨s, hs_eval, hs_rep⟩ := isRealizer_iff.mp hFf_real hxp (Part.get_mem hxf)
    have hs_mem := mem_erealLowerRep_iff.mp (mem_realLowerRep_iff.mp hs_rep)
    have hex : ∀ m : ℕ, ∃ n b : ℕ, step (prefixWord p n) m = some b := fun m ↦ by
      obtain ⟨n₂, hn₂⟩ := (hφf_mono.mem_evalWordMachine_iff_exists_getElem?.mp hs_eval)
        m.unpair.2.unpair.2
      let n := max (m.unpair.1 + 1) n₂
      refine ⟨n, ?_⟩
      by_cases hle : Metric.infDist (M.denseSeq ((prefixWord p n).getD m.unpair.1 0)) A ≤
          (2 : ℝ) ^ (-(m.unpair.1 : ℤ))
      · exact ⟨0, by dsimp only [step]; rw [dite_eq_left (by simp [n]),
          ite_eq_left_iff.mpr fun h ↦ absurd hle h]⟩
      · have hφn := hφf_mono.getElem?_eq_some
          ((prefixWord_isPrefix_iff (p := p)).mpr (le_max_right (m.unpair.1 + 1) n₂)) hn₂
        obtain ⟨hl, _⟩ := List.getElem?_eq_some_iff.mp hφn
        let c := (prefixWord p n).getD m.unpair.1 0
        exact ⟨if condCheck c m.unpair.1 m.unpair.2.unpair.1
            ((φf (prefixWord p n))[m.unpair.2.unpair.2]'hl)
          then m.unpair.2.unpair.1 + 1 else 0, by
          dsimp only [step]
          rw [dite_eq_left (by simp [n]), ite_eq_right_iff.mpr fun h ↦ absurd h hle,
            dite_eq_left hl]⟩
    let q : ℕ → ℕ := fun m ↦ (hex m).choose_spec.choose
    have hq_eval : q ∈ evalWordMachine (wordMachineOfStep step) p :=
      hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun m ↦
        ⟨(hex m).choose, (hex m).choose_spec.choose_spec⟩
    refine ⟨q, hq_eval, mem_openSetRep_iff.mpr ?_⟩
    rw [dugundjiBallFn_of_notMem hxA hxf]; ext y
    simp only [Metric.mem_ball, mem_openSetOfName_iff]
    constructor
    · intro hyx
      have hdx_pos : 0 < Metric.infDist x A := (hAc.notMem_iff_infDist_pos hAne).mp hxA
      have hfx_pos : 0 < (f x).get hxf := by
        by_contra hle; push Not at hle
        have hmul : (f x).get hxf * Metric.infDist x A ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle hdx_pos.le
        have hnn := dist_nonneg (x := y) (y := x)
        linarith
      obtain ⟨q_lb, hqlb_lo, hqlb_hi⟩ := exists_rat_btwn
        (max_lt hfx_pos (div_lt_iff₀ hdx_pos |>.mpr hyx) |>.trans_le (le_refl _))
      have hq_pos : (0 : ℚ) < q_lb := by
        exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hqlb_lo : 0 < (q_lb : ℝ))
      have hq_gt : dist y x < (q_lb : ℝ) * Metric.infDist x A :=
        (div_lt_iff₀ hdx_pos).mp (lt_of_le_of_lt (le_max_right _ _) hqlb_lo)
      let eq_lb := @Encodable.encode ℚ Primcodable.toEncodable q_lb
      have hqlb_ereal :
          ((Denumerable.ofNat ℚ eq_lb : ℝ) : EReal) < ((f x).get hxf : EReal) := by
        rw [Denumerable.ofNat_encode]
        exact EReal.coe_lt_coe_iff.mpr hqlb_hi
      obtain ⟨l, hl_ge, hl_eq⟩ := (hs_mem eq_lb).mp hqlb_ereal
      obtain ⟨n, hn⟩ := (hφf_mono.mem_evalWordMachine_iff_exists_getElem?.mp hs_eval) l
      set gap := (q_lb : ℝ) * Metric.infDist x A - dist y x
      have hgap : 0 < gap := sub_pos.mpr hq_gt
      obtain ⟨ε_b, hε_pos_r, hε_lt⟩ := exists_rat_btwn (show (0 : ℝ) < gap / 3 by linarith)
      have hε_pos : (0 : ℚ) < ε_b := by exact_mod_cast hε_pos_r
      obtain ⟨_, ⟨a, rfl⟩, hya⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq y)
        ((ε_b : ℝ) / 2) (by linarith)
      set thr := min (gap / (2 * (2 + 2 * (q_lb : ℝ)))) (Metric.infDist x A / 2)
      have hthr : 0 < thr := lt_min (div_pos hgap (by positivity)) (half_pos hdx_pos)
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hthr (show (2 : ℝ)⁻¹ < 1 by norm_num)
      have h2k_eq : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ)⁻¹) ^ k := by
        rw [zpow_neg, zpow_natCast, inv_pow]
      have hk1 : (2 + 2 * (q_lb : ℝ)) * (2 : ℝ) ^ (-(k : ℤ)) < gap / 2 := by
        rw [h2k_eq]
        have hlt := lt_of_lt_of_le hk (min_le_left _ _)
        calc (2 + 2 * (q_lb : ℝ)) * ((2 : ℝ)⁻¹) ^ k
            < (2 + 2 * (q_lb : ℝ)) * (gap / (2 * (2 + 2 * (q_lb : ℝ)))) :=
              mul_lt_mul_of_pos_left hlt (by positivity)
          _ = gap / 2 := by field_simp
      have hk2 : 2 * (2 : ℝ) ^ (-(k : ℤ)) < Metric.infDist x A := by
        rw [h2k_eq]; linarith [lt_of_lt_of_le hk (min_le_right _ _)]
      let b := Nat.pair a (posRatCode ε_b)
      let m := Nat.pair k (Nat.pair b l)
      let N := max (k + 1) n
      have hkN : k < (prefixWord p N).length := by rw [length_prefixWord]; omega
      have hφN : (φf (prefixWord p N))[l]? = some (s l) :=
        hφf_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_right _ _)) hn
      obtain ⟨hlN, hgetN⟩ := List.getElem?_eq_some_iff.mp hφN
      have hdist_pk := M.dist_denseSeq_le_of_mem_cauchyRep hxp k
      have hinf_tri : Metric.infDist x A ≤
          Metric.infDist (M.denseSeq (p k)) A + dist x (M.denseSeq (p k)) :=
        Metric.infDist_le_infDist_add_dist
      rw [dist_comm x (M.denseSeq (p k))] at hinf_tri
      have hinf_pk : (2 : ℝ) ^ (-(k : ℤ)) < Metric.infDist (M.denseSeq (p k)) A := by linarith
      have hcond : condCheck (p k) k b ((φf (prefixWord p N))[l]'hlN) := by
        have hcode : (φf (prefixWord p N))[l]'hlN = s l := hgetN
        have hqeq : Denumerable.ofNat ℚ (((φf (prefixWord p N))[l]'hlN) - 1) = q_lb := by
          rw [hcode, hl_eq]; exact Denumerable.ofNat_encode q_lb
        refine ⟨hcode ▸ hl_ge, hqeq ▸ hq_pos, hinf_pk, ?_⟩
        dsimp only [condCheck, b]
        rw [hqeq, Nat.unpair_pair, posRatNum_posRatCode hε_pos]
        have htri1 := dist_triangle (M.denseSeq a) y (M.denseSeq (p k))
        have htri2 := dist_triangle y x (M.denseSeq (p k))
        rw [dist_comm (M.denseSeq a) y] at htri1
        rw [dist_comm x (M.denseSeq (p k))] at htri2
        have hq_r : (0 : ℝ) ≤ (q_lb : ℝ) := by exact_mod_cast hq_pos.le
        have hmul_le : (q_lb : ℝ) * (Metric.infDist x A - 2 * (2 : ℝ) ^ (-(k : ℤ))) ≤
            (q_lb : ℝ) * (Metric.infDist (M.denseSeq (p k)) A - (2 : ℝ) ^ (-(k : ℤ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hq_r
        have hprod : (q_lb : ℝ) * (Metric.infDist x A - 2 * (2 : ℝ) ^ (-(k : ℤ))) =
            (q_lb : ℝ) * Metric.infDist x A - 2 * (q_lb : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by ring
        have hk1_exp : 2 * (2 : ℝ) ^ (-(k : ℤ)) + 2 * (q_lb : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) <
            gap / 2 := by
          nlinarith [hk1]
        linarith
      have hstepN : step (prefixWord p N) m = some (b + 1) := by
        dsimp only [step]
        simp only [m, Nat.unpair_pair, dite_eq_left hkN,
          getD_prefixWord p (by simpa [length_prefixWord] using hkN) 0,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hinf_pk), dite_eq_left hlN,
          ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      obtain ⟨N', hN'⟩ :=
        hcons.mem_evalWordMachine_wordMachineOfStep_iff.mp hq_eval m
      have hqm_eq : q m = b + 1 := by
        have h1 := isPrefixConsistent_iff.mp hcons
          (prefixWord_isPrefix_iff.mpr (le_max_left N N')) hstepN
        have h2 := isPrefixConsistent_iff.mp hcons
          (prefixWord_isPrefix_iff.mpr (le_max_right N N')) hN'
        exact Option.some.inj (h2.symm.trans h1)
      refine ⟨m, by rw [hqm_eq]; omega, ?_⟩
      rw [hqm_eq, Nat.add_sub_cancel, M.stdBallNum_apply]
      dsimp only [b]; rw [Nat.unpair_pair, posRatNum_posRatCode hε_pos, Metric.mem_ball]
      linarith
    · rintro ⟨m, hqm_ge, hym⟩
      obtain ⟨N, hN⟩ :=
        hcons.mem_evalWordMachine_wordMachineOfStep_iff.mp hq_eval m
      dsimp only [step] at hN
      have hbranch : m.unpair.1 < (prefixWord p N).length ∧
          ¬ Metric.infDist (M.denseSeq ((prefixWord p N).getD m.unpair.1 0)) A ≤
            (2 : ℝ) ^ (-(m.unpair.1 : ℤ)) ∧
          ∃ hl : m.unpair.2.unpair.2 < (φf (prefixWord p N)).length,
            condCheck ((prefixWord p N).getD m.unpair.1 0) m.unpair.1 m.unpair.2.unpair.1
              ((φf (prefixWord p N))[m.unpair.2.unpair.2]'hl) ∧
            q m = m.unpair.2.unpair.1 + 1 := by
        split_ifs at hN with hk hle hl hcond
        · simp only [Option.some.injEq] at hN; rw [← hN] at hqm_ge; omega
        · exact ⟨hk, hle, hl, hcond, (Option.some.inj hN).symm⟩
        · simp only [Option.some.injEq] at hN; rw [← hN] at hqm_ge; omega
      obtain ⟨hk, hle, hl, hcond, hq_eq⟩ := hbranch
      rw [hq_eq, Nat.add_sub_cancel, M.stdBallNum_apply, Metric.mem_ball] at hym
      have hc_eq : (prefixWord p N).getD m.unpair.1 0 = p m.unpair.1 :=
        getD_prefixWord p (by simpa [length_prefixWord] using hk) 0
      rw [hc_eq] at hcond
      set k := m.unpair.1; set b := m.unpair.2.unpair.1; set l := m.unpair.2.unpair.2
      set code := (φf (prefixWord p N))[l]'hl
      obtain ⟨N', hN'⟩ := (hφf_mono.mem_evalWordMachine_iff_exists_getElem?.mp hs_eval) l
      have hcode_eq : code = s l := by
        have h1 := hφf_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_left N N'))
          (List.getElem?_eq_getElem hl)
        have h2 := hφf_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_right N N')) hN'
        exact Option.some.inj (h1.symm.trans h2)
      have hqf_lt : (Denumerable.ofNat ℚ (code - 1) : ℝ) < (f x).get hxf := by
        have hlt_e : ((Denumerable.ofNat ℚ (code - 1) : ℝ) : EReal) <
            ((f x).get hxf : EReal) :=
          (hs_mem (code - 1)).mpr ⟨l, hcode_eq ▸ hcond.1, by rw [hcode_eq]⟩
        exact EReal.coe_lt_coe_iff.mp hlt_e
      have hqf_pos : (0 : ℝ) < (Denumerable.ofNat ℚ (code - 1) : ℝ) := by
        exact_mod_cast hcond.2.1
      have hdist_pk := M.dist_denseSeq_le_of_mem_cauchyRep hxp k
      have hinf_tri : Metric.infDist (M.denseSeq (p k)) A ≤
          Metric.infDist x A + dist (M.denseSeq (p k)) x :=
        Metric.infDist_le_infDist_add_dist
      have htri1 := dist_triangle y (M.denseSeq b.unpair.1) (M.denseSeq (p k))
      have htri2 := dist_triangle y (M.denseSeq (p k)) x
      have hmul1 : (Denumerable.ofNat ℚ (code - 1) : ℝ) *
            (Metric.infDist (M.denseSeq (p k)) A - (2 : ℝ) ^ (-(k : ℤ))) ≤
          (Denumerable.ofNat ℚ (code - 1) : ℝ) * Metric.infDist x A :=
        mul_le_mul_of_nonneg_left (by linarith) hqf_pos.le
      have hmul2 : (Denumerable.ofNat ℚ (code - 1) : ℝ) * Metric.infDist x A ≤
          (f x).get hxf * Metric.infDist x A :=
        mul_le_mul_of_nonneg_right hqf_lt.le Metric.infDist_nonneg
      have h4 := hcond.2.2.2
      linarith

/-- The sequence operator `(A, f) ↦ fun i ↦ dugundjiBallFn A f (M.denseSeq i.unpair.1)`
(using the cylindrified dense sequence `ν' ⟨k, l⟩ = ν k`) from Lemma 9 (L1759–1768). -/
noncomputable def dugundjiBallSeq {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (Af : ClosedSets X × RelCont M.cauchyRep realLowerRep IsOpen) :
    Part (ℕ → OpenSets X) :=
  ⟨Af.1.1.Nonempty ∧ Af.1.1 ≠ Set.univ ∧ Af.1.1ᶜ ⊆ Af.2.1.Dom ∧
      ∀ x ∈ Af.1.1ᶜ, ∀ v ∈ Af.2.1 x, (0 : ℝ) ≤ v ∧ v ≤ 1,
    fun _ i ↦ dugundjiBallFn Af.1.1 Af.2.1 (M.denseSeq i.unpair.1)⟩

/-- Definitional equality for `dugundjiBallSeq`. -/
theorem dugundjiBallSeq_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (Af : ClosedSets X × RelCont M.cauchyRep realLowerRep IsOpen) :
    dugundjiBallSeq M Af =
      ⟨Af.1.1.Nonempty ∧ Af.1.1 ≠ Set.univ ∧ Af.1.1ᶜ ⊆ Af.2.1.Dom ∧
          ∀ x ∈ Af.1.1ᶜ, ∀ v ∈ Af.2.1 x, (0 : ℝ) ≤ v ∧ v ≤ 1,
        fun _ i ↦ dugundjiBallFn Af.1.1 Af.2.1 (M.denseSeq i.unpair.1)⟩ := by rfl

/-- Domain characterization for `dugundjiBallSeq`. -/
@[simp] theorem dom_dugundjiBallSeq_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Af : ClosedSets X × RelCont M.cauchyRep realLowerRep IsOpen} :
    (dugundjiBallSeq M Af).Dom ↔
      Af.1.1.Nonempty ∧ Af.1.1 ≠ Set.univ ∧ Af.1.1ᶜ ⊆ Af.2.1.Dom ∧
        ∀ x ∈ Af.1.1ᶜ, ∀ v ∈ Af.2.1 x, (0 : ℝ) ≤ v ∧ v ≤ 1 := Iff.rfl

/-- Membership characterization for `dugundjiBallSeq`. -/
@[simp] theorem mem_dugundjiBallSeq_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {Af : ClosedSets X × RelCont M.cauchyRep realLowerRep IsOpen}
    {U : ℕ → OpenSets X} :
    U ∈ dugundjiBallSeq M Af ↔
      (Af.1.1.Nonempty ∧ Af.1.1 ≠ Set.univ ∧ Af.1.1ᶜ ⊆ Af.2.1.Dom ∧
        ∀ x ∈ Af.1.1ᶜ, ∀ v ∈ Af.2.1 x, (0 : ℝ) ≤ v ∧ v ≤ 1) ∧
      U = fun i ↦ dugundjiBallFn Af.1.1 Af.2.1 (M.denseSeq i.unpair.1) := by
  rw [dugundjiBallSeq_def, Part.mem_mk_iff]
  exact ⟨fun ⟨h, he⟩ ↦ ⟨h, he.symm⟩, fun ⟨h, he⟩ ↦ ⟨h, he.symm⟩⟩

/-- **Lemma 9** (Section 3, L1757–1786): computing the ball sequence
`i ↦ b_{A, f}(ν i)` from `(A, f)` is `(δ_dist^>, [δ_X → ρ_<]_{Σ⁰₁(X)}; δ_{Σ⁰₁(X)}^ω)`-computable. -/
theorem isComputableMap_dugundjiBallSeq {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    IsComputableMap
      (M.distGreaterRep.prod (relContRep M.cauchyRep realLowerRep (openSetRep M.stdBallNum)))
      (openSetRep M.stdBallNum).seqRep (dugundjiBallSeq M) := by
  obtain ⟨u, hu_comp, hu_eq⟩ := exists_utm_eta
  obtain ⟨φu, hφu_comp, hφu_mono, hu_eval⟩ := isType2Computable_iff.mp hu_comp
  let icP : List ℕ → ℕ → ℕ → List ℕ := fun wPref s i ↦
    (List.range (2 * s)).map fun t ↦ bif t.bodd then i else wPref.getD (2 * t.div2) 0
  let icQ : List ℕ → ℕ → ℕ → List ℕ := fun wPref s i ↦
    (List.range (2 * s)).map fun t ↦ bif t.bodd then i else wPref.getD (4 * t.div2 + 1) 0
  let step : List ℕ → ℕ → ℕ := fun wPref km ↦
    let i := km.unpair.1; let m := km.unpair.2
    let j := m.unpair.1; let lf := m.unpair.2.unpair.1
    let ld := m.unpair.2.unpair.2.unpair.1; let s := m.unpair.2.unpair.2.unpair.2
    let cf := listGetNat (φu (icQ wPref s i.unpair.1)) lf
    let cd := listGetNat (φu (icP wPref s i.unpair.1)) ld
    let qf := Denumerable.ofNat ℚ (cf - 1)
    let qd := Denumerable.ofNat ℚ (cd - 1)
    if 1 ≤ cf ∧ 1 ≤ cd ∧ 0 < qf ∧ 0 < qd ∧ posRatNum j < qf * qd then
      Nat.pair i.unpair.1 j + 1
    else 0
  let req : ℕ → ℕ := fun km ↦ 4 * km.unpair.2.unpair.2.unpair.2.unpair.2 + 2
  have hicP_pw : ∀ (w : ℕ → ℕ) (s i N : ℕ), 4 * s + 2 ≤ N →
      icP (prefixWord w N) s i =
        prefixWord (interleaveSeq (evenSubseq w) (fun _ ↦ i)) (2 * s) := by
    intro w s i N hN; refine List.ext_getElem (by simp [icP]) fun t ht _ ↦ ?_
    simp only [icP, List.length_map, List.length_range] at ht
    have hdiv : 2 * t.div2 < N := by rw [Nat.div2_val]; omega
    simp only [icP, List.getElem_map, List.getElem_range, getElem_prefixWord,
      ← pairStream_eq_interleaveSeq, pairStream_apply]
    cases t.bodd
    · simp only [Bool.cond_false]; rw [getD_prefixWord w hdiv 0, evenSubseq_apply]
    · simp
  have hicQ_pw : ∀ (w : ℕ → ℕ) (s i N : ℕ), 4 * s + 2 ≤ N →
      icQ (prefixWord w N) s i =
        prefixWord (interleaveSeq (evenSubseq (oddSubseq w)) (fun _ ↦ i)) (2 * s) := by
    intro w s i N hN; refine List.ext_getElem (by simp [icQ]) fun t ht _ ↦ ?_
    simp only [icQ, List.length_map, List.length_range] at ht
    have hdiv : 4 * t.div2 + 1 < N := by rw [Nat.div2_val]; omega
    simp only [icQ, List.getElem_map, List.getElem_range, getElem_prefixWord,
      ← pairStream_eq_interleaveSeq, pairStream_apply]
    cases t.bodd
    · simp only [Bool.cond_false]; rw [getD_prefixWord w hdiv 0, evenSubseq_apply, oddSubseq_apply]
      exact congrArg w (by omega)
    · simp
  have hicP_comp : Computable fun p : (List ℕ × ℕ) × ℕ ↦ icP p.1.1 p.1.2 p.2 :=
    (Computable.list_map
      (Primrec.list_range.to_comp.comp
        (comp_mul (Computable.const 2) (Computable.snd.comp Computable.fst)))
      (Computable.cond (Primrec.nat_bodd.to_comp.comp Computable.snd)
        (Computable.snd.comp Computable.fst)
        (comp_getD (0 : ℕ) (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (comp_mul (Computable.const 2)
            (Primrec.nat_div2.to_comp.comp Computable.snd)))).to₂).of_eq
      fun _ ↦ rfl
  have hicQ_comp : Computable fun p : (List ℕ × ℕ) × ℕ ↦ icQ p.1.1 p.1.2 p.2 :=
    (Computable.list_map
      (Primrec.list_range.to_comp.comp
        (comp_mul (Computable.const 2) (Computable.snd.comp Computable.fst)))
      (Computable.cond (Primrec.nat_bodd.to_comp.comp Computable.snd)
        (Computable.snd.comp Computable.fst)
        (comp_getD (0 : ℕ) (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (comp_add (comp_mul (Computable.const 4)
            (Primrec.nat_div2.to_comp.comp Computable.snd))
            (Computable.const 1)))).to₂).of_eq
      fun _ ↦ rfl
  have hstep_comp : Computable₂ step := by
    have hi := computable_unpair1.comp (Computable.snd : Computable fun p : List ℕ × ℕ ↦ p.2)
    have hm := computable_unpair2.comp (Computable.snd : Computable fun p : List ℕ × ℕ ↦ p.2)
    have hj := computable_unpair1.comp hm; have hlf := computable_unpair21.comp hm
    have hld := computable_unpair221.comp hm; have hs := computable_unpair222.comp hm
    have hi1 := computable_unpair1.comp hi
    have hcf := primrec_listGetNat.to_comp.comp
      (hφu_comp.comp (hicQ_comp.comp ((Computable.fst.pair hs).pair hi1))) hlf
    have hcd := primrec_listGetNat.to_comp.comp
      (hφu_comp.comp (hicP_comp.comp ((Computable.fst.pair hs).pair hi1))) hld
    have hqf := (Computable.ofNat ℚ).comp (Primrec.pred.to_comp.comp hcf)
    have hqd := (Computable.ofNat ℚ).comp (Primrec.pred.to_comp.comp hcd)
    have hc1 := comp_and (comp_le (Computable.const 1) hcf) (comp_le (Computable.const 1) hcd)
    have hc2 := comp_and (computable_rat_lt_decide.comp ((Computable.const (0 : ℚ)).pair hqf))
      (computable_rat_lt_decide.comp ((Computable.const (0 : ℚ)).pair hqd))
    have hc3 := computable_rat_lt_decide.comp
      ((computable_posRatNum.comp hj).pair (computable_rat_mul.comp hqf hqd))
    exact computable₂_mk (computable_ite_bool (comp_and (comp_and hc1 hc2) hc3)
      (Computable.succ.comp (comp_npair hi1 hj)) (Computable.const 0)) fun _ _ ↦ by
      simp [step, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  have hF_comp :
      IsType2Computable (fun w ↦ Part.some fun km ↦ step (prefixWord w (req km)) km) :=
    isType2Computable_of_prefixRead
      (comp_add (comp_mul (Computable.const 4) (computable_unpair222.comp computable_unpair2))
        (Computable.const 2))
      hstep_comp fun _ _ ↦ rfl
  refine isComputableMap_iff.mpr ⟨_, hF_comp, isRealizer_iff.mpr fun w ⟨A, f⟩ U hw hU ↦ ?_⟩
  rw [mem_dugundjiBallSeq_iff] at hU; rcases hU with ⟨⟨hAne, -, hdom, -⟩, rfl⟩
  rw [Representation.mem_prod_iff, M.mem_distGreaterRep_iff, mem_relContRep_iff] at hw
  rcases hw with ⟨hA_real, hf_real, -⟩
  let F : (ℕ → ℕ) → ℕ → ℕ := fun w km ↦ step (prefixWord w (req km)) km
  refine ⟨F w, Part.mem_some _, Representation.mem_seqRep_iff.mpr fun i ↦ ?_⟩
  refine mem_openSetRep_iff.mpr ?_
  let x := M.denseSeq i.unpair.1
  have hxp : x ∈ M.cauchyRep (fun _ ↦ i.unpair.1) := M.mem_cauchyRep_const i.unpair.1
  obtain ⟨sd, hsd_u, hsd_rep⟩ := isRealizer_lift_iff.mp hA_real hxp
  have hsd_eval :
      sd ∈ evalWordMachine φu (interleaveSeq (evenSubseq w) (fun _ ↦ i.unpair.1)) := by
    rwa [← hu_eval, hu_eq]
  have hsd_mem := mem_erealLowerRep_iff.mp (by rwa [setDistEReal_of_nonempty hAne] at hsd_rep)
  have hlistGet : ∀ {st q : ℕ → ℕ}, q ∈ evalWordMachine φu st →
      ∀ {n l : ℕ}, 1 ≤ listGetNat (φu (prefixWord st n)) l →
      listGetNat (φu (prefixWord st n)) l = q l := by
    intro st q hq n l hl
    have hlt : l < (φu (prefixWord st n)).length := by
      by_contra hnot
      rw [listGetNat_apply, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hnot),
        Option.getD_none] at hl
      omega
    obtain ⟨n', hn'⟩ := (hφu_mono.mem_evalWordMachine_iff_exists_getElem?.mp hq) l
    have h1 := hφu_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_left n n'))
      (List.getElem?_eq_getElem hlt)
    have h2 := hφu_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_right n n')) hn'
    have heq := Option.some.inj (h1.symm.trans h2)
    rw [listGetNat_apply, List.getElem?_eq_getElem hlt]
    exact heq
  by_cases hxA : x ∈ A.1
  · rw [dugundjiBallFn_of_mem hxA]; ext y; simp only [Set.mem_empty_iff_false,
      mem_openSetOfName_iff, unpairSeq_apply, false_iff, not_exists, not_and]
    intro m hm _; dsimp only [F, step] at hm; rw [Nat.unpair_pair] at hm
    split_ifs at hm with hok
    · dsimp only [req] at hok; rw [Nat.unpair_pair] at hok
      set s := m.unpair.2.unpair.2.unpair.2
      set ld := m.unpair.2.unpair.2.unpair.1
      rw [hicP_pw w s i.unpair.1 (4 * s + 2) le_rfl] at hok
      have hcd_eq :
          listGetNat (φu (prefixWord (interleaveSeq (evenSubseq w) (fun _ ↦ i.unpair.1)) (2 * s)))
            ld = sd ld :=
        hlistGet hsd_eval hok.2.1
      rw [hcd_eq] at hok
      have hlt_e : ((Denumerable.ofNat ℚ (sd ld - 1) : ℝ) : EReal) <
          (Metric.infDist x A.1 : EReal) := (hsd_mem (sd ld - 1)).mpr ⟨ld, hok.2.1, rfl⟩
      have hlt_r : (Denumerable.ofNat ℚ (sd ld - 1) : ℝ) < Metric.infDist x A.1 :=
        EReal.coe_lt_coe_iff.mp hlt_e
      rw [Metric.infDist_zero_of_mem hxA] at hlt_r
      have hpos_r : (0 : ℝ) < (Denumerable.ofNat ℚ (sd ld - 1) : ℝ) := by
        exact_mod_cast hok.2.2.2.1
      linarith
    · omega
  · have hxf : (f.1 x).Dom := hdom hxA
    obtain ⟨sf, hsf_u, hsf_rep⟩ := isRealizer_iff.mp hf_real hxp (Part.get_mem hxf)
    have hsf_eval :
        sf ∈ evalWordMachine φu
          (interleaveSeq (evenSubseq (oddSubseq w)) (fun _ ↦ i.unpair.1)) := by
      rwa [← hu_eval, hu_eq]
    have hsf_mem := mem_erealLowerRep_iff.mp (mem_realLowerRep_iff.mp hsf_rep)
    rw [dugundjiBallFn_of_notMem hxA hxf]; ext y
    simp only [Metric.mem_ball, mem_openSetOfName_iff, unpairSeq_apply]
    constructor
    · intro hy
      have hd_pos : 0 < Metric.infDist x A.1 := (A.2.notMem_iff_infDist_pos hAne).mp hxA
      have hfx_pos : 0 < (f.1 x).get hxf := by
        by_contra hle; push Not at hle
        have hmul : (f.1 x).get hxf * Metric.infDist x A.1 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle hd_pos.le
        have hnn := dist_nonneg (x := y) (y := x)
        linarith
      obtain ⟨q_d, hqd_lo, hqd_hi⟩ := exists_rat_btwn (max_lt hd_pos
        ((div_lt_iff₀ hfx_pos).mpr
          (by linarith : dist y x < Metric.infDist x A.1 * (f.1 x).get hxf)))
      have hqd_pos_r : (0 : ℝ) < q_d := lt_of_le_of_lt (le_max_left _ _) hqd_lo
      have hqd_pos : (0 : ℚ) < q_d := by exact_mod_cast hqd_pos_r
      have hy_qd : dist y x < (f.1 x).get hxf * (q_d : ℝ) := by
        have := (div_lt_iff₀ hfx_pos).mp (lt_of_le_of_lt (le_max_right _ _) hqd_lo)
        linarith
      obtain ⟨q_f, hqf_lo, hqf_hi⟩ := exists_rat_btwn
        (max_lt hfx_pos ((div_lt_iff₀ hqd_pos_r).mpr hy_qd))
      have hqf_pos_r : (0 : ℝ) < q_f := lt_of_le_of_lt (le_max_left _ _) hqf_lo
      have hqf_pos : (0 : ℚ) < q_f := by exact_mod_cast hqf_pos_r
      have hy_qfqd : dist y x < (q_f : ℝ) * (q_d : ℝ) := by
        have := (div_lt_iff₀ hqd_pos_r).mp (lt_of_le_of_lt (le_max_right _ _) hqf_lo)
        linarith
      obtain ⟨q_j, hqj_lo, hqj_hi⟩ := exists_rat_btwn hy_qfqd
      have hqj_pos : (0 : ℚ) < q_j := by
        exact_mod_cast (lt_of_le_of_lt dist_nonneg hqj_lo : 0 < (q_j : ℝ))
      let j := posRatCode q_j
      obtain ⟨lf, hlf_ge, hlf_eq⟩ :=
        (hsf_mem (@Encodable.encode ℚ Primcodable.toEncodable q_f)).mp
          (by rw [Denumerable.ofNat_encode]; exact EReal.coe_lt_coe_iff.mpr hqf_hi)
      obtain ⟨ld, hld_ge, hld_eq⟩ :=
        (hsd_mem (@Encodable.encode ℚ Primcodable.toEncodable q_d)).mp
          (by rw [Denumerable.ofNat_encode]; exact EReal.coe_lt_coe_iff.mpr hqd_hi)
      obtain ⟨Nf, hNf⟩ := (hφu_mono.mem_evalWordMachine_iff_exists_getElem?.mp hsf_eval) lf
      obtain ⟨Nd, hNd⟩ := (hφu_mono.mem_evalWordMachine_iff_exists_getElem?.mp hsd_eval) ld
      let s := max Nf Nd
      let m := Nat.pair j (Nat.pair lf (Nat.pair ld s))
      have hcf_eq : listGetNat (φu (icQ (prefixWord w (req (Nat.pair i m))) s i.unpair.1)) lf =
          sf lf := by
        have hreq_eq : req (Nat.pair i m) = 4 * s + 2 := by
          dsimp only [req, m]; simp only [Nat.unpair_pair]
        rw [hreq_eq, hicQ_pw w s i.unpair.1 (4 * s + 2) le_rfl]
        have hget : (φu (prefixWord (interleaveSeq (evenSubseq (oddSubseq w))
            (fun _ ↦ i.unpair.1)) (2 * s)))[lf]? = some (sf lf) :=
          hφu_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (by omega)) hNf
        rw [listGetNat_apply, hget]; rfl
      have hcd_eq : listGetNat (φu (icP (prefixWord w (req (Nat.pair i m))) s i.unpair.1)) ld =
          sd ld := by
        have hreq_eq : req (Nat.pair i m) = 4 * s + 2 := by
          dsimp only [req, m]; simp only [Nat.unpair_pair]
        rw [hreq_eq, hicP_pw w s i.unpair.1 (4 * s + 2) le_rfl]
        have hget : (φu (prefixWord (interleaveSeq (evenSubseq w)
            (fun _ ↦ i.unpair.1)) (2 * s)))[ld]? = some (sd ld) :=
          hφu_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (by omega)) hNd
        rw [listGetNat_apply, hget]; rfl
      have hqf_eq : Denumerable.ofNat ℚ (sf lf - 1) = q_f := by
        rw [hlf_eq]; exact Denumerable.ofNat_encode q_f
      have hqd_eq : Denumerable.ofNat ℚ (sd ld - 1) = q_d := by
        rw [hld_eq]; exact Denumerable.ofNat_encode q_d
      have hstep_eq : F w (Nat.pair i m) = Nat.pair i.unpair.1 j + 1 := by
        dsimp only [F, step]
        have hm1 : (Nat.pair i m).unpair.1 = i := by simp
        have hm2 : (Nat.pair i m).unpair.2 = m := by simp
        rw [hm1, hm2]
        have hj' : m.unpair.1 = j := by dsimp [m]; simp
        have hlf' : m.unpair.2.unpair.1 = lf := by dsimp [m]; simp
        have hld' : m.unpair.2.unpair.2.unpair.1 = ld := by dsimp [m]; simp
        have hs' : m.unpair.2.unpair.2.unpair.2 = s := by dsimp [m]; simp
        rw [hj', hlf', hld', hs', hcf_eq, hcd_eq, hqf_eq, hqd_eq,
          ite_eq_left_iff.mpr fun h ↦ absurd
            ⟨hlf_ge, hld_ge, hqf_pos, hqd_pos, by
              rw [posRatNum_posRatCode hqj_pos]; exact_mod_cast hqj_hi⟩ h]
      refine ⟨m, by rw [hstep_eq]; omega, ?_⟩
      rw [hstep_eq, Nat.add_sub_cancel, M.stdBallNum_apply, Nat.unpair_pair,
        posRatNum_posRatCode hqj_pos, Metric.mem_ball]
      exact hqj_lo
    · rintro ⟨m, hm, hym⟩
      dsimp only [F, step] at hm hym; rw [Nat.unpair_pair] at hm hym
      split_ifs at hm hym with hok
      · rw [Nat.add_sub_cancel, M.stdBallNum_apply, Nat.unpair_pair, Metric.mem_ball] at hym
        dsimp only [req] at hok; rw [Nat.unpair_pair] at hok
        set s := m.unpair.2.unpair.2.unpair.2
        set ld := m.unpair.2.unpair.2.unpair.1
        set lf := m.unpair.2.unpair.1
        rw [hicQ_pw w s i.unpair.1 (4 * s + 2) le_rfl,
          hicP_pw w s i.unpair.1 (4 * s + 2) le_rfl] at hok
        have hcf_eq :
            listGetNat (φu (prefixWord (interleaveSeq (evenSubseq (oddSubseq w))
              (fun _ ↦ i.unpair.1)) (2 * s))) lf = sf lf :=
          hlistGet hsf_eval hok.1
        have hcd_eq :
            listGetNat (φu (prefixWord (interleaveSeq (evenSubseq w)
              (fun _ ↦ i.unpair.1)) (2 * s))) ld = sd ld :=
          hlistGet hsd_eval hok.2.1
        rw [hcf_eq, hcd_eq] at hok
        have hqf_lt : (Denumerable.ofNat ℚ (sf lf - 1) : ℝ) < (f.1 x).get hxf :=
          EReal.coe_lt_coe_iff.mp ((hsf_mem (sf lf - 1)).mpr ⟨lf, hok.1, rfl⟩)
        have hqd_lt : (Denumerable.ofNat ℚ (sd ld - 1) : ℝ) < Metric.infDist x A.1 :=
          EReal.coe_lt_coe_iff.mp ((hsd_mem (sd ld - 1)).mpr ⟨ld, hok.2.1, rfl⟩)
        have hqf_pos : (0 : ℝ) < (Denumerable.ofNat ℚ (sf lf - 1) : ℝ) := by
          exact_mod_cast hok.2.2.1
        have hqd_pos : (0 : ℝ) < (Denumerable.ofNat ℚ (sd ld - 1) : ℝ) := by
          exact_mod_cast hok.2.2.2.1
        have hrat : (posRatNum m.unpair.1 : ℝ) <
            (Denumerable.ofNat ℚ (sf lf - 1) : ℝ) * (Denumerable.ofNat ℚ (sd ld - 1) : ℝ) := by
          exact_mod_cast hok.2.2.2.2
        have hprod : (Denumerable.ofNat ℚ (sf lf - 1) : ℝ) * (Denumerable.ofNat ℚ (sd ld - 1) : ℝ) <
            (f.1 x).get hxf * Metric.infDist x A.1 :=
          mul_lt_mul' hqf_lt.le hqd_lt hqd_pos.le (hqf_pos.trans hqf_lt)
        exact hym.trans (hrat.trans hprod)
      · omega

end DugundjiBallComp

end Papers.arxiv_1801_10280
