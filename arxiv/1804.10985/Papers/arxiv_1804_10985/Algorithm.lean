module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Brázdil, Krishnendu Chatterjee,
   Antonín Kučera, Petr Novotný, Dominik Velan, Florian Zuleger, "Efficient Algorithms for
   Asymptotic Bounds on Termination Time in VASS", arXiv:1804.10985,
   https://arxiv.org/abs/1804.10985. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_10985.QRF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 (`Decompose`), Depth Bounds, Non-Termination, and Polynomial Upper Bounds

Formalizes Algorithm 1 (`algo:main`, `main.tex:1003-1037`), recursion-depth bounds
(`thm:termination-dimension`), non-termination correctness (`thm:nonterm`), and termination and
polynomial upper-bound correctness (`thm:O-bound`) from `arXiv:1804.10985`:
*Efficient Algorithms for Asymptotic Bounds on Termination Time in VASS*.

## Main definitions

* `Papers.arxiv_1804_10985.AlgoOutput`: output of Algorithm 1 (`"non-terminating"` or
  `(k, tight)`).
* `Papers.arxiv_1804_10985.decompose`, `Papers.arxiv_1804_10985.decomposeDepth`,
  `Papers.arxiv_1804_10985.classifyVASS`: recursive `Decompose(A)` procedure and Algorithm 1.

## Main results

* `Papers.arxiv_1804_10985.decomposeDepth_le_dim`: general recursion-depth bound `≤ d` (tight
  for non-terminating VASSs).
* `Papers.arxiv_1804_10985.decomposeDepth_lt_dim_of_ne_top`: strict depth bound `< d` for every
  terminating VASS (`thm:termination-dimension`).
* `Papers.arxiv_1804_10985.nonterm_of_classify_nonTerminating`: Theorem `thm:nonterm`.
* `Papers.arxiv_1804_10985.terminating_and_bigO_of_classify_bound`: Theorem `thm:O-bound`.
-/

public section

namespace Papers.arxiv_1804_10985

open Finset Matrix VASS

variable {d : ℕ} {Q : Type*}

/-! ### Algorithm 1 (`algo:main`, `main.tex:1003-1037`) and Depth Bounds -/

/-- Output of Algorithm 1 (`algo:main`, `main.tex:1012-1014`). -/
inductive AlgoOutput where
  /-- `"non-terminating"`. -/
  | nonTerminating
  /-- `(k, tight)` with degree `k` and tightness flag `tight`. -/
  | bound (k : ℕ) (tight : Bool)
  deriving DecidableEq, Repr

private theorem card_lt_of_scc_neutral {A R : VASS d Q}
    (hNotAll : neutralTransitions A ≠ A.transitions)
    (hR : R ∈ sccsOf A.states (neutralTransitions A)) :
    R.transitions.card < A.transitions.card := by
  have hsub : R.transitions ⊆ neutralTransitions A := (mem_sccsOf_iff.mp hR).1.2
  have hss : neutralTransitions A ⊂ A.transitions :=
    Finset.ssubset_iff_subset_ne.mpr ⟨neutralTransitions_subset A, hNotAll⟩
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_lt_card hss)

/-- Procedure `Decompose(A)` of Algorithm 1 (`main.tex:1023-1032`), returning `⊤` (`∞`) or a
positive natural number `k`. -/
noncomputable def decompose (A : VASS d Q) : ℕ∞ := by
  classical
  exact if hAll : neutralTransitions A = A.transitions then
    ⊤
  else if _hEmpty : neutralTransitions A = ∅ then
    1
  else
    1 + (sccsOf A.states (neutralTransitions A)).attach.sup fun R =>
      have _hlt : R.1.transitions.card < A.transitions.card :=
        card_lt_of_scc_neutral hAll R.2
      decompose R.1
termination_by A.transitions.card

/-- Recursion depth of `Decompose(A)` (`0` when no recursive calls are made). -/
noncomputable def decomposeDepth (A : VASS d Q) : ℕ := by
  classical
  exact if hAll : neutralTransitions A = A.transitions then
    0
  else if _hEmpty : neutralTransitions A = ∅ then
    0
  else
    1 + (sccsOf A.states (neutralTransitions A)).attach.sup fun R =>
      have _hlt : R.1.transitions.card < A.transitions.card :=
        card_lt_of_scc_neutral hAll R.2
      decomposeDepth R.1
termination_by A.transitions.card

/-- Algorithm 1 (`algo:main`, `main.tex:1016-1020`). -/
noncomputable def classifyVASS (A : VASS d Q) : AlgoOutput := by
  classical
  let tight : Bool := decide (∃ f : LinearMapVASS d Q, f.IsQRF A ∧ f.IsPositive)
  exact if decompose A = ⊤ then .nonTerminating else .bound (decompose A).toNat tight

theorem decompose_eq_top_of_all_neutral {A : VASS d Q}
    (hAll : neutralTransitions A = A.transitions) : decompose A = ⊤ := by
  rw [decompose]
  simp only [hAll, ↓reduceDIte]

theorem decompose_eq_one_of_neutral_empty {A : VASS d Q}
    (hEmpty : neutralTransitions A = ∅) : decompose A = 1 := by
  have hNotAll : neutralTransitions A ≠ A.transitions := fun h => by
    rw [hEmpty] at h
    exact A.transitions_nonempty.ne_empty h.symm
  rw [decompose]
  simp only [hEmpty, ↓reduceDIte]
  split_ifs with h
  · exact absurd h hNotAll
  · rfl

theorem decompose_eq_one_add_sup {A : VASS d Q}
    (hNotAll : neutralTransitions A ≠ A.transitions)
    (hNotEmpty : neutralTransitions A ≠ ∅) :
    decompose A = 1 + (sccsOf A.states (neutralTransitions A)).sup decompose := by
  rw [decompose]
  simp only [hNotAll, hNotEmpty, ↓reduceDIte]
  congr 1
  simp [Finset.sup_attach]

theorem decomposeDepth_eq_zero_of_all_neutral {A : VASS d Q}
    (hAll : neutralTransitions A = A.transitions) : decomposeDepth A = 0 := by
  rw [decomposeDepth]
  simp only [hAll, ↓reduceDIte]

theorem decomposeDepth_eq_zero_of_neutral_empty {A : VASS d Q}
    (hEmpty : neutralTransitions A = ∅) : decomposeDepth A = 0 := by
  rw [decomposeDepth]
  simp only [hEmpty, ↓reduceDIte]
  split_ifs <;> rfl

theorem decomposeDepth_eq_one_add_sup {A : VASS d Q}
    (hNotAll : neutralTransitions A ≠ A.transitions)
    (hNotEmpty : neutralTransitions A ≠ ∅) :
    decomposeDepth A = 1 + (sccsOf A.states (neutralTransitions A)).sup decomposeDepth := by
  rw [decomposeDepth]
  simp only [hNotAll, hNotEmpty, ↓reduceDIte]
  congr 1
  simp [Finset.sup_attach]

/-- Sharp recursion depth bound for all strongly connected VASSs (including non-terminating ones):
`decomposeDepth A ≤ coneDim A.incRealSet ≤ d`. -/
theorem decomposeDepth_le_coneDim {A : VASS d Q} (hSC : A.StronglyConnected) :
    decomposeDepth A ≤ coneDim A.incRealSet := by
  suffices h : ∀ n (A : VASS d Q), A.transitions.card ≤ n → A.StronglyConnected →
      decomposeDepth A ≤ coneDim A.incRealSet from
    h A.transitions.card A le_rfl hSC
  intro n
  induction n with
  | zero =>
    intro A hcard _
    have := A.transitions_nonempty.card_pos; omega
  | succ n ih =>
    intro A hcard hSC
    by_cases hAll : neutralTransitions A = A.transitions
    · rw [decomposeDepth_eq_zero_of_all_neutral hAll]; exact Nat.zero_le _
    · by_cases hEmpty : neutralTransitions A = ∅
      · rw [decomposeDepth_eq_zero_of_neutral_empty hEmpty]; exact Nat.zero_le _
      · rw [decomposeDepth_eq_one_add_sup hAll hEmpty]
        have h1 : 1 ≤ coneDim A.incRealSet := one_le_coneDim_of_neutral_ne_all hSC hAll
        have hle : (sccsOf A.states (neutralTransitions A)).sup decomposeDepth ≤
            coneDim A.incRealSet - 1 := by
          rw [Finset.sup_le_iff]
          intro R hR
          have hRlt := card_lt_of_scc_neutral hAll hR
          have hRSC := (mem_sccsOf_iff.mp hR).2.1
          have hIH := ih R (by omega) hRSC
          have hDimLt := recursive_call_coneDim_lt hSC hAll hR
          omega
        omega

theorem decomposeDepth_le_dim {A : VASS d Q} (hSC : A.StronglyConnected) :
    decomposeDepth A ≤ d :=
  (decomposeDepth_le_coneDim hSC).trans (coneDim_le_dim _)

/-- For every terminating strongly connected VASS (`decompose A ≠ ⊤`), the recursion depth is
strictly less than `coneDim A.incRealSet ≤ d`, and `decompose A = decomposeDepth A + 1 ∈ [1, d]`
(`thm:termination-dimension`, `thm:O-bound`, `thm:omega-bound`). -/
theorem decompose_bounds_of_ne_top {A : VASS d Q} (hSC : A.StronglyConnected)
    (hne : decompose A ≠ ⊤) :
    decomposeDepth A + 1 ≤ coneDim A.incRealSet ∧
      decompose A = ((decomposeDepth A + 1 : ℕ) : ℕ∞) := by
  suffices h : ∀ n (A : VASS d Q), A.transitions.card ≤ n → A.StronglyConnected →
      decompose A ≠ ⊤ →
      decomposeDepth A + 1 ≤ coneDim A.incRealSet ∧
        decompose A = ((decomposeDepth A + 1 : ℕ) : ℕ∞) from
    h A.transitions.card A le_rfl hSC hne
  intro n
  induction n with
  | zero =>
    intro A hcard _ _
    have := A.transitions_nonempty.card_pos; omega
  | succ n ih =>
    intro A hcard hSC hne
    by_cases hAll : neutralTransitions A = A.transitions
    · exact absurd (decompose_eq_top_of_all_neutral hAll) hne
    · by_cases hEmpty : neutralTransitions A = ∅
      · rw [decomposeDepth_eq_zero_of_neutral_empty hEmpty,
          decompose_eq_one_of_neutral_empty hEmpty]
        exact ⟨one_le_coneDim_of_neutral_ne_all hSC hAll, by norm_num⟩
      · rw [decompose_eq_one_add_sup hAll hEmpty] at hne ⊢
        rw [decomposeDepth_eq_one_add_sup hAll hEmpty]
        have hSubNe : ∀ R ∈ sccsOf A.states (neutralTransitions A), decompose R ≠ ⊤ := by
          intro R hR htop
          apply hne
          have hsupTop : (sccsOf A.states (neutralTransitions A)).sup decompose = ⊤ :=
            top_unique (htop ▸ Finset.le_sup hR)
          rw [hsupTop]; simp
        have hNonempty : (sccsOf A.states (neutralTransitions A)).Nonempty :=
          sccsOf_neutralTransitions_nonempty (Finset.nonempty_iff_ne_empty.mpr hEmpty)
        have hDimLe : (sccsOf A.states (neutralTransitions A)).sup decomposeDepth + 2 ≤
            coneDim A.incRealSet := by
          obtain ⟨R₀, hR₀, hmax⟩ := Finset.exists_mem_eq_sup' hNonempty decomposeDepth
          have hEq : (sccsOf A.states (neutralTransitions A)).sup decomposeDepth =
              decomposeDepth R₀ := by
            rw [← Finset.sup'_eq_sup hNonempty, hmax]
          rw [hEq]
          have hIH := (ih R₀ (by have := card_lt_of_scc_neutral hAll hR₀; omega)
            (mem_sccsOf_iff.mp hR₀).2.1 (hSubNe R₀ hR₀)).1
          have hDimLt := recursive_call_coneDim_lt hSC hAll hR₀
          omega
        have hEqSup : (sccsOf A.states (neutralTransitions A)).sup decompose =
            (((sccsOf A.states (neutralTransitions A)).sup decomposeDepth + 1 : ℕ) : ℕ∞) := by
          apply le_antisymm
          · rw [Finset.sup_le_iff]
            intro R hR
            have hIH := (ih R (by have := card_lt_of_scc_neutral hAll hR; omega)
              (mem_sccsOf_iff.mp hR).2.1 (hSubNe R hR)).2
            rw [hIH]
            have hle : decomposeDepth R ≤
                (sccsOf A.states (neutralTransitions A)).sup decomposeDepth :=
              Finset.le_sup (f := decomposeDepth) hR
            exact_mod_cast Nat.add_le_add_right hle 1
          · obtain ⟨R₀, hR₀, hmax⟩ := Finset.exists_mem_eq_sup' hNonempty decomposeDepth
            have hEq : (sccsOf A.states (neutralTransitions A)).sup decomposeDepth =
                decomposeDepth R₀ := by
              rw [← Finset.sup'_eq_sup hNonempty, hmax]
            rw [hEq]
            have hIH := (ih R₀ (by have := card_lt_of_scc_neutral hAll hR₀; omega)
              (mem_sccsOf_iff.mp hR₀).2.1 (hSubNe R₀ hR₀)).2
            rw [← hIH]
            exact Finset.le_sup (f := decompose) hR₀
        refine ⟨by omega, ?_⟩
        rw [hEqSup]
        push_cast
        ring

theorem decomposeDepth_lt_dim_of_ne_top {A : VASS d Q} (hSC : A.StronglyConnected)
    (hne : decompose A ≠ ⊤) : decomposeDepth A < d := by
  have h1 := (decompose_bounds_of_ne_top hSC hne).1
  have h2 := coneDim_le_dim A.incRealSet
  omega

theorem decompose_range_of_eq_nat {A : VASS d Q} (hSC : A.StronglyConnected)
    {k : ℕ} (hk : decompose A = k) : 1 ≤ k ∧ k ≤ d := by
  have hne : decompose A ≠ ⊤ := by rw [hk]; exact ENat.natCast_ne_top k
  obtain ⟨h1, h2⟩ := decompose_bounds_of_ne_top hSC hne
  rw [hk] at h2
  have hkEq : k = decomposeDepth A + 1 := Nat.cast_injective h2
  have h3 := coneDim_le_dim A.incRealSet
  omega

theorem classifyVASS_eq_nonTerminating_iff (A : VASS d Q) :
    classifyVASS A = .nonTerminating ↔ decompose A = ⊤ := by
  classical
  simp only [classifyVASS]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem classifyVASS_eq_bound_iff (A : VASS d Q) (k : ℕ) (tight : Bool) :
    classifyVASS A = .bound k tight ↔
      decompose A = k ∧
        (tight = true ↔ ∃ f : LinearMapVASS d Q, f.IsQRF A ∧ f.IsPositive) := by
  classical
  simp only [classifyVASS]
  split_ifs with h
  · simp [h]
  · simp only [AlgoOutput.bound.injEq]
    constructor
    · rintro ⟨hk, ht⟩
      refine ⟨by rw [← hk, ENat.natCast_toNat h], ?_⟩
      rw [← ht]
      exact decide_eq_true_iff
    · rintro ⟨hk, hiff⟩
      refine ⟨by rw [hk]; rfl, ?_⟩
      cases tight
      · simp only [Bool.false_eq_true, false_iff, decide_eq_false_iff_not] at hiff ⊢
        exact hiff
      · simp only [true_iff, decide_eq_true_eq] at hiff ⊢
        exact hiff

/-! ### Theorem `thm:nonterm` (`main.tex:1055-1060`) -/

/-- If `Decompose(A) = ⊤` on a strongly connected VASS `A`, then `A` is non-terminating. -/
theorem nonterm_of_decompose_eq_top {A : VASS d Q} (hSC : A.StronglyConnected)
    (htop : decompose A = ⊤) : ¬ A.IsTerminating := by
  classical
  suffices h : ∀ n (A : VASS d Q), A.transitions.card ≤ n → A.StronglyConnected →
      decompose A = ⊤ → ¬ A.IsTerminating from
    h A.transitions.card A le_rfl hSC htop
  intro n
  induction n with
  | zero =>
    intro A hcard _ _
    have := A.transitions_nonempty.card_pos; omega
  | succ n ih =>
    intro A hcard hSC htop
    by_cases hAll : neutralTransitions A = A.transitions
    · have hEx : ∀ t : A.transitions, ∃ M : MultiCycle A,
          (∀ i, 0 ≤ multiCycleEffect M i) ∧ 1 ≤ multiCycleCountTrans M t := by
        intro t
        have htNeut : t.1 ∈ neutralTransitions A := hAll.symm ▸ t.2
        have hnotB : ¬ ∃ c w, conSysB A t c w := fun hB =>
          (mem_neutralTransitions.mp htNeut).2 ((conSysB_iff_exists_qrf_ranked A t).mp hB)
        obtain ⟨μ, hU, hnn, hF, ht1⟩ :=
          (conSysA_iff_conSysAInt A t).mp ((exists_conSysA_iff_not_exists_conSysB A t).mpr hnotB)
        obtain ⟨M, hMeff, hMcnt⟩ := (solution_is_multicycle_iff A μ).mp ⟨hU, hnn, hF⟩
        exact ⟨M, hMeff, by have := hMcnt t; omega⟩
      choose Mt hMtEff hMtCnt using hEx
      let M : MultiCycle A := ∑ t : A.transitions, Mt t
      have hMeff : ∀ i : Fin d, 0 ≤ multiCycleEffect M i := fun i => by
        have hfold : ∀ s : Finset A.transitions,
            0 ≤ multiCycleEffect (∑ t ∈ s, Mt t) i := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, multiCycleEffect_add, Pi.add_apply]
            exact add_nonneg (hMtEff a i) ih
        exact hfold Finset.univ
      have hMlov : ∀ t : A.transitions, 1 ≤ multiCycleCountTrans M t := fun t => by
        have hsplit : M = Mt t + ∑ s ∈ Finset.univ.erase t, Mt s :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ t)).symm
        rw [hsplit, multiCycleCountTrans_add]
        have := hMtCnt t
        omega
      obtain ⟨C, hCcyc, hClen, hCeff⟩ := merge_edge_covering_multicycle hSC M hMlov
      have hCeffNN : ∀ i : Fin d, -(0 : ℤ) ≤ C.effect i := fun i => by
        rw [hCeff]; simpa using hMeff i
      let n₀ : ℕ := C.length * A.maxUpdate
      intro hTerm
      have hfin := hTerm (vecSize (fun _ : Fin d => n₀))
      let m : ℕ := (A.termComplexity (vecSize (fun _ : Fin d => n₀))).toNat
      have hvalid := isValidComp_repeatCycle hCcyc hCeffNN (r := m + 1)
        (v₀ := fun _ : Fin d => n₀) (fun _ => by simp [n₀])
      have hle := A.length_le_termComplexity hvalid
      rw [VPath.repeatCycle_length, ← ENat.natCast_toNat hfin] at hle
      have hNat : (m + 1) * C.length ≤ m := by exact_mod_cast hle
      have hCpos : 1 ≤ C.length := hCcyc.1
      have : m + 1 ≤ (m + 1) * C.length := Nat.le_mul_of_pos_right _ hCpos
      omega
    · by_cases hEmpty : neutralTransitions A = ∅
      · rw [decompose_eq_one_of_neutral_empty hEmpty] at htop
        exact absurd htop (ENat.natCast_ne_top 1)
      · rw [decompose_eq_one_add_sup hAll hEmpty] at htop
        have hsupTop : (sccsOf A.states (neutralTransitions A)).sup decompose = ⊤ := by
          by_contra hne
          rw [← ENat.natCast_toNat hne] at htop
          have h1 : ((1 + ((sccsOf A.states (neutralTransitions A)).sup decompose).toNat : ℕ) :
              ℕ∞) = ⊤ := by
            rw [Nat.cast_add, Nat.cast_one]
            exact htop
          exact ENat.natCast_ne_top _ h1
        have hNonempty : (sccsOf A.states (neutralTransitions A)).Nonempty :=
          sccsOf_neutralTransitions_nonempty (Finset.nonempty_iff_ne_empty.mpr hEmpty)
        obtain ⟨R, hR, hReq⟩ := Finset.exists_mem_eq_sup' hNonempty decompose
        have hRtop : decompose R = ⊤ := by
          rw [← hReq, Finset.sup'_eq_sup hNonempty, hsupTop]
        have hRnt := ih R (by have := card_lt_of_scc_neutral hAll hR; omega)
          (mem_sccsOf_iff.mp hR).2.1 hRtop
        intro hTerm
        apply hRnt
        intro m
        have hsub : R.IsSubVASS A :=
          ⟨(mem_sccsOf_iff.mp hR).1.1,
            (mem_sccsOf_iff.mp hR).1.2.trans (neutralTransitions_subset A)⟩
        have hle := termComplexity_le_of_sub hsub m
        intro hRmTop
        rw [hRmTop, top_le_iff] at hle
        exact hTerm m hle

/-- **Theorem `thm:nonterm`** (`main.tex:1055-1060`):
If Algorithm 1 returns `"non-terminating"` on a strongly connected VASS `A`, then `A` is
non-terminating. -/
theorem nonterm_of_classify_nonTerminating {A : VASS d Q} (hSC : A.StronglyConnected)
    (h : classifyVASS A = .nonTerminating) : ¬ A.IsTerminating :=
  nonterm_of_decompose_eq_top hSC ((classifyVASS_eq_nonTerminating_iff A).mp h)

/-! ### QRF Step Bounds and Theorem `thm:O-bound` (`main.tex:1065-1072`) -/

/-- A QRF `f` linearly bounds the number of `f`-ranked transitions occurring in any valid
computation (`main.tex:1263`). -/
theorem ranked_count_le_of_isQRF {A : VASS d Q} {f : LinearMapVASS d Q} (hf : f.IsQRF A) :
    ∃ C D : ℕ, ∀ (v₀ : Fin d → ℕ) (π : VPath A), A.IsValidComp v₀ π →
      (π.edges.countP fun t => decide (f.delta t ≤ -1)) ≤ C * vecSize v₀ + D := by
  have hS : A.states.Nonempty := A.states_nonempty
  let wMax : ℚ := A.states.sup' hS f.weight
  let wMin : ℚ := A.states.inf' hS f.weight
  let C : ℕ := Nat.ceil (∑ i : Fin d, f.normal i)
  let D : ℕ := Nat.ceil (wMax - wMin)
  refine ⟨C, D, fun v₀ π hv => ?_⟩
  have hEval := f.eval_compEndVec hv
  have hStartLe : f.eval π.start v₀ ≤ (∑ i : Fin d, f.normal i) * (vecSize v₀ : ℚ) + wMax := by
    rw [LinearMapVASS.eval_eq]
    have hsum : ∑ i : Fin d, f.normal i * (v₀ i : ℚ) ≤
        (∑ i : Fin d, f.normal i) * (vecSize v₀ : ℚ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_vecSize v₀ i)) (hf.1 i)
    have hw : f.weight π.start ≤ wMax := Finset.le_sup' f.weight π.start_mem
    linarith
  have hEndGe : wMin ≤ f.eval π.endState (A.compEndVec v₀ π) := by
    rw [LinearMapVASS.eval_eq]
    have hsum : 0 ≤ ∑ i : Fin d, f.normal i * (A.compEndVec v₀ π i : ℚ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hf.1 i) (Nat.cast_nonneg _)
    have hw : wMin ≤ f.weight π.endState := Finset.inf'_le f.weight π.endState_mem
    linarith
  have hDeltaLe : (π.edges.map f.delta).sum ≤
      -((π.edges.countP fun t => decide (f.delta t ≤ -1) : ℕ) : ℚ) := by
    have hfold : ∀ l : List (Transition d Q), (∀ t ∈ l, t ∈ A.transitions) →
        (l.map f.delta).sum ≤
          -((l.countP fun t => decide (f.delta t ≤ -1) : ℕ) : ℚ) := fun l hl => by
      induction l with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons]
        have ih' := ih fun x hx => hl x (List.mem_cons_of_mem e hx)
        by_cases hr : f.delta e ≤ -1
        · simp only [decide_eq_true hr, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          linarith
        · simp only [decide_eq_false hr, Bool.false_eq_true, ↓reduceIte, add_zero]
          linarith [hf.delta_nonpos (hl e List.mem_cons_self)]
    exact hfold π.edges π.edges_mem
  have hCountQ : ((π.edges.countP fun t => decide (f.delta t ≤ -1) : ℕ) : ℚ) ≤
      (C : ℚ) * (vecSize v₀ : ℚ) + (D : ℚ) := by
    have hC : ∑ i : Fin d, f.normal i ≤ (C : ℚ) := Nat.le_ceil _
    have hD : wMax - wMin ≤ (D : ℚ) := Nat.le_ceil _
    have h1 : (∑ i : Fin d, f.normal i) * (vecSize v₀ : ℚ) ≤ (C : ℚ) * (vecSize v₀ : ℚ) :=
      mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)
    linarith
  exact_mod_cast hCountQ

/-- A positive QRF `g` linearly bounds the counter size at every reachable configuration
(`main.tex:1265-1275`). -/
theorem vecSize_le_of_positive_isQRF {A : VASS d Q} {g : LinearMapVASS d Q}
    (hg : g.IsQRF A) (hpos : g.IsPositive) :
    ∃ α β : ℕ, 1 ≤ α ∧ ∀ (v₀ : Fin d → ℕ) (π : VPath A), A.IsValidComp v₀ π →
      vecSize (A.compEndVec v₀ π) ≤ α * vecSize v₀ + β := by
  by_cases hd0 : d = 0
  · refine ⟨1, 0, le_rfl, fun v₀ π _ => ?_⟩
    rw [vecSize_le_iff]
    intro i
    exact Fin.elim0 (hd0 ▸ i)
  · have hDne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩
    have hS : A.states.Nonempty := A.states_nonempty
    set cMin : ℚ := Finset.univ.inf' hDne g.normal
    let cMax : ℚ := Finset.univ.sup' hDne g.normal
    let wMax : ℚ := A.states.sup' hS g.weight
    let wMin : ℚ := A.states.inf' hS g.weight
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hDne g.normal
    have hcMinPos : 0 < cMin := by
      rw [show cMin = g.normal i₀ from hi₀]; exact hpos i₀
    let α : ℕ := max 1 (Nat.ceil ((d : ℚ) * cMax / cMin))
    let β : ℕ := Nat.ceil ((wMax - wMin) / cMin)
    refine ⟨α, β, le_max_left _ _, fun v₀ π hv => ?_⟩
    rw [vecSize_le_iff]
    intro j
    have hEval := g.eval_compEndVec hv
    have hSumNonpos : (π.edges.map g.delta).sum ≤ 0 := by
      have hfold : ∀ l : List (Transition d Q), (∀ t ∈ l, t ∈ A.transitions) →
          (l.map g.delta).sum ≤ 0 := fun l hl => by
        induction l with
        | nil => simp
        | cons e es ih =>
          simp only [List.map_cons, List.sum_cons]
          linarith [hg.delta_nonpos (hl e List.mem_cons_self),
            ih fun x hx => hl x (List.mem_cons_of_mem e hx)]
      exact hfold π.edges π.edges_mem
    have hGe : cMin * (A.compEndVec v₀ π j : ℚ) + wMin ≤
        g.eval π.endState (A.compEndVec v₀ π) := by
      rw [LinearMapVASS.eval_eq]
      have hterm : cMin * (A.compEndVec v₀ π j : ℚ) ≤
          ∑ i : Fin d, g.normal i * (A.compEndVec v₀ π i : ℚ) := by
        have hsingle := Finset.single_le_sum
          (f := fun i : Fin d => g.normal i * (A.compEndVec v₀ π i : ℚ))
          (fun i _ => mul_nonneg (hg.1 i) (Nat.cast_nonneg _)) (Finset.mem_univ j)
        have hmin : cMin * (A.compEndVec v₀ π j : ℚ) ≤
            g.normal j * (A.compEndVec v₀ π j : ℚ) :=
          mul_le_mul_of_nonneg_right (Finset.inf'_le g.normal (Finset.mem_univ j))
            (Nat.cast_nonneg _)
        exact hmin.trans hsingle
      have hw : wMin ≤ g.weight π.endState := Finset.inf'_le g.weight π.endState_mem
      linarith
    have hLe : g.eval π.start v₀ ≤ (d : ℚ) * cMax * (vecSize v₀ : ℚ) + wMax := by
      rw [LinearMapVASS.eval_eq]
      have hsum : ∑ i : Fin d, g.normal i * (v₀ i : ℚ) ≤
          (d : ℚ) * cMax * (vecSize v₀ : ℚ) := by
        calc ∑ i : Fin d, g.normal i * (v₀ i : ℚ)
            ≤ ∑ _ : Fin d, cMax * (vecSize v₀ : ℚ) :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul (Finset.le_sup' g.normal (Finset.mem_univ i))
                  (Nat.cast_le.mpr (le_vecSize v₀ i)) (Nat.cast_nonneg _)
                  (le_trans (hg.1 i) (Finset.le_sup' g.normal (Finset.mem_univ i)))
          _ = (d : ℚ) * cMax * (vecSize v₀ : ℚ) := by simp [mul_assoc]
      have hw : g.weight π.start ≤ wMax := Finset.le_sup' g.weight π.start_mem
      linarith
    have hjQ : (A.compEndVec v₀ π j : ℚ) ≤ (α : ℚ) * (vecSize v₀ : ℚ) + (β : ℚ) := by
      have hbound : cMin * (A.compEndVec v₀ π j : ℚ) ≤
          (d : ℚ) * cMax * (vecSize v₀ : ℚ) + (wMax - wMin) := by linarith
      have hdiv : (A.compEndVec v₀ π j : ℚ) ≤
          ((d : ℚ) * cMax / cMin) * (vecSize v₀ : ℚ) + (wMax - wMin) / cMin := by
        have h1 : (A.compEndVec v₀ π j : ℚ) ≤
            ((d : ℚ) * cMax * (vecSize v₀ : ℚ) + (wMax - wMin)) / cMin :=
          (le_div_iff₀' hcMinPos).mpr hbound
        have hsplit : ((d : ℚ) * cMax * (vecSize v₀ : ℚ) + (wMax - wMin)) / cMin =
            ((d : ℚ) * cMax / cMin) * (vecSize v₀ : ℚ) + (wMax - wMin) / cMin := by
          field_simp [hcMinPos.ne']
        linarith
      have hα : (d : ℚ) * cMax / cMin ≤ (α : ℚ) := by
        have h1 : (d : ℚ) * cMax / cMin ≤ (Nat.ceil ((d : ℚ) * cMax / cMin) : ℚ) := Nat.le_ceil _
        have h2 : (Nat.ceil ((d : ℚ) * cMax / cMin) : ℚ) ≤ (α : ℚ) := by
          exact_mod_cast le_max_right 1 (Nat.ceil ((d : ℚ) * cMax / cMin))
        exact h1.trans h2
      have hβ : (wMax - wMin) / cMin ≤ (β : ℚ) := Nat.le_ceil _
      have hmul := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg (vecSize v₀))
      linarith
    exact_mod_cast hjQ

/-- General splitting bound: if every valid `T'`-computation from `v` has length `≤ L(vecSize v)`
and final counter size `≤ S(vecSize v)`, then any valid computation with `≤ r` transitions outside
`T'` has length bounded by an explicit monotone function `B(vecSize v₀)`. -/
private theorem length_le_of_outside_count [DecidableEq Q] {A : VASS d Q}
    {T' : Finset (Transition d Q)}
    {L S : ℕ → ℕ} (hLmono : Monotone L) (hSmono : Monotone S)
    (hT' : ∀ (v : Fin d → ℕ) (π : VPath A),
      (∀ t ∈ π.edges, t ∈ T') → A.IsValidComp v π →
        π.length ≤ L (vecSize v) ∧ vecSize (A.compEndVec v π) ≤ S (vecSize v)) :
    ∀ (r : ℕ), ∃ B : ℕ → ℕ, Monotone B ∧
      ∀ (v₀ : Fin d → ℕ) (π : VPath A), A.IsValidComp v₀ π →
        (π.edges.countP fun t => decide (t ∉ T')) ≤ r →
        π.length ≤ B (vecSize v₀) := by
  intro r
  induction r with
  | zero =>
    refine ⟨L, hLmono, fun v₀ π hv hcnt => ?_⟩
    have hall : ∀ t ∈ π.edges, t ∈ T' := by
      intro t ht
      by_contra hnot
      have hpos : 0 < π.edges.countP fun x => decide (x ∉ T') :=
        List.countP_pos_iff.mpr ⟨t, ht, decide_eq_true hnot⟩
      omega
    exact (hT' v₀ π hall hv).1
  | succ r ih =>
    obtain ⟨B, hBmono, hB⟩ := ih
    let B' : ℕ → ℕ := fun s => L s + 1 + B (S s + A.maxUpdate)
    have hB'mono : Monotone B' := fun x y hxy =>
      Nat.add_le_add (Nat.add_le_add_right (hLmono hxy) 1)
        (hBmono (Nat.add_le_add_right (hSmono hxy) A.maxUpdate))
    refine ⟨B', hB'mono, fun v₀ π hv hcnt => ?_⟩
    by_cases hall : ∀ t ∈ π.edges, t ∈ T'
    · exact (hT' v₀ π hall hv).1.trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
    · let idxs : Finset ℕ := (Finset.range π.length).filter fun k =>
        ∃ hk : k < π.length, π.edges[k]'hk ∉ T'
      have hidxs : idxs.Nonempty := by
        push Not at hall
        obtain ⟨t, ht, hnot⟩ := hall
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ht
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hk, hget.symm ▸ hnot⟩⟩
      let k := idxs.min' hidxs
      have hkMem := Finset.min'_mem idxs hidxs
      obtain ⟨hkLt, hkOut⟩ := (Finset.mem_filter.mp hkMem).2
      have hkBefore : ∀ t ∈ (π.take k).edges, t ∈ T' := by
        intro t ht
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ht
        have hjk : j < k := by
          have : j < (π.edges.take k).length := hj
          rw [List.length_take] at this; omega
        have hjLt : j < π.length := lt_trans hjk hkLt
        have hget' : π.edges[j]'hjLt = t := by
          rw [← hget]
          simp only [VPath.take_edges, List.getElem_take]
          rfl
        by_contra hnot
        have hjMem : j ∈ idxs := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hjLt, hjLt, hget'.symm ▸ hnot⟩
        have := Finset.min'_le idxs j hjMem
        omega
      let e : Transition d Q := π.edges[k]'hkLt
      have heA : e ∈ A.transitions := π.edges_mem e (List.getElem_mem hkLt)
      let π₂ : VPath A := π.drop (k + 1)
      have hDropEq : (π.drop k).edges = e :: π₂.edges := by
        simp only [VPath.drop_edges, π₂, e]; exact List.drop_eq_getElem_cons hkLt
      have hSrcE : e.src = (π.take k).endState := by
        have hsp := (List.take_append_drop k π.edges).symm
        have hc := π.chain
        rw [hsp, isChainFrom_append, List.drop_eq_getElem_cons hkLt] at hc
        exact hc.2.1
      have hDstE : (VPath.single A e heA).endState = π₂.start := by
        have htake1 : (π.take (k + 1)).edges = (π.take k).edges ++ [e] := by
          simp only [VPath.take_edges, e]; exact List.take_succ_eq_append_getElem hkLt
        change e.dst = (π.take (k + 1)).endState
        simp only [VPath.endState_eq_chainEnd, htake1, chainEnd_append]; rfl
      have hSplitDrop : π.drop k = (VPath.single A e heA).append π₂ hDstE :=
        VPath.ext hSrcE.symm hDropEq
      have hvSplit := (isValidComp_append_iff (α := π.take k) (β := π.drop k) rfl).mp
        (by rw [π.take_append_drop k]; exact hv)
      let v₁ := A.compEndVec v₀ (π.take k)
      have hvE2 := (isValidComp_append_iff (α := VPath.single A e heA) (β := π₂) hDstE).mp
        (hSplitDrop ▸ hvSplit.2)
      let v₂ := A.compEndVec v₁ (VPath.single A e heA)
      have hPre := hT' v₀ (π.take k) hkBefore hvSplit.1
      have hv₂Le : vecSize v₂ ≤ S (vecSize v₀) + A.maxUpdate := by
        have hsingle : vecSize v₂ ≤ vecSize v₁ + A.maxUpdate := by
          rw [vecSize_le_iff]; intro i
          have hcast : (v₂ i : ℤ) = (v₁ i : ℤ) + e.update i := by
            simpa [v₂] using A.compEndVec_cast hvE2.1 i
          have hup := A.update_le_maxUpdate heA i
          have hvi := le_vecSize v₁ i
          omega
        exact hsingle.trans (Nat.add_le_add_right hPre.2 A.maxUpdate)
      have hEdgesSplit : π.edges = (π.take k).edges ++ e :: π₂.edges := by
        rw [← hDropEq]; exact (List.take_append_drop k π.edges).symm
      have hcnt₂ : (π₂.edges.countP fun t => decide (t ∉ T')) ≤ r := by
        have h1 := congrArg (List.countP fun t => decide (t ∉ T')) hEdgesSplit
        have heOut : decide (e ∉ T') = true := decide_eq_true hkOut
        simp only [List.countP_append, List.countP_cons, heOut, ↓reduceIte] at h1
        omega
      have hSuf := (hB v₂ π₂ hvE2.2 hcnt₂).trans (hBmono hv₂Le)
      have hLenEq : π.length = (π.take k).length + 1 + π₂.length := by
        simp only [VPath.length_eq_edges_length, hEdgesSplit, List.length_append, List.length_cons]
        omega
      dsimp [B']
      omega

/-- Every strongly connected VASS with `decompose A ≠ ⊤` is terminating (`thm:O-bound` Part 1). -/
theorem terminating_of_decompose_ne_top [NeZero d] {A : VASS d Q} (hSC : A.StronglyConnected)
    (hne : decompose A ≠ ⊤) : A.IsTerminating := by
  classical
  suffices h : ∀ n (A : VASS d Q), A.transitions.card ≤ n → A.StronglyConnected →
      decompose A ≠ ⊤ → A.IsTerminating from
    h A.transitions.card A le_rfl hSC hne
  intro n
  induction n with
  | zero =>
    intro A hcard _ _
    have := A.transitions_nonempty.card_pos; omega
  | succ n ih =>
    intro A hcard hSC hne
    by_cases hAll : neutralTransitions A = A.transitions
    · exact absurd (decompose_eq_top_of_all_neutral hAll) hne
    · obtain ⟨f, hfMax⟩ := exists_maxRankedQRF A
      have hfQRF : f.IsQRF A := ((isMaxRankedQRF_iff_ranked_eq A f).mp hfMax).1
      obtain ⟨Cf, Df, hCfDf⟩ := ranked_count_le_of_isQRF hfQRF
      by_cases hEmpty : neutralTransitions A = ∅
      · intro m
        have hle : A.termComplexity m ≤ ((Cf * m + Df : ℕ) : ℕ∞) := by
          rw [VASS.termComplexity_le_iff]
          intro p _ v hv π _ hvalid
          have hAllRank : ∀ e ∈ π.edges, f.delta e ≤ -1 := fun e he => by
            have heA := π.edges_mem e he
            rcases hfQRF.2 e heA with hr | hn
            · exact hr
            · have heN := (isMaxRankedQRF_neutral_iff hfMax heA).mp hn
              rw [hEmpty] at heN; simp at heN
          have hcntEq : (π.edges.countP fun t => decide (f.delta t ≤ -1)) = π.length := by
            rw [List.countP_eq_length.mpr fun e he => decide_eq_true (hAllRank e he)]; rfl
          have h1 := hCfDf v π hvalid
          rw [hcntEq, hv] at h1
          exact_mod_cast h1
        intro htop
        rw [htop, top_le_iff] at hle
        exact ENat.natCast_ne_top _ hle
      · rw [decompose_eq_one_add_sup hAll hEmpty] at hne
        have hSubTerm : ∀ R ∈ sccsOf A.states (neutralTransitions A), R.IsTerminating := by
          intro R hR
          have hRne : decompose R ≠ ⊤ := fun htop => by
            apply hne
            have hsupTop : (sccsOf A.states (neutralTransitions A)).sup decompose = ⊤ :=
              top_unique (htop ▸ Finset.le_sup hR)
            rw [hsupTop]; simp
          exact ih R (by have := card_lt_of_scc_neutral hAll hR; omega)
            (mem_sccsOf_iff.mp hR).2.1 hRne
        let B_len : ℕ → ℕ := fun s =>
          (sccsOf A.states (neutralTransitions A)).sup fun R => (R.termComplexity s).toNat
        let B_size : ℕ → ℕ := fun s => s + B_len s * A.maxUpdate
        have hLenMono : Monotone B_len := fun x y hxy =>
          Finset.sup_mono_fun fun R hR => by
            have hle := R.termComplexity_mono hxy
            rw [← ENat.natCast_toNat (hSubTerm R hR x),
              ← ENat.natCast_toNat (hSubTerm R hR y)] at hle
            exact_mod_cast hle
        have hSizeMono : Monotone B_size := fun x y hxy =>
          Nat.add_le_add hxy (Nat.mul_le_mul_right A.maxUpdate (hLenMono hxy))
        have hSCCB : ∀ R ∈ sccsOf A.states (neutralTransitions A),
            ∀ (v₀ : Fin d → ℕ) (π : VPath R), R.IsValidComp v₀ π →
              π.length ≤ B_len (vecSize v₀) ∧
                vecSize (R.compEndVec v₀ π) ≤ B_size (vecSize v₀) := by
          intro R hR v₀ π hv
          have hlen1 := R.length_le_termComplexity hv
          rw [← ENat.natCast_toNat (hSubTerm R hR (vecSize v₀))] at hlen1
          have hlen2 : π.length ≤ (R.termComplexity (vecSize v₀)).toNat := by exact_mod_cast hlen1
          have hlen : π.length ≤ B_len (vecSize v₀) :=
            hlen2.trans (Finset.le_sup (f := fun R' : VASS d Q =>
              (R'.termComplexity (vecSize v₀)).toNat) hR)
          refine ⟨hlen, ?_⟩
          rw [vecSize_le_iff]; intro i
          have hcast := R.compEndVec_cast hv i
          have hsub : R.transitions ⊆ A.transitions :=
            (mem_sccsOf_iff.mp hR).1.2.trans (neutralTransitions_subset A)
          have hRmax : R.maxUpdate ≤ A.maxUpdate := Finset.sup_mono hsub
          have heff := π.effect_le_length_mul_maxUpdate i
          have hvi : (v₀ i : ℤ) ≤ (vecSize v₀ : ℤ) := Int.ofNat_le.mpr (le_vecSize v₀ i)
          have hprod : (π.length : ℤ) * (R.maxUpdate : ℤ) ≤
              (B_len (vecSize v₀) : ℤ) * (A.maxUpdate : ℤ) := by
            exact_mod_cast Nat.mul_le_mul hlen hRmax
          have hZ : (R.compEndVec v₀ π i : ℤ) ≤ (B_size (vecSize v₀) : ℤ) := by
            rw [hcast]; dsimp [B_size]; linarith
          exact Int.ofNat_le.mp hZ
        let L_Tf : ℕ → ℕ := fun s =>
          A.states.card * (B_len ((fun x => B_size x + A.maxUpdate)^[A.states.card] s) + 1)
        let S_Tf : ℕ → ℕ := fun s => (fun x => B_size x + A.maxUpdate)^[A.states.card] s
        have hStepMono : Monotone (fun x => B_size x + A.maxUpdate) := fun x y hxy =>
          Nat.add_le_add_right (hSizeMono hxy) A.maxUpdate
        have hS_Tf_mono : Monotone S_Tf := hStepMono.iterate A.states.card
        have hL_Tf_mono : Monotone L_Tf := fun x y hxy =>
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (hLenMono (hS_Tf_mono hxy)) 1)
        have hTfBound : ∀ (v : Fin d → ℕ) (π : VPath A),
            (∀ t ∈ π.edges, t ∈ neutralTransitions A) → A.IsValidComp v π →
              π.length ≤ L_Tf (vecSize v) ∧ vecSize (A.compEndVec v π) ≤ S_Tf (vecSize v) :=
          fun v π hT' hv =>
            scc_path_bound hLenMono hSizeMono (fun s => Nat.le_add_right s _) hSCCB v π hT' hv
        intro m
        obtain ⟨B, _, hB⟩ := length_le_of_outside_count hL_Tf_mono hS_Tf_mono
          hTfBound (Cf * m + Df)
        have hle : A.termComplexity m ≤ (B m : ℕ∞) := by
          rw [VASS.termComplexity_le_iff]
          intro p _ v hv π _ hvalid
          have hcntEq : (π.edges.countP fun t => decide (t ∉ neutralTransitions A)) =
              (π.edges.countP fun t => decide (f.delta t ≤ -1)) := by
            have hfold : ∀ l : List (Transition d Q), (∀ t ∈ l, t ∈ A.transitions) →
                (l.countP fun t => decide (t ∉ neutralTransitions A)) =
                (l.countP fun t => decide (f.delta t ≤ -1)) := fun l hl => by
              induction l with
              | nil => simp
              | cons e es ih =>
                have heA := hl e List.mem_cons_self
                have hiff : e ∉ neutralTransitions A ↔ f.delta e ≤ -1 := by
                  rw [← isMaxRankedQRF_neutral_iff hfMax heA]
                  constructor
                  · intro hn
                    rcases hfQRF.2 e heA with hr | hneut
                    · exact hr
                    · exact absurd hneut hn
                  · intro hr hn
                    rw [LinearMapVASS.isNeutral_iff] at hn
                    linarith
                simp only [List.countP_cons, hiff]
                rw [ih fun x hx => hl x (List.mem_cons_of_mem e hx)]
            exact hfold π.edges π.edges_mem
          have hcntLe : (π.edges.countP fun t => decide (t ∉ neutralTransitions A)) ≤
              Cf * m + Df := by
            rw [hcntEq, ← hv]; exact hCfDf v π hvalid
          have h1 := hB v π hvalid hcntLe
          rw [hv] at h1
          exact_mod_cast h1
        intro htop
        rw [htop, top_le_iff] at hle
        exact ENat.natCast_ne_top _ hle

/-- Splitting bound when every intermediate counter size is globally bounded by `M`. -/
private theorem length_le_of_outside_count_uniform [DecidableEq Q] {A : VASS d Q}
    {T' : Finset (Transition d Q)} {M L : ℕ}
    (hSeg : ∀ (v : Fin d → ℕ) (π : VPath A),
      vecSize v ≤ M → (∀ t ∈ π.edges, t ∈ T') → A.IsValidComp v π → π.length ≤ L) :
    ∀ (r : ℕ) (v₀ : Fin d → ℕ) (π : VPath A),
      A.IsValidComp v₀ π →
      (∀ j ≤ π.length, vecSize (A.compEndVec v₀ (π.take j)) ≤ M) →
      (π.edges.countP fun t => decide (t ∉ T')) ≤ r →
      π.length ≤ (r + 1) * (L + 1) := by
  intro r
  induction r with
  | zero =>
    intro v₀ π hv hM hcnt
    have hall : ∀ t ∈ π.edges, t ∈ T' := fun t ht => by
      by_contra hnot
      have hpos : 0 < π.edges.countP fun x => decide (x ∉ T') :=
        List.countP_pos_iff.mpr ⟨t, ht, decide_eq_true hnot⟩
      omega
    have hv₀ : vecSize v₀ ≤ M := by
      have h0 := hM 0 (Nat.zero_le _)
      have heq : A.compEndVec v₀ (π.take 0) = v₀ := by
        funext i; simp [VASS.compEndVec_eq_toNat, VPath.effect_eq_sum, VPath.take_edges]
      rwa [heq] at h0
    have h1 := hSeg v₀ π hv₀ hall hv
    omega
  | succ r ih =>
    intro v₀ π hv hM hcnt
    by_cases hall : ∀ t ∈ π.edges, t ∈ T'
    · have hv₀ : vecSize v₀ ≤ M := by
        have h0 := hM 0 (Nat.zero_le _)
        have heq : A.compEndVec v₀ (π.take 0) = v₀ := by
          funext i; simp [VASS.compEndVec_eq_toNat, VPath.effect_eq_sum, VPath.take_edges]
        rwa [heq] at h0
      have h1 := hSeg v₀ π hv₀ hall hv
      have h2 : L + 1 ≤ (r + 1 + 1) * (L + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    · let idxs : Finset ℕ := (Finset.range π.length).filter fun k =>
        ∃ hk : k < π.length, π.edges[k]'hk ∉ T'
      have hidxs : idxs.Nonempty := by
        push Not at hall
        obtain ⟨t, ht, hnot⟩ := hall
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ht
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hk, hget.symm ▸ hnot⟩⟩
      let k := idxs.min' hidxs
      have hkMem := Finset.min'_mem idxs hidxs
      obtain ⟨hkLt, hkOut⟩ := (Finset.mem_filter.mp hkMem).2
      have hkBefore : ∀ t ∈ (π.take k).edges, t ∈ T' := fun t ht => by
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ht
        have hjk : j < k := by
          have : j < (π.edges.take k).length := hj
          rw [List.length_take] at this; omega
        have hjLt : j < π.length := lt_trans hjk hkLt
        have hget' : π.edges[j]'hjLt = t := by
          rw [← hget]
          simp only [VPath.take_edges, List.getElem_take]
          rfl
        by_contra hnot
        have hjMem : j ∈ idxs := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hjLt, hjLt, hget'.symm ▸ hnot⟩
        have := Finset.min'_le idxs j hjMem
        omega
      let e : Transition d Q := π.edges[k]'hkLt
      have heA : e ∈ A.transitions := π.edges_mem e (List.getElem_mem hkLt)
      let π₂ : VPath A := π.drop (k + 1)
      have hDropEq : (π.drop k).edges = e :: π₂.edges := by
        simp only [VPath.drop_edges, π₂, e]; exact List.drop_eq_getElem_cons hkLt
      have hSrcE : e.src = (π.take k).endState := by
        have hsp := (List.take_append_drop k π.edges).symm
        have hc := π.chain
        rw [hsp, isChainFrom_append, List.drop_eq_getElem_cons hkLt] at hc
        exact hc.2.1
      have hDstE : (VPath.single A e heA).endState = π₂.start := by
        have htake1 : (π.take (k + 1)).edges = (π.take k).edges ++ [e] := by
          simp only [VPath.take_edges, e]; exact List.take_succ_eq_append_getElem hkLt
        change e.dst = (π.take (k + 1)).endState
        simp only [VPath.endState_eq_chainEnd, htake1, chainEnd_append]; rfl
      have hSplitDrop : π.drop k = (VPath.single A e heA).append π₂ hDstE :=
        VPath.ext hSrcE.symm hDropEq
      have hvSplit := (isValidComp_append_iff (α := π.take k) (β := π.drop k) rfl).mp
        (by rw [π.take_append_drop k]; exact hv)
      let v₁ := A.compEndVec v₀ (π.take k)
      have hvE2 := (isValidComp_append_iff (α := VPath.single A e heA) (β := π₂) hDstE).mp
        (hSplitDrop ▸ hvSplit.2)
      let v₂ := A.compEndVec v₁ (VPath.single A e heA)
      have hv₀ : vecSize v₀ ≤ M := by
        have h0 := hM 0 (Nat.zero_le _)
        have heq : A.compEndVec v₀ (π.take 0) = v₀ := by
          funext i; simp [VASS.compEndVec_eq_toNat, VPath.effect_eq_sum, VPath.take_edges]
        rwa [heq] at h0
      have hPreLen : (π.take k).length ≤ L := hSeg v₀ (π.take k) hv₀ hkBefore hvSplit.1
      have hEdgesSplit : π.edges = (π.take k).edges ++ e :: π₂.edges := by
        rw [← hDropEq]; exact (List.take_append_drop k π.edges).symm
      have hcnt₂ : (π₂.edges.countP fun t => decide (t ∉ T')) ≤ r := by
        have h1 := congrArg (List.countP fun t => decide (t ∉ T')) hEdgesSplit
        have heOut : decide (e ∉ T') = true := decide_eq_true hkOut
        simp only [List.countP_append, List.countP_cons, heOut, ↓reduceIte] at h1
        omega
      have hM₂ : ∀ j ≤ π₂.length, vecSize (A.compEndVec v₂ (π₂.take j)) ≤ M := by
        intro j hj
        have hπ₂len : π₂.length = π.length - (k + 1) := by
          simp [π₂, VPath.drop_length]
        have hkjLe : k + 1 + j ≤ π.length := by omega
        have hEqVec : A.compEndVec v₂ (π₂.take j) = A.compEndVec v₀ (π.take (k + 1 + j)) := by
          funext i
          have htakeEq : (π.take (k + 1 + j)).edges =
              (π.take k).edges ++ e :: (π₂.take j).edges := by
            simp only [VPath.take_edges, π₂, VPath.drop_edges]
            conv_lhs => rw [← List.take_append_drop (k + 1) π.edges]
            rw [List.take_append, List.take_of_length_le (by simp)]
            have hm : (π.edges.take (k + 1)).length = k + 1 := by
              rw [List.length_take]; exact Nat.min_eq_left (by change k + 1 ≤ π.length; omega)
            rw [hm, Nat.add_sub_cancel_left]
            have h1 : π.edges.take (k + 1) = π.edges.take k ++ [e] :=
              List.take_succ_eq_append_getElem hkLt
            rw [h1, List.append_assoc, List.singleton_append]
          have heff : (π.take (k + 1 + j)).effect i =
              (π.take k).effect i + e.update i + (π₂.take j).effect i := by
            simp only [VPath.effect_eq_sum, htakeEq, List.map_append, List.map_cons,
              List.sum_append, List.sum_cons]
            ring
          have hc1 := A.compEndVec_cast hvSplit.1 i
          have hc2 := A.compEndVec_cast hvE2.1 i
          have hce : (v₂ i : ℤ) = (v₀ i : ℤ) + (π.take k).effect i + e.update i := by
            change (A.compEndVec v₁ (VPath.single A e heA) i : ℤ) = _
            rw [hc2, VPath.single_effect, hc1]
          simp only [VASS.compEndVec_eq_toNat]
          rw [heff, hce]
          congr 1; ring
        rw [hEqVec]
        exact hM (k + 1 + j) hkjLe
      have hSufLen := ih v₂ π₂ hvE2.2 hM₂ hcnt₂
      have hLenEq : π.length = (π.take k).length + 1 + π₂.length := by
        simp only [VPath.length_eq_edges_length, hEdgesSplit, List.length_append, List.length_cons]
        omega
      have hMul : (r + 1 + 1) * (L + 1) = (L + 1) + (r + 1) * (L + 1) := by ring
      omega

private theorem affine_iter_le (a b k s : ℕ) (ha : 1 ≤ a) :
    (fun x => a * x + b)^[k] s ≤ a ^ k * s + k * a ^ k * b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hmul := Nat.mul_le_mul_left a ih
    have hpow : 1 ≤ a ^ (k + 1) := Nat.one_le_pow (k + 1) a ha
    have h1 : a * (a ^ k * s + k * a ^ k * b) + b =
        a ^ (k + 1) * s + k * a ^ (k + 1) * b + b := by ring
    have h2 : b ≤ a ^ (k + 1) * b := Nat.le_mul_of_pos_left b hpow
    have h3 : a ^ (k + 1) * s + (k + 1) * a ^ (k + 1) * b =
        a ^ (k + 1) * s + k * a ^ (k + 1) * b + a ^ (k + 1) * b := by ring
    omega

/-- Explicit polynomial length bound `C * (vecSize v₀ + 1)^k` when `decompose A = k` and `A`
admits a positive QRF (`thm:O-bound` Part 2). -/
theorem poly_length_bound_of_decompose_and_posQRF {A : VASS d Q}
    {k : ℕ} (hk : decompose A = k)
    {g : LinearMapVASS d Q} (hg : g.IsQRF A) (hgPos : g.IsPositive) :
    ∃ C : ℕ, ∀ (v₀ : Fin d → ℕ) (π : VPath A), A.IsValidComp v₀ π →
      π.length ≤ C * (vecSize v₀ + 1) ^ k := by
  classical
  suffices h : ∀ n (A : VASS d Q) (k : ℕ), A.transitions.card ≤ n →
      decompose A = k →
      ∀ (g : LinearMapVASS d Q), g.IsQRF A → g.IsPositive →
      ∃ C : ℕ, ∀ (v₀ : Fin d → ℕ) (π : VPath A), A.IsValidComp v₀ π →
        π.length ≤ C * (vecSize v₀ + 1) ^ k from
    h A.transitions.card A k le_rfl hk g hg hgPos
  intro n
  induction n with
  | zero =>
    intro A _ hcard _
    have := A.transitions_nonempty.card_pos; omega
  | succ n ih =>
    intro A k hcard hk g hg hgPos
    by_cases hAll : neutralTransitions A = A.transitions
    · rw [decompose_eq_top_of_all_neutral hAll] at hk
      exact absurd hk.symm (ENat.natCast_ne_top k)
    · obtain ⟨f, hfMax⟩ := exists_maxRankedQRF A
      have hfQRF : f.IsQRF A := ((isMaxRankedQRF_iff_ranked_eq A f).mp hfMax).1
      obtain ⟨Cf, Df, hCfDf⟩ := ranked_count_le_of_isQRF hfQRF
      by_cases hEmpty : neutralTransitions A = ∅
      · rw [decompose_eq_one_of_neutral_empty hEmpty] at hk
        have hk1 : k = 1 := (Nat.cast_injective hk).symm
        subst hk1
        refine ⟨Cf + Df, fun v₀ π hv => ?_⟩
        have hAllRank : ∀ e ∈ π.edges, f.delta e ≤ -1 := fun e he => by
          have heA := π.edges_mem e he
          rcases hfQRF.2 e heA with hr | hn
          · exact hr
          · have heN := (isMaxRankedQRF_neutral_iff hfMax heA).mp hn
            rw [hEmpty] at heN; simp at heN
        have hcntEq : (π.edges.countP fun t => decide (f.delta t ≤ -1)) = π.length := by
          rw [List.countP_eq_length.mpr fun e he => decide_eq_true (hAllRank e he)]; rfl
        have h1 := hCfDf v₀ π hv
        rw [hcntEq] at h1
        have h2 : Cf * vecSize v₀ + Df ≤ (Cf + Df) * (vecSize v₀ + 1) ^ 1 := by
          rw [pow_one]; nlinarith
        exact h1.trans h2
      · rw [decompose_eq_one_add_sup hAll hEmpty] at hk
        have hSupNe : (sccsOf A.states (neutralTransitions A)).sup decompose ≠ ⊤ := fun htop => by
          rw [htop] at hk; simp at hk
        let m : ℕ := ((sccsOf A.states (neutralTransitions A)).sup decompose).toNat
        have hkEq : k = m + 1 := by
          rw [← ENat.natCast_toNat hSupNe] at hk
          have : (1 + m : ℕ) = k := Nat.cast_injective (by simpa [Nat.cast_add] using hk)
          omega
        have hSubEx : ∀ R : sccsOf A.states (neutralTransitions A),
            ∃ CR : ℕ, ∀ (v : Fin d → ℕ) (π : VPath R.1), R.1.IsValidComp v π →
              π.length ≤ CR * (vecSize v + 1) ^ m := fun R => by
          have hRsub : R.1.IsSubVASS A :=
            ⟨(mem_sccsOf_iff.mp R.2).1.1,
              (mem_sccsOf_iff.mp R.2).1.2.trans (neutralTransitions_subset A)⟩
          have hRle : decompose R.1 ≤ (m : ℕ∞) := by
            rw [ENat.natCast_toNat hSupNe]
            exact Finset.le_sup (f := decompose) R.2
          have hRne : decompose R.1 ≠ ⊤ := fun htop => by
            rw [htop, top_le_iff] at hRle; exact ENat.natCast_ne_top m hRle
          let kR : ℕ := (decompose R.1).toNat
          have hkR : decompose R.1 = kR := (ENat.natCast_toNat hRne).symm
          have hkRle : kR ≤ m := by rw [hkR] at hRle; exact_mod_cast hRle
          obtain ⟨CR, hCR⟩ := ih R.1 kR (by have := card_lt_of_scc_neutral hAll R.2; omega)
            hkR g (hg.of_subVASS hRsub) hgPos
          refine ⟨CR, fun v π hv => (hCR v π hv).trans ?_⟩
          exact Nat.mul_le_mul_left CR (Nat.pow_le_pow_right (Nat.succ_pos _) hkRle)
        choose CR hCR using hSubEx
        let Cmax : ℕ := Finset.univ.sup CR
        obtain ⟨α, β, hα1, hαβ⟩ := vecSize_le_of_positive_isQRF hg hgPos
        let B_len : ℕ → ℕ := fun s => Cmax * (s + 1) ^ m
        let B_size : ℕ → ℕ := fun s => α * s + β
        have hLenMono : Monotone B_len := fun x y hxy =>
          Nat.mul_le_mul_left Cmax (Nat.pow_le_pow_left (Nat.add_le_add_right hxy 1) m)
        have hSizeMono : Monotone B_size := fun x y hxy =>
          Nat.add_le_add_right (Nat.mul_le_mul_left α hxy) β
        have hSizeGe : ∀ s, s ≤ B_size s := fun s => by
          dsimp [B_size]
          have : 1 * s ≤ α * s := Nat.mul_le_mul_right s hα1
          omega
        have hSCCB : ∀ R ∈ sccsOf A.states (neutralTransitions A),
            ∀ (v : Fin d → ℕ) (π : VPath R), R.IsValidComp v π →
              π.length ≤ B_len (vecSize v) ∧ vecSize (R.compEndVec v π) ≤ B_size (vecSize v) := by
          intro R hR v π hv
          have hsub : R.IsSubVASS A :=
            ⟨(mem_sccsOf_iff.mp hR).1.1,
              (mem_sccsOf_iff.mp hR).1.2.trans (neutralTransitions_subset A)⟩
          have hC1 : CR ⟨R, hR⟩ ≤ Cmax := Finset.le_sup (Finset.mem_univ _)
          refine ⟨(hCR ⟨R, hR⟩ v π hv).trans (Nat.mul_le_mul_right _ hC1), ?_⟩
          have hvA : A.IsValidComp v (π.mapSub hsub.1 hsub.2) := (isValidComp_sub hsub).mpr hv
          exact hαβ v (π.mapSub hsub.1 hsub.2) hvA
        let Qcard : ℕ := A.states.card
        let γ : ℕ := α ^ Qcard
        let δ : ℕ := Qcard * α ^ Qcard * (β + A.maxUpdate)
        have hSegBound : ∀ (v : Fin d → ℕ) (π : VPath A),
            (∀ t ∈ π.edges, t ∈ neutralTransitions A) → A.IsValidComp v π →
              π.length ≤ Qcard * (Cmax * (γ * vecSize v + δ + 1) ^ m + 1) := by
          intro v π hT' hv
          have h1 := (scc_path_bound hLenMono hSizeMono hSizeGe hSCCB v π hT' hv).1
          have hiter : (fun s => B_size s + A.maxUpdate)^[Qcard] (vecSize v) ≤
              γ * vecSize v + δ := by
            have hfun : (fun s => B_size s + A.maxUpdate) =
                fun s => α * s + (β + A.maxUpdate) := by
              funext s; dsimp [B_size]; ring
            rw [hfun]
            exact affine_iter_le α (β + A.maxUpdate) Qcard (vecSize v) hα1
          exact h1.trans (Nat.mul_le_mul_left Qcard (Nat.add_le_add_right (hLenMono hiter) 1))
        let K₁ : ℕ := γ * α + γ * β + δ + 1
        let Lconst : ℕ := Qcard * (Cmax * K₁ ^ m + 1) + 1
        let Ctot : ℕ := (Cf + Df + 1) * Lconst
        refine ⟨Ctot, fun v₀ π hv => ?_⟩
        let M : ℕ := α * vecSize v₀ + β
        let L : ℕ := Qcard * (Cmax * (γ * M + δ + 1) ^ m + 1)
        have hSegM : ∀ (v : Fin d → ℕ) (π' : VPath A),
            vecSize v ≤ M → (∀ t ∈ π'.edges, t ∈ neutralTransitions A) →
            A.IsValidComp v π' → π'.length ≤ L := fun v π' hvM hT' hv' =>
          (hSegBound v π' hT' hv').trans <|
            Nat.mul_le_mul_left Qcard <| Nat.add_le_add_right
              (Nat.mul_le_mul_left Cmax
                (Nat.pow_le_pow_left
                  (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left γ hvM) δ) 1) m))
              1
        have hMpref : ∀ j ≤ π.length, vecSize (A.compEndVec v₀ (π.take j)) ≤ M := fun j _ => by
          have hvTake := ((isValidComp_append_iff (α := π.take j) (β := π.drop j) rfl).mp
            (by rw [π.take_append_drop j]; exact hv)).1
          exact hαβ v₀ (π.take j) hvTake
        have hcntEq : (π.edges.countP fun t => decide (t ∉ neutralTransitions A)) =
            (π.edges.countP fun t => decide (f.delta t ≤ -1)) := by
          have hfold : ∀ l : List (Transition d Q), (∀ t ∈ l, t ∈ A.transitions) →
              (l.countP fun t => decide (t ∉ neutralTransitions A)) =
              (l.countP fun t => decide (f.delta t ≤ -1)) := fun l hl => by
            induction l with
            | nil => simp
            | cons e es ih =>
              have heA := hl e List.mem_cons_self
              have hiff : e ∉ neutralTransitions A ↔ f.delta e ≤ -1 := by
                rw [← isMaxRankedQRF_neutral_iff hfMax heA]
                constructor
                · intro hn
                  rcases hfQRF.2 e heA with hr | hneut
                  · exact hr
                  · exact absurd hneut hn
                · intro hr hn
                  rw [LinearMapVASS.isNeutral_iff] at hn
                  linarith
              simp only [List.countP_cons, hiff]
              rw [ih fun x hx => hl x (List.mem_cons_of_mem e hx)]
          exact hfold π.edges π.edges_mem
        have hcntLe : (π.edges.countP fun t => decide (t ∉ neutralTransitions A)) ≤
            Cf * vecSize v₀ + Df := by
          rw [hcntEq]; exact hCfDf v₀ π hv
        have hLen := length_le_of_outside_count_uniform hSegM (Cf * vecSize v₀ + Df) v₀ π
          hv hMpref hcntLe
        have hLin1 : γ * M + δ + 1 ≤ K₁ * (vecSize v₀ + 1) := by
          have h1 : γ * M + δ + 1 = γ * α * vecSize v₀ + (γ * β + δ + 1) := by
            dsimp [M]; ring
          have h2 : K₁ * (vecSize v₀ + 1) =
              γ * α * vecSize v₀ + (γ * β + δ + 1) * vecSize v₀ + γ * α + (γ * β + δ + 1) := by
            dsimp [K₁]; ring
          omega
        have hPow1 : (γ * M + δ + 1) ^ m ≤ K₁ ^ m * (vecSize v₀ + 1) ^ m := by
          rw [← mul_pow]; exact Nat.pow_le_pow_left hLin1 m
        have hLle : L + 1 ≤ Lconst * (vecSize v₀ + 1) ^ m := by
          have hpos : 1 ≤ (vecSize v₀ + 1) ^ m := Nat.one_le_pow m _ (Nat.succ_pos _)
          dsimp [L, Lconst]
          have hmul : Cmax * (γ * M + δ + 1) ^ m ≤ Cmax * K₁ ^ m * (vecSize v₀ + 1) ^ m := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left Cmax hPow1
          have hstep1 : Qcard * (Cmax * (γ * M + δ + 1) ^ m + 1) + 1 ≤
              Qcard * (Cmax * K₁ ^ m * (vecSize v₀ + 1) ^ m + (vecSize v₀ + 1) ^ m) +
                (vecSize v₀ + 1) ^ m := by
            have := Nat.mul_le_mul_left Qcard (Nat.add_le_add hmul hpos)
            omega
          have hstep2 : Qcard * (Cmax * K₁ ^ m * (vecSize v₀ + 1) ^ m + (vecSize v₀ + 1) ^ m) +
              (vecSize v₀ + 1) ^ m =
              (Qcard * (Cmax * K₁ ^ m + 1) + 1) * (vecSize v₀ + 1) ^ m := by ring
          omega
        have hRle : Cf * vecSize v₀ + Df + 1 ≤ (Cf + Df + 1) * (vecSize v₀ + 1) := by nlinarith
        rw [hkEq, pow_succ']
        have hprod := Nat.mul_le_mul hRle hLle
        have hrearr : (Cf + Df + 1) * (vecSize v₀ + 1) * (Lconst * (vecSize v₀ + 1) ^ m) =
            Ctot * ((vecSize v₀ + 1) * (vecSize v₀ + 1) ^ m) := by
          dsimp [Ctot]; ring
        exact hLen.trans (hprod.trans_eq hrearr)

/-- **Theorem `thm:O-bound`** (`main.tex:1065-1072`):
If Algorithm 1 returns `(k, tight)` on a strongly connected VASS `A`, then `1 ≤ k ≤ d`, `A` is
terminating, and if `tight = true` then `termComplexity(n) ∈ O(n^k)`. -/
theorem terminating_and_bigO_of_classify_bound [NeZero d] {A : VASS d Q}
    (hSC : A.StronglyConnected) {k : ℕ} {tight : Bool}
    (h : classifyVASS A = .bound k tight) :
    (1 ≤ k ∧ k ≤ d) ∧ A.IsTerminating ∧
      (tight = true → IsBigO A.termComplexity (fun n => n ^ k)) := by
  obtain ⟨hk, htight⟩ := (classifyVASS_eq_bound_iff A k tight).mp h
  have hrange := decompose_range_of_eq_nat hSC hk
  have hne : decompose A ≠ ⊤ := by rw [hk]; exact ENat.natCast_ne_top k
  have hTerm := terminating_of_decompose_ne_top hSC hne
  refine ⟨hrange, hTerm, fun ht => ?_⟩
  obtain ⟨g, hgQRF, hgPos⟩ := htight.mp ht
  obtain ⟨C, hC⟩ := poly_length_bound_of_decompose_and_posQRF hk hgQRF hgPos
  refine ⟨((C * 2 ^ k + 1 : ℕ) : ℝ), Nat.cast_pos.mpr (Nat.succ_pos _), 1, fun n hn => ?_⟩
  have hle : A.termComplexity n ≤ ((C * (n + 1) ^ k : ℕ) : ℕ∞) := by
    rw [VASS.termComplexity_le_iff]
    intro p _ v hv π _ hvalid
    have h1 := hC v π hvalid
    rw [hv] at h1
    exact_mod_cast h1
  refine ⟨(A.termComplexity n).toNat, (ENat.natCast_toNat (hTerm n)).symm, ?_⟩
  rw [← ENat.natCast_toNat (hTerm n)] at hle
  have hNat : (A.termComplexity n).toNat ≤ C * (n + 1) ^ k := by exact_mod_cast hle
  have hn2 : n + 1 ≤ 2 * n := by omega
  have hpow : (n + 1) ^ k ≤ 2 ^ k * n ^ k := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hn2 k
  have hNat2 : C * (n + 1) ^ k ≤ (C * 2 ^ k + 1) * n ^ k := by
    have h1 := Nat.mul_le_mul_left C hpow
    have h2 : C * (2 ^ k * n ^ k) = (C * 2 ^ k) * n ^ k := by ring
    have h3 : (C * 2 ^ k) * n ^ k ≤ (C * 2 ^ k + 1) * n ^ k :=
      Nat.mul_le_mul_right (n ^ k) (Nat.le_succ _)
    omega
  exact_mod_cast hNat.trans hNat2

end Papers.arxiv_1804_10985
