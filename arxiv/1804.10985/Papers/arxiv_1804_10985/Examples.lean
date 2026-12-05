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

public import Papers.arxiv_1804_10985.LowerBound
public import Papers.arxiv_1804_10985.PolyTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete VASS Benchmarks, Non-Vacuity Witnesses, and Recursion-Depth Witness

Formalizes the paper's benchmark VASSs and witnesses under standard Lean axioms (with zero
`native_decide`):

* `vassProg` (Figure 1(b), `main.tex:350-369, 414-422, 546-565`): a 2-dimensional, 2-state strongly
  connected VASS with linear termination complexity (`Θ(n)`) and explicit positive ranking function.
* `vassCS` (Figure 2(b), `main.tex:371-410, 424-434`): a 3-dimensional, 2-state strongly connected
  VASS modeling a parameterized concurrent system with quadratic termination complexity (`Θ(n^2)`).
* `vassDepthCounterexample`: a 1-dimensional, 2-state strongly connected non-terminating VASS
  satisfying all standing hypotheses of Section 4 (`d = 1 ≥ 1`, strongly connected) whose recursion
  depth in `Decompose` equals `1 = d` (refuting the strict `< d` claim of
  `thm:termination-dimension` for non-terminating inputs while matching `decomposeDepth_le_dim` and
  `decomposeDepth_lt_dim_of_ne_top`).

## Main definitions

* `Papers.arxiv_1804_10985.vassProg`, `Papers.arxiv_1804_10985.vassProgInstance`:
  VASS `A_prog` from Figure 1(b).
* `Papers.arxiv_1804_10985.vassCS`, `Papers.arxiv_1804_10985.vassCSPosQRF`:
  VASS `A_CS` from Figure 2(b) and its positive QRF.
* `Papers.arxiv_1804_10985.vassDepthCounterexample`: strongly connected `d = 1` non-terminating
  VASS witnessing `decomposeDepth = d`.

## Main results

* `Papers.arxiv_1804_10985.vassProg_classify`, `Papers.arxiv_1804_10985.vassProg_theta_linear`:
  `vassProg` is classified as `(1, true)` and has `Θ(n)` termination complexity.
* `Papers.arxiv_1804_10985.vassCS_classify`, `Papers.arxiv_1804_10985.vassCS_theta_quadratic`:
  `vassCS` is classified as `(2, true)` and has `Θ(n^2)` termination complexity.
* `Papers.arxiv_1804_10985.vassDepthCounterexample_depth_eq_dim`:
  `vassDepthCounterexample` is strongly connected, non-terminating, and achieves
  `decomposeDepth vassDepthCounterexample = 1` (`= d`, refuting `< d` on non-terminating inputs).
-/

public section

namespace Papers.arxiv_1804_10985

open Finset VASS

/-! ### Helper Constructors for Concrete Small Paths -/

private def mkSinglePath {d : ℕ} {Q : Type*} (A : VASS d Q) (t : Transition d Q)
    (ht : t ∈ A.transitions) : VPath A where
  start := t.src
  start_mem := A.src_mem t ht
  edges := [t]
  edges_mem := fun _ hx => by rw [List.mem_singleton.mp hx]; exact ht
  chain := ⟨rfl, trivial⟩

private def mkTwoPath {d : ℕ} {Q : Type*} (A : VASS d Q) (t₁ t₂ : Transition d Q)
    (ht₁ : t₁ ∈ A.transitions) (ht₂ : t₂ ∈ A.transitions) (hlink : t₁.dst = t₂.src) : VPath A where
  start := t₁.src
  start_mem := A.src_mem t₁ ht₁
  edges := [t₁, t₂]
  edges_mem := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx2
    · exact ht₁
    · rw [List.mem_singleton.mp hx2]; exact ht₂
  chain := ⟨rfl, hlink.symm, trivial⟩

private theorem mkSinglePath_length {d : ℕ} {Q : Type*} (A : VASS d Q) (t : Transition d Q)
    (ht : t ∈ A.transitions) : (mkSinglePath A t ht).length = 1 := rfl

private theorem mkTwoPath_length_pos {d : ℕ} {Q : Type*} (A : VASS d Q) (t₁ t₂ : Transition d Q)
    (ht₁ : t₁ ∈ A.transitions) (ht₂ : t₂ ∈ A.transitions) (hlink : t₁.dst = t₂.src) :
    1 ≤ (mkTwoPath A t₁ t₂ ht₁ ht₂ hlink).length := Nat.le_succ 1

/-! ### Example 1: `A_prog` (Figure 1(b), `main.tex:350-369, 414-422, 546-565`) -/

/-- Transition `t₁ = (q₁, (-1, 1), q₂)` of `vassProg`. -/
@[expose] def vassProgT1 : Transition 2 (Fin 2) := ⟨0, ![-1, 1], 1⟩

/-- Transition `t₂ = (q₂, (0, 0), q₁)` of `vassProg`. -/
@[expose] def vassProgT2 : Transition 2 (Fin 2) := ⟨1, ![0, 0], 0⟩

/-- Transition `t₃ = (q₂, (0, -1), q₂)` of `vassProg`. -/
@[expose] def vassProgT3 : Transition 2 (Fin 2) := ⟨1, ![0, -1], 1⟩

/-- VASS `A_prog` from Figure 1(b) (`main.tex:350-369, 546-565`). -/
@[expose] def vassProg : VASS 2 (Fin 2) where
  states := Finset.univ
  states_nonempty := ⟨0, Finset.mem_univ _⟩
  transitions := {vassProgT1, vassProgT2, vassProgT3}
  src_mem := fun _ _ => Finset.mem_univ _
  dst_mem := fun _ _ => Finset.mem_univ _
  out_exists := fun q _ => by
    fin_cases q
    · exact ⟨vassProgT1, by simp, rfl⟩
    · exact ⟨vassProgT2, by simp, rfl⟩

/-- Concrete binary-encoded `VASSInstance` for `vassProg`. -/
@[expose] def vassProgInstance : VASSInstance where
  dim := 2
  numStates := 2
  transitions := [(0, [-1, 1], 1), (1, [0, 0], 0), (1, [0, -1], 1)]

/-- `vassProgInstance` satisfies `VASSInstance.Valid`. -/
theorem vassProgInstance_valid : vassProgInstance.Valid := by
  refine ⟨by norm_num [vassProgInstance], by norm_num [vassProgInstance], ?_, ?_⟩
  · intro t ht
    simp only [vassProgInstance, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num [vassProgInstance]
  · intro q hq
    simp only [vassProgInstance] at hq
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl
    · exact ⟨(0, [-1, 1], 1), by simp [vassProgInstance], rfl⟩
    · exact ⟨(1, [0, 0], 0), by simp [vassProgInstance], rfl⟩

/-- `vassProgInstance.toVASS` realizes `vassProg` identically. -/
theorem vassProgInstance_toVASS : vassProgInstance.toVASS vassProgInstance_valid = vassProg := by
  apply VASS.ext
  · rfl
  · refine Finset.ext fun (e : Transition 2 (Fin 2)) => ?_
    let h : ∀ t ∈ vassProgInstance.transitions, t.1 < 2 ∧ t.2.2 < 2 :=
      fun t ht => ⟨(vassProgInstance_valid.2.2.1 t ht).1, (vassProgInstance_valid.2.2.1 t ht).2.1⟩
    change e ∈ edgesToFinset (d := 2) (m := 2) vassProgInstance.transitions h ↔
      e ∈ vassProg.transitions
    rw [mem_edgesToFinset_iff]
    simp only [vassProg, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [vassProgInstance, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · left; ext i <;> first | rfl | (fin_cases i <;> rfl)
      · right; left; ext i <;> first | rfl | (fin_cases i <;> rfl)
      · right; right; ext i <;> first | rfl | (fin_cases i <;> rfl)
    · rintro (rfl | rfl | rfl)
      · refine ⟨(0, [-1, 1], 1), by simp [vassProgInstance], ?_⟩
        ext i <;> first | rfl | (fin_cases i <;> rfl)
      · refine ⟨(1, [0, 0], 0), by simp [vassProgInstance], ?_⟩
        ext i <;> first | rfl | (fin_cases i <;> rfl)
      · refine ⟨(1, [0, -1], 1), by simp [vassProgInstance], ?_⟩
        ext i <;> first | rfl | (fin_cases i <;> rfl)

/-- `vassProg` is strongly connected. -/
theorem vassProg_stronglyConnected : vassProg.StronglyConnected := by
  intro p _ q _
  have h1 : vassProgT1 ∈ vassProg.transitions := by simp [vassProg]
  have h2 : vassProgT2 ∈ vassProg.transitions := by simp [vassProg]
  have h3 : vassProgT3 ∈ vassProg.transitions := by simp [vassProg]
  fin_cases p <;> fin_cases q
  · exact ⟨mkTwoPath vassProg vassProgT1 vassProgT2 h1 h2 rfl, rfl, rfl,
      mkTwoPath_length_pos _ _ _ _ _ _⟩
  · exact ⟨mkSinglePath vassProg vassProgT1 h1, rfl, rfl, by simp [mkSinglePath_length]⟩
  · exact ⟨mkSinglePath vassProg vassProgT2 h2, rfl, rfl, by simp [mkSinglePath_length]⟩
  · exact ⟨mkSinglePath vassProg vassProgT3 h3, rfl, rfl, by simp [mkSinglePath_length]⟩

/-- Explicit positive ranking function `f(q, (i, j)) = 3i + j + w(q)` (`w(0) = 0`, `w(1) = 1`)
for `vassProg` (`main.tex:420`). -/
@[expose] def vassProgRF : LinearMapVASS 2 (Fin 2) where
  normal := ![3, 1]
  weight := ![0, 1]

/-- `vassProgRF` is a positive ranking function for `vassProg`. -/
theorem vassProgRF_isRF_and_positive : vassProgRF.IsRF vassProg ∧ vassProgRF.IsPositive := by
  refine ⟨⟨fun i => by fin_cases i <;> norm_num [vassProgRF], fun t ht => ?_⟩,
    fun i => by fin_cases i <;> norm_num [vassProgRF]⟩
  simp only [vassProg, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · simp [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, vassProgRF, vassProgT1,
      Fin.sum_univ_two]
    norm_num
  · simp [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, vassProgRF, vassProgT2,
      Fin.sum_univ_two]
  · simp [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, vassProgRF, vassProgT3,
      Fin.sum_univ_two]

/-- Algorithm 1 classifies `vassProg` as `(1, true)` (`O(n)` tight). -/
theorem vassProg_classify : classifyVASS vassProg = .bound 1 true := by
  have hrf := vassProgRF_isRF_and_positive
  have hNeut : neutralTransitions vassProg = ∅ := by
    ext t
    rw [mem_neutralTransitions]
    simp only [Finset.notMem_empty, iff_false, not_and, not_not]
    intro ht
    exact ⟨vassProgRF, hrf.1.isQRF, hrf.1.2 t ht⟩
  have hDec : decompose vassProg = 1 := decompose_eq_one_of_neutral_empty hNeut
  rw [classifyVASS_eq_bound_iff]
  exact ⟨by simpa using hDec, ⟨fun _ => ⟨vassProgRF, hrf.1.isQRF, hrf.2⟩, fun _ => rfl⟩⟩

/-- `vassProg` has `Θ(n)` termination complexity (`main.tex:420`), and its binary encoding
belongs to `linearVASSLang` and `positiveQRFVASSLang` with
`algoMainExec vassProgInstance = .bound 1 true`. -/
theorem vassProg_theta_linear :
    IsTheta vassProg.termComplexity id ∧
      vassProgInstance ∈ linearVASSLang ∧
      vassProgInstance ∈ positiveQRFVASSLang ∧
      algoMainExec vassProgInstance = .bound 1 true := by
  have hO : IsBigO vassProg.termComplexity id :=
    (linear_iff_exists_rf vassProg_stronglyConnected).mpr
      ⟨vassProgRF, vassProgRF_isRF_and_positive.1⟩
  have hOm : IsOmega vassProg.termComplexity id := by
    have h1 := (omega_of_classify_bound vassProg_stronglyConnected vassProg_classify).2
    have hEq : (fun n : ℕ => n ^ 1) = id := funext pow_one
    exact hEq ▸ h1
  have hInstSC : (vassProgInstance.toVASS vassProgInstance_valid).StronglyConnected := by
    rw [vassProgInstance_toVASS]; exact vassProg_stronglyConnected
  refine ⟨⟨hO, hOm⟩, ?_, ?_, ?_⟩
  · exact ⟨vassProgInstance_valid, by rw [vassProgInstance_toVASS]; exact hO⟩
  · exact ⟨vassProgInstance_valid, by
      rw [vassProgInstance_toVASS]
      exact ⟨vassProgRF, vassProgRF_isRF_and_positive.1.isQRF, vassProgRF_isRF_and_positive.2⟩⟩
  · rw [algoMainExec_eq_classifyVASS vassProgInstance vassProgInstance_valid hInstSC]
    change classifyVASS (d := 2) (Q := Fin 2)
      (vassProgInstance.toVASS vassProgInstance_valid) = .bound 1 true
    exact (congrArg classifyVASS vassProgInstance_toVASS).trans vassProg_classify

/-! ### Example 2: `A_CS` (Figure 2(b), `main.tex:371-410, 424-434`) -/

/-- Transition `t₁ = (q_tt, (-1, 1, 0), q_ff)` of `vassCS`. -/
@[expose] def vassCST1 : Transition 3 (Fin 2) := ⟨0, ![-1, 1, 0], 1⟩

/-- Transition `t₂ = (q_ff, (-1, 1, 0), q_ff)` of `vassCS`. -/
@[expose] def vassCST2 : Transition 3 (Fin 2) := ⟨1, ![-1, 1, 0], 1⟩

/-- Transition `t₃ = (q_ff, (-1, 0, 1), q_tt)` of `vassCS`. -/
@[expose] def vassCST3 : Transition 3 (Fin 2) := ⟨1, ![-1, 0, 1], 0⟩

/-- Transition `t₄ = (q_tt, (1, -1, 0), q_tt)` of `vassCS`. -/
@[expose] def vassCST4 : Transition 3 (Fin 2) := ⟨0, ![1, -1, 0], 0⟩

/-- VASS `A_CS` from Figure 2(b) (`main.tex:371-410, 424-434`), modeling a parameterized concurrent
system with quadratic (`Θ(n^2)`) termination complexity. -/
@[expose] def vassCS : VASS 3 (Fin 2) where
  states := Finset.univ
  states_nonempty := ⟨0, Finset.mem_univ _⟩
  transitions := {vassCST1, vassCST2, vassCST3, vassCST4}
  src_mem := fun _ _ => Finset.mem_univ _
  dst_mem := fun _ _ => Finset.mem_univ _
  out_exists := fun q _ => by
    fin_cases q
    · exact ⟨vassCST1, by simp, rfl⟩
    · exact ⟨vassCST2, by simp, rfl⟩

/-- `vassCS` is strongly connected. -/
theorem vassCS_stronglyConnected : vassCS.StronglyConnected := by
  intro p _ q _
  have h1 : vassCST1 ∈ vassCS.transitions := by simp [vassCS]
  have h2 : vassCST2 ∈ vassCS.transitions := by simp [vassCS]
  have h3 : vassCST3 ∈ vassCS.transitions := by simp [vassCS]
  have h4 : vassCST4 ∈ vassCS.transitions := by simp [vassCS]
  fin_cases p <;> fin_cases q
  · exact ⟨mkSinglePath vassCS vassCST4 h4, rfl, rfl, by simp [mkSinglePath_length]⟩
  · exact ⟨mkSinglePath vassCS vassCST1 h1, rfl, rfl, by simp [mkSinglePath_length]⟩
  · exact ⟨mkSinglePath vassCS vassCST3 h3, rfl, rfl, by simp [mkSinglePath_length]⟩
  · exact ⟨mkSinglePath vassCS vassCST2 h2, rfl, rfl, by simp [mkSinglePath_length]⟩

/-- Positive QRF `f(q, (i, j, k)) = i + j + k` for `vassCS` (total process count is invariant). -/
@[expose] def vassCSPosQRF : LinearMapVASS 3 (Fin 2) where
  normal := ![1, 1, 1]
  weight := ![0, 0]

/-- `vassCSPosQRF` is a positive QRF for `vassCS`. -/
theorem vassCSPosQRF_isQRF_and_positive : vassCSPosQRF.IsQRF vassCS ∧ vassCSPosQRF.IsPositive := by
  refine ⟨⟨fun i => by fin_cases i <;> norm_num [vassCSPosQRF], fun t ht => Or.inr ?_⟩,
    fun i => by fin_cases i <;> norm_num [vassCSPosQRF]⟩
  simp only [vassCS, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
    simp [LinearMapVASS.isNeutral_iff, LinearMapVASS.delta_eq, vassCSPosQRF, vassCST1, vassCST2,
      vassCST3, vassCST4, Fin.sum_univ_three]

private def vassCSRankQRF : LinearMapVASS 3 (Fin 2) where
  normal := ![2, 2, 0]
  weight := ![1, 0]

private theorem vassCSRankQRF_spec :
    vassCSRankQRF.IsQRF vassCS ∧ vassCSRankQRF.IsRanked vassCST1 ∧
      vassCSRankQRF.IsRanked vassCST3 := by
  refine ⟨⟨fun i => by fin_cases i <;> norm_num [vassCSRankQRF], fun t ht => ?_⟩, ?_, ?_⟩
  · simp only [vassCS, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · left; simp [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, vassCSRankQRF, vassCST1,
        Fin.sum_univ_three]
    · right; simp [LinearMapVASS.isNeutral_iff, LinearMapVASS.delta_eq, vassCSRankQRF, vassCST2,
        Fin.sum_univ_three]
    · left
      simp [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, vassCSRankQRF, vassCST3,
        Fin.sum_univ_three]
      norm_num
    · right; simp [LinearMapVASS.isNeutral_iff, LinearMapVASS.delta_eq, vassCSRankQRF, vassCST4,
        Fin.sum_univ_three]
  · simp [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, vassCSRankQRF, vassCST1,
      Fin.sum_univ_three]
  · simp [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, vassCSRankQRF, vassCST3,
      Fin.sum_univ_three]
    norm_num

/-- Algorithm 1 classifies `vassCS` as `(2, true)` (`Θ(n^2)` tight). -/
theorem vassCS_classify : classifyVASS vassCS = .bound 2 true := by
  have hQ := vassCSRankQRF_spec
  have hNeut : neutralTransitions vassCS = {vassCST2, vassCST4} := by
    ext t
    rw [mem_neutralTransitions]
    simp only [vassCS, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
      · exact absurd ⟨vassCSRankQRF, hQ.1, hQ.2.1⟩ hnot
      · exact Or.inl rfl
      · exact absurd ⟨vassCSRankQRF, hQ.1, hQ.2.2⟩ hnot
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨Or.inr (Or.inl rfl), fun ⟨f, hfQRF, hfRank⟩ => ?_⟩
        have h2 := hfQRF.delta_nonpos (by simp [vassCS] : vassCST2 ∈ vassCS.transitions)
        have h4 := hfQRF.delta_nonpos (by simp [vassCS] : vassCST4 ∈ vassCS.transitions)
        simp only [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, vassCST2, vassCST4,
          Fin.sum_univ_three] at hfRank h2 h4
        norm_num at hfRank h2 h4
        linarith
      · refine ⟨Or.inr (Or.inr (Or.inr rfl)), fun ⟨f, hfQRF, hfRank⟩ => ?_⟩
        have h2 := hfQRF.delta_nonpos (by simp [vassCS] : vassCST2 ∈ vassCS.transitions)
        have h4 := hfQRF.delta_nonpos (by simp [vassCS] : vassCST4 ∈ vassCS.transitions)
        simp only [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, vassCST2, vassCST4,
          Fin.sum_univ_three] at hfRank h2 h4
        norm_num at hfRank h2 h4
        linarith
  have hNotAll : neutralTransitions vassCS ≠ vassCS.transitions := by
    intro hEq
    have h1 : vassCST1 ∈ neutralTransitions vassCS := hEq ▸ (by simp [vassCS])
    rw [hNeut] at h1
    simp [vassCST1, vassCST2, vassCST4] at h1
  have hNotEmp : neutralTransitions vassCS ≠ ∅ := by
    rw [hNeut]; simp
  -- Every SCC `R` of `(vassCS.states, {vassCST2, vassCST4})` has `decompose R = 1`.
  have hSCCOne : ∀ R ∈ sccsOf vassCS.states (neutralTransitions vassCS), decompose R = 1 := by
    intro R hR
    have hRscc := mem_sccsOf_iff.mp hR
    have hSub : R.transitions ⊆ {vassCST2, vassCST4} := hNeut ▸ hRscc.1.2
    obtain ⟨t₀, ht₀⟩ := R.transitions_nonempty
    have ht₀' := hSub ht₀
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht₀'
    have hEmptyR : neutralTransitions R = ∅ := by
      rcases ht₀' with rfl | rfl
      · -- `R` contains `vassCST2` (self-loop at `1`), so cannot contain `vassCST4` (at `0`).
        have hNo4 : vassCST4 ∉ R.transitions := fun h4 => by
          obtain ⟨π, hs, he, _⟩ := hRscc.2.1 1 (R.src_mem _ ht₀) 0 (R.src_mem _ h4)
          have hstay : ∀ l : List (Transition 3 (Fin 2)),
              (∀ e ∈ l, e ∈ ({vassCST2, vassCST4} : Finset _)) → IsChainFrom 1 l →
              chainEnd 1 l = 1 := by
            intro l
            induction l with
            | nil => intro _ _; rfl
            | cons e es ih =>
              intro hl hch
              have heMem := hl e List.mem_cons_self
              simp only [Finset.mem_insert, Finset.mem_singleton] at heMem
              rcases heMem with rfl | rfl
              · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hch.2
              · exfalso; have := hch.1; simp [vassCST4] at this
          have h10 := hstay π.edges (fun e he' => hSub (π.edges_mem e he')) (hs ▸ π.chain)
          have hEnd : chainEnd 1 π.edges = 0 := by
            simpa [VPath.endState_eq_chainEnd, hs] using he
          rw [h10] at hEnd; exact absurd hEnd (by decide)
        let fR : LinearMapVASS 3 (Fin 2) := ⟨![1, 0, 0], ![0, 0]⟩
        have hfR : fR.IsRF R := by
          refine ⟨fun i => by fin_cases i <;> norm_num [fR], fun t ht => ?_⟩
          have ht' := hSub ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
          rcases ht' with rfl | rfl
          · simp [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, fR, vassCST2,
              Fin.sum_univ_three]
          · exact absurd ht hNo4
        ext t
        rw [mem_neutralTransitions]
        simp only [Finset.notMem_empty, iff_false, not_and, not_not]
        exact fun ht => ⟨fR, hfR.isQRF, hfR.2 t ht⟩
      · -- `R` contains `vassCST4` (self-loop at `0`), so cannot contain `vassCST2` (at `1`).
        have hNo2 : vassCST2 ∉ R.transitions := fun h2 => by
          obtain ⟨π, hs, he, _⟩ := hRscc.2.1 0 (R.src_mem _ ht₀) 1 (R.src_mem _ h2)
          have hstay : ∀ l : List (Transition 3 (Fin 2)),
              (∀ e ∈ l, e ∈ ({vassCST2, vassCST4} : Finset _)) → IsChainFrom 0 l →
              chainEnd 0 l = 0 := by
            intro l
            induction l with
            | nil => intro _ _; rfl
            | cons e es ih =>
              intro hl hch
              have heMem := hl e List.mem_cons_self
              simp only [Finset.mem_insert, Finset.mem_singleton] at heMem
              rcases heMem with rfl | rfl
              · exfalso; have := hch.1; simp [vassCST2] at this
              · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hch.2
          have h01 := hstay π.edges (fun e he' => hSub (π.edges_mem e he')) (hs ▸ π.chain)
          have hEnd : chainEnd 0 π.edges = 1 := by
            simpa [VPath.endState_eq_chainEnd, hs] using he
          rw [h01] at hEnd; exact absurd hEnd (by decide)
        let fR : LinearMapVASS 3 (Fin 2) := ⟨![0, 1, 0], ![0, 0]⟩
        have hfR : fR.IsRF R := by
          refine ⟨fun i => by fin_cases i <;> norm_num [fR], fun t ht => ?_⟩
          have ht' := hSub ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
          rcases ht' with rfl | rfl
          · exact absurd ht hNo2
          · simp [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, fR, vassCST4,
              Fin.sum_univ_three]
        ext t
        rw [mem_neutralTransitions]
        simp only [Finset.notMem_empty, iff_false, not_and, not_not]
        exact fun ht => ⟨fR, hfR.isQRF, hfR.2 t ht⟩
    exact decompose_eq_one_of_neutral_empty hEmptyR
  have hDec : decompose vassCS = 2 := by
    rw [decompose_eq_one_add_sup hNotAll hNotEmp]
    have hne : (sccsOf vassCS.states (neutralTransitions vassCS)).Nonempty :=
      sccsOf_neutralTransitions_nonempty (Finset.nonempty_iff_ne_empty.mpr hNotEmp)
    have hsup1 : (sccsOf vassCS.states (neutralTransitions vassCS)).sup decompose = 1 := by
      apply le_antisymm
      · rw [Finset.sup_le_iff]; intro R hR; rw [hSCCOne R hR]
      · obtain ⟨R₀, hR₀⟩ := hne
        rw [← hSCCOne R₀ hR₀]
        exact Finset.le_sup (f := decompose) hR₀
    rw [hsup1]; norm_num
  rw [classifyVASS_eq_bound_iff]
  exact ⟨by simpa using hDec,
    ⟨fun _ => ⟨vassCSPosQRF, vassCSPosQRF_isQRF_and_positive⟩, fun _ => rfl⟩⟩

/-- `vassCS` has `Θ(n^2)` termination complexity (`main.tex:433`) and is not linear (`¬ O(n)`),
jointly witnessing `terminating_and_bigO_of_classify_bound`, `omega_of_classify_bound`, and
`precise_complexity_unbounded`. -/
theorem vassCS_theta_quadratic :
    IsTheta vassCS.termComplexity (fun n => n ^ 2) ∧ ¬ IsBigO vassCS.termComplexity id := by
  have hO :=
    (terminating_and_bigO_of_classify_bound vassCS_stronglyConnected vassCS_classify).2.2 rfl
  have hOm := (omega_of_classify_bound vassCS_stronglyConnected vassCS_classify).2
  refine ⟨⟨hO, hOm⟩, fun hLin => ?_⟩
  obtain ⟨f, hfRF⟩ := (linear_iff_exists_rf vassCS_stronglyConnected).mp hLin
  have h2 := hfRF.2 vassCST2 (by simp [vassCS])
  have h4 := hfRF.2 vassCST4 (by simp [vassCS])
  simp only [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, vassCST2, vassCST4,
    Fin.sum_univ_three] at h2 h4
  norm_num at h2 h4
  linarith

/-! ### Recursion-Depth Witness for `thm:termination-dimension` on Non-Terminating VASSs -/

/-- Transition `t₁ = (0, (-1), 1)` of `vassDepthCounterexample`. -/
@[expose] def vassDepthT1 : Transition 1 (Fin 2) := ⟨0, ![-1], 1⟩

/-- Transition `t₂ = (1, (0), 0)` of `vassDepthCounterexample`. -/
@[expose] def vassDepthT2 : Transition 1 (Fin 2) := ⟨1, ![0], 0⟩

/-- Transition `t₃ = (1, (0), 1)` of `vassDepthCounterexample`. -/
@[expose] def vassDepthT3 : Transition 1 (Fin 2) := ⟨1, ![0], 1⟩

/-- Strongly connected 1-dimensional non-terminating VASS satisfying all standing assumptions of
Section 4 (`d = 1 ≥ 1`, strongly connected) whose `Decompose` recursion depth equals `1 = d`. -/
@[expose] def vassDepthCounterexample : VASS 1 (Fin 2) where
  states := Finset.univ
  states_nonempty := ⟨0, Finset.mem_univ _⟩
  transitions := {vassDepthT1, vassDepthT2, vassDepthT3}
  src_mem := fun _ _ => Finset.mem_univ _
  dst_mem := fun _ _ => Finset.mem_univ _
  out_exists := fun q _ => by
    fin_cases q
    · exact ⟨vassDepthT1, by simp, rfl⟩
    · exact ⟨vassDepthT2, by simp, rfl⟩

/-- `vassDepthCounterexample` is strongly connected. -/
theorem vassDepthCounterexample_stronglyConnected : vassDepthCounterexample.StronglyConnected := by
  intro p _ q _
  have h1 : vassDepthT1 ∈ vassDepthCounterexample.transitions := by simp [vassDepthCounterexample]
  have h2 : vassDepthT2 ∈ vassDepthCounterexample.transitions := by simp [vassDepthCounterexample]
  have h3 : vassDepthT3 ∈ vassDepthCounterexample.transitions := by simp [vassDepthCounterexample]
  fin_cases p <;> fin_cases q
  · exact ⟨mkTwoPath vassDepthCounterexample vassDepthT1 vassDepthT2 h1 h2 rfl, rfl, rfl,
      mkTwoPath_length_pos _ _ _ _ _ _⟩
  · exact ⟨mkSinglePath vassDepthCounterexample vassDepthT1 h1, rfl, rfl,
      by simp [mkSinglePath_length]⟩
  · exact ⟨mkSinglePath vassDepthCounterexample vassDepthT2 h2, rfl, rfl,
      by simp [mkSinglePath_length]⟩
  · exact ⟨mkSinglePath vassDepthCounterexample vassDepthT3 h3, rfl, rfl,
      by simp [mkSinglePath_length]⟩

/-- **Recursion-depth witness for `thm:termination-dimension`** (`main.tex:1050, 1104-1105`):
`vassDepthCounterexample` is a 1-dimensional strongly connected VASS (satisfying all standing
hypotheses of Section 4) for which `Decompose` returns `⊤`, Algorithm 1 returns
`"non-terminating"`, the VASS is non-terminating, and the recursion depth equals `1 = d`
(not `< d`). -/
theorem vassDepthCounterexample_depth_eq_dim :
    vassDepthCounterexample.StronglyConnected ∧
      decompose vassDepthCounterexample = ⊤ ∧
      classifyVASS vassDepthCounterexample = .nonTerminating ∧
      ¬ vassDepthCounterexample.IsTerminating ∧
      decomposeDepth vassDepthCounterexample = 1 := by
  let f0 : LinearMapVASS 1 (Fin 2) := ⟨![2], ![0, 1]⟩
  have hf0 :
      f0.IsQRF vassDepthCounterexample ∧ f0.IsRanked vassDepthT1 ∧ f0.IsRanked vassDepthT2 := by
    refine ⟨⟨fun i => by fin_cases i; norm_num [f0], fun t ht => ?_⟩, ?_, ?_⟩
    · simp only [vassDepthCounterexample, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · left; simp [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, f0, vassDepthT1]; norm_num
      · left; simp [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, f0, vassDepthT2]
      · right; simp [LinearMapVASS.isNeutral_iff, LinearMapVASS.delta_eq, f0, vassDepthT3]
    · simp [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, f0, vassDepthT1]; norm_num
    · simp [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, f0, vassDepthT2]
  have hNeut : neutralTransitions vassDepthCounterexample = {vassDepthT3} := by
    ext t
    rw [mem_neutralTransitions]
    simp only [vassDepthCounterexample, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hnot⟩
      · exact absurd ⟨f0, hf0.1, hf0.2.1⟩ hnot
      · exact absurd ⟨f0, hf0.1, hf0.2.2⟩ hnot
      · rfl
    · rintro rfl
      refine ⟨Or.inr (Or.inr rfl), fun ⟨g, _, hgRank⟩ => ?_⟩
      simp [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, vassDepthT3] at hgRank
      linarith
  have hNotAll :
      neutralTransitions vassDepthCounterexample ≠ vassDepthCounterexample.transitions := by
    intro hEq
    have h1 : vassDepthT1 ∈ neutralTransitions vassDepthCounterexample :=
      hEq ▸ (by simp [vassDepthCounterexample])
    rw [hNeut] at h1
    simp [vassDepthT1, vassDepthT3] at h1
  have hNotEmp : neutralTransitions vassDepthCounterexample ≠ ∅ := by
    rw [hNeut]; simp
  -- Every SCC `R` of `(Finset.univ, {vassDepthT3})` has `R.transitions = {vassDepthT3}`,
  -- all-neutral, hence `decompose R = ⊤` and `decomposeDepth R = 0`.
  have hSCCSpec : ∀ R ∈ sccsOf vassDepthCounterexample.states
      (neutralTransitions vassDepthCounterexample),
      decompose R = ⊤ ∧ decomposeDepth R = 0 := by
    intro R hR
    have hRscc := mem_sccsOf_iff.mp hR
    have hSub : R.transitions ⊆ {vassDepthT3} := hNeut ▸ hRscc.1.2
    obtain ⟨t₀, ht₀⟩ := R.transitions_nonempty
    have ht₀Eq : t₀ = vassDepthT3 := Finset.mem_singleton.mp (hSub ht₀)
    have hRtrans : R.transitions = {vassDepthT3} :=
      Finset.Subset.antisymm hSub (Finset.singleton_subset_iff.mpr (ht₀Eq ▸ ht₀))
    have hAllNeutR : neutralTransitions R = R.transitions := by
      apply Finset.Subset.antisymm (neutralTransitions_subset R)
      intro t ht
      rw [mem_neutralTransitions]
      refine ⟨ht, fun ⟨g, _, hgRank⟩ => ?_⟩
      rw [hRtrans, Finset.mem_singleton] at ht
      subst ht
      simp [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_eq, vassDepthT3] at hgRank
      linarith
    exact ⟨decompose_eq_top_of_all_neutral hAllNeutR,
      decomposeDepth_eq_zero_of_all_neutral hAllNeutR⟩
  have hne : (sccsOf vassDepthCounterexample.states
      (neutralTransitions vassDepthCounterexample)).Nonempty :=
    sccsOf_neutralTransitions_nonempty (Finset.nonempty_iff_ne_empty.mpr hNotEmp)
  have hDecTop : decompose vassDepthCounterexample = ⊤ := by
    rw [decompose_eq_one_add_sup hNotAll hNotEmp]
    obtain ⟨R₀, hR₀⟩ := hne
    have hsupTop : (sccsOf vassDepthCounterexample.states
        (neutralTransitions vassDepthCounterexample)).sup decompose = ⊤ :=
      top_unique ((hSCCSpec R₀ hR₀).1 ▸ Finset.le_sup hR₀)
    rw [hsupTop]; simp
  have hDepth1 : decomposeDepth vassDepthCounterexample = 1 := by
    rw [decomposeDepth_eq_one_add_sup hNotAll hNotEmp]
    have hsup0 : (sccsOf vassDepthCounterexample.states
        (neutralTransitions vassDepthCounterexample)).sup decomposeDepth = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [Finset.sup_le_iff]
      intro R hR
      rw [(hSCCSpec R hR).2]
    rw [hsup0]
  have hCls : classifyVASS vassDepthCounterexample = .nonTerminating :=
    (classifyVASS_eq_nonTerminating_iff vassDepthCounterexample).mpr hDecTop
  exact ⟨vassDepthCounterexample_stronglyConnected, hDecTop, hCls,
    nonterm_of_classify_nonTerminating vassDepthCounterexample_stronglyConnected hCls, hDepth1⟩

end Papers.arxiv_1804_10985
