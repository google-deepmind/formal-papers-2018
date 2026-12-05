module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Gyárfás,
   "The Turán number of Berge-K_4 in triple systems", arXiv:1807.11211 (v1, 2018),
   https://arxiv.org/abs/1807.11211v1. Source dedicated to the public domain under CC0 1.0
   Universal (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_1807_11211.MainTheorem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Source Discrepancy Counterexamples and Sharp Repaired Statements (`arXiv:1807.11211v1`)

Records compiled `0`-sorry counterexample theorems and paired sharp repaired theorems on the
paper's exact shared carriers (`balancedPartiteCount`, `UniformHypergraph 3`, `BergeTriangle`,
`IsTraceComponent`, `IsBadTraceSet`, `traceSurplus`, `surplusGraph`, `traceEdges`,
`traceSimpleSubEdges`, `balancedThreePartite`) for three literal mathematical discrepancies in
`main.tex`:

1. **Observation 3 (`main.tex:157–165`) and Proposition 9 Case 1 (`main.tex:382–386`)**:
   `main.tex:161` states $f(n) - f(n - 1) = k^2 + 2$ when $n = 3k$; the true value is $k^2$ for all
   $k \ge 1$ (`observation_three_mod_zero_counterexample`, paired with
   `balancedPartiteCount_sub_pred_three_mul` and `proposition_nine_case_one_repaired`).
2. **Lemma 8 (`main.tex:244–252`) and Subclaim 3 (`main.tex:285–295`)**:
   On `Fin 6`, the $7$-edge Berge-$K_4$-free triple system `lemma8Counterexample` contains
   $K_4^3 - e$ and no $K_4^3$, yet for **every** choice of `B : BergeTriangle lemma8Counterexample`,
   the trace vertex set `univ` is a single $3$-vertex bad connected component with surplus $4 > 3$
   and **zero double edges** (`surplusGraph = ⊥`), refuting items 1–4 of Lemma 8 simultaneously;
   paired with the sharp repaired bound `exists_base_traceEdges_le_of_k4MinusEdge_without_k4`
   (`#traceEdges ≤ traceBound (n - 3)`, attained with equality $6 = 6$ on `lemma8Counterexample`).
3. **Trace Degree-Sum Display (`main.tex:364–365`)**:
   `main.tex:365` writes $|E(G^*)| = |E(G)| - s(G) \ge 3\delta(H_n) - s(G)$ (double-counting the
   base triple $3$ times and trace loops $2$ times across $d(1) + d(2) + d(3)$); refuted on
   `balancedThreePartite 6` (`trace_degree_sum_inequality_counterexample`), paired with the exact
   identity `sum_degree_eq_three_mul_induce_add_loops_add_traceEdges` and the $3$-step base-deletion
   partition `card_edges_eq_one_add_traceEdges_of_mem`.
-/

@[expose] public section

namespace Papers.arxiv_1807_11211

open Finset
open TauCeti
open TauCeti.UniformHypergraph

/-! ### 1. Discrepancy 1: Observation 3 (`main.tex:157–165`) and Proposition 9 (`main.tex:382`) -/

/-- **Counterexample to Observation 3 (`main.tex:161`)**: for every $k \ge 1$, the first branch
$f(3k) - f(3k - 1) = k^2 + 2$ fails literally (`4 ≠ 6` at $k = 2, n = 6$); the exact value is $k^2$
(`balancedPartiteCount_sub_pred_three_mul`). -/
theorem observation_three_mod_zero_counterexample :
    (∀ k : ℕ, 1 ≤ k →
      balancedPartiteCount (3 * k) - balancedPartiteCount (3 * k - 1) ≠ k ^ 2 + 2) ∧
    balancedPartiteCount 6 - balancedPartiteCount 5 = 4 ∧
    2 ^ 2 + 2 = 6 ∧
    (∀ k : ℕ, 1 ≤ k →
      balancedPartiteCount (3 * k) - balancedPartiteCount (3 * k - 1) = k ^ 2) := by
  refine ⟨fun k hk ↦ ?_, by decide, by decide, fun _ hk ↦
    balancedPartiteCount_sub_pred_three_mul hk⟩
  rw [balancedPartiteCount_sub_pred_three_mul hk]
  omega

/-- **Repaired Proposition 9 Case 1 (`main.tex:382–386`)**: at $n = 3k$ ($k \ge 2$), substituting
the true value $f(3k) - f(3k - 1) = k^2$ instead of $k^2 + 2$ shifts the constant term by $-18$
(at $k = 2, \alpha = 0$ the expression equals $15$, not $33$), yielding the sharp lower bound
$\alpha((3k - 3)^2 - 3(3k - 3)) + 9k - 3 \ge 15 > 0$ for all $0 \le \alpha \le 1$. -/
theorem proposition_nine_case_one_repaired :
    (9 * ((balancedPartiteCount 6 - balancedPartiteCount 5 : ℕ) : ℝ) -
      3 * (1 + (0 : ℝ)) * ((6 - 3 : ℕ) : ℝ) -
      (1 - (0 : ℝ)) ^ 2 * ((6 - 3 : ℕ) : ℝ) ^ 2 - 3 = 15) ∧
    ∀ {k : ℕ}, 2 ≤ k → ∀ {α : ℝ}, 0 ≤ α → α ≤ 1 →
      15 ≤ α * ((3 * (k : ℝ) - 3) ^ 2 - 3 * (3 * (k : ℝ) - 3)) + 9 * (k : ℝ) - 3 ∧
      α * ((3 * (k : ℝ) - 3) ^ 2 - 3 * (3 * (k : ℝ) - 3)) + 9 * (k : ℝ) - 3 ≤
        9 * ((balancedPartiteCount (3 * k) - balancedPartiteCount (3 * k - 1) : ℕ) : ℝ) -
          3 * (1 + α) * ((3 * k - 3 : ℕ) : ℝ) -
          (1 - α) ^ 2 * ((3 * k - 3 : ℕ) : ℝ) ^ 2 - 3 := by
  refine ⟨?_, fun {k} hk {α} hα0 hα1 ↦ ?_⟩
  · have h6 : balancedPartiteCount 6 = 8 := by decide
    have h5 : balancedPartiteCount 5 = 4 := by decide
    rw [h6, h5]
    norm_num
  · rw [balancedPartiteCount_sub_pred_three_mul (by omega)]
    have hn3 : ((3 * k - 3 : ℕ) : ℝ) = 3 * (k : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hn3]
    push_cast
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hα_sub : 0 ≤ 1 - α := by linarith
    have h1 : 0 ≤ α * ((3 * (k : ℝ) - 3) ^ 2 - 3 * (3 * (k : ℝ) - 3)) := by
      have hfac : (3 * (k : ℝ) - 3) ^ 2 - 3 * (3 * (k : ℝ) - 3) =
          (3 * (k : ℝ) - 3) * (3 * (k : ℝ) - 6) := by ring
      rw [hfac]
      exact mul_nonneg hα0 (mul_nonneg (by linarith) (by linarith))
    have h2 : 0 ≤ α * (1 - α) * (3 * (k : ℝ) - 3) ^ 2 := by positivity
    have hexp : 9 * (k : ℝ) ^ 2 - 3 * (1 + α) * (3 * k - 3) -
        (1 - α) ^ 2 * (3 * k - 3) ^ 2 - 3 =
        (α * ((3 * k - 3) ^ 2 - 3 * (3 * k - 3)) + 9 * k - 3) +
          α * (1 - α) * (3 * k - 3) ^ 2 := by ring
    exact ⟨by linarith, by linarith⟩

/-! ### 2. Discrepancy 2: Lemma 8 (`main.tex:244–252`) & Subclaim 3 (`main.tex:285–295`) -/

/-- Explicit $7$-triple hypergraph on `Fin 6` refuting the literal bad-component classification of
Lemma 8 (`main.tex:244–252`): `{0, 1, 2, 3}` spans $K_4^3 - e$ (`{0, 1, 2}, {0, 1, 3}, {1, 2, 3}`),
while vertices `4` and `5` each carry a loop `{1, 2, z}` and a simple edge `{0, 3, z}`. -/
def lemma8Counterexample : UniformHypergraph 3 (Fin 6) where
  edges := {{0, 1, 2}, {0, 1, 3}, {1, 2, 3}, {0, 3, 4}, {1, 2, 4}, {0, 3, 5}, {1, 2, 5}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma lemma8Counterexample_degree_lt_three {v : Fin 6}
    (hdeg : 3 ≤ lemma8Counterexample.degree v) :
    v ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by
  rw [degree_def, incEdges_def] at hdeg
  revert hdeg v
  decide

/-- `lemma8Counterexample` is Berge-$K_4$-free (`IsBergeFree completeGraphFour`), contains
$K_4^3 - e$, and does NOT contain $K_4^3$, satisfying every hypothesis of Lemma 8 / Subclaim 3
(`main.tex:244, 285`). -/
theorem lemma8Counterexample_hypotheses :
    #lemma8Counterexample.edges = 7 ∧
      lemma8Counterexample.IsBergeFree completeGraphFour ∧
      k4MinusEdge.Embeds lemma8Counterexample ∧
      ¬ completeTripleFour.Embeds lemma8Counterexample := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [isBergeFree_iff, containsBerge_iff]
    rintro ⟨b⟩
    have hv_sub : ∀ i : Fin 4, b.toVert i ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by
      intro i
      apply lemma8Counterexample_degree_lt_three
      rw [degree_def, incEdges_def]
      let others : Finset (Fin 4) := univ.erase i
      have ho3 : #others = 3 := by
        rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      let fEdge : {j : Fin 4 // j ∈ others} → Finset (Fin 6) := fun j ↦
        (b.toEdge ⟨s(i, j.1), completeGraphFour.mem_edgeSet.mpr
          (ne_of_mem_erase j.2).symm⟩).1
      have hfinj : Function.Injective fEdge := by
        intro j₁ j₂ hEq
        have he_eq := b.toEdge.injective (Subtype.ext hEq)
        have hsym : (s(i, j₁.1) : Sym2 (Fin 4)) = s(i, j₂.1) := congrArg Subtype.val he_eq
        rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨h1, _⟩
        · exact Subtype.ext h
        · exact absurd h1.symm (ne_of_mem_erase j₂.2)
      have hsub_inc : (univ : Finset {j : Fin 4 // j ∈ others}).image fEdge ⊆
          lemma8Counterexample.edges.filter (fun e ↦ b.toVert i ∈ e) := by
        intro e he
        rcases mem_image.mp he with ⟨j, _, rfl⟩
        exact mem_filter.mpr ⟨(b.toEdge _).2, b.mem_toEdge _ (Sym2.mem_mk_left i j.1)⟩
      calc 3 = #others := ho3.symm
        _ = Fintype.card {j : Fin 4 // j ∈ others} := (Fintype.card_coe others).symm
        _ = #(univ : Finset {j : Fin 4 // j ∈ others}) := card_univ.symm
        _ = #((univ : Finset {j : Fin 4 // j ∈ others}).image fEdge) :=
            (card_image_of_injective _ hfinj).symm
        _ ≤ _ := card_le_card hsub_inc
    have himg_eq : (univ : Finset (Fin 4)).image b.toVert = {0, 1, 2, 3} :=
      eq_of_subset_of_card_le
        (fun u hu ↦ by rcases mem_image.mp hu with ⟨i, _, rfl⟩; exact hv_sub i)
        (by rw [card_image_of_injective _ b.toVert.injective, card_univ, Fintype.card_fin]; decide)
    have hex_idx : ∀ v ∈ ({0, 1, 2, 3} : Finset (Fin 6)), ∃ i : Fin 4, b.toVert i = v := by
      intro v hv
      rw [← himg_eq] at hv
      rcases mem_image.mp hv with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    rcases hex_idx 0 (by decide) with ⟨i₀, hi₀⟩
    rcases hex_idx 1 (by decide) with ⟨i₁, hi₁⟩
    rcases hex_idx 2 (by decide) with ⟨i₂, hi₂⟩
    rcases hex_idx 3 (by decide) with ⟨i₃, hi₃⟩
    have h02 : i₀ ≠ i₂ := fun h ↦
      absurd (hi₀ ▸ hi₂ ▸ congrArg b.toVert h : (0 : Fin 6) = 2) (by decide)
    have h23 : i₂ ≠ i₃ := fun h ↦
      absurd (hi₂ ▸ hi₃ ▸ congrArg b.toVert h : (2 : Fin 6) = 3) (by decide)
    have h01 : i₀ ≠ i₁ := fun h ↦
      absurd (hi₀ ▸ hi₁ ▸ congrArg b.toVert h : (0 : Fin 6) = 1) (by decide)
    have h13 : i₁ ≠ i₃ := fun h ↦
      absurd (hi₁ ▸ hi₃ ▸ congrArg b.toVert h : (1 : Fin 6) = 3) (by decide)
    let e02 : completeGraphFour.edgeSet := ⟨s(i₀, i₂), completeGraphFour.mem_edgeSet.mpr h02⟩
    let e23 : completeGraphFour.edgeSet := ⟨s(i₂, i₃), completeGraphFour.mem_edgeSet.mpr h23⟩
    let e01 : completeGraphFour.edgeSet := ⟨s(i₀, i₁), completeGraphFour.mem_edgeSet.mpr h01⟩
    let e13 : completeGraphFour.edgeSet := ⟨s(i₁, i₃), completeGraphFour.mem_edgeSet.mpr h13⟩
    have h4edges_ne : [e02, e23, e01, e13].Nodup := by
      have hpair_ne : ∀ {x₁ y₁ x₂ y₂ : Fin 4},
          ({b.toVert x₁, b.toVert y₁} : Finset (Fin 6)) ≠ {b.toVert x₂, b.toVert y₂} →
          (s(x₁, y₁) : Sym2 (Fin 4)) ≠ s(x₂, y₂) := by
        intro x₁ y₁ x₂ y₂ hp hsym
        apply hp
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · ext u; simp [or_comm]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_false, not_or, not_false_eq_true, and_true, ← ne_eq, Subtype.ext_iff]
      refine ⟨⟨hpair_ne (by rw [hi₀, hi₂, hi₃]; decide),
               hpair_ne (by rw [hi₀, hi₂, hi₁]; decide),
               hpair_ne (by rw [hi₀, hi₂, hi₁, hi₃]; decide)⟩,
              ⟨hpair_ne (by rw [hi₂, hi₃, hi₀, hi₁]; decide),
               hpair_ne (by rw [hi₂, hi₃, hi₁]; decide)⟩,
              hpair_ne (by rw [hi₀, hi₁, hi₃]; decide)⟩
    have hin3 : ∀ eG ∈ ([e02, e23, e01, e13] : List completeGraphFour.edgeSet),
        (b.toEdge eG).1 ∈ ({{0, 1, 2}, {0, 1, 3}, {1, 2, 3}} : Finset (Finset (Fin 6))) := by
      intro eG heG
      have hmemH := (b.toEdge eG).2
      have hcov : ((0 : Fin 6) ∈ (b.toEdge eG).1 ∧ (2 : Fin 6) ∈ (b.toEdge eG).1) ∨
          ((2 : Fin 6) ∈ (b.toEdge eG).1 ∧ (3 : Fin 6) ∈ (b.toEdge eG).1) ∨
          ((0 : Fin 6) ∈ (b.toEdge eG).1 ∧ (1 : Fin 6) ∈ (b.toEdge eG).1) ∨
          ((1 : Fin 6) ∈ (b.toEdge eG).1 ∧ (3 : Fin 6) ∈ (b.toEdge eG).1) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at heG
        rcases heG with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨hi₀ ▸ b.mem_toEdge e02 (Sym2.mem_mk_left _ _),
            hi₂ ▸ b.mem_toEdge e02 (Sym2.mem_mk_right _ _)⟩
        · exact Or.inr (Or.inl ⟨hi₂ ▸ b.mem_toEdge e23 (Sym2.mem_mk_left _ _),
            hi₃ ▸ b.mem_toEdge e23 (Sym2.mem_mk_right _ _)⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hi₀ ▸ b.mem_toEdge e01 (Sym2.mem_mk_left _ _),
            hi₁ ▸ b.mem_toEdge e01 (Sym2.mem_mk_right _ _)⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hi₁ ▸ b.mem_toEdge e13 (Sym2.mem_mk_left _ _),
            hi₃ ▸ b.mem_toEdge e13 (Sym2.mem_mk_right _ _)⟩))
      set t := (b.toEdge eG).1
      simp only [lemma8Counterexample, mem_insert, mem_singleton] at hmemH
      rcases hmemH with ht | ht | ht | ht | ht | ht | ht <;> rw [ht] at hcov ⊢ <;>
        revert hcov <;> decide
    let L4 : List (Finset (Fin 6)) := [e02, e23, e01, e13].map (fun eG ↦ (b.toEdge eG).1)
    have hL4_nd : L4.Nodup :=
      h4edges_ne.map fun a₁ a₂ hEq ↦ b.toEdge.injective (Subtype.ext hEq)
    have hL4_sub : L4.toFinset ⊆ ({{0, 1, 2}, {0, 1, 3}, {1, 2, 3}} : Finset (Finset (Fin 6))) := by
      intro t ht
      rcases List.mem_map.mp (List.mem_toFinset.mp ht) with ⟨eG, heG, rfl⟩
      exact hin3 eG heG
    have h4_le_3 : 4 ≤ #({{0, 1, 2}, {0, 1, 3}, {1, 2, 3}} : Finset (Finset (Fin 6))) := by
      calc 4 = L4.length := by rfl
        _ = #L4.toFinset := (List.toFinset_card_of_nodup hL4_nd).symm
        _ ≤ _ := card_le_card hL4_sub
    have h3 : #({{0, 1, 2}, {0, 1, 3}, {1, 2, 3}} : Finset (Finset (Fin 6))) = 3 := by decide
    omega
  · refine embeds_iff.mpr ⟨fun i ↦ ⟨i.1, by omega⟩, isEmbed_iff.mpr
      ⟨fun a b h ↦ Fin.ext (Fin.mk.inj h), isHom_iff.mpr fun t ht ↦ ?_⟩⟩
    simp only [k4MinusEdge_edges, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  · intro hk4
    rcases embeds_iff.mp hk4 with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    have hv_sub : ∀ i : Fin 4, f i ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by
      intro i
      apply lemma8Counterexample_degree_lt_three
      rw [degree_def, incEdges_def]
      let tris : Finset (Finset (Fin 4)) := (univ.powersetCard 3).filter (fun t ↦ i ∈ t)
      have ht3 : #tris = 3 := by fin_cases i <;> decide
      have hsub : tris.image (fun t ↦ t.image f) ⊆
          lemma8Counterexample.edges.filter (fun e ↦ f i ∈ e) := by
        intro e he
        rcases mem_image.mp he with ⟨t, ht, rfl⟩
        rcases mem_filter.mp ht with ⟨htc, hit⟩
        have htK : t ∈ completeTripleFour.edges := by
          rw [completeTripleFour_def, mem_edges_complete]
          exact (mem_powersetCard.mp htc).2
        exact mem_filter.mpr ⟨(isHom_iff.mp hfhom) t htK, mem_image_of_mem f hit⟩
      calc 3 = #tris := ht3.symm
        _ = #(tris.image (fun t ↦ t.image f)) :=
            (card_image_of_injective _ (fun a b h ↦ image_injective hfinj h)).symm
        _ ≤ _ := card_le_card hsub
    have himg_eq : (univ : Finset (Fin 4)).image f = {0, 1, 2, 3} :=
      eq_of_subset_of_card_le
        (fun u hu ↦ by rcases mem_image.mp hu with ⟨i, _, rfl⟩; exact hv_sub i)
        (by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]; decide)
    have hex_i : ∀ v ∈ ({0, 1, 2, 3} : Finset (Fin 6)), ∃ i : Fin 4, f i = v := by
      intro v hv; rw [← himg_eq] at hv; rcases mem_image.mp hv with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
    rcases hex_i 0 (by decide) with ⟨i₀, hi₀⟩
    rcases hex_i 2 (by decide) with ⟨i₂, hi₂⟩
    rcases hex_i 3 (by decide) with ⟨i₃, hi₃⟩
    have ht_mem : ({i₀, i₂, i₃} : Finset (Fin 4)) ∈ completeTripleFour.edges := by
      rw [completeTripleFour_def, mem_edges_complete, card_insert_of_notMem, card_pair]
      · exact fun h ↦ absurd (hi₂ ▸ hi₃ ▸ congrArg f h : (2 : Fin 6) = 3) (by decide)
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h ↦ absurd (hi₀ ▸ hi₂ ▸ congrArg f h : (0 : Fin 6) = 2) (by decide),
          fun h ↦ absurd (hi₀ ▸ hi₃ ▸ congrArg f h : (0 : Fin 6) = 3) (by decide)⟩
    have himg023 := (isHom_iff.mp hfhom) {i₀, i₂, i₃} ht_mem
    have heq023 : ({i₀, i₂, i₃} : Finset (Fin 4)).image f = {0, 2, 3} := by
      simp [image_insert, image_singleton, hi₀, hi₂, hi₃]
    rw [heq023] at himg023
    revert himg023; decide

private lemma bergeTriangle_base_in_core (B : BergeTriangle lemma8Counterexample) :
    B.base = {0, 1, 2} ∨ B.base = {0, 1, 3} ∨ B.base = {1, 2, 3} := by
  have hb := B.base_mem
  have hL := B.left_loop_mem
  have hR := B.right_loop_mem
  have hL_ne : ({B.v₁, B.v₂, B.x} : Finset (Fin 6)) ≠ B.base :=
    fun hEq ↦ B.x_not_mem (hEq.subset (by simp))
  have hR_ne : ({B.v₂, B.v₃, B.y} : Finset (Fin 6)) ≠ B.base :=
    fun hEq ↦ B.y_not_mem (hEq.subset (by simp))
  have hL_int : 2 ≤ #(({B.v₁, B.v₂, B.x} : Finset (Fin 6)) ∩ B.base) := by
    have hsub : ({B.v₁, B.v₂} : Finset (Fin 6)) ⊆ {B.v₁, B.v₂, B.x} ∩ B.base := by
      intro u hu; rcases mem_insert.mp hu with rfl | hu'
      · exact mem_inter.mpr ⟨by simp, by simp [BergeTriangle.base_def]⟩
      · rw [mem_singleton.mp hu']
        exact mem_inter.mpr ⟨by simp, by simp [BergeTriangle.base_def]⟩
    exact (card_pair B.ne₁₂) ▸ card_le_card hsub
  have hR_int : 2 ≤ #(({B.v₂, B.v₃, B.y} : Finset (Fin 6)) ∩ B.base) := by
    have hsub : ({B.v₂, B.v₃} : Finset (Fin 6)) ⊆ {B.v₂, B.v₃, B.y} ∩ B.base := by
      intro u hu; rcases mem_insert.mp hu with rfl | hu'
      · exact mem_inter.mpr ⟨by simp, by simp [BergeTriangle.base_def]⟩
      · rw [mem_singleton.mp hu']
        exact mem_inter.mpr ⟨by simp, by simp [BergeTriangle.base_def]⟩
    exact (card_pair B.ne₂₃) ▸ card_le_card hsub
  have hLR_diff : ({B.v₁, B.v₂, B.x} : Finset (Fin 6)) ∩ B.base ≠
      ({B.v₂, B.v₃, B.y} : Finset (Fin 6)) ∩ B.base := by
    intro hEq
    have hv1 : B.v₁ ∈ ({B.v₂, B.v₃, B.y} : Finset (Fin 6)) :=
      (mem_inter.mp (hEq ▸ mem_inter.mpr ⟨by simp, by simp [BergeTriangle.base_def]⟩)).1
    simp only [mem_insert, mem_singleton] at hv1
    rcases hv1 with h12 | h13 | h1y
    · exact B.ne₁₂ h12
    · exact B.ne₁₃ h13
    · exact B.y_not_mem (h1y ▸ by simp)
  have hno_two : ∀ A ∈ ({{0, 3, 4}, {1, 2, 4}, {0, 3, 5}, {1, 2, 5}} : Finset (Finset (Fin 6))),
      ¬ ∃ e₁ ∈ lemma8Counterexample.edges, ∃ e₂ ∈ lemma8Counterexample.edges,
          e₁ ≠ A ∧ e₂ ≠ A ∧ 2 ≤ #(e₁ ∩ A) ∧ 2 ≤ #(e₂ ∩ A) ∧ e₁ ∩ A ≠ e₂ ∩ A := by
    decide
  change B.base ∈ lemma8Counterexample.edges at hb
  simp only [lemma8Counterexample, mem_insert, mem_singleton] at hb
  rcases hb with h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exfalso
    exact hno_two B.base
      (h.symm ▸ (by decide : ({0, 3, 4} : Finset (Fin 6)) ∈
        ({{0, 3, 4}, {1, 2, 4}, {0, 3, 5}, {1, 2, 5}} : Finset (Finset (Fin 6)))))
      ⟨{B.v₁, B.v₂, B.x}, hL, {B.v₂, B.v₃, B.y}, hR, hL_ne, hR_ne, hL_int, hR_int, hLR_diff⟩
  · exfalso
    exact hno_two B.base
      (h.symm ▸ (by decide : ({1, 2, 4} : Finset (Fin 6)) ∈
        ({{0, 3, 4}, {1, 2, 4}, {0, 3, 5}, {1, 2, 5}} : Finset (Finset (Fin 6)))))
      ⟨{B.v₁, B.v₂, B.x}, hL, {B.v₂, B.v₃, B.y}, hR, hL_ne, hR_ne, hL_int, hR_int, hLR_diff⟩
  · exfalso
    exact hno_two B.base
      (h.symm ▸ (by decide : ({0, 3, 5} : Finset (Fin 6)) ∈
        ({{0, 3, 4}, {1, 2, 4}, {0, 3, 5}, {1, 2, 5}} : Finset (Finset (Fin 6)))))
      ⟨{B.v₁, B.v₂, B.x}, hL, {B.v₂, B.v₃, B.y}, hR, hL_ne, hR_ne, hL_int, hR_int, hLR_diff⟩
  · exfalso
    exact hno_two B.base
      (h.symm ▸ (by decide : ({1, 2, 5} : Finset (Fin 6)) ∈
        ({{0, 3, 4}, {1, 2, 4}, {0, 3, 5}, {1, 2, 5}} : Finset (Finset (Fin 6)))))
      ⟨{B.v₁, B.v₂, B.x}, hL, {B.v₂, B.v₃, B.y}, hR, hL_ne, hR_ne, hL_int, hR_int, hLR_diff⟩

private lemma trace_bad_on_fixed_base {A : Finset (Fin 6)}
    (hA : A = {0, 1, 2} ∨ A = {0, 1, 3} ∨ A = {1, 2, 3}) :
    IsTraceComponent lemma8Counterexample A univ ∧
      #(univ : Finset {v : Fin 6 // v ∉ A}) = 3 ∧
      traceSurplus lemma8Counterexample A univ = 4 ∧
      IsBadTraceSet lemma8Counterexample A univ ∧
      surplusGraph lemma8Counterexample A = ⊥ ∧
      #(traceEdges lemma8Counterexample A) = 6 := by
  have hcheck : ∀ A₀ : Finset (Fin 6),
      (A₀ = {0, 1, 2} ∨ A₀ = {0, 1, 3} ∨ A₀ = {1, 2, 3}) →
      #(univ : Finset {v : Fin 6 // v ∉ A₀}) = 3 ∧
      traceSurplus lemma8Counterexample A₀ univ = 4 ∧
      #(traceEdges lemma8Counterexample A₀) = 6 ∧
      (∀ u w : {v : Fin 6 // v ∉ A₀}, u ≠ w → edgeMult lemma8Counterexample A₀ u.1 w.1 ≤ 1) ∧
      (∃ center : {v : Fin 6 // v ∉ A₀}, ∀ w : {v : Fin 6 // v ∉ A₀},
        w = center ∨ (center ≠ w ∧ 1 ≤ edgeMult lemma8Counterexample A₀ center.1 w.1)) := by
    intro A₀ hA₀
    rcases hA₀ with rfl | rfl | rfl <;> decide
  rcases hcheck A hA with ⟨hc3, hsurp4, htr6, hmult1, ⟨c, hstar⟩⟩
  have hreach : ∀ u w : {v : Fin 6 // v ∉ A},
      (traceSimpleGraph lemma8Counterexample A).Reachable u w := by
    have hc_reach : ∀ w : {v : Fin 6 // v ∉ A},
        (traceSimpleGraph lemma8Counterexample A).Reachable c w := by
      intro w
      rcases hstar w with hwc | ⟨hcw, hm1⟩
      · rw [hwc]
      · exact SimpleGraph.Adj.reachable ⟨hcw, hm1⟩
    exact fun u w ↦ (hc_reach u).symm.trans (hc_reach w)
  have hcomp : IsTraceComponent lemma8Counterexample A univ :=
    ⟨⟨c, mem_univ c⟩, fun u _ w ↦ ⟨fun _ ↦ mem_univ w, fun _ ↦ hreach u w⟩⟩
  have hbad : IsBadTraceSet lemma8Counterexample A univ := by
    rw [isBadTraceSet_iff, hc3, hsurp4]; decide
  have hbot : surplusGraph lemma8Counterexample A = ⊥ := by
    ext u w
    simp only [SimpleGraph.bot_adj, iff_false]
    rintro ⟨hne, hm2⟩
    have := hmult1 u w hne
    omega
  exact ⟨hcomp, hc3, hsurp4, hbad, hbot, htr6⟩

/-- **Counterexample to Lemma 8 (`main.tex:244–252`) paired with Sharp Repaired Subclaim 3**:
`lemma8Counterexample` is Berge-$K_4$-free on $6$ vertices, contains $K_4^3 - e$, and avoids
$K_4^3$, yet for **every** `B : BergeTriangle lemma8Counterexample`, the trace graph $G(B)$ has a
single $3$-vertex bad connected component (`s(C) = 4 > 3 = |V(C)|`) with **zero double edges**
(`surplusGraph = ⊥`), refuting all four bad-component shapes in Lemma 8 (`|V(C)| ≠ 1`,
`|V(C)| ≠ 2`, and no $m$-star of double edges exists), while attaining exact equality
`6 = traceBound (6 - 3)` in our repaired theorem
`exists_base_traceEdges_le_of_k4MinusEdge_without_k4`. -/
theorem lemma_eight_counterexample_and_repaired :
    lemma8Counterexample.IsBergeFree completeGraphFour ∧
      k4MinusEdge.Embeds lemma8Counterexample ∧
      ¬ completeTripleFour.Embeds lemma8Counterexample ∧
      (∀ B : BergeTriangle lemma8Counterexample,
        IsTraceComponent lemma8Counterexample B.base univ ∧
          #(univ : Finset {v : Fin 6 // v ∉ B.base}) = 3 ∧
          traceSurplus lemma8Counterexample B.base univ = 4 ∧
          IsBadTraceSet lemma8Counterexample B.base univ ∧
          surplusGraph lemma8Counterexample B.base = ⊥ ∧
          #(traceEdges lemma8Counterexample B.base) = traceBound (6 - 3)) ∧
      (∃ A ∈ lemma8Counterexample.edges,
        #(traceEdges lemma8Counterexample A) ≤ traceBound (Fintype.card (Fin 6) - 3)) := by
  rcases lemma8Counterexample_hypotheses with ⟨_, hbf, hk4m, hnk4⟩
  have hn9 : ¬ ContainsBoundedBergeK4 lemma8Counterexample 9 :=
    fun hb ↦ (isBergeFree_iff.mp hbf) hb.containsBerge
  refine ⟨hbf, hk4m, hnk4, fun B ↦ ?_,
    exists_base_traceEdges_le_of_k4MinusEdge_without_k4 (by decide) hk4m hnk4 hn9⟩
  rcases trace_bad_on_fixed_base (bergeTriangle_base_in_core B) with
    ⟨hcomp, hc3, hs4, hbad, hbot, htr6⟩
  exact ⟨hcomp, hc3, hs4, hbad, hbot, htr6⟩

/-! ### 3. Discrepancy 3: Trace Degree-Sum Display (`main.tex:364–365`) -/

/-- **Counterexample to the Trace Degree-Sum Display (`main.tex:364–365`) paired with the Exact
Degree-Sum Identity**: on `balancedThreePartite 6` ($n = 6$), every vertex has degree $\delta = 4$,
and for the base triple `A = {0, 1, 2} ∈ edges`, `#(traceEdges) = 6`, `traceSurplus = 3`, and
`#(traceSimpleSubEdges) = 3`, strictly violating both $|E(G)| \ge 3\delta = 12$ and
$|E(G)| \ge 3(\delta - 1) = 9$ (as well as $|E(G^*)| \ge 3\delta - s(G) = 9$ and
$|E(G^*)| \ge 3(\delta - 1) - s(G) = 6$), while satisfying the exact repaired identity
`sum_degree_eq_three_mul_induce_add_loops_add_traceEdges` ($4 + 4 + 4 = 3 \cdot 1 + 3 + 6$). -/
theorem trace_degree_sum_inequality_counterexample :
    let H := balancedThreePartite 6
    let A : Finset (Fin 6) := {0, 1, 2}
    H.IsBergeFree completeGraphFour ∧
      A ∈ H.edges ∧
      (∀ v : Fin 6, H.degree v = 4) ∧
      #(traceEdges H A) = 6 ∧
      traceSurplus H A univ = 3 ∧
      #(traceSimpleSubEdges H A univ) = 3 ∧
      #(traceSimpleSubEdges H A univ) < 3 * 4 - traceSurplus H A univ ∧
      #(traceSimpleSubEdges H A univ) < 3 * (4 - 1) - traceSurplus H A univ ∧
      ∑ v ∈ A, H.degree v =
        3 * #(H.induce A).edges + ∑ u : {v : Fin 6 // v ∉ A}, loopMult H A u.1 +
          #(traceEdges H A) := by
  dsimp only
  refine ⟨isBergeFree_balancedThreePartite 6, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    sum_degree_eq_three_mul_induce_add_loops_add_traceEdges (balancedThreePartite 6) {0, 1, 2}⟩
  · decide
  · intro v; fin_cases v <;> (rw [degree_def, incEdges_def]; decide)
  · decide
  · decide
  · decide
  · decide
  · decide

end Papers.arxiv_1807_11211
