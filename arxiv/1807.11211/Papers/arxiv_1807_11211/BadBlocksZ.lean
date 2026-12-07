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

public import Papers.arxiv_1807_11211.BergeTriangleProps

import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bad Surplus Blocks in $Z$ and $K_4^3$ Reduction (`arXiv:1807.11211v1`)

Formalizes the finite-model lifting machinery, superadditive component bound
`componentBound c = max (2 * c) (traceBound c)`, and Subclaims 1 and 2 of Lemma 8 from Section 2
of András Gyárfás, *The Turán number of Berge-$K_4$ in triple systems* (`arXiv:1807.11211v1`):

1. **Finite-model lifting (`HasFinBergeK4`, `HasFinK4MinusEdge`)**: decidable finite pattern
   predicates on `Fin k` (`k ≤ 9`) that lift along any injection `Fin k → V` to
   `ContainsBoundedBergeK4 H 9` and `k4MinusEdge.Embeds H`.
2. **Component bound calculus**: `componentBound`, `componentBound_add_le`,
   `componentBound_eq_traceBound`, `IsTraceComponent`, and componentwise induction on `G*`-closed
   subsets.
3. **Subclaim 1 (`main.tex:259–265`)**: every bad surplus block inside $Z$ is either an isolated
   double loop (`#Q = 1, #trace = 2`) or an isolated $2$-vertex dumbbell (`#Q = 2, #trace = 4`),
   so every connected component of $G^*$ contained in $Z$ has at most `componentBound #C` edges.
4. **Subclaim 2 (`main.tex:267–283`)**: when $K_4^3$ embeds in `H`, some face `A ∈ H.edges` isolates
   the fourth vertex as a triple loop and satisfies
   `#(traceEdges H A) ≤ 3 + componentBound (Fintype.card V - 4)`.
-/

public section

namespace Papers.arxiv_1807_11211

open Finset
open TauCeti
open TauCeti.UniformHypergraph

/-! ### 1. Finite-model lifting on `Fin k` (`k ≤ 9`) -/

section FiniteModelLifting

/-- Helper: `{a, b, c} = {a, c, b}` as finsets. -/
theorem finset_triple_swap23 {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V) = {a, c, b} := by
  ext v; simp only [mem_insert, mem_singleton]; tauto

/-- Helper: `{a, b, c} = {b, a, c}` as finsets. -/
theorem finset_triple_swap12 {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V) = {b, a, c} := by
  ext v; simp only [mem_insert, mem_singleton]; tauto

/-- Helper: `{x, y} ∪ {p} = {p, x, y}` as finsets. -/
theorem finset_pair_union_singleton {V : Type*} [DecidableEq V] (x y p : V) :
    ({x, y} : Finset V) ∪ {p} = {p, x, y} := by
  ext v; simp only [mem_union, mem_insert, mem_singleton]; tauto

/-- Helper: `{x} ∪ {p, q} = {p, q, x}` as finsets. -/
theorem finset_singleton_union_pair {V : Type*} [DecidableEq V] (x p q : V) :
    ({x} : Finset V) ∪ {p, q} = {p, q, x} := by
  ext v; simp only [mem_union, mem_insert, mem_singleton]; tauto

/-- Injectivity of a $5$-element vector `![x₀, x₁, x₂, x₃, x₄]` from `Nodup`. -/
theorem vec5_injective {V : Type*} {x₀ x₁ x₂ x₃ x₄ : V}
    (hnd : [x₀, x₁, x₂, x₃, x₄].Nodup) :
    Function.Injective ![x₀, x₁, x₂, x₃, x₄] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, -⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Injectivity of a $6$-element vector `![x₀, x₁, x₂, x₃, x₄, x₅]` from `Nodup`. -/
theorem vec6_injective {V : Type*} {x₀ x₁ x₂ x₃ x₄ x₅ : V}
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅].Nodup) :
    Function.Injective ![x₀, x₁, x₂, x₃, x₄, x₅] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩,
    ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, -⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Decidable finite predicate testing whether a triple set `E₀` on `Fin k` contains six distinct
triples covering the six pairs of four core vertices `c₀ < c₁ < c₂ < c₃`. -/
abbrev HasFinBergeK4 {k : ℕ} (E₀ : Finset (Finset (Fin k))) : Prop :=
  ∃ c₀ : Fin k, ∃ c₁ : Fin k, ∃ c₂ : Fin k, ∃ c₃ : Fin k,
    c₀ < c₁ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧
    ∃ t₀₁ ∈ E₀.filter (fun t ↦ c₀ ∈ t ∧ c₁ ∈ t),
    ∃ t₀₂ ∈ E₀.filter (fun t ↦ c₀ ∈ t ∧ c₂ ∈ t),
    ∃ t₀₃ ∈ E₀.filter (fun t ↦ c₀ ∈ t ∧ c₃ ∈ t),
    ∃ t₁₂ ∈ E₀.filter (fun t ↦ c₁ ∈ t ∧ c₂ ∈ t),
    ∃ t₁₃ ∈ E₀.filter (fun t ↦ c₁ ∈ t ∧ c₃ ∈ t),
    ∃ t₂₃ ∈ E₀.filter (fun t ↦ c₂ ∈ t ∧ c₃ ∈ t),
      [t₀₁, t₀₂, t₀₃, t₁₂, t₁₃, t₂₃].Nodup

/-- Decidable finite predicate testing whether `E₀` on `Fin k` contains a copy of $K_4^3 - e$. -/
abbrev HasFinK4MinusEdge {k : ℕ} (E₀ : Finset (Finset (Fin k))) : Prop :=
  ∃ a₀ : Fin k, ∃ a₁ : Fin k, ∃ a₂ : Fin k, ∃ a₃ : Fin k,
    [a₀, a₁, a₂, a₃].Nodup ∧
    {a₀, a₁, a₂} ∈ E₀ ∧ {a₀, a₁, a₃} ∈ E₀ ∧ {a₁, a₂, a₃} ∈ E₀

/-- Lift `HasFinBergeK4 E₀` on `Fin k` (`k ≤ bound`) along an injective map `f : Fin k → V` into
`ContainsBoundedBergeK4 H bound`. -/
theorem containsBoundedBergeK4_of_hasFinBergeK4 {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {k bound : ℕ} (hk : k ≤ bound)
    {f : Fin k → V} (hfinj : Function.Injective f)
    {E₀ : Finset (Finset (Fin k))} (hsub : ∀ t ∈ E₀, t.image f ∈ H.edges)
    (hfin : HasFinBergeK4 E₀) :
    ContainsBoundedBergeK4 H bound := by
  rcases hfin with ⟨c₀, c₁, c₂, c₃, h01, h12, h23,
    t₀₁, ht₀₁, t₀₂, ht₀₂, t₀₃, ht₀₃, t₁₂, ht₁₂, t₁₃, ht₁₃, t₂₃, ht₂₃, hnd_t⟩
  rcases mem_filter.mp ht₀₁ with ⟨hm₀₁, hc₀₁⟩
  rcases mem_filter.mp ht₀₂ with ⟨hm₀₂, hc₀₂⟩
  rcases mem_filter.mp ht₀₃ with ⟨hm₀₃, hc₀₃⟩
  rcases mem_filter.mp ht₁₂ with ⟨hm₁₂, hc₁₂⟩
  rcases mem_filter.mp ht₁₃ with ⟨hm₁₃, hc₁₃⟩
  rcases mem_filter.mp ht₂₃ with ⟨hm₂₃, hc₂₃⟩
  have himg_inj : Function.Injective (fun t : Finset (Fin k) ↦ t.image f) :=
    fun a b hab ↦ image_injective hfinj hab
  let S : Finset V := (univ : Finset (Fin k)).image f
  have hS_le : #S ≤ bound := by
    rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
    exact hk
  have himg_sub : ∀ t : Finset (Fin k), t.image f ⊆ S :=
    fun t ↦ image_subset_image (subset_univ t)
  have hnd_v : [f c₀, f c₁, f c₂, f c₃].Nodup := by
    have hc_nd : [c₀, c₁, c₂, c₃].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_false, not_or, not_false_eq_true, and_true]
      exact ⟨⟨ne_of_lt h01, ne_of_lt (h01.trans h12), ne_of_lt ((h01.trans h12).trans h23)⟩,
        ⟨ne_of_lt h12, ne_of_lt (h12.trans h23)⟩, ne_of_lt h23⟩
    simpa using hc_nd.map hfinj
  have hnd_edges : [t₀₁.image f, t₀₂.image f, t₀₃.image f,
      t₁₂.image f, t₁₃.image f, t₂₃.image f].Nodup := by
    simpa using hnd_t.map himg_inj
  exact containsBoundedBergeK4_of_six_triples hnd_v
    ⟨hsub _ hm₀₁, hsub _ hm₀₂, hsub _ hm₀₃, hsub _ hm₁₂, hsub _ hm₁₃, hsub _ hm₂₃⟩
    hnd_edges
    ⟨⟨mem_image_of_mem f hc₀₁.1, mem_image_of_mem f hc₀₁.2⟩,
     ⟨mem_image_of_mem f hc₀₂.1, mem_image_of_mem f hc₀₂.2⟩,
     ⟨mem_image_of_mem f hc₀₃.1, mem_image_of_mem f hc₀₃.2⟩,
     ⟨mem_image_of_mem f hc₁₂.1, mem_image_of_mem f hc₁₂.2⟩,
     ⟨mem_image_of_mem f hc₁₃.1, mem_image_of_mem f hc₁₃.2⟩,
     ⟨mem_image_of_mem f hc₂₃.1, mem_image_of_mem f hc₂₃.2⟩⟩
    ⟨himg_sub t₀₁, himg_sub t₀₂, himg_sub t₀₃, himg_sub t₁₂, himg_sub t₁₃, himg_sub t₂₃⟩
    hS_le

/-- Lift `HasFinK4MinusEdge E₀` on `Fin k` along an injective map `f : Fin k → V` into
`k4MinusEdge.Embeds H`. -/
theorem embeds_k4MinusEdge_of_hasFinK4MinusEdge {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {k : ℕ}
    {f : Fin k → V} (hfinj : Function.Injective f)
    {E₀ : Finset (Finset (Fin k))} (hsub : ∀ t ∈ E₀, t.image f ∈ H.edges)
    (hfin : HasFinK4MinusEdge E₀) :
    k4MinusEdge.Embeds H := by
  rcases hfin with ⟨a₀, a₁, a₂, a₃, hnd, hm012, hm013, hm123⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, -⟩
  let g : Fin 4 → V := ![f a₀, f a₁, f a₂, f a₃]
  have hginj : Function.Injective g := by
    have ha01 := hfinj.ne h01; have ha02 := hfinj.ne h02; have ha03 := hfinj.ne h03
    have ha12 := hfinj.ne h12; have ha13 := hfinj.ne h13; have ha23 := hfinj.ne h23
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  refine embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hginj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  simp only [k4MinusEdge_edges, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · have heq : ({0, 1, 2} : Finset (Fin 4)).image g = ({a₀, a₁, a₂} : Finset (Fin k)).image f := by
      ext u; simp [g]
    rw [heq]; exact hsub _ hm012
  · have heq : ({0, 1, 3} : Finset (Fin 4)).image g = ({a₀, a₁, a₃} : Finset (Fin k)).image f := by
      ext u; simp [g]
    rw [heq]; exact hsub _ hm013
  · have heq : ({1, 2, 3} : Finset (Fin 4)).image g = ({a₁, a₂, a₃} : Finset (Fin k)).image f := by
      ext u; simp [g]
    rw [heq]; exact hsub _ hm123

/-- Direct 4-vertex constructor for `k4MinusEdge.Embeds H`. -/
theorem embeds_k4MinusEdge_of_four_verts {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u₀ u₁ u₂ u₃ : V}
    (hnd : [u₀, u₁, u₂, u₃].Nodup)
    (he012 : ({u₀, u₁, u₂} : Finset V) ∈ H.edges)
    (he013 : ({u₀, u₁, u₃} : Finset V) ∈ H.edges)
    (he123 : ({u₁, u₂, u₃} : Finset V) ∈ H.edges) :
    k4MinusEdge.Embeds H := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, -⟩
  let g : Fin 4 → V := ![u₀, u₁, u₂, u₃]
  have hginj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  refine embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hginj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  simp only [k4MinusEdge_edges, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · have heq : ({0, 1, 2} : Finset (Fin 4)).image g = {u₀, u₁, u₂} := by ext u; simp [g]
    rw [heq]; exact he012
  · have heq : ({0, 1, 3} : Finset (Fin 4)).image g = {u₀, u₁, u₃} := by ext u; simp [g]
    rw [heq]; exact he013
  · have heq : ({1, 2, 3} : Finset (Fin 4)).image g = {u₁, u₂, u₃} := by ext u; simp [g]
    rw [heq]; exact he123

end FiniteModelLifting

/-! ### 2. Superadditive component bound `componentBound` and `G*`-component aggregation -/

section ComponentBound

/-- Upper bound `max (2 * c) (traceBound c)` on `#(traceSubEdges H A C)` for a single connected
component `C` of size `c` (accommodating $1$-vertex double loops of size $2$ and $2$-vertex
dumbbells of size $4$, while agreeing with `traceBound c` for all `c ≥ 3`). -/
@[expose]
def componentBound (c : ℕ) : ℕ :=
  max (2 * c) (traceBound c)

@[simp]
theorem componentBound_zero : componentBound 0 = 0 := by decide

@[simp]
theorem componentBound_one : componentBound 1 = 2 := by decide

@[simp]
theorem componentBound_two : componentBound 2 = 4 := by decide

/-- `traceBound c ≤ componentBound c` for all `c`. -/
theorem traceBound_le_componentBound (c : ℕ) : traceBound c ≤ componentBound c :=
  le_max_right _ _

/-- For `3 ≤ c`, `componentBound c = traceBound c` because `2 * c ≤ c + c ^ 2 / 3`. -/
theorem componentBound_eq_traceBound {c : ℕ} (hc : 3 ≤ c) :
    componentBound c = traceBound c := by
  rw [componentBound, max_eq_right_iff, traceBound_def]
  have hsq : 3 * c ≤ c ^ 2 := by nlinarith
  omega

/-- **Unconditional superadditivity** of `componentBound`. -/
theorem componentBound_add_le (a b : ℕ) :
    componentBound a + componentBound b ≤ componentBound (a + b) := by
  rcases lt_or_ge a 3 with ha | ha <;> rcases lt_or_ge b 3 with hb | hb
  · rcases a with _ | _ | _ | a
    · simp
    · rcases b with _ | _ | _ | b
      · decide
      · decide
      · decide
      · omega
    · rcases b with _ | _ | _ | b
      · decide
      · decide
      · decide
      · omega
    · omega
  · rw [componentBound_eq_traceBound hb]
    rcases a with _ | _ | _ | a
    · simp [traceBound_le_componentBound]
    · rw [show 0 + 1 + b = b + 1 by omega, componentBound_one,
        componentBound_eq_traceBound (by omega), traceBound_def, traceBound_def]
      have hsq : b ^ 2 + 6 ≤ (b + 1) ^ 2 := by nlinarith
      omega
    · rw [show 0 + 1 + 1 + b = b + 2 by omega, componentBound_two,
        componentBound_eq_traceBound (by omega), traceBound_def, traceBound_def]
      have hsq : b ^ 2 + 12 ≤ (b + 2) ^ 2 := by nlinarith
      omega
    · omega
  · rw [componentBound_eq_traceBound ha]
    rcases b with _ | _ | _ | b
    · simp [traceBound_le_componentBound]
    · rw [show a + (0 + 1) = a + 1 by omega, componentBound_one,
        componentBound_eq_traceBound (by omega), traceBound_def, traceBound_def]
      have hsq : a ^ 2 + 6 ≤ (a + 1) ^ 2 := by nlinarith
      omega
    · rw [show a + (0 + 1 + 1) = a + 2 by omega, componentBound_two,
        componentBound_eq_traceBound (by omega), traceBound_def, traceBound_def]
      have hsq : a ^ 2 + 12 ≤ (a + 2) ^ 2 := by nlinarith
      omega
    · omega
  · rw [componentBound_eq_traceBound ha, componentBound_eq_traceBound hb,
      componentBound_eq_traceBound (by omega)]
    exact traceBound_add_le a b

/-- For `4 ≤ m` ($n \ge 7$), `3 + componentBound (m - 1) ≤ traceBound m`. -/
theorem three_add_componentBound_sub_one_le_traceBound {m : ℕ} (hm : 4 ≤ m) :
    3 + componentBound (m - 1) ≤ traceBound m := by
  rw [componentBound_eq_traceBound (by omega), traceBound_def, traceBound_def]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 4 + d - 1 = 3 + d by omega]
  have hsq : (3 + d) ^ 2 + 6 ≤ (4 + d) ^ 2 := by nlinarith
  omega

/-- `IsTraceComponent H A C` holds when `C` is the vertex finset of a connected component of
`traceSimpleGraph H A`. -/
@[expose]
def IsTraceComponent {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (A : Finset V)
    (C : Finset {v : V // v ∉ A}) : Prop :=
  C.Nonempty ∧
    ∀ u ∈ C, ∀ w : {v : V // v ∉ A}, (traceSimpleGraph H A).Reachable u w ↔ w ∈ C

/-- Every `IsTraceComponent H A C` is closed under `surplusGraph H A`. -/
theorem isSurplusClosed_of_isTraceComponent {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {A : Finset V} {C : Finset {v : V // v ∉ A}}
    (hC : IsTraceComponent H A C) :
    ∀ u ∈ C, ∀ w : {v : V // v ∉ A}, (surplusGraph H A).Adj u w → w ∈ C :=
  fun u hu w hadj ↦ (hC.2 u hu w).mp (surplusGraph_le_traceSimpleGraph H A hadj).reachable

/-- **Componentwise aggregation**: if `U` is closed under `traceSimpleGraph H A` and every
connected component `C ⊆ U` satisfies `#(traceSubEdges H A C) ≤ componentBound #C`, then
`#(traceSubEdges H A U) ≤ componentBound #U`. -/
theorem card_traceSubEdges_le_componentBound_of_closed {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {A : Finset V} {U : Finset {v : V // v ∉ A}}
    (hclosed : ∀ u ∈ U, ∀ w : {v : V // v ∉ A}, (traceSimpleGraph H A).Adj u w → w ∈ U)
    (hcomp : ∀ C : Finset {v : V // v ∉ A},
      IsTraceComponent H A C → C ⊆ U → #(traceSubEdges H A C) ≤ componentBound #C) :
    #(traceSubEdges H A U) ≤ componentBound #U := by
  classical
  suffices ∀ m (Q : Finset {v : V // v ∉ A}), #Q = m →
      (∀ u ∈ Q, ∀ w, (traceSimpleGraph H A).Adj u w → w ∈ Q) →
      (∀ C, IsTraceComponent H A C → C ⊆ Q → #(traceSubEdges H A C) ≤ componentBound #C) →
      #(traceSubEdges H A Q) ≤ componentBound #Q from
    this #U U rfl hclosed hcomp
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Q rfl hQclosed hQcomp
    by_cases hQne : Q.Nonempty
    · rcases hQne with ⟨u₀, hu₀⟩
      set C := Q.filter (fun w ↦ (traceSimpleGraph H A).Reachable u₀ w)
      have hu₀C : u₀ ∈ C := mem_filter.mpr ⟨hu₀, SimpleGraph.Reachable.refl u₀⟩
      have hCsub : C ⊆ Q := filter_subset _ Q
      have hCcomp : IsTraceComponent H A C := by
        refine ⟨⟨u₀, hu₀C⟩, fun u huC w ↦ ?_⟩
        have hu0u : (traceSimpleGraph H A).Reachable u₀ u := (mem_filter.mp huC).2
        exact ⟨fun huw ↦ mem_filter.mpr
            ⟨mem_of_reachable_of_adj_closed hQclosed hu₀ (hu0u.trans huw), hu0u.trans huw⟩,
          fun hwC ↦ hu0u.symm.trans (mem_filter.mp hwC).2⟩
      set R := Q \ C
      have hdisj : Disjoint C R := disjoint_sdiff_self_right
      have hunion : C ∪ R = Q := union_sdiff_of_subset hCsub
      have hno_cross : ∀ u ∈ C, ∀ w ∈ R, ¬ (traceSimpleGraph H A).Adj u w := by
        intro u huC w hwR hadj
        exact (mem_sdiff.mp hwR).2 ((hCcomp.2 u huC w).mp hadj.reachable)
      have hRclosed : ∀ u ∈ R, ∀ w, (traceSimpleGraph H A).Adj u w → w ∈ R := by
        intro u huR w hadj
        rcases mem_sdiff.mp huR with ⟨huQ, _⟩
        exact mem_sdiff.mpr ⟨hQclosed u huQ w hadj, fun hwC ↦ hno_cross w hwC u huR hadj.symm⟩
      have hC_bound : #(traceSubEdges H A C) ≤ componentBound #C := hQcomp C hCcomp hCsub
      have hCpos : 0 < #C := card_pos.mpr ⟨u₀, hu₀C⟩
      have hcard_eq : #Q = #C + #R := by rw [← hunion, card_union_of_disjoint hdisj]
      have hR_bound : #(traceSubEdges H A R) ≤ componentBound #R :=
        ih #R (by omega) R rfl hRclosed
          (fun C' hC' hsub' ↦ hQcomp C' hC' (hsub'.trans sdiff_subset))
      have hsplit := card_traceSubEdges_union_of_no_cross_edge H A hdisj hno_cross
      rw [hunion] at hsplit
      calc #(traceSubEdges H A Q)
          = #(traceSubEdges H A C) + #(traceSubEdges H A R) := hsplit
        _ ≤ componentBound #C + componentBound #R := Nat.add_le_add hC_bound hR_bound
        _ ≤ componentBound (#C + #R) := componentBound_add_le #C #R
        _ = componentBound #Q := by rw [← hcard_eq]
    · rw [not_nonempty_iff_eq_empty.mp hQne]
      have hemp : traceSubEdges H A ∅ = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro e he
        rcases mem_filter.mp he with ⟨heT, hsub⟩
        rcases mem_traceEdges_iff.mp heT with ⟨heH, _, h2⟩
        have hc := card_sdiff_add_card_inter e A
        rw [H.edge_card e heH] at hc
        rcases card_pos.mp (by omega : 0 < #(e \ A)) with ⟨v, hv⟩
        simpa using hsub hv
      simp [hemp]

/-- Cardinality of `univ : Finset {v : V // v ∉ A}` equals `Fintype.card V - #A`. -/
theorem card_traceVerts_univ {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) :
    #(univ : Finset {v : V // v ∉ A}) = Fintype.card V - #A := by
  have hbij : #(univ : Finset {v : V // v ∉ A}) = #(univ \ A) :=
    card_bij (fun u _ ↦ u.1)
      (fun u _ ↦ mem_sdiff.mpr ⟨mem_univ u.1, u.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (mem_sdiff.mp hv).2⟩, mem_univ _, rfl⟩)
  rw [hbij, card_sdiff_of_subset (subset_univ A), card_univ]

end ComponentBound

/-! ### 3. Subclaim 1 (`main.tex:256–265`): Bad Surplus Blocks Inside $Z$ -/

section Subclaim1

variable {V : Type*} [DecidableEq V]

/-- Finite check for dumbbell isolation (`main.tex:262`): on `Fin 6` (`0,1,2 = A`, `3,4 = z₁, z₂`,
`5 = extra`), `{0,1,2}`, double edge `{0,3,4}, {1,3,4}`, loops `{0,1,3}, {0,1,4}`, plus any extra
trace edge `{0,3,5}` or `{1,3,5}` contains Berge-$K_4$. -/
private lemma fin_dumbbell_extra_edge_bergeK4 (l : Fin 6) (hl : l = 0 ∨ l = 1) :
    HasFinBergeK4 ({ {0, 1, 2}, {0, 3, 4}, {1, 3, 4}, {0, 1, 3}, {0, 1, 4}, {l, 3, 5} } :
      Finset (Finset (Fin 6))) := by
  rcases hl with rfl | rfl <;> decide

/-- Finite check for a chorded dumbbell (`{0,3,4}, {1,3,4}, {0,1,3}, {0,1,4}` plus a third edge on
`3` within `{0,1,2,3,4}`, e.g. `{2,3,4}` or `{0,2,3}` or `{1,2,3}`): already prohibited by
`vertexLabelUnion z₁ = {i, j}`. Let's state the clean isolation lemma for any bad 2-vertex block
in $Z$. -/
theorem bad_pair_in_Z_isolated {H : UniformHypergraph 3 V} (B : BergeTriangle H)
    (hfree : ¬ ContainsBoundedBergeK4 H 9)
    {u₁ u₂ : {v : V // v ∉ B.base}} (hne : u₁ ≠ u₂)
    (hu₁Z : u₁.1 ≠ B.x ∧ u₁.1 ≠ B.y) (hu₂Z : u₂.1 ≠ B.x ∧ u₂.1 ≠ B.y)
    (hbad : IsBadTraceSet H B.base ({u₁, u₂} : Finset {v : V // v ∉ B.base}))
    (hsurp_adj : (surplusGraph H B.base).Adj u₁ u₂) :
    loopMult H B.base u₁.1 = 1 ∧ loopMult H B.base u₂.1 = 1 ∧
      edgeMult H B.base u₁.1 u₂.1 = 2 ∧
      #(traceSubEdges H B.base ({u₁, u₂} : Finset {v : V // v ∉ B.base})) = 4 ∧
      (∀ w : {v : V // v ∉ B.base}, w ∉ ({u₁, u₂} : Finset {v : V // v ∉ B.base}) →
        ¬ (traceSimpleGraph H B.base).Adj u₁ w ∧ ¬ (traceSimpleGraph H B.base).Adj u₂ w) ∧
      k4MinusEdge.Embeds H := by
  have hval_ne : u₁.1 ≠ u₂.1 := fun h ↦ hne (Subtype.ext h)
  have hm_le2 := (mult_le_two_at_Z B hfree u₁.2 hu₁Z.1 hu₁Z.2).2 u₂.1 u₂.2 hval_ne
  have hm_eq2 : edgeMult H B.base u₁.1 u₂.1 = 2 := by
    have := hsurp_adj.2
    omega
  -- Neither `u₁` nor `u₂` can have `loopMult = 2` (since `u₁, u₂` are adjacent in `G*`).
  have hl1_le1 : loopMult H B.base u₁.1 ≤ 1 := by
    have hle2 := (mult_le_two_at_Z B hfree u₁.2 hu₁Z.1 hu₁Z.2).1
    by_contra hgt1
    have heq2 : loopMult H B.base u₁.1 = 2 := by omega
    exact (double_loop_isolated_at_Z B hfree u₁.2 hu₁Z.1 hu₁Z.2 heq2).2.2 u₂
      (surplusGraph_le_traceSimpleGraph H B.base hsurp_adj)
  have hl2_le1 : loopMult H B.base u₂.1 ≤ 1 := by
    have hle2 := (mult_le_two_at_Z B hfree u₂.2 hu₂Z.1 hu₂Z.2).1
    by_contra hgt1
    have heq2 : loopMult H B.base u₂.1 = 2 := by omega
    exact (double_loop_isolated_at_Z B hfree u₂.2 hu₂Z.1 hu₂Z.2 heq2).2.2 u₁
      (surplusGraph_le_traceSimpleGraph H B.base hsurp_adj.symm)
  -- Compute `traceSurplus H B.base {u₁, u₂}`.
  have hp_set : (({u₁, u₂} : Finset {v : V // v ∉ B.base}).sym2.filter (fun p ↦ ¬ p.IsDiag)) =
      {s(u₁, u₂)} := by
    ext p
    refine Sym2.ind (fun a b ↦ ?_) p
    simp only [mem_filter, mem_sym2_iff, Sym2.mk_isDiag_iff, mem_singleton, Sym2.eq_iff,
      mem_insert]
    constructor
    · rintro ⟨hab_mem, hab_ne⟩
      have ha := hab_mem a (Sym2.mem_mk_left a b)
      have hb := hab_mem b (Sym2.mem_mk_right a b)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab_ne
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hab_ne
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨fun z hz ↦ ?_, hne⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
      · refine ⟨fun z hz ↦ ?_, hne.symm⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
  have hsurp_val : traceSurplus H B.base {u₁, u₂} =
      loopMult H B.base u₁.1 + loopMult H B.base u₂.1 + 1 := by
    rw [traceSurplus_def, sum_pair hne, hp_set, sum_singleton, edgeMultSym2_mk]
    simp only [hne, ↓reduceIte, hm_eq2]
  have hbad' : 2 < traceSurplus H B.base {u₁, u₂} := by
    simpa [isBadTraceSet_iff, card_pair hne] using hbad
  have hl1_eq1 : loopMult H B.base u₁.1 = 1 := by omega
  have hl2_eq1 : loopMult H B.base u₂.1 = 1 := by omega
  -- Extract `{i, j} = vertexLabelUnion u₁ = vertexLabelUnion u₂`!
  rcases multiedge_mem_Z_pair B hfree u₁.2 hu₁Z.1 hu₁Z.2 u₂.2 hval_ne hsurp_adj.2 with
    ⟨i, hiB, j, hjB, hij, he12_i, he12_j, hZ1⟩
  have hsurp21 : 2 ≤ edgeMult H B.base u₂.1 u₁.1 := by
    rw [edgeMult_comm]; exact hsurp_adj.2
  rcases multiedge_mem_Z_pair B hfree u₂.2 hu₂Z.1 hu₂Z.2 u₁.2 hval_ne.symm hsurp21 with
    ⟨i', _, j', _, _, he21_i', he21_j', hZ2⟩
  -- Both `{i, j}` and `{i', j'}` equal `vertexLabelUnion H B.base u₂.1`:
  have hZ2_ij : vertexLabelUnion H B.base u₂.1 = {i, j} := by
    have hsub_ij : ({i, j} : Finset V) ⊆ vertexLabelUnion H B.base u₂.1 := by
      have hm_i : ({i, u₁.1, u₂.1} : Finset V) ∈ traceEdges H B.base := by
        have hp : ({i, u₁.1, u₂.1} : Finset V) ∈ tracePairEdges H B.base u₁.1 u₂.1 := by
          refine (mem_tracePairEdges_iff u₁.2 u₂.2 hval_ne).mpr ⟨he12_i, by simp, by simp, ?_⟩
          have heq : ({i, u₁.1, u₂.1} : Finset V) ∩ B.base = {i} := by
            ext v; simp only [mem_inter, mem_insert, mem_singleton]
            exact ⟨fun ⟨h, hvB⟩ ↦ h.elim id (fun h2 ↦ h2.elim (fun hv ↦ absurd (hv ▸ hvB) u₁.2)
              (fun hv ↦ absurd (hv ▸ hvB) u₂.2)), fun hv ↦ ⟨Or.inl hv, hv ▸ hiB⟩⟩
          rw [heq, card_singleton]
        exact (mem_filter.mp hp).1
      have hm_j : ({j, u₁.1, u₂.1} : Finset V) ∈ traceEdges H B.base := by
        have hp : ({j, u₁.1, u₂.1} : Finset V) ∈ tracePairEdges H B.base u₁.1 u₂.1 := by
          refine (mem_tracePairEdges_iff u₁.2 u₂.2 hval_ne).mpr ⟨he12_j, by simp, by simp, ?_⟩
          have heq : ({j, u₁.1, u₂.1} : Finset V) ∩ B.base = {j} := by
            ext v; simp only [mem_inter, mem_insert, mem_singleton]
            exact ⟨fun ⟨h, hvB⟩ ↦ h.elim id (fun h2 ↦ h2.elim (fun hv ↦ absurd (hv ▸ hvB) u₁.2)
              (fun hv ↦ absurd (hv ▸ hvB) u₂.2)), fun hv ↦ ⟨Or.inl hv, hv ▸ hjB⟩⟩
          rw [heq, card_singleton]
        exact (mem_filter.mp hp).1
      intro v hv
      rcases mem_insert.mp hv with rfl | hv'
      · exact mem_biUnion.mpr ⟨{v, u₁.1, u₂.1}, mem_filter.mpr ⟨hm_i, by simp⟩,
          mem_inter.mpr ⟨by simp, hiB⟩⟩
      · rw [mem_singleton.mp hv']
        exact mem_biUnion.mpr ⟨{j, u₁.1, u₂.1}, mem_filter.mpr ⟨hm_j, by simp⟩,
          mem_inter.mpr ⟨by simp, hjB⟩⟩
    apply (eq_of_subset_of_card_le hsub_ij ?_).symm
    rw [hZ2, card_pair hij]
    exact (card_insert_le i' {j'}).trans (by simp)
  -- Extract the unique loops `{i, j, u₁.1} ∈ H.edges` and `{i, j, u₂.1} ∈ H.edges`!
  have hloop_u1 : ({i, j, u₁.1} : Finset V) ∈ H.edges := by
    rcases card_eq_one.mp hl1_eq1 with ⟨eL, heL_eq⟩
    have heL_mem : eL ∈ traceLoops H B.base u₁.1 := by rw [heL_eq]; simp
    rcases (mem_traceLoops_iff u₁.2).mp heL_mem with ⟨heLH, hu1L, hc2L⟩
    have hsub_ij : eL ∩ B.base ⊆ {i, j} := by
      rw [← hZ1]
      intro a ha
      exact mem_biUnion.mpr ⟨eL, mem_filter.mpr ⟨(mem_filter.mp heL_mem).1, hu1L⟩, ha⟩
    have hinter_eq : eL ∩ B.base = {i, j} :=
      eq_of_subset_of_card_le hsub_ij (by rw [hc2L, card_pair hij])
    have heL_form : eL = {i, j, u₁.1} := by
      rw [← sdiff_union_inter eL B.base, (mem_filter.mp heL_mem).2, hinter_eq]
      ext v; simp only [mem_union, mem_insert, mem_singleton]; tauto
    exact heL_form ▸ heLH
  have hloop_u2 : ({i, j, u₂.1} : Finset V) ∈ H.edges := by
    rcases card_eq_one.mp hl2_eq1 with ⟨eL, heL_eq⟩
    have heL_mem : eL ∈ traceLoops H B.base u₂.1 := by rw [heL_eq]; simp
    rcases (mem_traceLoops_iff u₂.2).mp heL_mem with ⟨heLH, hu2L, hc2L⟩
    have hsub_ij : eL ∩ B.base ⊆ {i, j} := by
      rw [← hZ2_ij]
      intro a ha
      exact mem_biUnion.mpr ⟨eL, mem_filter.mpr ⟨(mem_filter.mp heL_mem).1, hu2L⟩, ha⟩
    have hinter_eq : eL ∩ B.base = {i, j} :=
      eq_of_subset_of_card_le hsub_ij (by rw [hc2L, card_pair hij])
    have heL_form : eL = {i, j, u₂.1} := by
      rw [← sdiff_union_inter eL B.base, (mem_filter.mp heL_mem).2, hinter_eq]
      ext v; simp only [mem_union, mem_insert, mem_singleton]; tauto
    exact heL_form ▸ heLH
  -- Embed `k4MinusEdge` on `{i, j, u₁.1, u₂.1}` (`{i, j, u₁}, {i, u₁, u₂}, {j, u₁, u₂}`):
  have hk4m : k4MinusEdge.Embeds H := by
    refine embeds_k4MinusEdge_of_four_verts (u₀ := i) (u₁ := u₁.1) (u₂ := j) (u₃ := u₂.1)
      ?_ ?_ ?_ ?_
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_false, not_or, not_false_eq_true, and_true]
      exact ⟨⟨fun h ↦ u₁.2 (h ▸ hiB), hij, fun h ↦ u₂.2 (h ▸ hiB)⟩,
        ⟨fun h ↦ u₁.2 (h ▸ hjB), hval_ne⟩, fun h ↦ u₂.2 (h ▸ hjB)⟩
    · rw [finset_triple_swap23]; exact hloop_u1
    · exact he12_i
    · rw [finset_triple_swap12]; exact he12_j
  -- Compute `#(traceSubEdges H B.base {u₁, u₂}) = 4`:
  have hsimple_eq1 : #(traceSimpleSubEdges H B.base {u₁, u₂}) = 1 := by
    have hflt : traceSimpleSubEdges H B.base {u₁, u₂} = {s(u₁, u₂)} := by
      rw [traceSimpleSubEdges_def, hp_set, filter_singleton]
      have h1_le : 1 ≤ edgeMultSym2 H B.base s(u₁, u₂) := by
        simp [edgeMultSym2_mk, hne, hm_eq2]
      simp only [h1_le, ↓reduceIte]
    rw [hflt, card_singleton]
  have hsub_card4 : #(traceSubEdges H B.base {u₁, u₂}) = 4 := by
    rw [card_traceSubEdges_eq_simple_add_surplus, hsimple_eq1, hsurp_val, hl1_eq1, hl2_eq1]
  -- Prove no edge in `G*` crosses from `u₁` or `u₂` to `w ∉ {u₁, u₂}`!
  rcases card_eq_one.mp (by
      rw [card_sdiff_of_subset (fun x hx ↦ by
        rcases mem_insert.mp hx with rfl | hx'
        · exact hiB
        · rw [mem_singleton.mp hx']; exact hjB), B.card_base, card_pair hij] :
      #(B.base \ {i, j}) = 1) with ⟨k, hk_eq⟩
  have hk_in : k ∈ B.base \ {i, j} := by rw [hk_eq]; exact mem_singleton_self k
  have hkB : k ∈ B.base := (mem_sdiff.mp hk_in).1
  have hk_not_ij : k ∉ ({i, j} : Finset V) := (mem_sdiff.mp hk_in).2
  have hbase_ijk : B.base = {i, j, k} := by
    ext v
    by_cases hv : v ∈ ({i, j} : Finset V)
    · rcases mem_insert.mp hv with rfl | hv'
      · simp [hiB]
      · rw [mem_singleton.mp hv']; simp [hjB]
    · have hv_iff : v ∈ B.base ↔ v ∈ B.base \ {i, j} := by simp [hv]
      rw [hv_iff, hk_eq]
      simp only [mem_singleton, mem_insert]
      exact ⟨fun hvk ↦ Or.inr (Or.inr hvk), fun h ↦ by
        rcases h with rfl | rfl | rfl
        · exact absurd (by simp) hv
        · exact absurd (by simp) hv
        · rfl⟩
  have hno_extra : ∀ (a b : {v : V // v ∉ B.base}),
      a ≠ b → ({i, a.1, b.1} : Finset V) ∈ H.edges → ({j, a.1, b.1} : Finset V) ∈ H.edges →
      ({i, j, a.1} : Finset V) ∈ H.edges → ({i, j, b.1} : Finset V) ∈ H.edges →
      vertexLabelUnion H B.base a.1 = {i, j} →
      ∀ w : {v : V // v ∉ B.base}, w ≠ a → w ≠ b → ¬ (traceSimpleGraph H B.base).Adj a w := by
    intro a b hab ha_i ha_j haL hbL haZ w hwa hwb hadj_aw
    rcases traceSimpleGraph_adj_iff_exists.mp hadj_aw with ⟨_, e_aw, he_awH, ha_e, hw_e, hc1_aw⟩
    rcases card_eq_one.mp hc1_aw with ⟨p, hp_eq⟩
    have hp_ij : p ∈ ({i, j} : Finset V) := by
      rw [← haZ]
      exact mem_biUnion.mpr ⟨e_aw,
        mem_filter.mpr ⟨mem_traceEdges_iff.mpr ⟨he_awH, by omega, by omega⟩, ha_e⟩,
        by rw [traceEdgeLabel_def, hp_eq]; exact mem_singleton_self p⟩
    have he_aw_form : e_aw = {p, a.1, w.1} := by
      have hsdiff_aw : e_aw \ B.base = {a.1, w.1} := by
        apply eq_of_subset_of_card_le
        · intro z hz
          have : ({a.1, w.1} : Finset V) ⊆ e_aw \ B.base := by
            intro x hx
            rcases mem_insert.mp hx with rfl | hx'
            · exact mem_sdiff.mpr ⟨ha_e, a.2⟩
            · rw [mem_singleton.mp hx']; exact mem_sdiff.mpr ⟨hw_e, w.2⟩
          have hc_sum := card_sdiff_add_card_inter e_aw B.base
          rw [H.edge_card e_aw he_awH, hc1_aw] at hc_sum
          have heq_sub := eq_of_subset_of_card_le this
            (by rw [card_pair (fun h ↦ hwa.symm (Subtype.ext h))]; omega)
          rwa [heq_sub]
        · rw [card_pair (fun h ↦ hwa.symm (Subtype.ext h))]
          have hc_sum := card_sdiff_add_card_inter e_aw B.base
          rw [H.edge_card e_aw he_awH, hc1_aw] at hc_sum
          omega
      rw [← sdiff_union_inter e_aw B.base, hsdiff_aw, hp_eq, finset_pair_union_singleton]
    -- Lift from `Fin 6` via `![i, j, k, a.1, b.1, w.1]`!
    let f6 : Fin 6 → V := ![i, j, k, a.1, b.1, w.1]
    have hf6 : Function.Injective f6 := by
      apply vec6_injective
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_false, not_or, not_false_eq_true, and_true]
      exact ⟨⟨hij, fun h ↦ hk_not_ij (h ▸ by simp), fun h ↦ a.2 (h ▸ hiB),
              fun h ↦ b.2 (h ▸ hiB), fun h ↦ w.2 (h ▸ hiB)⟩,
        ⟨fun h ↦ hk_not_ij (h ▸ by simp), fun h ↦ a.2 (h ▸ hjB),
         fun h ↦ b.2 (h ▸ hjB), fun h ↦ w.2 (h ▸ hjB)⟩,
        ⟨fun h ↦ a.2 (h ▸ hkB), fun h ↦ b.2 (h ▸ hkB), fun h ↦ w.2 (h ▸ hkB)⟩,
        ⟨fun h ↦ hab (Subtype.ext h), fun h ↦ hwa (Subtype.ext h.symm)⟩,
        fun h ↦ hwb (Subtype.ext h.symm)⟩
    rcases mem_insert.mp hp_ij with rfl | hp_j
    · apply hfree
      refine containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 6 ≤ 9) hf6
        (E₀ := { {0, 1, 2}, {0, 3, 4}, {1, 3, 4}, {0, 1, 3}, {0, 1, 4}, {0, 3, 5} }) ?_
        (fin_dumbbell_extra_edge_bergeK4 0 (Or.inl rfl))
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · have heq : ({0, 1, 2} : Finset (Fin 6)).image f6 = B.base := by
          rw [hbase_ijk]; ext v; simp [f6]
        rw [heq]; exact B.base_mem
      · have heq : ({0, 3, 4} : Finset (Fin 6)).image f6 = {p, a.1, b.1} := by ext v; simp [f6]
        rw [heq]; exact ha_i
      · have heq : ({1, 3, 4} : Finset (Fin 6)).image f6 = {j, a.1, b.1} := by ext v; simp [f6]
        rw [heq]; exact ha_j
      · have heq : ({0, 1, 3} : Finset (Fin 6)).image f6 = {p, j, a.1} := by ext v; simp [f6]
        rw [heq]; exact haL
      · have heq : ({0, 1, 4} : Finset (Fin 6)).image f6 = {p, j, b.1} := by ext v; simp [f6]
        rw [heq]; exact hbL
      · have heq : ({0, 3, 5} : Finset (Fin 6)).image f6 = e_aw := by
          rw [he_aw_form]; ext v; simp [f6]
        rw [heq]; exact he_awH
    · rw [mem_singleton.mp hp_j] at he_aw_form
      apply hfree
      refine containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 6 ≤ 9) hf6
        (E₀ := { {0, 1, 2}, {0, 3, 4}, {1, 3, 4}, {0, 1, 3}, {0, 1, 4}, {1, 3, 5} }) ?_
        (fin_dumbbell_extra_edge_bergeK4 1 (Or.inr rfl))
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · have heq : ({0, 1, 2} : Finset (Fin 6)).image f6 = B.base := by
          rw [hbase_ijk]; ext v; simp [f6]
        rw [heq]; exact B.base_mem
      · have heq : ({0, 3, 4} : Finset (Fin 6)).image f6 = {i, a.1, b.1} := by ext v; simp [f6]
        rw [heq]; exact ha_i
      · have heq : ({1, 3, 4} : Finset (Fin 6)).image f6 = {j, a.1, b.1} := by ext v; simp [f6]
        rw [heq]; exact ha_j
      · have heq : ({0, 1, 3} : Finset (Fin 6)).image f6 = {i, j, a.1} := by ext v; simp [f6]
        rw [heq]; exact haL
      · have heq : ({0, 1, 4} : Finset (Fin 6)).image f6 = {i, j, b.1} := by ext v; simp [f6]
        rw [heq]; exact hbL
      · have heq : ({1, 3, 5} : Finset (Fin 6)).image f6 = e_aw := by
          rw [he_aw_form]; ext v; simp [f6]
        rw [heq]; exact he_awH
  have he21_i : ({i, u₂.1, u₁.1} : Finset V) ∈ H.edges := by
    rwa [finset_triple_swap23]
  have he21_j : ({j, u₂.1, u₁.1} : Finset V) ∈ H.edges := by
    rwa [finset_triple_swap23]
  refine ⟨hl1_eq1, hl2_eq1, hm_eq2, hsub_card4, fun w hw ↦ ?_, hk4m⟩
  simp only [mem_insert, mem_singleton, not_or] at hw
  exact ⟨hno_extra u₁ u₂ hne he12_i he12_j hloop_u1 hloop_u2 hZ1 w hw.1 hw.2,
    hno_extra u₂ u₁ hne.symm he21_i he21_j hloop_u2 hloop_u1 hZ2_ij w hw.2 hw.1⟩

/-- Helper: extract the two parallel hyperedges `{i, u, w}` and `{j, u, w}` whenever
`vertexLabelUnion H B.base u = {i, j}` (`i ≠ j`) and `2 ≤ edgeMult H B.base u w` (`u ∈ Z`). -/
theorem mem_edges_of_multiedge_and_label_pair {H : UniformHypergraph 3 V} (B : BergeTriangle H)
    (hfree : ¬ ContainsBoundedBergeK4 H 9)
    {u w : V} (hu_base : u ∉ B.base) (hux : u ≠ B.x) (huy : u ≠ B.y)
    (hw_base : w ∉ B.base) (huw : u ≠ w)
    {i j : V} (hij : i ≠ j)
    (hZ : vertexLabelUnion H B.base u = {i, j})
    (hmult : 2 ≤ edgeMult H B.base u w) :
    ({i, u, w} : Finset V) ∈ H.edges ∧ ({j, u, w} : Finset V) ∈ H.edges := by
  rcases multiedge_mem_Z_pair B hfree hu_base hux huy hw_base huw hmult with
    ⟨i', _, j', _, _, he_i', he_j', hZ'⟩
  have hpair_eq : ({i, j} : Finset V) = {i', j'} := hZ.symm.trans hZ'
  have hi_mem : i ∈ ({i', j'} : Finset V) := by rw [← hpair_eq]; simp
  have hj_mem : j ∈ ({i', j'} : Finset V) := by rw [← hpair_eq]; simp
  rcases mem_insert.mp hi_mem with hi1 | hi2 <;> rcases mem_insert.mp hj_mem with hj1 | hj2
  · exact absurd (hi1.trans hj1.symm) hij
  · rw [hi1, mem_singleton.mp hj2]; exact ⟨he_i', he_j'⟩
  · rw [mem_singleton.mp hi2, hj1]; exact ⟨he_j', he_i'⟩
  · exact absurd ((mem_singleton.mp hi2).trans (mem_singleton.mp hj2).symm) hij

/-- **Subclaim 1 of Lemma 8 (`main.tex:259–265`)**: every bad surplus block `Q`
contained in $Z$ has `#Q ≤ 2`, is an isolated connected component of `traceSimpleGraph H B.base`,
satisfies `#(traceSubEdges H B.base Q) = 2 * #Q`, and forces `k4MinusEdge.Embeds H`. -/
theorem bad_surplusBlock_in_Z_structure {H : UniformHypergraph 3 V} (B : BergeTriangle H)
    (hfree : ¬ ContainsBoundedBergeK4 H 9)
    {Q : Finset {v : V // v ∉ B.base}}
    (hQblk : IsSurplusBlock H B.base Q)
    (hQZ : ∀ u ∈ Q, u.1 ≠ B.x ∧ u.1 ≠ B.y)
    (hQbad : IsBadTraceSet H B.base Q) :
    (#Q = 1 ∨ #Q = 2) ∧
      IsTraceComponent H B.base Q ∧
      #(traceSubEdges H B.base Q) = 2 * #Q ∧
      k4MinusEdge.Embeds H := by
  classical
  have hQne := hQblk.1
  have hpos : 1 ≤ #Q := card_pos.mpr hQne
  rcases lt_or_ge #Q 3 with hlt3 | hge3
  · have h12 : #Q = 1 ∨ #Q = 2 := by omega
    rcases h12 with hc1 | hc2
    · -- `#Q = 1`: isolated double loop in $Z$!
      rcases card_eq_one.mp hc1 with ⟨u₀, rfl⟩
      have hu₀Z := hQZ u₀ (mem_singleton_self u₀)
      have hp_empty : (({u₀} : Finset {v : V // v ∉ B.base}).sym2.filter (fun p ↦ ¬ p.IsDiag)) =
          ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro p hp
        refine Sym2.ind (fun a b hp' ↦ ?_) p hp
        rcases mem_filter.mp hp' with ⟨hmem, hnd⟩
        have ha : a = u₀ := mem_singleton.mp ((mem_sym2_iff.mp hmem) a (Sym2.mem_mk_left a b))
        have hb : b = u₀ := mem_singleton.mp ((mem_sym2_iff.mp hmem) b (Sym2.mem_mk_right a b))
        exact hnd (Sym2.mk_isDiag_iff.mpr (ha.trans hb.symm))
      have hsurp_u0 : traceSurplus H B.base {u₀} = loopMult H B.base u₀.1 := by
        rw [traceSurplus_def, sum_singleton, hp_empty, sum_empty, add_zero]
      have hl_gt1 : 1 < loopMult H B.base u₀.1 := by
        simpa [isBadTraceSet_iff, hsurp_u0] using hQbad
      have hl_le2 := (mult_le_two_at_Z B hfree u₀.2 hu₀Z.1 hu₀Z.2).1
      have hl_eq2 : loopMult H B.base u₀.1 = 2 := by omega
      have hiso := (double_loop_isolated_at_Z B hfree u₀.2 hu₀Z.1 hu₀Z.2 hl_eq2).2.2
      have hcomp : IsTraceComponent H B.base {u₀} := by
        refine ⟨singleton_nonempty u₀, fun u hu w ↦ ?_⟩
        rw [mem_singleton.mp hu]
        refine ⟨fun hreach ↦ ?_, fun hw ↦ by rw [mem_singleton.mp hw]⟩
        rcases hreach with ⟨p⟩
        cases p with
        | nil => exact mem_singleton_self u₀
        | cons hadj _ => exact absurd hadj (hiso _)
      have hsimple0 : #(traceSimpleSubEdges H B.base {u₀}) = 0 := by
        rw [traceSimpleSubEdges_def, hp_empty, filter_empty, card_empty]
      have hcard2 : #(traceSubEdges H B.base {u₀}) = 2 := by
        rw [card_traceSubEdges_eq_simple_add_surplus, hsimple0, hsurp_u0, hl_eq2, zero_add]
      -- Extract `k4MinusEdge` on `B.base ∪ {u₀.1}` from the 2 loops + `B.base`!
      have hk4m : k4MinusEdge.Embeds H := by
        rcases card_eq_two.mp hl_eq2 with ⟨e₁, e₂, hne12, hl_set⟩
        have he1L : e₁ ∈ traceLoops H B.base u₀.1 := by rw [hl_set]; simp
        have he2L : e₂ ∈ traceLoops H B.base u₀.1 := by rw [hl_set]; simp
        rcases (mem_traceLoops_iff u₀.2).mp he1L with ⟨he1H, hu1, hc1_2⟩
        rcases (mem_traceLoops_iff u₀.2).mp he2L with ⟨he2H, hu2, hc2_2⟩
        have hl_ne : e₁ ∩ B.base ≠ e₂ ∩ B.base := fun hEq ↦
          hne12 (traceEdgeLabel_injOn_traceLoops he1L he2L hEq)
        -- `#((e₁ ∩ B.base) ∩ (e₂ ∩ B.base)) = 1` because their union in `B.base` has card `3`!
        have hunion_eq : (e₁ ∩ B.base) ∪ (e₂ ∩ B.base) = B.base := by
          apply eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
          rw [B.card_base]
          by_contra hlt
          have heq1 : e₁ ∩ B.base = (e₁ ∩ B.base) ∪ (e₂ ∩ B.base) :=
            eq_of_subset_of_card_le subset_union_left (by omega)
          have heq2 : e₂ ∩ B.base = (e₁ ∩ B.base) ∪ (e₂ ∩ B.base) :=
            eq_of_subset_of_card_le subset_union_right (by omega)
          exact hl_ne (heq1.trans heq2.symm)
        have hinter_card1 : #((e₁ ∩ B.base) ∩ (e₂ ∩ B.base)) = 1 := by
          have := card_union_add_card_inter (e₁ ∩ B.base) (e₂ ∩ B.base)
          rw [hunion_eq, B.card_base, hc1_2, hc2_2] at this
          omega
        rcases card_eq_one.mp hinter_card1 with ⟨b, hb_eq⟩
        rcases card_eq_one.mp (by
            rw [card_sdiff_of_subset (by rw [← hb_eq]; exact inter_subset_left),
              hc1_2, card_singleton] : #((e₁ ∩ B.base) \ {b}) = 1) with ⟨a, ha_eq⟩
        rcases card_eq_one.mp (by
            rw [card_sdiff_of_subset (by rw [← hb_eq]; exact inter_subset_right),
              hc2_2, card_singleton] : #((e₂ ∩ B.base) \ {b}) = 1) with ⟨c, hc_eq⟩
        have hb_in : b ∈ (e₁ ∩ B.base) ∩ (e₂ ∩ B.base) := by rw [hb_eq]; simp
        have ha_in : a ∈ (e₁ ∩ B.base) \ {b} := by rw [ha_eq]; simp
        have hc_in : c ∈ (e₂ ∩ B.base) \ {b} := by rw [hc_eq]; simp
        have hab : a ≠ b := mem_singleton.not.mp (mem_sdiff.mp ha_in).2
        have hcb : c ≠ b := mem_singleton.not.mp (mem_sdiff.mp hc_in).2
        have hac : a ≠ c := fun h ↦ by
          subst h
          have ha_both : a ∈ (e₁ ∩ B.base) ∩ (e₂ ∩ B.base) :=
            mem_inter.mpr ⟨(mem_sdiff.mp ha_in).1, (mem_sdiff.mp hc_in).1⟩
          rw [hb_eq] at ha_both
          exact hab (mem_singleton.mp ha_both)
        have he1_eq : e₁ = {a, b, u₀.1} := by
          have hi1 : e₁ ∩ B.base = {a, b} := by
            apply (eq_of_subset_of_card_le ?_ (by rw [hc1_2, card_pair hab])).symm
            intro x hx
            rcases mem_insert.mp hx with rfl | hx'
            · exact (mem_sdiff.mp ha_in).1
            · rw [mem_singleton.mp hx']; exact (mem_inter.mp hb_in).1
          rw [← sdiff_union_inter e₁ B.base, (mem_filter.mp he1L).2, hi1]
          ext x; simp [or_comm, or_left_comm]
        have he2_eq : e₂ = {b, c, u₀.1} := by
          have hi2 : e₂ ∩ B.base = {b, c} := by
            apply (eq_of_subset_of_card_le ?_ (by rw [hc2_2, card_pair hcb.symm])).symm
            intro x hx
            rcases mem_insert.mp hx with rfl | hx'
            · exact (mem_inter.mp hb_in).2
            · rw [mem_singleton.mp hx']; exact (mem_sdiff.mp hc_in).1
          rw [← sdiff_union_inter e₂ B.base, (mem_filter.mp he2L).2, hi2]
          ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
        have hbase_eq : B.base = {a, b, c} := by
          apply eq_of_subset_of_card_le ?_ ?_ |>.symm
          · intro x hx
            rcases mem_insert.mp hx with rfl | hx'
            · exact (mem_inter.mp (mem_sdiff.mp ha_in).1).2
            · rcases mem_insert.mp hx' with rfl | hx''
              · exact (mem_inter.mp (mem_inter.mp hb_in).1).2
              · rw [mem_singleton.mp hx'']; exact (mem_inter.mp (mem_sdiff.mp hc_in).1).2
          · rw [B.card_base, card_insert_of_notMem (by simp [hab, hac]), card_pair hcb.symm]
        refine embeds_k4MinusEdge_of_four_verts (u₀ := a) (u₁ := b) (u₂ := c) (u₃ := u₀.1)
          ?_ (hbase_eq ▸ B.base_mem) (he1_eq ▸ he1H) (he2_eq ▸ he2H)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          or_false, not_or, not_false_eq_true, and_true]
        exact ⟨⟨hab, hac, fun h ↦ u₀.2 (h ▸ (mem_inter.mp (mem_sdiff.mp ha_in).1).2)⟩,
          ⟨hcb.symm, fun h ↦ u₀.2 (h ▸ (mem_inter.mp (mem_inter.mp hb_in).1).2)⟩,
          fun h ↦ u₀.2 (h ▸ (mem_inter.mp (mem_sdiff.mp hc_in).1).2)⟩
      exact ⟨Or.inl rfl, hcomp, by rw [hcard2, card_singleton], hk4m⟩
    · -- `#Q = 2`: isolated 2-vertex dumbbell in $Z$!
      rcases card_eq_two.mp hc2 with ⟨u₁, u₂, hne, rfl⟩
      have hu₁Z := hQZ u₁ (by simp)
      have hu₂Z := hQZ u₂ (by simp)
      have hreach12 : (surplusGraph H B.base).Reachable u₁ u₂ :=
        (hQblk.2 u₁ (by simp) u₂).mpr (by simp)
      have hadj12 : (surplusGraph H B.base).Adj u₁ u₂ := by
        -- Any walk from `u₁` to `u₂` inside `{u₁, u₂}` must have a step `u₁ - u₂`!
        have hclosed12 : ∀ a ∈ ({u₁, u₂} : Finset {v : V // v ∉ B.base}),
            ∀ b, (surplusGraph H B.base).Adj a b → b ∈ ({u₁, u₂} : Finset _) :=
          fun a ha b hadj ↦ (hQblk.2 a ha b).mp hadj.reachable
        by_contra hnot_adj
        have hclosed1 : ∀ a ∈ ({u₁} : Finset {v : V // v ∉ B.base}),
            ∀ b, (surplusGraph H B.base).Adj a b → b ∈ ({u₁} : Finset _) := by
          intro a ha b hadj
          have hadj1 : (surplusGraph H B.base).Adj u₁ b := (mem_singleton.mp ha) ▸ hadj
          have hb12 := hclosed12 u₁ (by simp) b hadj1
          rcases mem_insert.mp hb12 with hb1 | hb2
          · exact absurd (hb1 ▸ hadj1) ((surplusGraph H B.base).loopless.irrefl u₁)
          · exact absurd ((mem_singleton.mp hb2) ▸ hadj1) hnot_adj
        have hu2_in1 := mem_of_reachable_of_adj_closed hclosed1 (mem_singleton_self u₁) hreach12
        exact hne (mem_singleton.mp hu2_in1).symm
      rcases bad_pair_in_Z_isolated B hfree hne hu₁Z hu₂Z hQbad hadj12 with
        ⟨_, _, _, hcard4, hiso_pair, hk4m⟩
      have hG_closed : ∀ a ∈ ({u₁, u₂} : Finset {v : V // v ∉ B.base}),
          ∀ b, (traceSimpleGraph H B.base).Adj a b → b ∈ ({u₁, u₂} : Finset _) := by
        intro a ha b hadj
        by_contra hb_not
        rcases mem_insert.mp ha with rfl | ha2
        · exact (hiso_pair b hb_not).1 hadj
        · rw [mem_singleton.mp ha2] at hadj
          exact (hiso_pair b hb_not).2 hadj
      have hcomp : IsTraceComponent H B.base {u₁, u₂} := by
        refine ⟨⟨u₁, by simp⟩, fun u hu w ↦ ⟨fun hreach ↦
          mem_of_reachable_of_adj_closed hG_closed hu hreach, fun hw ↦ ?_⟩⟩
        have hadj_G := surplusGraph_le_traceSimpleGraph H B.base hadj12
        rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hw with rfl | hw'
        · exact SimpleGraph.Reachable.refl _
        · rw [mem_singleton.mp hw']; exact hadj_G.reachable
        · rw [mem_singleton.mp hu']; exact hadj_G.symm.reachable
        · rw [mem_singleton.mp hu', mem_singleton.mp hw']
      exact ⟨Or.inr (card_pair hne), hcomp, by rw [hcard4, card_pair hne], hk4m⟩
  · -- `#Q ≥ 3`: impossible! Show `Q` is a star of double edges in `Z`, so `traceSurplus ≤ #Q`!
    exfalso
    rcases hQne with ⟨u₁, hu₁Q⟩
    -- Since `#Q ≥ 3`, `u₁` has a `surplusGraph`-neighbor `u₂ ∈ Q`, and `{u₁, u₂}` has a
    -- `surplusGraph`-neighbor `u₃ ∈ Q \ {u₁, u₂}`, yielding a 2-edge path `v₁ - c - v₂` in `Q`.
    have hex_u2 : ∃ u₂ ∈ Q, (surplusGraph H B.base).Adj u₁ u₂ := by
      by_contra hno
      push Not at hno
      have hclosed1 : ∀ a ∈ ({u₁} : Finset {v : V // v ∉ B.base}),
          ∀ b, (surplusGraph H B.base).Adj a b → b ∈ ({u₁} : Finset _) := by
        intro a ha b hadj
        rw [mem_singleton.mp ha] at hadj
        have hbQ : b ∈ Q := (hQblk.2 u₁ hu₁Q b).mp hadj.reachable
        exact absurd hadj (hno b hbQ)
      have hsub1 : Q ⊆ {u₁} := fun w hw ↦
        mem_of_reachable_of_adj_closed hclosed1 (mem_singleton_self u₁)
          ((hQblk.2 u₁ hu₁Q w).mpr hw)
      have := (card_le_card hsub1).trans_eq (card_singleton u₁)
      omega
    rcases hex_u2 with ⟨u₂, hu₂Q, hadj12⟩
    have hex_u3 : ∃ a ∈ ({u₁, u₂} : Finset _), ∃ u₃ ∈ Q \ {u₁, u₂},
        (surplusGraph H B.base).Adj a u₃ := by
      by_contra hno
      push Not at hno
      have hclosed2 : ∀ a ∈ ({u₁, u₂} : Finset {v : V // v ∉ B.base}),
          ∀ b, (surplusGraph H B.base).Adj a b → b ∈ ({u₁, u₂} : Finset _) := by
        intro a ha b hadj
        have haQ : a ∈ Q := by
          rcases mem_insert.mp ha with rfl | ha'
          · exact hu₁Q
          · rw [mem_singleton.mp ha']; exact hu₂Q
        have hbQ : b ∈ Q := (hQblk.2 a haQ b).mp hadj.reachable
        by_contra hb_not
        exact hno a ha b (mem_sdiff.mpr ⟨hbQ, hb_not⟩) hadj
      have hsub2 : Q ⊆ {u₁, u₂} := fun w hw ↦
        mem_of_reachable_of_adj_closed hclosed2 (by simp) ((hQblk.2 u₁ hu₁Q w).mpr hw)
      have hle2 := (card_le_card hsub2).trans (card_insert_le u₁ {u₂})
      rw [card_singleton] at hle2
      omega
    rcases hex_u3 with ⟨a, ha12, u₃, hu₃_sdiff, hadj_au3⟩
    rcases mem_sdiff.mp hu₃_sdiff with ⟨hu₃Q, hu₃_not12⟩
    have hex_center : ∃ c ∈ Q, ∃ v₁ ∈ Q, ∃ v₂ ∈ Q,
        v₁ ≠ v₂ ∧ (surplusGraph H B.base).Adj c v₁ ∧ (surplusGraph H B.base).Adj c v₂ := by
      rcases mem_insert.mp ha12 with rfl | ha2
      · exact ⟨a, hu₁Q, u₂, hu₂Q, u₃, hu₃Q,
          fun h ↦ hu₃_not12 (h ▸ by simp), hadj12, hadj_au3⟩
      · rw [mem_singleton.mp ha2] at hadj_au3
        exact ⟨u₂, hu₂Q, u₁, hu₁Q, u₃, hu₃Q,
          fun h ↦ hu₃_not12 (h ▸ by simp), hadj12.symm, hadj_au3⟩
    rcases hex_center with ⟨c, hcQ, v₁, hv₁Q, v₂, hv₂Q, hv12, hcv1, hcv2⟩
    have hcZ := hQZ c hcQ
    rcases multiedge_mem_Z_pair B hfree c.2 hcZ.1 hcZ.2 v₁.2
      (fun h ↦ hcv1.1 (Subtype.ext h)) hcv1.2 with ⟨i, hiB, j, hjB, hij, _, _, hZc⟩
    -- Every `surplusGraph`-neighbor `w` of `c` lies in `Q` (hence in `Z`), has `loopMult w = 0`,
    -- and has `c` as its unique neighbor in `traceSimpleGraph H B.base`!
    set L := Q.filter (fun w ↦ (surplusGraph H B.base).Adj c w)
    have hc_not_L : c ∉ L := fun h ↦ ((mem_filter.mp h).2).1 rfl
    have hv1L : v₁ ∈ L := mem_filter.mpr ⟨hv₁Q, hcv1⟩
    have hv2L : v₂ ∈ L := mem_filter.mpr ⟨hv₂Q, hcv2⟩
    have hleaf_props : ∀ w ∈ L, loopMult H B.base w.1 = 0 ∧
        ∀ u : {v : V // v ∉ B.base}, u ≠ c → ¬ (traceSimpleGraph H B.base).Adj w u := by
      intro w hwL
      rcases mem_filter.mp hwL with ⟨hwQ, hcw⟩
      have hwZ := hQZ w hwQ
      -- Pick `v' ∈ {v₁, v₂}` distinct from `w`:
      obtain ⟨v', hv'L, hv'w⟩ : ∃ v' ∈ L, v' ≠ w := by
        by_cases hw1 : w = v₁
        · exact ⟨v₂, hv2L, hw1 ▸ hv12.symm⟩
        · exact ⟨v₁, hv1L, Ne.symm hw1⟩
      rcases mem_filter.mp hv'L with ⟨_, hcv'⟩
      have he_cv' := mem_edges_of_multiedge_and_label_pair B hfree c.2 hcZ.1 hcZ.2 v'.2
        (fun h ↦ hcv'.1 (Subtype.ext h)) hij hZc hcv'.2
      have he_cw := mem_edges_of_multiedge_and_label_pair B hfree c.2 hcZ.1 hcZ.2 w.2
        (fun h ↦ hcw.1 (Subtype.ext h)) hij hZc hcw.2
      have he_v'c_i : ({i, v'.1, c.1} : Finset V) ∈ H.edges := by
        have heq : ({i, v'.1, c.1} : Finset V) = {i, c.1, v'.1} := by
          ext x; simp only [mem_insert, mem_singleton]; tauto
        rw [heq]; exact he_cv'.1
      have he_v'c_j : ({j, v'.1, c.1} : Finset V) ∈ H.edges := by
        have heq : ({j, v'.1, c.1} : Finset V) = {j, c.1, v'.1} := by
          ext x; simp only [mem_insert, mem_singleton]; tauto
        rw [heq]; exact he_cv'.2
      have hp64 := no_further_edge_or_loop_of_double_edge_path B hfree v'.2 c.2 w.2 hwZ.1 hwZ.2
        (fun h ↦ hcv'.1.symm (Subtype.ext h)) (fun h ↦ hv'w (Subtype.ext h))
        (fun h ↦ hcw.1 (Subtype.ext h)) hiB hjB hij he_v'c_i he_v'c_j he_cw.1 he_cw.2
      exact ⟨hp64.2.1, fun u huc ↦ hp64.2.2 u (fun h ↦ huc (Subtype.ext h))⟩
    -- Hence `insert c L` is closed under `surplusGraph`, so `Q = insert c L`!
    have hQ_eq : Q = insert c L := by
      apply Subset.antisymm
      · intro w hwQ
        have hclosed_star : ∀ a ∈ insert c L,
            ∀ b, (surplusGraph H B.base).Adj a b → b ∈ insert c L := by
          intro a ha b hadj
          rcases mem_insert.mp ha with rfl | haL
          · exact mem_insert_of_mem
              (mem_filter.mpr ⟨(hQblk.2 a hcQ b).mp hadj.reachable, hadj⟩)
          · by_cases hbc : b = c
            · rw [hbc]; exact mem_insert_self c L
            · exact absurd (surplusGraph_le_traceSimpleGraph H B.base hadj)
                ((hleaf_props a haL).2 b hbc)
        exact mem_of_reachable_of_adj_closed hclosed_star (mem_insert_self c L)
          ((hQblk.2 c hcQ w).mpr hwQ)
      · exact insert_subset_iff.mpr ⟨hcQ, filter_subset _ Q⟩
    -- `loopMult c ≤ 1` since `c` is adjacent to `v₁` in `G*`!
    have hlc_le1 : loopMult H B.base c.1 ≤ 1 := by
      have hle2 := (mult_le_two_at_Z B hfree c.2 hcZ.1 hcZ.2).1
      by_contra hgt1
      have heq2 : loopMult H B.base c.1 = 2 := by omega
      exact (double_loop_isolated_at_Z B hfree c.2 hcZ.1 hcZ.2 heq2).2.2 v₁
        (surplusGraph_le_traceSimpleGraph H B.base hcv1)
    -- Bound `traceSurplus H B.base Q` on `insert c L`:
    have hloops_sum : ∑ u ∈ Q, loopMult H B.base u.1 = loopMult H B.base c.1 := by
      rw [hQ_eq, sum_insert hc_not_L, sum_eq_zero (fun w hw ↦ (hleaf_props w hw).1), add_zero]
    -- Every non-diagonal pair in `Q.sym2` with `edgeMultSym2 - 1 > 0` is `s(c, w)` for `w ∈ L`!
    have hpairs_sum :
        ∑ p ∈ Q.sym2.filter (fun p ↦ ¬ p.IsDiag), (edgeMultSym2 H B.base p - 1) ≤ #L := by
      have hsub_img :
          (Q.sym2.filter (fun p ↦ ¬ p.IsDiag)).filter
            (fun p ↦ 0 < edgeMultSym2 H B.base p - 1) ⊆ L.image (fun w ↦ s(c, w)) := by
        intro p hp
        rcases mem_filter.mp hp with ⟨hp_nd, hpos_p⟩
        refine Sym2.ind (fun a b hp_nd' hpos_p' ↦ ?_) p hp_nd hpos_p
        rcases mem_filter.mp hp_nd' with ⟨habQ, hab_ne⟩
        have hne_ab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hab_ne
        simp only [edgeMultSym2_mk, hne_ab, ↓reduceIte] at hpos_p'
        have hadj_ab : (surplusGraph H B.base).Adj a b := ⟨hne_ab, by omega⟩
        have ha_mem : a ∈ insert c L := hQ_eq ▸ (mem_sym2_iff.mp habQ) a (Sym2.mem_mk_left a b)
        have hb_mem : b ∈ insert c L := hQ_eq ▸ (mem_sym2_iff.mp habQ) b (Sym2.mem_mk_right a b)
        rcases mem_insert.mp ha_mem with rfl | haL
        · rcases mem_insert.mp hb_mem with rfl | hbL
          · exact absurd rfl hne_ab
          · exact mem_image.mpr ⟨b, hbL, rfl⟩
        · by_cases hbc : b = c
          · rw [hbc, Sym2.eq_swap]
            exact mem_image.mpr ⟨a, haL, rfl⟩
          · exact absurd (surplusGraph_le_traceSimpleGraph H B.base hadj_ab)
              ((hleaf_props a haL).2 b hbc)
      -- Moreover, every `p` in `Q.sym2` (`¬ p.IsDiag`) has `edgeMultSym2 p - 1 ≤ 1` (Prop 6.1)!
      have hle1_all : ∀ p ∈ Q.sym2.filter (fun p ↦ ¬ p.IsDiag),
          edgeMultSym2 H B.base p - 1 ≤ 1 := by
        intro p hp
        refine Sym2.ind (fun a b hp' ↦ ?_) p hp
        rcases mem_filter.mp hp' with ⟨habQ, hab_ne⟩
        have hne_ab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hab_ne
        have haZ := hQZ a ((mem_sym2_iff.mp habQ) a (Sym2.mem_mk_left a b))
        have hm2 := (mult_le_two_at_Z B hfree a.2 haZ.1 haZ.2).2 b.1 b.2
          (fun h ↦ hne_ab (Subtype.ext h))
        simp only [edgeMultSym2_mk, hne_ab, ↓reduceIte]
        omega
      set Ppos := (Q.sym2.filter (fun p ↦ ¬ p.IsDiag)).filter
        (fun p ↦ 0 < edgeMultSym2 H B.base p - 1)
      have hsum_eq : ∑ p ∈ Q.sym2.filter (fun p ↦ ¬ p.IsDiag), (edgeMultSym2 H B.base p - 1) =
          ∑ p ∈ Ppos, (edgeMultSym2 H B.base p - 1) := by
        rw [← sum_filter_add_sum_filter_not (Q.sym2.filter (fun p ↦ ¬ p.IsDiag))
          (fun p ↦ 0 < edgeMultSym2 H B.base p - 1)]
        have hzero : ∑ p ∈ (Q.sym2.filter (fun p ↦ ¬ p.IsDiag)).filter
            (fun p ↦ ¬ 0 < edgeMultSym2 H B.base p - 1),
            (edgeMultSym2 H B.base p - 1) = 0 :=
          sum_eq_zero fun p hp ↦ by
            have := (mem_filter.mp hp).2
            omega
        rw [hzero, add_zero]
      calc ∑ p ∈ Q.sym2.filter (fun p ↦ ¬ p.IsDiag), (edgeMultSym2 H B.base p - 1)
          = ∑ p ∈ Ppos, (edgeMultSym2 H B.base p - 1) := hsum_eq
        _ ≤ ∑ _p ∈ Ppos, 1 := sum_le_sum fun p hp ↦ hle1_all p (mem_filter.mp hp).1
        _ = #Ppos := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ #(L.image (fun w ↦ s(c, w))) := card_le_card hsub_img
        _ ≤ #L := card_image_le
    have hQ_card : #Q = 1 + #L := by rw [hQ_eq, card_insert_of_notMem hc_not_L, add_comm]
    have hnot_bad : traceSurplus H B.base Q ≤ #Q := by
      rw [traceSurplus_def, hloops_sum]
      omega
    exact (not_lt_of_ge hnot_bad) hQbad

/-- Every `IsTraceComponent H B.base C` contained in $Z$ satisfies
`#(traceSubEdges H B.base C) ≤ componentBound #C` (and if `¬ k4MinusEdge.Embeds H`, `C` is good so
`#(traceSubEdges H B.base C) ≤ traceBound #C`). -/
theorem card_traceSubEdges_le_componentBound_of_subset_Z {H : UniformHypergraph 3 V}
    (B : BergeTriangle H) (hfree : ¬ ContainsBoundedBergeK4 H 9)
    {C : Finset {v : V // v ∉ B.base}} (hC : IsTraceComponent H B.base C)
    (hCZ : ∀ u ∈ C, u.1 ≠ B.x ∧ u.1 ≠ B.y) :
    #(traceSubEdges H B.base C) ≤ componentBound #C := by
  by_cases hbad : IsBadTraceSet H B.base C
  · rcases exists_bad_surplusBlock_of_isBadTraceSet (isSurplusClosed_of_isTraceComponent hC)
      hbad with ⟨Q, hQblk, hQC, hQbad⟩
    rcases bad_surplusBlock_in_Z_structure B hfree hQblk (fun u hu ↦ hCZ u (hQC hu)) hQbad with
      ⟨hcard12, hQcomp, hQedges, _⟩
    -- Since both `Q` and `C` are connected components of `G*` and `Q ⊆ C` with `Q.Nonempty`,
    -- `Q = C`!
    rcases hQcomp.1 with ⟨u₀, hu₀Q⟩
    have hQC_eq : Q = C := by
      ext w
      exact ⟨fun hw ↦ hQC hw, fun hwC ↦ (hQcomp.2 u₀ hu₀Q w).mp ((hC.2 u₀ (hQC hu₀Q) w).mpr hwC)⟩
    subst hQC_eq
    rw [hQedges]
    exact le_max_left _ _
  · exact (card_traceSubEdges_le_traceBound_of_good B.card_base hfree hbad).trans
      (traceBound_le_componentBound #C)

end Subclaim1

/-! ### 4. Subclaim 2 (`main.tex:267–283`): Trace Bound When $K_4^3$ Embeds -/

section Subclaim2

private lemma fin_k4_five_verts_bergeK4 (q : Fin 5) (hq : q = 0 ∨ q = 1 ∨ q = 3) :
    HasFinBergeK4 ({ {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 3, 4},
      {q, 2, 4} } : Finset (Finset (Fin 5))) := by
  rcases hq with rfl | rfl | rfl <;> decide

private lemma fin_k4_two_incident_edges_bergeK4 (p : Fin 6) (hp : p = 0 ∨ p = 1 ∨ p = 3) :
    HasFinBergeK4 ({ {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 3, 4},
      {p, 2, 5} } : Finset (Finset (Fin 6))) := by
  rcases hp with rfl | rfl | rfl <;> decide

/-- **Subclaim 2 of Lemma 8 (Eq. (1), `main.tex:267–283`)**: if
`completeTripleFour.Embeds H` ($K_4^3$) on a finite vertex type `V` with
`¬ ContainsBoundedBergeK4 H 9`, then some face `A ∈ H.edges` of $K_4^3$ satisfies
`#(traceEdges H A) ≤ 3 + componentBound (Fintype.card V - 4)`. In particular, whenever
`7 ≤ Fintype.card V`, `#(traceEdges H A) ≤ traceBound (Fintype.card V - 3)`. -/
theorem exists_base_traceEdges_le_of_completeTripleFour {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ ContainsBoundedBergeK4 H 9)
    (hk4 : completeTripleFour.Embeds H) :
    ∃ A ∈ H.edges, #(traceEdges H A) ≤ 3 + componentBound (Fintype.card V - 4) := by
  classical
  rcases embeds_iff.mp hk4 with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hhom⟩
  have hmem4_fin : ∀ (i j k : Fin 4), i < j → j < k →
      ({i, j, k} : Finset (Fin 4)) ∈ completeTripleFour.edges := by
    intro i j k hij hjk
    rw [completeTripleFour_def, mem_edges_complete,
      card_insert_of_notMem (by simp [ne_of_lt hij, ne_of_lt (hij.trans hjk)]),
      card_pair (ne_of_lt hjk)]
  have hmem4 : ∀ (i j k : Fin 4), i < j → j < k → ({f i, f j, f k} : Finset V) ∈ H.edges := by
    intro i j k hij hjk
    simpa [image_insert, image_singleton] using
      (isHom_iff.mp hhom) {i, j, k} (hmem4_fin i j k hij hjk)
  set v₁ := f 0; set v₂ := f 1; set v₃ := f 2; set x := f 3
  have he123 : ({v₁, v₂, v₃} : Finset V) ∈ H.edges := hmem4 0 1 2 (by decide) (by decide)
  have he12x : ({v₁, v₂, x} : Finset V) ∈ H.edges := hmem4 0 1 3 (by decide) (by decide)
  have he13x : ({v₁, v₃, x} : Finset V) ∈ H.edges := hmem4 0 2 3 (by decide) (by decide)
  have he23x : ({v₂, v₃, x} : Finset V) ∈ H.edges := hmem4 1 2 3 (by decide) (by decide)
  -- Helper: whenever a 4-clique `{a, b, c, d}` has `d` isolated in `traceSimpleGraph H {a, b, c}`,
  -- `#(traceEdges H {a, b, c}) ≤ 3 + componentBound (Fintype.card V - 4)`.
  have hisolated_bound : ∀ (a b c d : V), (hnd : [a, b, c, d].Nodup) →
      ({a, b, c} : Finset V) ∈ H.edges → ({a, b, d} : Finset V) ∈ H.edges →
      ({b, c, d} : Finset V) ∈ H.edges → ({a, c, d} : Finset V) ∈ H.edges →
      (∀ w : {v : V // v ∉ ({a, b, c} : Finset V)},
        ¬ (traceSimpleGraph H {a, b, c}).Adj ⟨d, by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_or] at hnd
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨Ne.symm hnd.1.2.2, Ne.symm hnd.2.1.2, Ne.symm hnd.2.2.1⟩⟩ w) →
      #(traceEdges H {a, b, c}) ≤ 3 + componentBound (Fintype.card V - 4) := by
    intro a b c d hnd habc habd hbcd hacd hiso_d
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, -⟩
    have hd_not : d ∉ ({a, b, c} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm had, Ne.symm hbd, Ne.symm hcd⟩
    let B₀ : BergeTriangle H :=
      { v₁ := a, v₂ := b, v₃ := c, x := d, y := d,
        ne₁₂ := hab, ne₁₃ := hac, ne₂₃ := hbc,
        x_not_mem := hd_not,
        y_not_mem := hd_not,
        base_mem := habc, left_loop_mem := habd, right_loop_mem := hbcd }
    let d₀ : {v : V // v ∉ B₀.base} := ⟨d, B₀.x_not_mem⟩
    set R := (univ : Finset {v : V // v ∉ B₀.base}) \ {d₀}
    have hdisj : Disjoint ({d₀} : Finset _) R := disjoint_sdiff_self_right
    have hunion : ({d₀} : Finset _) ∪ R = univ := union_sdiff_of_subset (subset_univ _)
    have hno_cross : ∀ u ∈ ({d₀} : Finset _), ∀ w ∈ R,
        ¬ (traceSimpleGraph H B₀.base).Adj u w := by
      intro u hu w _
      rw [mem_singleton.mp hu]
      exact hiso_d w
    have hRclosed : ∀ u ∈ R, ∀ w, (traceSimpleGraph H B₀.base).Adj u w → w ∈ R := by
      intro u hu w hadj
      refine mem_sdiff.mpr ⟨mem_univ w, fun hwd ↦ ?_⟩
      rw [mem_singleton.mp hwd] at hadj
      exact hiso_d u hadj.symm
    -- `#(traceSubEdges H B₀.base {d₀}) ≤ 3` since `d` is isolated in `G*` and `#B₀.base = 3`:
    have hd_edges_le3 : #(traceSubEdges H B₀.base {d₀}) ≤ 3 := by
      have hp0 : #(traceSimpleSubEdges H B₀.base {d₀}) = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro p hp
        refine Sym2.ind (fun x₁ x₂ hp' ↦ ?_) p hp
        rcases mem_filter.mp (mem_filter.mp hp').1 with ⟨hmem, hnd_p⟩
        have h1 : x₁ = d₀ := mem_singleton.mp ((mem_sym2_iff.mp hmem) x₁ (Sym2.mem_mk_left _ _))
        have h2 : x₂ = d₀ := mem_singleton.mp ((mem_sym2_iff.mp hmem) x₂ (Sym2.mem_mk_right _ _))
        exact hnd_p (Sym2.mk_isDiag_iff.mpr (h1.trans h2.symm))
      have hsurp_le3 : traceSurplus H B₀.base {d₀} ≤ 3 := by
        have hp_empty : (({d₀} : Finset _).sym2.filter (fun p ↦ ¬ p.IsDiag)) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro p hp
          refine Sym2.ind (fun x₁ x₂ hp' ↦ ?_) p hp
          rcases mem_filter.mp hp' with ⟨hmem, hnd_p⟩
          have h1 : x₁ = d₀ := mem_singleton.mp ((mem_sym2_iff.mp hmem) x₁ (Sym2.mem_mk_left _ _))
          have h2 : x₂ = d₀ := mem_singleton.mp ((mem_sym2_iff.mp hmem) x₂ (Sym2.mem_mk_right _ _))
          exact hnd_p (Sym2.mk_isDiag_iff.mpr (h1.trans h2.symm))
        rw [traceSurplus_def, sum_singleton, hp_empty, sum_empty, add_zero, loopMult_def]
        have hinj : ∀ e₁ ∈ traceLoops H B₀.base d, ∀ e₂ ∈ traceLoops H B₀.base d,
            traceEdgeLabel B₀.base e₁ = traceEdgeLabel B₀.base e₂ → e₁ = e₂ :=
          fun _ h1 _ h2 hEq ↦ traceEdgeLabel_injOn_traceLoops h1 h2 hEq
        have hsub : (traceLoops H B₀.base d).image (traceEdgeLabel B₀.base) ⊆
            B₀.base.powersetCard 2 := by
          intro L hL
          rcases mem_image.mp hL with ⟨e, he, rfl⟩
          exact mem_powersetCard.mpr ⟨inter_subset_right, ((mem_traceLoops_iff d₀.2).mp he).2.2⟩
        have h3 : #(B₀.base.powersetCard 2) = 3 := by rw [card_powersetCard, B₀.card_base]; decide
        rw [← card_image_of_injOn hinj]
        exact (card_le_card hsub).trans_eq h3
      rw [card_traceSubEdges_eq_simple_add_surplus, hp0, zero_add]
      exact hsurp_le3
    have hR_bound : #(traceSubEdges H B₀.base R) ≤ componentBound #R :=
      card_traceSubEdges_le_componentBound_of_closed hRclosed fun C hC hCR ↦
        card_traceSubEdges_le_componentBound_of_subset_Z B₀ hfree hC fun u hu ↦ by
          have hud : u ≠ d₀ := mem_singleton.not.mp (mem_sdiff.mp (hCR hu)).2
          have hval : u.1 ≠ d := fun h ↦ hud (Subtype.ext h)
          exact ⟨hval, hval⟩
    have hRcard : #R = Fintype.card V - 4 := by
      rw [card_sdiff_of_subset (subset_univ _), card_traceVerts_univ, B₀.card_base, card_singleton]
      omega
    have hsplit := card_traceSubEdges_union_of_no_cross_edge H B₀.base hdisj hno_cross
    rw [hunion, traceSubEdges_univ] at hsplit
    change #(traceEdges H B₀.base) ≤ _
    rw [hsplit, ← hRcard]
    exact Nat.add_le_add hd_edges_le3 hR_bound
  have hnd4 : [v₁, v₂, v₃, x].Nodup := by
    have h0123 : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
    simpa [v₁, v₂, v₃, x] using h0123.map hfinj
  -- Check whether `x` is already isolated in `traceSimpleGraph H {v₁, v₂, v₃}`!
  by_cases hiso_x : ∀ w : {v : V // v ∉ ({v₁, v₂, v₃} : Finset V)},
      ¬ (traceSimpleGraph H {v₁, v₂, v₃}).Adj
        ⟨x, by simp [v₁, v₂, v₃, x, hfinj.eq_iff]⟩ w
  · exact ⟨{v₁, v₂, v₃}, he123, hisolated_bound v₁ v₂ v₃ x hnd4 he123 he12x he23x he13x hiso_x⟩
  · push Not at hiso_x
    rcases hiso_x with ⟨z, hadj_xz⟩
    rcases traceSimpleGraph_adj_iff_exists.mp hadj_xz with ⟨hxz_sub, e_xz, he_xzH, hx_e, hz_e, hc1⟩
    have hxz : x ≠ z.1 := fun h ↦ hxz_sub (Subtype.ext h)
    rcases card_eq_one.mp hc1 with ⟨a_lbl, ha_lbl⟩
    have ha_in_base : a_lbl ∈ ({v₁, v₂, v₃} : Finset V) :=
      (mem_inter.mp (ha_lbl ▸ mem_singleton_self a_lbl)).2
    have he_xz_form : e_xz = {a_lbl, x, z.1} := by
      have hsdiff_xz : e_xz \ {v₁, v₂, v₃} = {x, z.1} := by
        apply eq_of_subset_of_card_le
        · have hsub : ({x, z.1} : Finset V) ⊆ e_xz \ {v₁, v₂, v₃} := by
            intro u hu
            rcases mem_insert.mp hu with rfl | hu'
            · exact mem_sdiff.mpr ⟨hx_e, by simp [v₁, v₂, v₃, x, hfinj.eq_iff]⟩
            · rw [mem_singleton.mp hu']; exact mem_sdiff.mpr ⟨hz_e, z.2⟩
          have hc_sum := card_sdiff_add_card_inter e_xz {v₁, v₂, v₃}
          rw [H.edge_card e_xz he_xzH, hc1] at hc_sum
          exact (eq_of_subset_of_card_le hsub (by rw [card_pair hxz]; omega)).symm.subset
        · rw [card_pair hxz]
          have hc_sum := card_sdiff_add_card_inter e_xz {v₁, v₂, v₃}
          rw [H.edge_card e_xz he_xzH, hc1] at hc_sum
          omega
      rw [← sdiff_union_inter e_xz {v₁, v₂, v₃}, hsdiff_xz, ha_lbl]
      ext u; simp only [mem_union, mem_insert, mem_singleton]; tauto
    -- Permute `(v₁, v₂, v₃)` to `(a, b, c)` with `a = a_lbl` so `{a, x, z.1} ∈ H.edges`, and switch
    -- to `A₂ = {a, b, x}` (leaving `c` isolated in `traceSimpleGraph H {a, b, x}`)!
    obtain ⟨a, b, c, hperm⟩ : ∃ a b c : V,
        [a, b, c, x].Nodup ∧
        ({a, b, c} : Finset V) = {v₁, v₂, v₃} ∧
        ({a, b, x} : Finset V) ∈ H.edges ∧
        ({a, c, x} : Finset V) ∈ H.edges ∧
        ({b, c, x} : Finset V) ∈ H.edges ∧
        a = a_lbl := by
      simp only [mem_insert, mem_singleton] at ha_in_base
      rcases ha_in_base with ha1 | ha2 | ha3
      · exact ⟨v₁, v₂, v₃, hnd4, rfl, he12x, he13x, he23x, ha1.symm⟩
      · have hq21 : ({v₂, v₁, x} : Finset V) = {v₁, v₂, x} := by
          ext u; simp only [mem_insert, mem_singleton]; tauto
        refine ⟨v₂, v₁, v₃, ?_,
          by ext u; simp only [mem_insert, mem_singleton]; tauto,
          hq21.symm ▸ he12x, he23x, he13x, ha2.symm⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4 ⊢
        tauto
      · have hq31 : ({v₃, v₁, x} : Finset V) = {v₁, v₃, x} := by
          ext u; simp only [mem_insert, mem_singleton]; tauto
        have hq32 : ({v₃, v₂, x} : Finset V) = {v₂, v₃, x} := by
          ext u; simp only [mem_insert, mem_singleton]; tauto
        refine ⟨v₃, v₁, v₂, ?_,
          by ext u; simp only [mem_insert, mem_singleton]; tauto,
          hq31.symm ▸ he13x, hq32.symm ▸ he23x, he12x, ha3.symm⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4 ⊢
        tauto
    rcases hperm with ⟨hnd_abcx, habc_eq, habx, hacx, hbcx, rfl⟩
    have habc_H : ({a, b, c} : Finset V) ∈ H.edges := habc_eq ▸ he123
    have haxz_H : ({a, x, z.1} : Finset V) ∈ H.edges := he_xz_form ▸ he_xzH
    have hnd_abxc : [a, b, x, c].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_abcx ⊢
      tauto
    have hbxc_H : ({b, x, c} : Finset V) ∈ H.edges := by
      have hq : ({b, x, c} : Finset V) = {b, c, x} := by
        ext u; simp only [mem_insert, mem_singleton]; tauto
      rwa [hq]
    have haxc_H : ({a, x, c} : Finset V) ∈ H.edges := by
      have hq : ({a, x, c} : Finset V) = {a, c, x} := by
        ext u; simp only [mem_insert, mem_singleton]; tauto
      rwa [hq]
    refine ⟨{a, b, x}, habx, hisolated_bound a b x c hnd_abxc habx habc_H hbxc_H haxc_H ?_⟩
    intro w hadj_cw
    rcases traceSimpleGraph_adj_iff_exists.mp hadj_cw with ⟨hcw_sub, e_cw, he_cwH, hc_e, hw_e, hc1'⟩
    have hcw : c ≠ w.1 := fun h ↦ hcw_sub (Subtype.ext h)
    rcases card_eq_one.mp hc1' with ⟨p_lbl, hp_lbl⟩
    have hp_abx : p_lbl ∈ ({a, b, x} : Finset V) :=
      (mem_inter.mp (hp_lbl ▸ mem_singleton_self p_lbl)).2
    have he_cw_form : e_cw = {p_lbl, c, w.1} := by
      have hsdiff_cw : e_cw \ {a, b, x} = {c, w.1} := by
        apply eq_of_subset_of_card_le
        · have hsub : ({c, w.1} : Finset V) ⊆ e_cw \ {a, b, x} := by
            intro u hu
            rcases mem_insert.mp hu with rfl | hu'
            · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                not_or] at hnd_abxc
              exact mem_sdiff.mpr ⟨hc_e, by simp; tauto⟩
            · rw [mem_singleton.mp hu']; exact mem_sdiff.mpr ⟨hw_e, w.2⟩
          have hc_sum := card_sdiff_add_card_inter e_cw {a, b, x}
          rw [H.edge_card e_cw he_cwH, hc1'] at hc_sum
          exact (eq_of_subset_of_card_le hsub (by rw [card_pair hcw]; omega)).symm.subset
        · rw [card_pair hcw]
          have hc_sum := card_sdiff_add_card_inter e_cw {a, b, x}
          rw [H.edge_card e_cw he_cwH, hc1'] at hc_sum
          omega
      rw [← sdiff_union_inter e_cw {a, b, x}, hsdiff_cw, hp_lbl, finset_pair_union_singleton]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_abcx
    rcases hnd_abcx with ⟨⟨hab, hac, hax⟩, ⟨hbc, hbx⟩, hcx, -⟩
    have hz_abc : z.1 ∉ ({a, b, c} : Finset V) := habc_eq.symm ▸ z.2
    simp only [mem_insert, mem_singleton, not_or] at hz_abc
    have hw_abx : w.1 ∉ ({a, b, x} : Finset V) := w.2
    simp only [mem_insert, mem_singleton, not_or] at hw_abx
    by_cases hwz : w.1 = z.1
    · -- 5 vertices `[a, b, c, x, z.1]` on `Fin 5`:
      let f5 : Fin 5 → V := ![a, b, c, x, z.1]
      have hf5 : Function.Injective f5 := by
        apply vec5_injective
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          or_false, not_or, not_false_eq_true, and_true]
        exact ⟨⟨hab, hac, hax, Ne.symm hz_abc.1⟩,
          ⟨hbc, hbx, Ne.symm hz_abc.2.1⟩,
          ⟨hcx, Ne.symm hz_abc.2.2⟩, hxz⟩
      simp only [mem_insert, mem_singleton] at hp_abx
      rcases hp_abx with rfl | rfl | rfl
      · exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 5 ≤ 9) hf5
          (E₀ := { {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 3, 4}, {0, 2, 4} })
          (by intro t ht; simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
              · simpa [f5, image_insert, image_singleton] using habc_H
              · simpa [f5, image_insert, image_singleton] using habx
              · simpa [f5, image_insert, image_singleton] using hacx
              · simpa [f5, image_insert, image_singleton] using hbcx
              · simpa [f5, image_insert, image_singleton] using haxz_H
              · have hq : ({0, 2, 4} : Finset (Fin 5)).image f5 = e_cw := by
                  rw [he_cw_form, hwz]; ext u; simp [f5]
                rw [hq]; exact he_cwH)
          (fin_k4_five_verts_bergeK4 0 (Or.inl rfl)))
      · exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 5 ≤ 9) hf5
          (E₀ := { {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 3, 4}, {1, 2, 4} })
          (by intro t ht; simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
              · simpa [f5, image_insert, image_singleton] using habc_H
              · simpa [f5, image_insert, image_singleton] using habx
              · simpa [f5, image_insert, image_singleton] using hacx
              · simpa [f5, image_insert, image_singleton] using hbcx
              · simpa [f5, image_insert, image_singleton] using haxz_H
              · have hq : ({1, 2, 4} : Finset (Fin 5)).image f5 = e_cw := by
                  rw [he_cw_form, hwz]; ext u; simp [f5]
                rw [hq]; exact he_cwH)
          (fin_k4_five_verts_bergeK4 1 (Or.inr (Or.inl rfl))))
      · exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 5 ≤ 9) hf5
          (E₀ := { {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 3, 4}, {3, 2, 4} })
          (by intro t ht; simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
              · simpa [f5, image_insert, image_singleton] using habc_H
              · simpa [f5, image_insert, image_singleton] using habx
              · simpa [f5, image_insert, image_singleton] using hacx
              · simpa [f5, image_insert, image_singleton] using hbcx
              · simpa [f5, image_insert, image_singleton] using haxz_H
              · have hq : ({3, 2, 4} : Finset (Fin 5)).image f5 = e_cw := by
                  rw [he_cw_form, hwz]; ext u; simp [f5]
                rw [hq]; exact he_cwH)
          (fin_k4_five_verts_bergeK4 3 (Or.inr (Or.inr rfl))))
    · -- 6 distinct vertices `[a, b, c, x, z.1, w.1]` on `Fin 6`:
      let f6 : Fin 6 → V := ![a, b, c, x, z.1, w.1]
      have hf6 : Function.Injective f6 := by
        apply vec6_injective
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          or_false, not_or, not_false_eq_true, and_true]
        exact ⟨⟨hab, hac, hax, Ne.symm hz_abc.1, Ne.symm hw_abx.1⟩,
          ⟨hbc, hbx, Ne.symm hz_abc.2.1, Ne.symm hw_abx.2.1⟩,
          ⟨hcx, Ne.symm hz_abc.2.2, hcw⟩,
          ⟨hxz, Ne.symm hw_abx.2.2⟩,
          Ne.symm hwz⟩
      simp only [mem_insert, mem_singleton] at hp_abx
      rcases hp_abx with rfl | rfl | rfl
      · exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 6 ≤ 9) hf6
          (E₀ := { {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 3, 4}, {0, 2, 5} })
          (by intro t ht; simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
              · simpa [f6, image_insert, image_singleton] using habc_H
              · simpa [f6, image_insert, image_singleton] using habx
              · simpa [f6, image_insert, image_singleton] using hacx
              · simpa [f6, image_insert, image_singleton] using hbcx
              · simpa [f6, image_insert, image_singleton] using haxz_H
              · have hq : ({0, 2, 5} : Finset (Fin 6)).image f6 = e_cw := by
                  rw [he_cw_form]; ext u; simp [f6]
                rw [hq]; exact he_cwH)
          (fin_k4_two_incident_edges_bergeK4 0 (Or.inl rfl)))
      · exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 6 ≤ 9) hf6
          (E₀ := { {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 3, 4}, {1, 2, 5} })
          (by intro t ht; simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
              · simpa [f6, image_insert, image_singleton] using habc_H
              · simpa [f6, image_insert, image_singleton] using habx
              · simpa [f6, image_insert, image_singleton] using hacx
              · simpa [f6, image_insert, image_singleton] using hbcx
              · simpa [f6, image_insert, image_singleton] using haxz_H
              · have hq : ({1, 2, 5} : Finset (Fin 6)).image f6 = e_cw := by
                  rw [he_cw_form]; ext u; simp [f6]
                rw [hq]; exact he_cwH)
          (fin_k4_two_incident_edges_bergeK4 1 (Or.inr (Or.inl rfl))))
      · exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 6 ≤ 9) hf6
          (E₀ := { {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 3, 4}, {3, 2, 5} })
          (by intro t ht; simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
              · simpa [f6, image_insert, image_singleton] using habc_H
              · simpa [f6, image_insert, image_singleton] using habx
              · simpa [f6, image_insert, image_singleton] using hacx
              · simpa [f6, image_insert, image_singleton] using hbcx
              · simpa [f6, image_insert, image_singleton] using haxz_H
              · have hq : ({3, 2, 5} : Finset (Fin 6)).image f6 = e_cw := by
                  rw [he_cw_form]; ext u; simp [f6]
                rw [hq]; exact he_cwH)
          (fin_k4_two_incident_edges_bergeK4 3 (Or.inr (Or.inr rfl))))

end Subclaim2

end Papers.arxiv_1807_11211
