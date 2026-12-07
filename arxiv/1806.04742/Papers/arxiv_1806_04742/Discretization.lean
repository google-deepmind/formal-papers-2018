module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Cabello, Kshitij Jain, Anna Lubiw,
   Debajyoti Mondal, "Minimum Shared-Power Edge Cut", arXiv:1806.04742,
   https://arxiv.org/abs/1806.04742. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_04742.Defs
public import Papers.arxiv_1806_04742.Bottleneck
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Separator
public import CslibFrontier.Algorithms.Lean.MaxFlow.Dinitz
public import CslibFrontier.Algorithms.Lean.MaxFlow.VertexSeparator
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discretization Graph, Nested Separators, and Algorithms 1–2

This module formalizes the discretization construction and structural lemmas of Section 5
(`main.tex:353–497`) of Sergio Cabello, Kshitij Jain, Anna Lubiw, and Debajyoti Mondal,
*Minimum Shared-Power Edge Cut* (`arXiv:1806.04742v1`):

* **Lemma 2 (`main.tex:364–371`)**: `p* ≤ OPT ≤ n * p*`.
* **Algorithms 1 & 2 (`main.tex:382–409`)**: discretized graph `G'` and power extraction from a
  minimum `s`–`t` vertex separator of `G'`, wired to the executable solver
  `Cslib.Algorithms.Lean.MaxFlow.dinitz`.
* **Claim 2 (`main.tex:415–427`)** and **Claim 3 (`main.tex:429–440`)**: nested neighborhoods
  `N(v(i₁)) ⊇ N(v(i₂))` for `i₁ < i₂` and the prefix structure of minimum vertex separators.
* **Sharp Repaired Lemma 3 (`lemma_feasible`, `main.tex:443–473`)** and **Lemma 4
  (`lemma_vc_bound`, `main.tex:478–497`)**: feasibility under the sharp copy-count condition
  `copyCount K v < c` and the vertex-cut upper bound `|K*| ≤ ∑ ⌈p*_v / α⌉₊`.
* **Formalization Note Counterexample (`algorithm1_literal_infeasible_counterexample`)**: proves
  that with the paper's literal copy count `c = ⌈n² / ε⌉₊`, Algorithm 1 + 2 returns an infeasible
  power assignment on a 4-vertex graph (`|V| = 2`) for infinitely many arbitrarily small
  `ε ∈ (0, 1)` (and even for `c = ⌈n² / ε⌉₊ + n - 1`), proving sharpness of the `+ n` repair.
-/

public section

namespace Papers.arxiv_1806_04742

section LemmaNApprox

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Lemma 2 (Section 5, `main.tex:364–371`)**: for every finite MSPEC instance with `s ≠ t` and
`¬ G.Adj s t`, the bottleneck optimum `p*` and MSPEC optimum `OPT` satisfy
`p* ≤ OPT ≤ n * p*`, where `n = numInternal s t = |V|`. -/
theorem lemma_n_approx {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) :
    bottleneckOpt G w s t ≤ mspecOpt G w s t ∧
      mspecOpt G w s t ≤ (numInternal s t : ℝ) * bottleneckOpt G w s t := by
  classical
  obtain ⟨pBot, _, hpBot_opt, hpBot_eq⟩ := exists_isBottleneckOptimal (G := G) (w := w) hst hnadj
  obtain ⟨pOpt, hpOpt_opt, hpOpt_eq⟩ := exists_isOptimal (G := G) (w := w) hst hnadj
  rw [← hpBot_eq, ← hpOpt_eq]
  constructor
  · have hne : (Finset.univ : Finset α).Nonempty := ⟨s, Finset.mem_univ s⟩
    obtain ⟨vMax, _, hvMax⟩ := Finset.univ.exists_max_image pOpt hne
    set pMax := pOpt vMax
    have hpMax_nn : 0 ≤ pMax := hpOpt_opt.feasible.power.nonneg vMax
    have hle_unif : ∀ v, pOpt v ≤ uniformPower s t pMax v := by
      intro v
      by_cases hvs : v = s
      · subst hvs; rw [hpOpt_opt.feasible.power.at_s, uniformPower_apply_s]
      · by_cases hvt : v = t
        · subst hvt; rw [hpOpt_opt.feasible.power.at_t, uniformPower_apply_t]
        · rw [uniformPower_apply_internal hvs hvt]
          exact hvMax v (Finset.mem_univ v)
    have hbot_feas : IsBottleneckFeasible G w s t pMax :=
      isBottleneckFeasible_iff.mpr
        ⟨hpMax_nn,
          (hpOpt_opt.feasible.mono (isPowerAssignment_uniformPower hpMax_nn)
            hle_unif).not_reachable⟩
    have h1 : pBot ≤ pMax := hpBot_opt.le_of_feasible hbot_feas
    have h2 : pMax ≤ totalPower pOpt := by
      rw [totalPower_eq_sum]
      exact Finset.single_le_sum (fun v _ => hpOpt_opt.feasible.power.nonneg v)
        (Finset.mem_univ vMax)
    exact h1.trans h2
  · have hfeas : IsFeasible G w s t (uniformPower s t pBot) :=
      (isBottleneckFeasible_iff_isFeasible.mp hpBot_opt.feasible).2
    calc totalPower pOpt ≤ totalPower (uniformPower s t pBot) := hpOpt_opt.le_totalPower hfeas
      _ = (numInternal s t : ℝ) * pBot := totalPower_uniformPower hpBot_opt.feasible.nonneg

end LemmaNApprox

section DiscretizedGraph

/-- Vertices of the discretized graph `G'` (Algorithm 1): terminals `src` (`s`), `snk` (`t`), and
`c` copies `copy v i` (`0 ≤ i < c`) of each internal vertex `v ∈ V = α \ {s, t}`. -/
inductive DiscretizedVert (α : Type*) (s t : α) (c : ℕ) where
  /-- Source terminal `s`. -/
  | src : DiscretizedVert α s t c
  /-- Sink terminal `t`. -/
  | snk : DiscretizedVert α s t c
  /-- Copy `v(i)` (`0 ≤ i < c`) of an internal vertex `v ∈ α \ {s, t}`. -/
  | copy (v : {x : α // x ≠ s ∧ x ≠ t}) (i : Fin c) : DiscretizedVert α s t c
  deriving DecidableEq

/-- Equivalence between `DiscretizedVert α s t c` and
`Option (Option ({x : α // x ≠ s ∧ x ≠ t} × Fin c))`. -/
def DiscretizedVert.equivOption (α : Type*) (s t : α) (c : ℕ) :
    DiscretizedVert α s t c ≃ Option (Option ({x : α // x ≠ s ∧ x ≠ t} × Fin c)) where
  toFun
    | .src => none
    | .snk => some none
    | .copy v i => some (some (v, i))
  invFun
    | none => .src
    | some none => .snk
    | some (some (v, i)) => .copy v i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | ⟨v, i⟩) <;> rfl

instance DiscretizedVert.instFintype {α : Type*} [Fintype α] [DecidableEq α] (s t : α) (c : ℕ) :
    Fintype (DiscretizedVert α s t c) :=
  Fintype.ofEquiv _ (DiscretizedVert.equivOption α s t c).symm

/-- Vertex count of `G'`: `|V'| = n * c + 2`, where `n = numInternal s t`. -/
theorem card_discretizedVert {α : Type*} [Fintype α] [DecidableEq α] (s t : α) (c : ℕ) :
    Fintype.card (DiscretizedVert α s t c) = numInternal s t * c + 2 := by
  rw [Fintype.card_congr (DiscretizedVert.equivOption α s t c), Fintype.card_option,
    Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have hsub : Fintype.card {x : α // x ≠ s ∧ x ≠ t} = numInternal s t := by
    rw [numInternal_eq_card, Fintype.card_subtype]
    congr 1
    ext x
    simp [mem_internalVerts]
  rw [hsub]

/-- Project a vertex of `G'` back to its underlying vertex in `G`. -/
def DiscretizedVert.proj {α : Type*} {s t : α} {c : ℕ} : DiscretizedVert α s t c → α
  | .src => s
  | .snk => t
  | .copy v _ => v.1

/-- `DiscretizedVert.proj` sends `src` to `s`. -/
theorem DiscretizedVert.proj_src {α : Type*} {s t : α} {c : ℕ} :
    (DiscretizedVert.src : DiscretizedVert α s t c).proj = s := by
  rfl

/-- `DiscretizedVert.proj` sends `snk` to `t`. -/
theorem DiscretizedVert.proj_snk {α : Type*} {s t : α} {c : ℕ} :
    (DiscretizedVert.snk : DiscretizedVert α s t c).proj = t := by
  rfl

/-- `DiscretizedVert.proj` sends `copy v i` to `v.1`. -/
theorem DiscretizedVert.proj_copy {α : Type*} {s t : α} {c : ℕ}
    (v : {x : α // x ≠ s ∧ x ≠ t}) (i : Fin c) :
    (DiscretizedVert.copy v i).proj = v.1 := by
  rfl

/-- **Algorithm 1 (Section 5, `main.tex:382–394`)**: the discretized graph
`G' = (V', E')` with `c` copies per internal vertex and step size `αStep`. -/
def discretizedGraph {α : Type*} (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α)
    (αStep : ℝ) (c : ℕ) : SimpleGraph (DiscretizedVert α s t c) where
  Adj
    | .copy u i, .copy v j =>
        G.Adj u.1 v.1 ∧ (i.1 : ℝ) * αStep + (j.1 : ℝ) * αStep < w s(u.1, v.1)
    | .src, .copy u i => G.Adj s u.1 ∧ (i.1 : ℝ) * αStep < w s(s, u.1)
    | .copy u i, .src => G.Adj s u.1 ∧ (i.1 : ℝ) * αStep < w s(s, u.1)
    | .snk, .copy u i => G.Adj t u.1 ∧ (i.1 : ℝ) * αStep < w s(t, u.1)
    | .copy u i, .snk => G.Adj t u.1 ∧ (i.1 : ℝ) * αStep < w s(t, u.1)
    | _, _ => False
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, by rw [add_comm, Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun a h => by
    cases a
    · exact h
    · exact h
    · exact G.loopless.irrefl _ h.1⟩

/-- `src` and `snk` are non-adjacent in `discretizedGraph`. -/
theorem discretizedGraph_not_adj_terminals {α : Type*} (G : SimpleGraph α) (w : Sym2 α → ℝ)
    (s t : α) (αStep : ℝ) (c : ℕ) :
    ¬ (discretizedGraph G w s t αStep c).Adj .src .snk :=
  fun h => h

/-- Adjacency characterization between `src` and a copy in `discretizedGraph`. -/
theorem discretizedGraph_adj_src_copy {α : Type*} {G : SimpleGraph α} {w : Sym2 α → ℝ}
    {s t : α} {αStep : ℝ} {c : ℕ} {u : {x : α // x ≠ s ∧ x ≠ t}} {i : Fin c} :
    (discretizedGraph G w s t αStep c).Adj .src (.copy u i) ↔
      G.Adj s u.1 ∧ (i.1 : ℝ) * αStep < w s(s, u.1) :=
  Iff.rfl

/-- Adjacency characterization between `snk` and a copy in `discretizedGraph`. -/
theorem discretizedGraph_adj_snk_copy {α : Type*} {G : SimpleGraph α} {w : Sym2 α → ℝ}
    {s t : α} {αStep : ℝ} {c : ℕ} {u : {x : α // x ≠ s ∧ x ≠ t}} {i : Fin c} :
    (discretizedGraph G w s t αStep c).Adj .snk (.copy u i) ↔
      G.Adj t u.1 ∧ (i.1 : ℝ) * αStep < w s(t, u.1) :=
  Iff.rfl

/-- Adjacency characterization between two copies in `discretizedGraph`. -/
theorem discretizedGraph_adj_copy_copy {α : Type*} {G : SimpleGraph α} {w : Sym2 α → ℝ}
    {s t : α} {αStep : ℝ} {c : ℕ} {u v : {x : α // x ≠ s ∧ x ≠ t}} {i j : Fin c} :
    (discretizedGraph G w s t αStep c).Adj (.copy u i) (.copy v j) ↔
      G.Adj u.1 v.1 ∧ (i.1 : ℝ) * αStep + (j.1 : ℝ) * αStep < w s(u.1, v.1) :=
  Iff.rfl

/-- Edge-count bound for `G'` (Section 5, line 525): when `s ≠ t` and `1 ≤ c`,
`|E'| ≤ |E| * c²`. -/
theorem ncard_edgeSet_discretizedGraph_le {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (w : Sym2 α → ℝ) {s t : α} (hst : s ≠ t)
    (αStep : ℝ) {c : ℕ} (hc : 1 ≤ c) :
    (discretizedGraph G w s t αStep c).edgeSet.ncard ≤ G.edgeFinset.card * c ^ 2 := by
  classical
  set G' := discretizedGraph G w s t αStep c
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  let projEdge : Sym2 (DiscretizedVert α s t c) → Sym2 α := Sym2.map DiscretizedVert.proj
  have himg_sub : G'.edgeFinset.image projEdge ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with
    | _ a b =>
      have hab : G'.Adj a b := SimpleGraph.mem_edgeFinset.mp he'
      rw [SimpleGraph.mem_edgeFinset]
      change G.Adj a.proj b.proj
      cases a <;> cases b
      · exact hab.elim
      · exact hab.elim
      · exact hab.1
      · exact hab.elim
      · exact hab.elim
      · exact hab.1
      · exact hab.1.symm
      · exact hab.1.symm
      · exact hab.1
  let liftV (x : α) : Finset (DiscretizedVert α s t c) :=
    if hx : x = s then {.src}
    else if hxt : x = t then {.snk}
    else Finset.univ.image fun i : Fin c => DiscretizedVert.copy ⟨x, hx, hxt⟩ i
  have hlift_card (x : α) : (liftV x).card ≤ c := by
    dsimp only [liftV]
    split_ifs
    · simpa using hc
    · simpa using hc
    · exact Finset.card_image_le.trans (by simp)
  have hmem_lift (v : DiscretizedVert α s t c) : v ∈ liftV v.proj := by
    cases v with
    | src => simp [liftV, DiscretizedVert.proj]
    | snk => simp [liftV, DiscretizedVert.proj, hst.symm]
    | copy u i =>
      simp only [liftV, DiscretizedVert.proj, u.2.1, u.2.2, ↓reduceDIte, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨i, rfl⟩
  let EF := G'.edgeFinset
  have hfiber (e : Sym2 α) :
      (EF.filter fun e' => projEdge e' = e).card ≤ c ^ 2 := by
    induction e using Sym2.ind with
    | _ a b =>
      let S : Finset (Sym2 (DiscretizedVert α s t c)) :=
        ((liftV a) ×ˢ (liftV b)).image fun p => s(p.1, p.2)
      have hsub : (EF.filter fun e' => projEdge e' = s(a, b)) ⊆ S := by
        intro e' he'
        have hpe := (Finset.mem_filter.mp he').2
        induction e' using Sym2.ind with
        | _ u v =>
          change s(u.proj, v.proj) = s(a, b) at hpe
          rw [Sym2.eq_iff] at hpe
          rcases hpe with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ?_, rfl⟩
            exact ⟨hu ▸ hmem_lift u, hv ▸ hmem_lift v⟩
          · refine Finset.mem_image.mpr ⟨(v, u), Finset.mem_product.mpr ?_, Sym2.eq_swap⟩
            exact ⟨hv ▸ hmem_lift v, hu ▸ hmem_lift u⟩
      calc (EF.filter fun e' => projEdge e' = s(a, b)).card
          ≤ S.card := Finset.card_le_card hsub
        _ ≤ ((liftV a) ×ˢ (liftV b)).card := Finset.card_image_le
        _ = (liftV a).card * (liftV b).card := Finset.card_product _ _
        _ ≤ c * c := Nat.mul_le_mul (hlift_card a) (hlift_card b)
        _ = c ^ 2 := (sq c).symm
  calc EF.card
      = ∑ e ∈ EF.image projEdge, (EF.filter fun e' => projEdge e' = e).card := by
        rw [Finset.card_eq_sum_card_image projEdge EF]
    _ ≤ ∑ _e ∈ EF.image projEdge, c ^ 2 := Finset.sum_le_sum fun e _ => hfiber e
    _ = (EF.image projEdge).card * c ^ 2 := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ G.edgeFinset.card * c ^ 2 := Nat.mul_le_mul_right _ (Finset.card_le_card himg_sub)

/-- **Claim 2 (Section 5, `main.tex:415–427`)**: for `0 ≤ αStep`,
`v ∈ V`, and `i₁ < i₂`, the neighborhood of `v(i₂)` in `G'` is contained in the neighborhood of
`v(i₁)`. -/
theorem claim_neighbourhoods {α : Type*} (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α)
    {αStep : ℝ} (hα : 0 ≤ αStep) {c : ℕ} (v : {x : α // x ≠ s ∧ x ≠ t}) {i₁ i₂ : Fin c}
    (hlt : i₁.1 < i₂.1) :
    (discretizedGraph G w s t αStep c).neighborSet (.copy v i₂) ⊆
      (discretizedGraph G w s t αStep c).neighborSet (.copy v i₁) := by
  intro x hx
  have hi_le : (i₁.1 : ℝ) * αStep ≤ (i₂.1 : ℝ) * αStep :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) hα
  cases x with
  | src => exact ⟨hx.1, lt_of_le_of_lt hi_le hx.2⟩
  | snk => exact ⟨hx.1, lt_of_le_of_lt hi_le hx.2⟩
  | copy u j => exact ⟨hx.1, by linarith [hx.2]⟩

/-- General graph-theoretic lemma behind Claim 3: if `H.neighborSet x ⊆ H.neighborSet y` and `K`
is a minimum `s`–`t` vertex separator containing `x`, then `y ∈ K`. -/
theorem mem_of_neighborSet_subset_of_isMinVertexSeparator {β : Type*}
    {H : SimpleGraph β} {s t x y : β} {K : Finset β}
    (hK : H.IsVertexSeparator s t K)
    (hmin : ∀ K', H.IsVertexSeparator s t K' → K.card ≤ K'.card)
    (hnbr : H.neighborSet x ⊆ H.neighborSet y) (hxK : x ∈ K) :
    y ∈ K := by
  classical
  by_contra hyK
  have hnot_sep : ¬ H.IsVertexSeparator s t (K.erase x) := by
    intro hsep
    have hle := hmin (K.erase x) hsep
    have hlt := Finset.card_erase_lt_of_mem hxK
    omega
  rw [SimpleGraph.isVertexSeparator_iff_forall_walk] at hK hnot_sep
  push Not at hnot_sep
  have hs_ne : s ∉ K.erase x := fun h => hK.1 (Finset.mem_of_mem_erase h)
  have ht_ne : t ∉ K.erase x := fun h => hK.2.1 (Finset.mem_of_mem_erase h)
  obtain ⟨w, hw⟩ := hnot_sep hs_ne ht_ne
  let f : H →g H :=
    { toFun := fun z => if z = x then y else z
      map_rel' := by
        intro a b hab
        by_cases ha : a = x <;> by_cases hb : b = x
        · subst ha; subst hb; exact (H.loopless.irrefl _ hab).elim
        · subst ha
          simp only [↓reduceIte, hb]
          exact hnbr hab
        · subst hb
          simp only [ha, ↓reduceIte]
          exact (hnbr hab.symm).symm
        · simp only [ha, hb, ↓reduceIte]
          exact hab }
  have hxs : s ≠ x := fun h => hK.1 (h ▸ hxK)
  have hxt : t ≠ x := fun h => hK.2.1 (h ▸ hxK)
  have hfs : f s = s := by simp [f, hxs]
  have hft : f t = t := by simp [f, hxt]
  let w' : H.Walk s t := (w.map f).copy hfs hft
  obtain ⟨z, hz_supp, hzK⟩ := hK.2.2 w'
  have hz_map : z ∈ (w.map f).support := by simpa [w'] using hz_supp
  rw [SimpleGraph.Walk.support_map] at hz_map
  obtain ⟨u, hu_supp, rfl⟩ := List.mem_map.mp hz_map
  by_cases hux : u = x
  · subst hux
    have hfu : f u = y := by simp [f]
    rw [hfu] at hzK
    exact hyK hzK
  · have hfu : f u = u := by simp [f, hux]
    rw [hfu] at hzK
    exact hw u hu_supp (Finset.mem_erase.mpr ⟨hux, hzK⟩)

/-- Number `k*_v = |{v(j) ∈ K}|` of copies of internal vertex `v` contained in `K`. -/
def copyCount {α : Type*} [DecidableEq α] {s t : α} {c : ℕ}
    (K : Finset (DiscretizedVert α s t c)) (v : {x : α // x ≠ s ∧ x ≠ t}) : ℕ :=
  (Finset.univ.filter fun i : Fin c => DiscretizedVert.copy v i ∈ K).card

/-- Definitional characterization of `copyCount`. -/
theorem copyCount_eq {α : Type*} [DecidableEq α] {s t : α} {c : ℕ}
    (K : Finset (DiscretizedVert α s t c)) (v : {x : α // x ≠ s ∧ x ≠ t}) :
    copyCount K v = (Finset.univ.filter fun i : Fin c => DiscretizedVert.copy v i ∈ K).card := by
  rfl

/-- `copyCount K v` never exceeds `K.card`. -/
theorem copyCount_le_card {α : Type*} [DecidableEq α] {s t : α} {c : ℕ}
    (K : Finset (DiscretizedVert α s t c)) (v : {x : α // x ≠ s ∧ x ≠ t}) :
    copyCount K v ≤ K.card := by
  unfold copyCount
  calc (Finset.univ.filter fun i : Fin c => DiscretizedVert.copy v i ∈ K).card
      = ((Finset.univ.filter fun i : Fin c => DiscretizedVert.copy v i ∈ K).image
          (DiscretizedVert.copy v)).card :=
        (Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)).symm
    _ ≤ K.card := Finset.card_le_card fun z hz => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp hi).2

/-- **Claim 3 (Section 5, `main.tex:429–440`)**: in any minimum
`s`–`t` vertex separator `K*` of `G'`, the copies of `v` in `K*` form the exact prefix
`v(0), v(1), …, v(k*_v - 1)`. -/
theorem claim_nested_structure {α : Type*} [DecidableEq α] {G : SimpleGraph α} {w : Sym2 α → ℝ}
    {s t : α} {αStep : ℝ} (hα : 0 ≤ αStep) {c : ℕ}
    {K : Finset (DiscretizedVert α s t c)}
    (hK : (discretizedGraph G w s t αStep c).IsVertexSeparator .src .snk K)
    (hmin : ∀ K', (discretizedGraph G w s t αStep c).IsVertexSeparator .src .snk K' →
      K.card ≤ K'.card)
    (v : {x : α // x ≠ s ∧ x ≠ t}) (i : Fin c) :
    DiscretizedVert.copy v i ∈ K ↔ i.1 < copyCount K v := by
  let S : Finset (Fin c) := Finset.univ.filter fun j : Fin c => DiscretizedVert.copy v j ∈ K
  have hdown : ∀ j₁ j₂ : Fin c, j₁.1 < j₂.1 → j₂ ∈ S → j₁ ∈ S := by
    intro j₁ j₂ hlt hj₂
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact mem_of_neighborSet_subset_of_isMinVertexSeparator hK hmin
      (claim_neighbourhoods G w s t hα v hlt) (Finset.mem_filter.mp hj₂).2
  have hS_eq : S = Finset.univ.filter fun j : Fin c => j.1 < S.card := by
    have hsub : S ⊆ Finset.univ.filter fun j : Fin c => j.1 < S.card := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hle_sub : (Finset.univ.filter fun k : Fin c => k.1 ≤ j.1) ⊆ S := by
        intro k hk
        rcases eq_or_lt_of_le (Finset.mem_filter.mp hk).2 with heq | hlt
        · exact Fin.ext heq ▸ hj
        · exact hdown k j hlt hj
      have hcard_le := Finset.card_le_card hle_sub
      have hcard_init : (Finset.univ.filter fun k : Fin c => k.1 ≤ j.1).card = j.1 + 1 := by
        have hbij : Finset.univ.filter (fun k : Fin c => k.1 ≤ j.1) =
            (Finset.univ : Finset (Fin (j.1 + 1))).map
              ⟨fun m => ⟨m.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun hk => ⟨⟨k.1, by omega⟩, rfl⟩,
            fun ⟨m, hm⟩ => by have : m.1 = k.1 := congrArg Fin.val hm; omega⟩
        rw [hbij, Finset.card_map, Finset.card_fin]
      omega
    have hcard_eq : S.card = (Finset.univ.filter fun j : Fin c => j.1 < S.card).card := by
      have hSc : S.card ≤ c := by simpa using Finset.card_le_univ S
      have hbij : Finset.univ.filter (fun j : Fin c => j.1 < S.card) =
          (Finset.univ : Finset (Fin S.card)).map
            ⟨fun m => ⟨m.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hk => ⟨⟨k.1, hk⟩, rfl⟩,
          fun ⟨m, hm⟩ => by have : m.1 = k.1 := congrArg Fin.val hm; omega⟩
      rw [hbij, Finset.card_map, Finset.card_fin]
    exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
  have hmem : i ∈ S ↔ i.1 < S.card := by
    conv_lhs => rw [hS_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simpa only [S, copyCount, Finset.mem_filter, Finset.mem_univ, true_and] using hmem

end DiscretizedGraph

section Algorithm2AndLemmas

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Algorithm 2 (Section 5, `main.tex:399–409`)** power
extraction: assign `p v = copyCount K v * αStep` for internal vertices `v ∈ V` and
`p s = p t = 0`. -/
def approxPowerOfCut (s t : α) (αStep : ℝ) (c : ℕ)
    (K : Finset (DiscretizedVert α s t c)) : α → ℝ :=
  fun v => if h : v ≠ s ∧ v ≠ t then (copyCount K ⟨v, h⟩ : ℝ) * αStep else 0

omit [Fintype α] in
/-- Algorithm 2 assigns `copyCount K v * αStep` to every internal vertex `v`. -/
theorem approxPowerOfCut_apply_internal {s t : α} {αStep : ℝ} {c : ℕ}
    {K : Finset (DiscretizedVert α s t c)} {v : α} (hvs : v ≠ s) (hvt : v ≠ t) :
    approxPowerOfCut s t αStep c K v = (copyCount K ⟨v, hvs, hvt⟩ : ℝ) * αStep := by
  simp [approxPowerOfCut, hvs, hvt]

omit [Fintype α] in
/-- Algorithm 2 assigns a valid MSPEC power assignment whenever `0 ≤ αStep`. -/
theorem isPowerAssignment_approxPowerOfCut {s t : α} {αStep : ℝ} (hα : 0 ≤ αStep) {c : ℕ}
    (K : Finset (DiscretizedVert α s t c)) :
    IsPowerAssignment s t (approxPowerOfCut s t αStep c K) := by
  rw [isPowerAssignment_iff]
  refine ⟨fun v => ?_, by simp [approxPowerOfCut], by simp [approxPowerOfCut]⟩
  dsimp only [approxPowerOfCut]
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) hα
  · exact le_rfl

/-- Second part of Lemma 3 (Section 5, `main.tex:443–473`): for any vertex set `K`
avoiding `src` and `snk`, the total power assigned by Algorithm 2 equals `αStep * K.card`. -/
theorem totalPower_approxPowerOfCut {s t : α} {αStep : ℝ} (hα : 0 ≤ αStep) {c : ℕ}
    {K : Finset (DiscretizedVert α s t c)} (hsrc : .src ∉ K) (hsnk : .snk ∉ K) :
    totalPower (approxPowerOfCut s t αStep c K) = αStep * (K.card : ℝ) := by
  have hcard_eq : K.card = ∑ v : {x : α // x ≠ s ∧ x ≠ t}, copyCount K v := by
    have hbi : K = Finset.univ.biUnion fun v : {x : α // x ≠ s ∧ x ≠ t} =>
        (Finset.univ.filter fun i : Fin c => DiscretizedVert.copy v i ∈ K).image
          (DiscretizedVert.copy v) := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
      cases z with
      | src =>
        simp only [reduceCtorEq, and_false, exists_false, iff_false]
        exact hsrc
      | snk =>
        simp only [reduceCtorEq, and_false, exists_false, iff_false]
        exact hsnk
      | copy v i =>
        exact ⟨fun h => ⟨v, i, h, rfl⟩, fun ⟨v', i', h', heq⟩ => by cases heq; exact h'⟩
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl), copyCount]
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hz2
      cases heq
      exact hne rfl
  rw [totalPower_eq_sum_internal (isPowerAssignment_approxPowerOfCut hα K)]
  have hsum_int : ∑ v ∈ internalVerts s t, approxPowerOfCut s t αStep c K v =
      ∑ v : {x : α // x ≠ s ∧ x ≠ t}, (copyCount K v : ℝ) * αStep := by
    symm
    refine Finset.sum_nbij (fun v => v.1)
      (fun v _ => mem_internalVerts.mpr v.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, mem_internalVerts.mp hx⟩, Finset.mem_univ _, rfl⟩)
      (fun v _ => by simp [approxPowerOfCut, v.2.1, v.2.2])
  rw [hsum_int, ← Finset.sum_mul, hcard_eq, Nat.cast_sum, mul_comm]

/-- **Sharp Repaired Lemma 3 (Section 5, `main.tex:443–473`)**: if `K`
is a minimum `src`–`snk` vertex separator of `G'` with `0 ≤ αStep` and `copyCount K v < c` for
every internal vertex `v` (which holds whenever `K.card < c`), then
`approxPowerOfCut s t αStep c K` is a feasible MSPEC solution of total power `αStep * K.card`. -/
theorem lemma_feasible {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) {αStep : ℝ} (hα : 0 ≤ αStep) {c : ℕ}
    {K : Finset (DiscretizedVert α s t c)}
    (hK : (discretizedGraph G w s t αStep c).IsVertexSeparator .src .snk K)
    (hmin : ∀ K', (discretizedGraph G w s t αStep c).IsVertexSeparator .src .snk K' →
      K.card ≤ K'.card)
    (hstrict : ∀ v : {x : α // x ≠ s ∧ x ≠ t}, copyCount K v < c) :
    IsFeasible G w s t (approxPowerOfCut s t αStep c K) ∧
      totalPower (approxPowerOfCut s t αStep c K) = αStep * (K.card : ℝ) := by
  set p := approxPowerOfCut s t αStep c K
  set G' := discretizedGraph G w s t αStep c
  have hpa : IsPowerAssignment s t p := isPowerAssignment_approxPowerOfCut hα K
  refine ⟨isFeasible_iff.mpr ⟨hpa, fun ⟨walk⟩ => ?_⟩,
    totalPower_approxPowerOfCut hα hK.1 hK.2.1⟩
  let lift (x : α) : DiscretizedVert α s t c :=
    if hxs : x = s then .src
    else if hxt : x = t then .snk
    else .copy ⟨x, hxs, hxt⟩ ⟨copyCount K ⟨x, hxs, hxt⟩, hstrict ⟨x, hxs, hxt⟩⟩
  have hlift_not_K (x : α) : lift x ∉ K := by
    dsimp only [lift]
    split_ifs with hxs hxt
    · exact hK.1
    · exact hK.2.1
    · intro hmem
      have := (claim_nested_structure hα hK hmin ⟨x, hxs, hxt⟩
        ⟨copyCount K ⟨x, hxs, hxt⟩, hstrict ⟨x, hxs, hxt⟩⟩).mp hmem
      exact Nat.lt_irrefl _ this
  have hlift_adj : ∀ {u v : α}, (residualGraph G w p).Adj u v → G'.Adj (lift u) (lift v) := by
    intro u v huv
    rw [residualGraph_adj] at huv
    dsimp only [lift]
    by_cases hus : u = s <;> by_cases hut : u = t <;> by_cases hvs : v = s <;> by_cases hvt : v = t
    · exact (hst (hus.symm.trans hut)).elim
    · exact (hst (hus.symm.trans hut)).elim
    · exact (hst (hus.symm.trans hut)).elim
    · exact (hst (hus.symm.trans hut)).elim
    · exact (hst (hvs.symm.trans hvt)).elim
    · subst hus; subst hvs; exact (G.loopless.irrefl _ huv.1).elim
    · subst hus; subst hvt; exact (hnadj huv.1).elim
    · subst hus
      simp only [↓reduceDIte, hvs, hvt]
      have hpv : p v = (copyCount K ⟨v, hvs, hvt⟩ : ℝ) * αStep :=
        approxPowerOfCut_apply_internal hvs hvt
      exact ⟨huv.1, by rw [hpa.at_s, zero_add, hpv] at huv; exact huv.2⟩
    · exact (hst (hvs.symm.trans hvt)).elim
    · subst hut; subst hvs; exact (hnadj huv.1.symm).elim
    · subst hut; subst hvt; exact (G.loopless.irrefl _ huv.1).elim
    · subst hut
      simp only [hst.symm, ↓reduceDIte, hvs, hvt]
      have hpv : p v = (copyCount K ⟨v, hvs, hvt⟩ : ℝ) * αStep :=
        approxPowerOfCut_apply_internal hvs hvt
      exact ⟨huv.1, by rw [hpa.at_t, zero_add, hpv] at huv; exact huv.2⟩
    · exact (hst (hvs.symm.trans hvt)).elim
    · subst hvs
      simp only [hus, hut, ↓reduceDIte]
      have hpu : p u = (copyCount K ⟨u, hus, hut⟩ : ℝ) * αStep :=
        approxPowerOfCut_apply_internal hus hut
      exact ⟨huv.1.symm, by rw [hpa.at_s, add_zero, hpu, Sym2.eq_swap] at huv; exact huv.2⟩
    · subst hvt
      simp only [hus, hut, hst.symm, ↓reduceDIte]
      have hpu : p u = (copyCount K ⟨u, hus, hut⟩ : ℝ) * αStep :=
        approxPowerOfCut_apply_internal hus hut
      exact ⟨huv.1.symm, by rw [hpa.at_t, add_zero, hpu, Sym2.eq_swap] at huv; exact huv.2⟩
    · simp only [hus, hut, hvs, hvt, ↓reduceDIte]
      have hpu : p u = (copyCount K ⟨u, hus, hut⟩ : ℝ) * αStep :=
        approxPowerOfCut_apply_internal hus hut
      have hpv : p v = (copyCount K ⟨v, hvs, hvt⟩ : ℝ) * αStep :=
        approxPowerOfCut_apply_internal hvs hvt
      exact ⟨huv.1, by rw [hpu, hpv] at huv; exact huv.2⟩
  let f : residualGraph G w p →g G' := ⟨lift, fun h => hlift_adj h⟩
  have hfs : f s = .src := by simp [f, lift]
  have hft : f t = .snk := by simp [f, lift, hst.symm]
  let w' : G'.Walk .src .snk := (walk.map f).copy hfs hft
  obtain ⟨z, hz_supp, hzK⟩ := (SimpleGraph.isVertexSeparator_iff_forall_walk.mp hK).2.2 w'
  have hz_map : z ∈ (walk.map f).support := by simpa [w'] using hz_supp
  rw [SimpleGraph.Walk.support_map] at hz_map
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz_map
  exact hlift_not_K u hzK

/-- **Lemma 4 (Section 5, `main.tex:478–497`)**: for any feasible MSPEC
power assignment `pStar` and positive step size `αStep` with `⌈pStar v / αStep⌉₊ ≤ c` for all
internal `v`, the graph `G'` admits a `src`–`snk` vertex separator `K` of size
`∑ v ∈ internalVerts s t, ⌈pStar v / αStep⌉₊`. Hence every minimum `src`–`snk` vertex separator
`K*` satisfies `K*.card ≤ ∑ v ∈ internalVerts s t, ⌈pStar v / αStep⌉₊`. -/
theorem lemma_vc_bound {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    {αStep : ℝ} (hα : 0 < αStep) {c : ℕ} {pStar : α → ℝ}
    (hpStar : IsFeasible G w s t pStar)
    (hc : ∀ v ∈ internalVerts s t, Nat.ceil (pStar v / αStep) ≤ c) :
    ∃ K : Finset (DiscretizedVert α s t c),
      (discretizedGraph G w s t αStep c).IsVertexSeparator .src .snk K ∧
      K.card = ∑ v ∈ internalVerts s t, Nat.ceil (pStar v / αStep) := by
  classical
  set G' := discretizedGraph G w s t αStep c
  let kv (v : {x : α // x ≠ s ∧ x ≠ t}) : ℕ := Nat.ceil (pStar v.1 / αStep)
  let K : Finset (DiscretizedVert α s t c) :=
    Finset.univ.filter fun z =>
      match z with
      | .src => False
      | .snk => False
      | .copy v i => i.1 < kv v
  have hsrc : .src ∉ K := by simp [K]
  have hsnk : .snk ∉ K := by simp [K]
  have hsep : G'.IsVertexSeparator .src .snk K := by
    rw [SimpleGraph.isVertexSeparator_iff_forall_walk]
    refine ⟨hsrc, hsnk, fun walk => ?_⟩
    by_contra hnone
    push Not at hnone
    have hnot_copy (v : {x : α // x ≠ s ∧ x ≠ t}) (j : Fin c)
        (hj : DiscretizedVert.copy v j ∉ K) : pStar v.1 ≤ (j.1 : ℝ) * αStep := by
      have hj_ge : kv v ≤ j.1 := by
        by_contra hlt; push Not at hlt
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ (DiscretizedVert.copy v j), hlt⟩)
      have h1 : pStar v.1 / αStep ≤ (kv v : ℝ) := Nat.le_ceil _
      have h2 : (kv v : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hj_ge
      have h3 : pStar v.1 / αStep ≤ (j.1 : ℝ) := h1.trans h2
      rwa [div_le_iff₀ hα] at h3
    have hproj_adj : ∀ {a b : DiscretizedVert α s t c},
        G'.Adj a b → a ∉ K → b ∉ K → (residualGraph G w pStar).Adj a.proj b.proj := by
      intro a b hab ha hb
      rw [residualGraph_adj]
      cases a <;> cases b
      · exact hab.elim
      · exact hab.elim
      · rename_i v j
        have hpv := hnot_copy v j hb
        dsimp only [DiscretizedVert.proj]
        exact ⟨hab.1, by rw [hpStar.power.at_s, zero_add]; linarith [hab.2]⟩
      · exact hab.elim
      · exact hab.elim
      · rename_i v j
        have hpv := hnot_copy v j hb
        dsimp only [DiscretizedVert.proj]
        exact ⟨hab.1, by rw [hpStar.power.at_t, zero_add]; linarith [hab.2]⟩
      · rename_i u i
        have hpu := hnot_copy u i ha
        dsimp only [DiscretizedVert.proj]
        exact ⟨hab.1.symm, by rw [hpStar.power.at_s, add_zero, Sym2.eq_swap]; linarith [hab.2]⟩
      · rename_i u i
        have hpu := hnot_copy u i ha
        dsimp only [DiscretizedVert.proj]
        exact ⟨hab.1.symm, by rw [hpStar.power.at_t, add_zero, Sym2.eq_swap]; linarith [hab.2]⟩
      · rename_i u i v j
        have hpu := hnot_copy u i ha
        have hpv := hnot_copy v j hb
        dsimp only [DiscretizedVert.proj]
        exact ⟨hab.1, by linarith [hab.2]⟩
    suffices ∀ {a b : DiscretizedVert α s t c} (w' : G'.Walk a b),
        (∀ x ∈ w'.support, x ∉ K) → (residualGraph G w pStar).Reachable a.proj b.proj from
      hpStar.not_reachable (this walk hnone)
    intro a b w'
    induction w' with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy rest ih =>
      intro hsupp
      have hx : x ∉ K := hsupp x List.mem_cons_self
      have hy : y ∉ K := hsupp y (List.mem_cons_of_mem x rest.start_mem_support)
      have hrest := ih fun u hu => hsupp u (List.mem_cons_of_mem x hu)
      exact (hproj_adj hxy hx hy).reachable.trans hrest
  have hcard : K.card = ∑ v ∈ internalVerts s t, Nat.ceil (pStar v / αStep) := by
    have hbi : K = Finset.univ.biUnion fun v : {x : α // x ≠ s ∧ x ≠ t} =>
        (Finset.univ.filter fun i : Fin c => i.1 < kv v).image (DiscretizedVert.copy v) := by
      ext z
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image]
      cases z with
      | src => simp
      | snk => simp
      | copy v i =>
        exact ⟨fun h => ⟨v, i, h, rfl⟩, fun ⟨v', i', h', heq⟩ => by cases heq; exact h'⟩
    rw [hbi, Finset.card_biUnion]
    · have hsum1 : ∑ v : {x : α // x ≠ s ∧ x ≠ t},
          ((Finset.univ.filter fun i : Fin c => i.1 < kv v).image
            (DiscretizedVert.copy v)).card =
          ∑ v : {x : α // x ≠ s ∧ x ≠ t}, kv v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
        have hkv_le : kv v ≤ c := hc v.1 (mem_internalVerts.mpr v.2)
        have hbij : Finset.univ.filter (fun i : Fin c => i.1 < kv v) =
            (Finset.univ : Finset (Fin (kv v))).map
              ⟨fun m => ⟨m.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩,
            fun ⟨m, hm⟩ => by have : m.1 = i.1 := congrArg Fin.val hm; omega⟩
        rw [hbij, Finset.card_map, Finset.card_fin]
      rw [hsum1]
      refine Finset.sum_nbij (fun v => v.1)
        (fun v _ => mem_internalVerts.mpr v.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, mem_internalVerts.mp hx⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hz2
      cases heq
      exact hne rfl
  exact ⟨K, hsep, hcard⟩

@[instance_reducible]
private def comapDecidableRel {β : Type*} {n : ℕ} (e : β ≃ Fin n) (H : SimpleGraph β)
    [DecidableRel H.Adj] : DecidableRel (SimpleGraph.comap e.symm H).Adj :=
  fun u v => inferInstanceAs (Decidable (H.Adj (e.symm u) (e.symm v)))

/-- Sparse valid neighbor list for any `Network (Fin N)` keeping only non-loop pairs `(u, v)`
with positive capacity in either direction (`total length ≤ 2 * net.posArcs.card`). -/
def sparseNetAdj {N : ℕ} (net : Cslib.Algorithms.Lean.MaxFlow.Network (Fin N)) :
    Fin N → List (Fin N) :=
  fun u => (List.finRange N).filter fun v => decide (u ≠ v ∧ 0 < net.cap u v + net.cap v u)

/-- Definitional expansion of `sparseNetAdj`. -/
theorem sparseNetAdj_def {N : ℕ} (net : Cslib.Algorithms.Lean.MaxFlow.Network (Fin N))
    (u : Fin N) :
    sparseNetAdj net u =
      (List.finRange N).filter fun v => decide (u ≠ v ∧ 0 < net.cap u v + net.cap v u) := by
  unfold sparseNetAdj
  rfl

/-- Validity of `sparseNetAdj net`. -/
theorem adjValid_sparseNetAdj {N : ℕ}
    (net : Cslib.Algorithms.Lean.MaxFlow.Network (Fin N)) :
    Cslib.Algorithms.Lean.MaxFlow.AdjValid net (sparseNetAdj net) := by
  intro u v huv hpos
  simp [sparseNetAdj, huv]
  omega

/-- Dinitz output on the reindexed vertex-split network for `(H, s, t)`. -/
noncomputable def computeMinVertexSepDinitzOut {β : Type*} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) [DecidableRel H.Adj] (s t : β) :
    let n := Fintype.card β
    let e : β ≃ Fin n := Fintype.equivFin β
    let Z : Vector Bool n := Vector.ofFn fun i => decide (e.symm i = s ∨ e.symm i = t)
    let A : Vector Bool n := Vector.ofFn fun i => decide (H.Adj s (e.symm i))
    let B : Vector Bool n := Vector.ofFn fun i => decide (H.Adj t (e.symm i))
    let net := (Cslib.Algorithms.Lean.MaxFlow.vertexSplitNetwork
      (SimpleGraph.comap e.symm H) Z A B).reindex
        (Cslib.Algorithms.Lean.MaxFlow.SplitNode.equivFin n)
    Cslib.Algorithms.Lean.MaxFlow.DinitzOutput net :=
  let n := Fintype.card β
  let e : β ≃ Fin n := Fintype.equivFin β
  let Z : Vector Bool n := Vector.ofFn fun i => decide (e.symm i = s ∨ e.symm i = t)
  let A : Vector Bool n := Vector.ofFn fun i => decide (H.Adj s (e.symm i))
  let B : Vector Bool n := Vector.ofFn fun i => decide (H.Adj t (e.symm i))
  let net := (Cslib.Algorithms.Lean.MaxFlow.vertexSplitNetwork
    (SimpleGraph.comap e.symm H) Z A B).reindex
      (Cslib.Algorithms.Lean.MaxFlow.SplitNode.equivFin n)
  Cslib.Algorithms.Lean.MaxFlow.dinitz net (sparseNetAdj net)

/-- Definitional expansion of `computeMinVertexSepDinitzOut`. -/
theorem computeMinVertexSepDinitzOut_def {β : Type*} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) [DecidableRel H.Adj] (s t : β) :
    let n := Fintype.card β
    let e : β ≃ Fin n := Fintype.equivFin β
    let Z : Vector Bool n := Vector.ofFn fun i => decide (e.symm i = s ∨ e.symm i = t)
    let A : Vector Bool n := Vector.ofFn fun i => decide (H.Adj s (e.symm i))
    let B : Vector Bool n := Vector.ofFn fun i => decide (H.Adj t (e.symm i))
    let net := (Cslib.Algorithms.Lean.MaxFlow.vertexSplitNetwork
      (SimpleGraph.comap e.symm H) Z A B).reindex
        (Cslib.Algorithms.Lean.MaxFlow.SplitNode.equivFin n)
    computeMinVertexSepDinitzOut H s t =
      Cslib.Algorithms.Lean.MaxFlow.dinitz net (sparseNetAdj net) := by
  unfold computeMinVertexSepDinitzOut
  rfl

/-- Executable minimum `s`–`t` vertex separator computed via Dinitz's blocking-flow algorithm
(`Cslib.Algorithms.Lean.MaxFlow.dinitz` on `vertexSplitNetwork` with `sparseNetAdj`). -/
noncomputable def computeMinVertexSep {β : Type*} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) [DecidableRel H.Adj] (s t : β) : Finset β :=
  let n := Fintype.card β
  let e : β ≃ Fin n := Fintype.equivFin β
  let Z : Vector Bool n := Vector.ofFn fun i => decide (e.symm i = s ∨ e.symm i = t)
  let out := computeMinVertexSepDinitzOut H s t
  let sepOut := Cslib.Algorithms.Lean.MaxFlow.separatorOfCut Z
    (Cslib.Algorithms.Lean.MaxFlow.Network.cutOfReindex
      (Cslib.Algorithms.Lean.MaxFlow.SplitNode.equivFin n) out.cut)
  sepOut.sep.toFinset.image e.symm

/-- Exact correctness and minimality of `computeMinVertexSep` when `s ≠ t` and `¬ H.Adj s t`. -/
theorem computeMinVertexSep_spec {β : Type*} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) [DecidableRel H.Adj] {s t : β} (hst : s ≠ t) (hnadj : ¬ H.Adj s t) :
    let K := computeMinVertexSep H s t
    H.IsVertexSeparator s t K ∧ ∀ K', H.IsVertexSeparator s t K' → K.card ≤ K'.card := by
  classical
  let n := Fintype.card β
  let e : β ≃ Fin n := Fintype.equivFin β
  let Hfin : SimpleGraph (Fin n) := SimpleGraph.comap e.symm H
  let instAdj : DecidableRel Hfin.Adj := comapDecidableRel e H
  let Z : Vector Bool n := Vector.ofFn fun i => decide (e.symm i = s ∨ e.symm i = t)
  let A : Vector Bool n := Vector.ofFn fun i => decide (H.Adj s (e.symm i))
  let B : Vector Bool n := Vector.ofFn fun i => decide (H.Adj t (e.symm i))
  let baseNet := @Cslib.Algorithms.Lean.MaxFlow.vertexSplitNetwork n Hfin instAdj Z A B
  let net := baseNet.reindex (Cslib.Algorithms.Lean.MaxFlow.SplitNode.equivFin n)
  let out := @Cslib.Algorithms.Lean.MaxFlow.dinitz _ net (sparseNetAdj net)
  have hnet_st : net.s ≠ net.t :=
    (Cslib.Algorithms.Lean.MaxFlow.SplitNode.equivFin n).injective.ne
      (by simp [baseNet, Cslib.Algorithms.Lean.MaxFlow.vertexSplitNetwork])
  have hdin := Cslib.Algorithms.Lean.MaxFlow.dinitz_correct (adjValid_sparseNetAdj net) hnet_st
  let S : Finset (Cslib.Algorithms.Lean.MaxFlow.SplitNode n) :=
    Cslib.Algorithms.Lean.MaxFlow.Network.cutOfReindex
      (Cslib.Algorithms.Lean.MaxFlow.SplitNode.equivFin n) out.cut
  have hS_min : baseNet.IsMinCut S :=
    Cslib.Algorithms.Lean.MaxFlow.Network.isMinCut_cutOfReindex
      (Cslib.Algorithms.Lean.MaxFlow.SplitNode.equivFin n) hdin.2.1
  let sepOut := Cslib.Algorithms.Lean.MaxFlow.separatorOfCut Z S
  let K : Finset β := sepOut.sep.toFinset.image e.symm
  have hsep_fin : Hfin.IsSeparator {v | Cslib.Algorithms.Lean.MaxFlow.vget A v = true}
      {v | Cslib.Algorithms.Lean.MaxFlow.vget B v = true}
      ({v | Cslib.Algorithms.Lean.MaxFlow.vget Z v = true} ∪ {v | v ∈ sepOut.sep}) :=
    Cslib.Algorithms.Lean.MaxFlow.separatorOfCut_isSeparator hS_min
  have hnot_Z (i : Fin n) (hi : i ∈ sepOut.sep) : e.symm i ≠ s ∧ e.symm i ≠ t := by
    have hZ := Cslib.Algorithms.Lean.MaxFlow.separatorOfCut_vget_eq_false_of_mem_sep hi
    simp only [Cslib.Algorithms.Lean.MaxFlow.vget, Z, Vector.getElem_ofFn,
      decide_eq_false_iff_not, not_or] at hZ
    exact hZ
  have hsK : s ∉ K := by
    intro hmem
    obtain ⟨i, hi, his⟩ := Finset.mem_image.mp hmem
    exact (hnot_Z i (List.mem_toFinset.mp hi)).1 his
  have htK : t ∉ K := by
    intro hmem
    obtain ⟨i, hi, hit⟩ := Finset.mem_image.mp hmem
    exact (hnot_Z i (List.mem_toFinset.mp hi)).2 hit
  have hK_sep : H.IsVertexSeparator s t K := by
    refine ⟨hsK, htK, fun w hw => ?_⟩
    cases w with
    | nil => exact (hst rfl).elim
    | @cons _ a _ hsa w1 =>
      have ha_ne_t : a ≠ t := fun h => hnadj (h ▸ hsa)
      have hw1_path : w1.IsPath := hw.of_cons
      have hs_not_w1 : s ∉ w1.support := (List.nodup_cons.mp hw.support_nodup).1
      cases hw1r : w1.reverse with
      | nil =>
        exact (ha_ne_t (by
          have hlen := congrArg SimpleGraph.Walk.length hw1r
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at hlen
          exact SimpleGraph.Walk.eq_of_length_eq_zero hlen)).elim
      | @cons _ b' _ htb' wmid_rev =>
        let wmid : H.Walk a b' := wmid_rev.reverse
        have hwmid_supp : ∀ x ∈ wmid.support, x ∈ w1.support ∧ x ≠ s ∧ x ≠ t := by
          intro x hx
          have hx_rev : x ∈ wmid_rev.support := by simpa [wmid] using hx
          have hx_w1r : x ∈ w1.reverse.support := by
            rw [hw1r]; exact List.mem_cons_of_mem t hx_rev
          have hx_w1 : x ∈ w1.support := by simpa using hx_w1r
          have ht_not : t ∉ wmid_rev.support := by
            have hnd : (SimpleGraph.Walk.cons htb' wmid_rev).support.Nodup := by
              rw [← hw1r]; exact hw1_path.reverse.support_nodup
            exact (List.nodup_cons.mp hnd).1
          exact ⟨hx_w1, fun h => hs_not_w1 (h ▸ hx_w1), fun h => ht_not (h ▸ hx_rev)⟩
        let f : H →g Hfin := ⟨e, fun h => by simpa [Hfin] using h⟩
        let wfin : Hfin.Walk (e a) (e b') := wmid.map f
        have ha_A : Cslib.Algorithms.Lean.MaxFlow.vget A (e a) = true := by
          simp [Cslib.Algorithms.Lean.MaxFlow.vget, A, hsa]
        have hb_B : Cslib.Algorithms.Lean.MaxFlow.vget B (e b') = true := by
          simp [Cslib.Algorithms.Lean.MaxFlow.vget, B, htb']
        obtain ⟨y, hy_supp, hy_sep⟩ := hsep_fin.exists_mem_support ha_A hb_B wfin
        rw [SimpleGraph.Walk.support_map] at hy_supp
        obtain ⟨x, hx_mid, rfl⟩ := List.mem_map.mp hy_supp
        obtain ⟨hx_w1, hxs, hxt⟩ := hwmid_supp x hx_mid
        rcases hy_sep with hyZ | hyS
        · simp only [Set.mem_ofPred_eq, Cslib.Algorithms.Lean.MaxFlow.vget, Z,
            Vector.getElem_ofFn, decide_eq_true_eq] at hyZ
          change e.symm (e x) = s ∨ e.symm (e x) = t at hyZ
          rw [e.symm_apply_apply] at hyZ
          rcases hyZ with rfl | rfl
          · exact (hxs rfl).elim
          · exact (hxt rfl).elim
        · refine ⟨x, List.mem_cons_of_mem s hx_w1,
            Finset.mem_image.mpr ⟨e x, ?_, e.symm_apply_apply x⟩⟩
          exact List.mem_toFinset.mpr hyS
  refine ⟨hK_sep, fun K' hK' => ?_⟩
  have hcard_K : K.card = sepOut.sep.length := by
    rw [Finset.card_image_of_injective _ e.symm.injective,
      List.toFinset_card_of_nodup (Cslib.Algorithms.Lean.MaxFlow.separatorOfCut_nodup_sep Z S)]
  change K.card ≤ K'.card
  rw [hcard_K]
  let Y : Finset (Fin n) := K'.image e
  have hcard_Y : Y.card = K'.card := Finset.card_image_of_injective K' e.injective
  rw [← hcard_Y]
  refine Cslib.Algorithms.Lean.MaxFlow.separatorOfCut_length_sep_le hS_min ?_
  rw [SimpleGraph.isSeparator_iff_forall_isPath]
  intro u hu v hv p _
  simp only [Set.mem_ofPred_eq, Cslib.Algorithms.Lean.MaxFlow.vget, A, B, Vector.getElem_ofFn,
    decide_eq_true_eq] at hu hv
  let fInv : Hfin →g H := ⟨e.symm, fun h => h⟩
  let wH : H.Walk s t := SimpleGraph.Walk.cons hu ((p.map fInv).concat hv.symm)
  obtain ⟨x, hx_supp, hxK'⟩ := (SimpleGraph.isVertexSeparator_iff_forall_walk.mp hK').2.2 wH
  have hxs : x ≠ s := fun h => hK'.1 (h ▸ hxK')
  have hxt : x ≠ t := fun h => hK'.2.1 (h ▸ hxK')
  rw [SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_concat,
    List.mem_append, List.mem_singleton] at hx_supp
  have hx_map : x ∈ (p.map fInv).support := by
    rcases hx_supp with rfl | (h | rfl)
    · exact (hxs rfl).elim
    · exact h
    · exact (hxt rfl).elim
  rw [SimpleGraph.Walk.support_map] at hx_map
  obtain ⟨z, hz_p, rfl⟩ := List.mem_map.mp hx_map
  exact ⟨z, hz_p,
    Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e.symm z, hxK', e.apply_symm_apply z⟩))⟩

end Algorithm2AndLemmas

section LiteralCopyCounterexample

/-- The 4-vertex counterexample graph (`0 = s, 1 = u, 2 = v, 3 = t`) with edges
`{s, u}`, `{u, t}`, `{u, v}`, `{v, t}`. -/
def literalCopyCounterexampleGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun a b =>
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3)

/-- Adjacency characterization of `literalCopyCounterexampleGraph`. -/
theorem literalCopyCounterexampleGraph_adj (a b : Fin 4) :
    literalCopyCounterexampleGraph.Adj a b ↔
      a ≠ b ∧
        (((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3)) ∨
          ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 3) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3))) :=
  Iff.rfl

/-- Edge weights for `literalCopyCounterexampleGraph`: `w(s, u) = w(u, v) = 100`,
`w(u, t) = w(v, t) = 1`. -/
def literalCopyCounterexampleWeight : Sym2 (Fin 4) → ℝ :=
  fun e => if e = s(0, 1) ∨ e = s(1, 2) then 100 else 1

/-- Explicit evaluation of `literalCopyCounterexampleWeight`. -/
theorem literalCopyCounterexampleWeight_apply (e : Sym2 (Fin 4)) :
    literalCopyCounterexampleWeight e = if e = s(0, 1) ∨ e = s(1, 2) then 100 else 1 := by
  rfl

/-- Core separation/infeasibility lemma on `literalCopyCounterexampleGraph` for any copy count
`c` with `2 * m + 1 ≤ c ≤ 4 * m + 2` and step size `αStep = 2 / (4 * m + 1)`. Shared between the
Section 5 (`c = ⌈n² / ε⌉₊`) and Section 7 (`c = ⌈2n / ε⌉₊`) copy-count counterexamples. -/
theorem literalCopyCounterexample_core (m : ℕ) (hm : 1 ≤ m) {c : ℕ}
    (hc_lo : 2 * m + 1 ≤ c) (hc_hi : c ≤ 4 * m + 2) :
    let G := literalCopyCounterexampleGraph
    let w := literalCopyCounterexampleWeight
    let αStep : ℝ := 2 / (4 * (m : ℝ) + 1)
    ∃ K : Finset (DiscretizedVert (Fin 4) 0 3 c),
      (discretizedGraph G w 0 3 αStep c).IsVertexSeparator .src .snk K ∧
      K.card = c ∧
      (∀ K', (discretizedGraph G w 0 3 αStep c).IsVertexSeparator .src .snk K' →
        K' ≠ K → (4 * m + 2 ≤ K'.card ∨ c < K'.card)) ∧
      ¬ IsFeasible G w 0 3 (approxPowerOfCut 0 3 αStep c K) := by
  intro G w αStep
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden_pos : (0 : ℝ) < 4 * (m : ℝ) + 1 := by linarith
  have hadj01 : G.Adj 0 1 := by simp [G, literalCopyCounterexampleGraph]
  have hadj13 : G.Adj 1 3 := by simp [G, literalCopyCounterexampleGraph]
  have hadj12 : G.Adj 1 2 := by simp [G, literalCopyCounterexampleGraph]
  have hadj23 : G.Adj 2 3 := by simp [G, literalCopyCounterexampleGraph]
  have hw01 : w s(0, 1) = 100 := by simp [w, literalCopyCounterexampleWeight]
  have hw12 : w s(1, 2) = 100 := by simp [w, literalCopyCounterexampleWeight]
  have hw13 : w s(1, 3) = 1 := by simp [w, literalCopyCounterexampleWeight]
  have hw23 : w s(2, 3) = 1 := by simp [w, literalCopyCounterexampleWeight]
  let uV : {x : Fin 4 // x ≠ 0 ∧ x ≠ 3} := ⟨1, by decide, by decide⟩
  let vV : {x : Fin 4 // x ≠ 0 ∧ x ≠ 3} := ⟨2, by decide, by decide⟩
  let Ku : Finset (DiscretizedVert (Fin 4) 0 3 c) :=
    Finset.univ.image fun i : Fin c => DiscretizedVert.copy uV i
  have hKu_card : Ku.card = c := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl), Finset.card_fin]
  have hKu_sep : (discretizedGraph G w 0 3 αStep c).IsVertexSeparator .src .snk Ku := by
    rw [SimpleGraph.isVertexSeparator_iff_forall_walk]
    refine ⟨by simp [Ku], by simp [Ku], fun walk => ?_⟩
    cases walk with
    | @cons _ x _ hsx rest =>
      cases x with
      | src => exact hsx.elim
      | snk => exact hsx.elim
      | copy y i =>
        have hy1 : y = uV := by
          rcases y with ⟨y, hy0, hy3⟩
          apply Subtype.ext
          have h := hsx.1
          fin_cases y
          · simp [G, literalCopyCounterexampleGraph] at h
          · rfl
          · simp [G, literalCopyCounterexampleGraph] at h
          · simp [G, literalCopyCounterexampleGraph] at h
        subst hy1
        exact ⟨.copy uV i, List.mem_cons_of_mem _ rest.start_mem_support,
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hstep_pos : 0 < αStep := by dsimp [αStep]; positivity
  have hbound_c : (c : ℝ) * αStep < 50 := by
    dsimp only [αStep]
    have hcR : (c : ℝ) ≤ 4 * (m : ℝ) + 2 := by exact_mod_cast hc_hi
    have h1 : (c : ℝ) * (2 / (4 * (m : ℝ) + 1)) = (2 * (c : ℝ)) / (4 * (m : ℝ) + 1) := by ring
    rw [h1, div_lt_iff₀ hden_pos]
    linarith
  have hedge_su (i : Fin c) : (discretizedGraph G w 0 3 αStep c).Adj .src (.copy uV i) := by
    refine ⟨hadj01, ?_⟩
    rw [hw01]
    have hi : (i.1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast i.2.le
    nlinarith
  have hedge_uv (i j : Fin c) :
      (discretizedGraph G w 0 3 αStep c).Adj (.copy uV i) (.copy vV j) := by
    refine ⟨hadj12, ?_⟩
    rw [hw12]
    have hi : (i.1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast i.2.le
    have hj : (j.1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast j.2.le
    nlinarith
  have hedge_ut (i : Fin c) (hi : i.1 < 2 * m + 1) :
      (discretizedGraph G w 0 3 αStep c).Adj (.copy uV i) .snk := by
    refine ⟨hadj13.symm, ?_⟩
    rw [Sym2.eq_swap, hw13]
    dsimp only [αStep]
    have hiR : (i.1 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hi
    have h1 : (i.1 : ℝ) * (2 / (4 * (m : ℝ) + 1)) = (2 * (i.1 : ℝ)) / (4 * (m : ℝ) + 1) := by ring
    rw [h1, div_lt_one hden_pos]
    linarith
  have hedge_vt (j : Fin c) (hj : j.1 < 2 * m + 1) :
      (discretizedGraph G w 0 3 αStep c).Adj (.copy vV j) .snk := by
    refine ⟨hadj23.symm, ?_⟩
    rw [Sym2.eq_swap, hw23]
    dsimp only [αStep]
    have hjR : (j.1 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hj
    have h1 : (j.1 : ℝ) * (2 / (4 * (m : ℝ) + 1)) = (2 * (j.1 : ℝ)) / (4 * (m : ℝ) + 1) := by ring
    rw [h1, div_lt_one hden_pos]
    linarith
  have hother : ∀ K', (discretizedGraph G w 0 3 αStep c).IsVertexSeparator .src .snk K' →
      K' ≠ Ku → 4 * m + 2 ≤ K'.card ∨ c < K'.card := by
    intro K' hK' hne
    by_cases hsub : Ku ⊆ K'
    · right
      have hssub : Ku ⊂ K' := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩
      exact lt_of_eq_of_lt hKu_card.symm (Finset.card_lt_card hssub)
    · left
      obtain ⟨z, hzKu, hzNot⟩ := Finset.not_subset.mp hsub
      obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hzKu
      let Su : Finset (DiscretizedVert (Fin 4) 0 3 c) :=
        (Finset.univ : Finset (Fin (2 * m + 1))).image
          fun k => DiscretizedVert.copy uV ⟨k.1, by omega⟩
      let Sv : Finset (DiscretizedVert (Fin 4) 0 3 c) :=
        (Finset.univ : Finset (Fin (2 * m + 1))).image
          fun k => DiscretizedVert.copy vV ⟨k.1, by omega⟩
      have hSu_sub : Su ⊆ K' := by
        intro x hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        let w3 : (discretizedGraph G w 0 3 αStep c).Walk .src .snk :=
          SimpleGraph.Walk.cons (hedge_su ⟨k.1, by omega⟩)
            (SimpleGraph.Walk.cons (hedge_ut ⟨k.1, by omega⟩ k.2) .nil)
        obtain ⟨y, hy_supp, hyK'⟩ :=
          (SimpleGraph.isVertexSeparator_iff_forall_walk.mp hK').2.2 w3
        simp only [w3, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hy_supp
        rcases hy_supp with rfl | rfl | rfl
        · exact (hK'.1 hyK').elim
        · exact hyK'
        · exact (hK'.2.1 hyK').elim
      have hSv_sub : Sv ⊆ K' := by
        intro x hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        let w4 : (discretizedGraph G w 0 3 αStep c).Walk .src .snk :=
          SimpleGraph.Walk.cons (hedge_su i₀)
            (SimpleGraph.Walk.cons (hedge_uv i₀ ⟨k.1, by omega⟩)
              (SimpleGraph.Walk.cons (hedge_vt ⟨k.1, by omega⟩ k.2) .nil))
        obtain ⟨y, hy_supp, hyK'⟩ :=
          (SimpleGraph.isVertexSeparator_iff_forall_walk.mp hK').2.2 w4
        simp only [w4, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hy_supp
        rcases hy_supp with rfl | rfl | rfl | rfl
        · exact (hK'.1 hyK').elim
        · exact (hzNot hyK').elim
        · exact hyK'
        · exact (hK'.2.1 hyK').elim
      have hdisj : Disjoint Su Sv := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨k₂, _, heq⟩ := Finset.mem_image.mp hx2
        have hproj := congrArg DiscretizedVert.proj heq
        simp [DiscretizedVert.proj, uV, vV] at hproj
      have hcard_u : Su.card = 2 * m + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
          injection h with _ hi
          exact Fin.ext (congrArg (Fin.val : Fin c → ℕ) hi)), Finset.card_fin]
      have hcard_v : Sv.card = 2 * m + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
          injection h with _ hi
          exact Fin.ext (congrArg (Fin.val : Fin c → ℕ) hi)), Finset.card_fin]
      have hle := Finset.card_le_card (Finset.union_subset hSu_sub hSv_sub)
      rw [Finset.card_union_of_disjoint hdisj, hcard_u, hcard_v] at hle
      omega
  have hinfeas : ¬ IsFeasible G w 0 3 (approxPowerOfCut 0 3 αStep c Ku) := by
    intro hfeas
    set p := approxPowerOfCut 0 3 αStep c Ku
    have hcu : copyCount Ku uV = c := by
      unfold copyCount
      have hfilt : (Finset.univ.filter fun i : Fin c => DiscretizedVert.copy uV i ∈ Ku) =
          Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rw [hfilt, Finset.card_fin]
    have hcv : copyCount Ku vV = 0 := by
      unfold copyCount
      have hfilt : (Finset.univ.filter fun i : Fin c => DiscretizedVert.copy vV i ∈ Ku) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hmem
        obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hmem
        have hproj := congrArg DiscretizedVert.proj heq
        simp [DiscretizedVert.proj, uV, vV] at hproj
      rw [hfilt, Finset.card_empty]
    have hp0 : p 0 = 0 := hfeas.power.at_s
    have hp3 : p 3 = 0 := hfeas.power.at_t
    have hp1 : p 1 = (c : ℝ) * αStep := by
      simp only [p, approxPowerOfCut, uV] at hcu ⊢
      simp [show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 3 by decide, hcu]
    have hp2 : p 2 = 0 := by
      simp only [p, approxPowerOfCut, vV] at hcv ⊢
      simp [show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 3 by decide, hcv]
    have e01 : (residualGraph G w p).Adj 0 1 :=
      residualGraph_adj.mpr ⟨hadj01, by rw [hp0, hp1, hw01]; linarith⟩
    have e12 : (residualGraph G w p).Adj 1 2 :=
      residualGraph_adj.mpr ⟨hadj12, by rw [hp1, hp2, hw12]; linarith⟩
    have e23 : (residualGraph G w p).Adj 2 3 :=
      residualGraph_adj.mpr ⟨hadj23, by rw [hp2, hp3, hw23]; norm_num⟩
    exact hfeas.not_reachable (e01.reachable.trans (e12.reachable.trans e23.reachable))
  exact ⟨Ku, hKu_sep, hKu_card, hother, hinfeas⟩

/-- **Source Discrepancy Counterexample (Algorithm 1 & Lemma 3, `main.tex:387, 443–473`)**:
for every `m ≥ 1` and `ε = 4 / (4 * m + 1) ∈ (0, 1)`, on the 4-vertex graph
`literalCopyCounterexampleGraph` (`n = |V| = 2`, `p* = 1`, `OPT = 2`, connected `s`–`t`,
positive weights, `¬ G.Adj s t`):
1. With the literal Algorithm 1 copy count `c = ⌈n² / ε⌉₊ = 4 * m + 1`, the set `K_u` of all `c`
   copies of vertex `u` is the **unique** minimum `s`–`t` vertex separator of `G'`, and Algorithm 2
   outputs `p u = 2, p v = 0`, which is **not feasible** for MSPEC.
2. Even with `c = ⌈n² / ε⌉₊ + n - 1 = 4 * m + 2`, `K_u` remains a minimum `s`–`t` vertex
   separator whose Algorithm 2 output is **not feasible**, proving the sharpness of the repaired
   copy count `c = ⌈n² / ε⌉₊ + n`. -/
theorem algorithm1_literal_infeasible_counterexample (m : ℕ) (hm : 1 ≤ m) :
    let G := literalCopyCounterexampleGraph
    let w := literalCopyCounterexampleWeight
    let ε : ℝ := 4 / (4 * (m : ℝ) + 1)
    let n : ℕ := numInternal (0 : Fin 4) 3
    let pBot : ℝ := bottleneckOpt G w 0 3
    let αStep : ℝ := ε * pBot / (n : ℝ)
    let cLit : ℕ := Nat.ceil ((n : ℝ) ^ 2 / ε)
    let cMinusOne : ℕ := cLit + n - 1
    0 < ε ∧ ε < 1 ∧ (0 : Fin 4) ≠ 3 ∧ ¬ G.Adj 0 3 ∧ G.Reachable 0 3 ∧
    n = 2 ∧ pBot = 1 ∧ mspecOpt G w 0 3 = 2 ∧
    cLit = 4 * m + 1 ∧
    (∃ K : Finset (DiscretizedVert (Fin 4) 0 3 cLit),
      (discretizedGraph G w 0 3 αStep cLit).IsVertexSeparator .src .snk K ∧
      (∀ K', (discretizedGraph G w 0 3 αStep cLit).IsVertexSeparator .src .snk K' →
        K' ≠ K → K.card < K'.card) ∧
      ¬ IsFeasible G w 0 3 (approxPowerOfCut 0 3 αStep cLit K)) ∧
    (∃ K : Finset (DiscretizedVert (Fin 4) 0 3 cMinusOne),
      (discretizedGraph G w 0 3 αStep cMinusOne).IsVertexSeparator .src .snk K ∧
      (∀ K', (discretizedGraph G w 0 3 αStep cMinusOne).IsVertexSeparator .src .snk K' →
        K.card ≤ K'.card) ∧
      ¬ IsFeasible G w 0 3 (approxPowerOfCut 0 3 αStep cMinusOne K)) := by
  intro G w ε n pBot αStep cLit cMinusOne
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden_pos : (0 : ℝ) < 4 * (m : ℝ) + 1 := by linarith
  have hε_pos : 0 < ε := div_pos (by norm_num) hden_pos
  have hε_lt : ε < 1 := by
    dsimp only [ε]; rw [div_lt_one hden_pos]; linarith
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have hnadj : ¬ G.Adj 0 3 := by simp [G, literalCopyCounterexampleGraph]
  have hadj01 : G.Adj 0 1 := by simp [G, literalCopyCounterexampleGraph]
  have hadj13 : G.Adj 1 3 := by simp [G, literalCopyCounterexampleGraph]
  have hadj12 : G.Adj 1 2 := by simp [G, literalCopyCounterexampleGraph]
  have hadj23 : G.Adj 2 3 := by simp [G, literalCopyCounterexampleGraph]
  have hconn : G.Reachable 0 3 := hadj01.reachable.trans hadj13.reachable
  have hn_eq : n = 2 := by
    have := card_internalVerts_add_two h03
    rw [Fintype.card_fin] at this
    omega
  have hw01 : w s(0, 1) = 100 := by simp [w, literalCopyCounterexampleWeight]
  have hw12 : w s(1, 2) = 100 := by simp [w, literalCopyCounterexampleWeight]
  have hw13 : w s(1, 3) = 1 := by simp [w, literalCopyCounterexampleWeight]
  have hw23 : w s(2, 3) = 1 := by simp [w, literalCopyCounterexampleWeight]
  have hpBot_eq : pBot = 1 := by
    have hopt : IsBottleneckOptimal G w 0 3 1 := by
      refine isBottleneckOptimal_iff.mpr
        ⟨isBottleneckFeasible_iff.mpr ⟨by norm_num, fun ⟨walk⟩ => ?_⟩, fun c hc => ?_⟩
      · cases walk.reverse with
        | @cons _ x _ htx _ =>
          rw [residualGraph_adj] at htx
          have hx : x = 1 ∨ x = 2 := by
            have h := htx.1
            fin_cases x <;> simp [G, literalCopyCounterexampleGraph] at h ⊢
          rcases hx with rfl | rfl
          · have h1 : uniformPower (0 : Fin 4) 3 1 3 + uniformPower (0 : Fin 4) 3 1 1 <
                w s(3, 1) := htx.2
            rw [uniformPower_apply_t, uniformPower_apply_internal (by decide) (by decide),
              Sym2.eq_swap, hw13] at h1
            linarith
          · have h1 : uniformPower (0 : Fin 4) 3 1 3 + uniformPower (0 : Fin 4) 3 1 2 <
                w s(3, 2) := htx.2
            rw [uniformPower_apply_t, uniformPower_apply_internal (by decide) (by decide),
              Sym2.eq_swap, hw23] at h1
            linarith
      · by_contra hlt
        push Not at hlt
        have e01 : (residualGraph G w (uniformPower 0 3 c)).Adj 0 1 := by
          rw [residualGraph_adj, uniformPower_apply_s,
            uniformPower_apply_internal (by decide) (by decide), hw01]
          exact ⟨hadj01, by linarith⟩
        have e13 : (residualGraph G w (uniformPower 0 3 c)).Adj 1 3 := by
          rw [residualGraph_adj, uniformPower_apply_t,
            uniformPower_apply_internal (by decide) (by decide), hw13]
          exact ⟨hadj13, by linarith⟩
        exact hc.not_reachable (e01.reachable.trans e13.reachable)
    exact hopt.eq_bottleneckOpt.symm
  have hopt_eq : mspecOpt G w 0 3 = 2 := by
    apply le_antisymm
    · have hle := (lemma_n_approx (G := G) (w := w) h03 hnadj).2
      change mspecOpt G w 0 3 ≤ (n : ℝ) * pBot at hle
      rw [hn_eq, hpBot_eq] at hle
      norm_num at hle
      linarith
    · obtain ⟨q, hq, hqval⟩ := exists_isOptimal (G := G) (w := w) h03 hnadj
      rw [← hqval]
      by_cases hq1 : 100 ≤ q 1
      · rw [totalPower_eq_sum, Fin.sum_univ_four, hq.feasible.power.at_s, hq.feasible.power.at_t]
        linarith [hq.feasible.power.nonneg 2]
      · push Not at hq1
        have e01 : (residualGraph G w q).Adj 0 1 :=
          residualGraph_adj.mpr ⟨hadj01, by rw [hq.feasible.power.at_s, zero_add, hw01]; exact hq1⟩
        have hq1_ge : 1 ≤ q 1 := by
          by_contra hlt; push Not at hlt
          have e13 : (residualGraph G w q).Adj 1 3 :=
            residualGraph_adj.mpr
              ⟨hadj13, by rw [hq.feasible.power.at_t, add_zero, hw13]; exact hlt⟩
          exact hq.feasible.not_reachable (e01.reachable.trans e13.reachable)
        by_cases hq12 : 100 ≤ q 1 + q 2
        · rw [totalPower_eq_sum, Fin.sum_univ_four, hq.feasible.power.at_s, hq.feasible.power.at_t]
          linarith
        · push Not at hq12
          have hq2_ge : 1 ≤ q 2 := by
            by_contra hlt; push Not at hlt
            have e12 : (residualGraph G w q).Adj 1 2 :=
              residualGraph_adj.mpr ⟨hadj12, by rw [hw12]; exact hq12⟩
            have e23 : (residualGraph G w q).Adj 2 3 :=
              residualGraph_adj.mpr
                ⟨hadj23, by rw [hq.feasible.power.at_t, add_zero, hw23]; exact hlt⟩
            exact hq.feasible.not_reachable
              (e01.reachable.trans (e12.reachable.trans e23.reachable))
          rw [totalPower_eq_sum, Fin.sum_univ_four, hq.feasible.power.at_s, hq.feasible.power.at_t]
          linarith
  have hcLit_eq : cLit = 4 * m + 1 := by
    have hcalc : (n : ℝ) ^ 2 / ε = ((4 * m + 1 : ℕ) : ℝ) := by
      rw [hn_eq]
      dsimp only [ε]
      push_cast
      field_simp [hden_pos.ne']
      norm_num
    dsimp only [cLit]
    rw [hcalc, Nat.ceil_natCast]
  have hα_eq : αStep = 2 / (4 * (m : ℝ) + 1) := by
    dsimp only [αStep, ε]
    rw [hn_eq, hpBot_eq]
    field_simp [hden_pos.ne']
    ring
  refine ⟨hε_pos, hε_lt, h03, hnadj, hconn, hn_eq, hpBot_eq, hopt_eq, hcLit_eq, ?_, ?_⟩
  · obtain ⟨K, hKsep, hKcard, hKother, hKinfeas⟩ :=
      literalCopyCounterexample_core m hm (c := cLit) (by omega) (by omega)
    rw [hα_eq]
    refine ⟨K, hKsep, fun K' hK' hne => ?_, hKinfeas⟩
    rcases hKother K' hK' hne with h1 | h2 <;> omega
  · have hcM : cMinusOne = 4 * m + 2 := by dsimp [cMinusOne]; omega
    obtain ⟨K, hKsep, hKcard, hKother, hKinfeas⟩ :=
      literalCopyCounterexample_core m hm (c := cMinusOne) (by omega) (by omega)
    rw [hα_eq]
    refine ⟨K, hKsep, fun K' hK' => ?_, hKinfeas⟩
    by_cases heq : K' = K
    · subst heq; exact le_rfl
    · rcases hKother K' hK' heq with h1 | h2 <;> omega

end LiteralCopyCounterexample

end Papers.arxiv_1806_04742
