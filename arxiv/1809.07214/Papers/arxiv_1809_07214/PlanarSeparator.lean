module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Supantha Pandit, "Covering
   and Packing of Rectilinear Subdivision", arXiv:1809.07214, https://arxiv.org/abs/1809.07214.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_1809_07214.PlanarTriangulate
import Papers.arxiv_1809_07214.PlanarDualTree
import PaperLib.Combinatorics.GraphMinor.Contraction
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lipton–Tarjan Balanced Separator Theorem for Topologically Planar Graphs

Proves `exists_planar_balancedSeparator`: every finite topologically planar simple graph on `n`
vertices has a `2/3`-balanced vertex separator of size at most `8 √n`, unconditionally under
standard Lean axioms.
-/

namespace Papers.arxiv_1809_07214

public section

/-- A finite vertex subset `S` is a `2/3`-balanced separator of `G` if every connected component
of `G.induce (S : Set V)ᶜ` has at most `2 |V| / 3` vertices. -/
@[expose] def IsBalancedSeparator {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ C : (G.induce (S : Set V)ᶜ).ConnectedComponent,
    ∀ A : Finset ↥(S : Set V)ᶜ,
      (∀ x ∈ A, (G.induce (S : Set V)ᶜ).connectedComponentMk x = C) →
      (A.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3

/-! ### 3. BFS Layering and the Main `8 √n` Planar Balanced Separator Theorem -/

/-- **Lipton–Tarjan Balanced Separator Theorem**: every finite topologically planar simple graph
`G` on `n` vertices has a `2/3`-balanced vertex separator of size at most `8 √n`. -/
theorem exists_planar_balancedSeparator {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hplan : G.IsTopologicallyPlanar) :
    ∃ S : Finset V, IsBalancedSeparator G S ∧
      (S.card : ℝ) ≤ 8 * Real.sqrt (Fintype.card V : ℝ) := by
  classical
  let n := Fintype.card V
  by_cases hn64 : n ≤ 64
  · -- Small graph (`n ≤ 64`): `S = Finset.univ` has `n ≤ 8 √n`!
    refine ⟨Finset.univ, fun C A _ => ?_, ?_⟩
    · have hempty : A = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro _; exact x.2 (Finset.mem_univ x.1)
      rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
    · rw [Finset.card_univ]
      have hnR : (n : ℝ) ≤ 64 := by exact_mod_cast hn64
      have hsq : (n : ℝ) ^ 2 ≤ (8 * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
  · -- Large graph (`n ≥ 65`): check if any component of `G` exceeds `2 n / 3`
    have hn65 : 65 ≤ n := by omega
    by_cases hheavy : ∃ C : G.ConnectedComponent,
        2 * (n : ℝ) / 3 < ((Finset.univ.filter fun v : V => G.connectedComponentMk v = C).card : ℝ)
    · obtain ⟨C₀, hC₀⟩ := hheavy
      have hW : G.IsWagnerPlanar := isWagnerPlanar_of_isTopologicallyPlanar hplan
      let V₀ : Finset V := Finset.univ.filter fun v : V => G.connectedComponentMk v = C₀
      have hcardV₀ : Fintype.card ↥(V₀ : Set V) = V₀.card := by
        rw [Fintype.card_subtype]; simp
      have hV₀_gt : 2 * (n : ℝ) / 3 < (V₀.card : ℝ) := hC₀
      have hV₀_card_ge : 44 ≤ V₀.card := by
        have : (43 : ℝ) < (V₀.card : ℝ) := by
          have : (65 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn65
          linarith
        exact_mod_cast (by linarith : (43 : ℝ) < (V₀.card : ℝ))
      let G₀ : SimpleGraph ↥(V₀ : Set V) := G.induce (V₀ : Set V)
      have hG₀_conn : G₀.Connected := by
        obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < V₀.card)
        let : Nonempty ↥(V₀ : Set V) := ⟨⟨v₀, hv₀⟩⟩
        refine SimpleGraph.Connected.mk fun x y => ?_
        have hreach : G.Reachable x.1 y.1 :=
          SimpleGraph.ConnectedComponent.exact
            ((Finset.mem_filter.mp x.2).2.trans (Finset.mem_filter.mp y.2).2.symm)
        obtain ⟨p⟩ := hreach
        have hp_in : ∀ z ∈ p.support, z ∈ (V₀ : Set V) := by
          intro z hz
          have hrz : G.Reachable x.1 z := (p.takeUntil z hz).reachable
          simp only [Finset.mem_coe, V₀, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (SimpleGraph.ConnectedComponent.eq.mpr hrz.symm).trans (Finset.mem_filter.mp x.2).2
        exact ⟨p.induce _ hp_in⟩
      obtain ⟨r₀⟩ := hG₀_conn.nonempty
      let lvl : ↥(V₀ : Set V) → ℕ := fun x => G₀.dist r₀ x
      let layer (j : ℕ) : Finset ↥(V₀ : Set V) := Finset.univ.filter fun x => lvl x = j
      let belowEq (j : ℕ) : Finset ↥(V₀ : Set V) := Finset.univ.filter fun x => lvl x ≤ j
      have hlvl_adj : ∀ x y : ↥(V₀ : Set V), G₀.Adj x y → lvl y ≤ lvl x + 1 := by
        intro x y hxy
        have := hG₀_conn.dist_triangle (u := r₀) (v := x) (w := y)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxy] at this; exact this
      -- Median layer `l₁`: smallest `j` with `2 * (belowEq j).card ≥ V₀.card`
      have hex_med : ∃ j : ℕ, V₀.card ≤ 2 * (belowEq j).card := by
        obtain ⟨xmax, _, hxmax⟩ := (Finset.univ : Finset ↥(V₀ : Set V)).exists_max_image lvl
          ⟨r₀, Finset.mem_univ _⟩
        refine ⟨lvl xmax, ?_⟩
        have hall : belowEq (lvl xmax) = Finset.univ := by
          ext x; simp [belowEq, hxmax x (Finset.mem_univ _)]
        rw [hall, Finset.card_univ, hcardV₀]; omega
      let l₁ := Nat.find hex_med
      have hl₁_ge : V₀.card ≤ 2 * (belowEq l₁).card := Nat.find_spec hex_med
      have hl₁_lt : ∀ j < l₁, 2 * (belowEq j).card < V₀.card :=
        fun j hj => Nat.lt_of_not_le (Nat.find_min hex_med hj)
      -- Layer width parameter `d := Nat.ceil (Real.sqrt n)` (`d ≥ 9`)
      let d : ℕ := Nat.ceil (Real.sqrt (n : ℝ))
      have hsqrtn_ge : (8 : ℝ) < Real.sqrt (n : ℝ) := by
        have h1 : (64 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 64 < n)
        rw [show (8 : ℝ) = Real.sqrt 64 by
          rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) h1
      have hd_ge : 9 ≤ d := by
        have : (8 : ℝ) < (d : ℝ) := lt_of_lt_of_le hsqrtn_ge (Nat.le_ceil _)
        exact_mod_cast (by linarith : (8 : ℝ) < (d : ℝ))
      have hd_le : (d : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
        have := Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ)); linarith
      have hd_ge_sqrt : Real.sqrt (n : ℝ) ≤ (d : ℝ) := Nat.le_ceil _
      -- Pigeonhole lemma: among `d` consecutive layers, some layer has size `≤ √n`
      have hex_light : ∀ a : ℕ,
          ∃ j ∈ Finset.Ico a (a + d), ((layer j).card : ℝ) ≤ Real.sqrt (n : ℝ) := by
        intro a
        have hne : (Finset.Ico a (a + d)).Nonempty :=
          Finset.nonempty_Ico.mpr (by omega)
        obtain ⟨j, hj, hmin⟩ :=
          (Finset.Ico a (a + d)).exists_min_image (fun i => (layer i).card) hne
        refine ⟨j, hj, ?_⟩
        have hdisj : ∀ i₁ ∈ Finset.Ico a (a + d), ∀ i₂ ∈ Finset.Ico a (a + d), i₁ ≠ i₂ →
            Disjoint (layer i₁) (layer i₂) := by
          intro i₁ _ i₂ _ hne'; rw [Finset.disjoint_left]; intro x h1 h2'
          simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2'
          exact hne' (h1.symm.trans h2')
        have hsum_le : ∑ i ∈ Finset.Ico a (a + d), (layer i).card ≤ n := by
          rw [← Finset.card_biUnion hdisj]
          calc ((Finset.Ico a (a + d)).biUnion layer).card
              ≤ (Finset.univ : Finset ↥(V₀ : Set V)).card := Finset.card_le_univ _
            _ = V₀.card := by rw [Finset.card_univ, hcardV₀]
            _ ≤ n := Finset.card_le_univ _
        have hmul : d * (layer j).card ≤ n := by
          calc d * (layer j).card
              = ∑ _i ∈ Finset.Ico a (a + d), (layer j).card := by simp
            _ ≤ ∑ i ∈ Finset.Ico a (a + d), (layer i).card :=
                Finset.sum_le_sum fun i hi => hmin i hi
            _ ≤ n := hsum_le
        have hmulR : (d : ℝ) * ((layer j).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmul
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg n)
        nlinarith
      obtain ⟨l₂, hl₂_mem, hl₂_card⟩ := hex_light (l₁ + 1)
      have hl₂_lo : l₁ + 1 ≤ l₂ := (Finset.mem_Ico.mp hl₂_mem).1
      have hl₂_hi : l₂ < l₁ + 1 + d := (Finset.mem_Ico.mp hl₂_mem).2
      -- Above-`l₂` vertices have cardinality `≤ V₀.card / 2 ≤ n / 2`
      have habove_le : ((Finset.univ.filter fun x : ↥(V₀ : Set V) => l₂ < lvl x).card : ℝ) ≤
          2 * (n : ℝ) / 3 := by
        have hsub : (Finset.univ.filter fun x : ↥(V₀ : Set V) => l₂ < lvl x) ⊆ (belowEq l₁)ᶜ := by
          intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [Finset.mem_compl, belowEq, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_compl, hcardV₀] at h1
        have hV₀_le : V₀.card ≤ n := Finset.card_le_univ _
        have h2' : 2 * (Finset.univ.filter fun x : ↥(V₀ : Set V) => l₂ < lvl x).card ≤ n := by omega
        have : (2 : ℝ) * ((Finset.univ.filter fun x : ↥(V₀ : Set V) => l₂ < lvl x).card : ℝ) ≤
            (n : ℝ) := by exact_mod_cast h2'
        linarith
      -- Split on whether `l₁ < d` or `d ≤ l₁`
      by_cases hl₁_small : l₁ < d
      · -- Case 1: `l₁ < d`. Only slice at `l₂`! Middle strip `Mset = {x | lvl x < l₂}` has
        -- radius `< l₂ ≤ 2 * d` from `r₀` directly!
        let S_lay : Finset V := (layer l₂).image Subtype.val
        let Mset : Finset ↥(V₀ : Set V) := Finset.univ.filter fun x => lvl x < l₂
        by_cases hM_le : (Mset.card : ℝ) ≤ 2 * (n : ℝ) / 3
        · -- `S_lay` alone is already balanced!
          refine ⟨S_lay, fun C A hA => ?_, ?_⟩
          · let comp : Finset ↥(S_lay : Set V)ᶜ :=
              Finset.univ.filter fun x => (G.induce (S_lay : Set V)ᶜ).connectedComponentMk x = C
            have hA_le : (A.card : ℝ) ≤ (comp.card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card fun x hx =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA x hx⟩)
            refine hA_le.trans ?_
            by_cases hemp : comp = ∅
            · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
            · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
              have hcomp_in : ∀ x ∈ comp, G.Reachable x.1 x₀.1 := fun x hx =>
                (SimpleGraph.ConnectedComponent.exact
                  ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm)).map
                  (SimpleGraph.Embedding.induce (S_lay : Set V)ᶜ).toHom
              by_cases hx0V : x₀.1 ∈ V₀
              · -- Every `x ∈ comp` lies in `V₀` and stays on one side of `layer l₂`!
                have hside : (∀ x ∈ comp, ∃ hx : x.1 ∈ V₀, lvl ⟨x.1, hx⟩ < l₂) ∨
                    (∀ x ∈ comp, ∃ hx : x.1 ∈ V₀, l₂ < lvl ⟨x.1, hx⟩) := by
                  have hstep : ∀ {a b : ↥(S_lay : Set V)ᶜ}, (G.induce (S_lay : Set V)ᶜ).Adj a b →
                      ∀ (ha : a.1 ∈ V₀) (hb : b.1 ∈ V₀),
                        (lvl ⟨a.1, ha⟩ < l₂ ↔ lvl ⟨b.1, hb⟩ < l₂) := by
                    intro a b hab ha hb
                    have hne_a : lvl ⟨a.1, ha⟩ ≠ l₂ := fun h =>
                      a.2 (Finset.mem_image.mpr ⟨⟨a.1, ha⟩, by simp [layer, h], rfl⟩)
                    have hne_b : lvl ⟨b.1, hb⟩ ≠ l₂ := fun h =>
                      b.2 (Finset.mem_image.mpr ⟨⟨b.1, hb⟩, by simp [layer, h], rfl⟩)
                    have h1 := hlvl_adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab
                    have h2' := hlvl_adj ⟨b.1, hb⟩ ⟨a.1, ha⟩ hab.symm
                    omega
                  have hx0_ne : lvl ⟨x₀.1, hx0V⟩ ≠ l₂ := fun h =>
                    x₀.2 (Finset.mem_image.mpr ⟨⟨x₀.1, hx0V⟩, by simp [layer, h], rfl⟩)
                  have hall_V₀ : ∀ x ∈ comp, x.1 ∈ V₀ := fun x hx => by
                    simp only [V₀, Finset.mem_filter, Finset.mem_univ, true_and] at hx0V ⊢
                    exact (SimpleGraph.ConnectedComponent.eq.mpr (hcomp_in x hx)).trans hx0V
                  have hall_iff : ∀ x (hx : x ∈ comp),
                      lvl ⟨x.1, hall_V₀ x hx⟩ < l₂ ↔ lvl ⟨x₀.1, hx0V⟩ < l₂ := by
                    intro x hx
                    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact
                      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm)
                    have hwalk : ∀ {a b : ↥(S_lay : Set V)ᶜ}
                        (w' : (G.induce (S_lay : Set V)ᶜ).Walk a b)
                        (ha : a.1 ∈ V₀) (hb : b.1 ∈ V₀),
                        lvl ⟨a.1, ha⟩ < l₂ ↔ lvl ⟨b.1, hb⟩ < l₂ := by
                      intro a b w'
                      induction w' with
                      | nil => intro _ _; exact Iff.rfl
                      | @cons r s t hrs q ih =>
                        intro hr ht
                        have hs : s.1 ∈ V₀ := by
                          simp only [V₀, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
                          exact (SimpleGraph.ConnectedComponent.eq.mpr
                            (SimpleGraph.Adj.reachable (show G.Adj r.1 s.1 from hrs)).symm).trans hr
                        exact (hstep hrs hr hs).trans (ih hs ht)
                    exact hwalk p (hall_V₀ x hx) hx0V
                  rcases lt_or_gt_of_ne hx0_ne with hlt | hgt
                  · left; exact fun x hx => ⟨hall_V₀ x hx, (hall_iff x hx).mpr hlt⟩
                  · right; refine fun x hx => ⟨hall_V₀ x hx, ?_⟩
                    have hne : lvl ⟨x.1, hall_V₀ x hx⟩ ≠ l₂ := fun h =>
                      x.2 (Finset.mem_image.mpr ⟨⟨x.1, hall_V₀ x hx⟩, by simp [layer, h], rfl⟩)
                    have hnotlt : ¬ lvl ⟨x.1, hall_V₀ x hx⟩ < l₂ := fun h =>
                      by have := (hall_iff x hx).mp h; omega
                    omega
                rcases hside with hlt | hgt
                · have hle : comp.card ≤ Mset.card := by
                    have hsub : comp.image Subtype.val ⊆ Mset.image Subtype.val := by
                      intro v hv; rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
                      obtain ⟨hxV, hxlt⟩ := hlt x hx
                      exact Finset.mem_image.mpr ⟨⟨x.1, hxV⟩, by simp [Mset, hxlt], rfl⟩
                    have hc1 := Finset.card_image_of_injective comp Subtype.val_injective
                    have hc2 := Finset.card_image_of_injective Mset Subtype.val_injective
                    rw [← hc1, ← hc2]; exact Finset.card_le_card hsub
                  exact (Nat.cast_le.mpr hle).trans hM_le
                · have hle : comp.card ≤
                      (Finset.univ.filter fun x : ↥(V₀ : Set V) => l₂ < lvl x).card := by
                    have hsub : comp.image Subtype.val ⊆
                        (Finset.univ.filter fun x : ↥(V₀ : Set V) =>
                          l₂ < lvl x).image Subtype.val := by
                      intro v hv; rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
                      obtain ⟨hxV, hxgt⟩ := hgt x hx
                      exact Finset.mem_image.mpr ⟨⟨x.1, hxV⟩, by simp [hxgt], rfl⟩
                    rw [← Finset.card_image_of_injective comp Subtype.val_injective,
                      ← Finset.card_image_of_injective _ Subtype.val_injective]
                    exact Finset.card_le_card hsub
                  exact (Nat.cast_le.mpr hle).trans habove_le
              · -- `x₀.1 ∉ V₀`, so `comp ⊆ V₀ᶜ`, which has size `< n / 3 ≤ 2 n / 3`!
                have hsub : comp.image Subtype.val ⊆ V₀ᶜ := by
                  intro v hv; rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
                  simp only [Finset.mem_compl, V₀, Finset.mem_filter, Finset.mem_univ, true_and]
                    at hx0V ⊢
                  intro h; exact hx0V ((SimpleGraph.ConnectedComponent.eq.mpr
                    (hcomp_in x hx).symm).trans h)
                have hle : comp.card ≤ V₀ᶜ.card := by
                  rw [← Finset.card_image_of_injective comp Subtype.val_injective]
                  exact Finset.card_le_card hsub
                rw [Finset.card_compl] at hle
                have : (comp.card : ℝ) ≤ (n : ℝ) - (V₀.card : ℝ) := by
                  have hV₀_le : V₀.card ≤ n := Finset.card_le_univ _
                  exact_mod_cast hle
                linarith
          · have h1 : S_lay.card = (layer l₂).card :=
              Finset.card_image_of_injective _ Subtype.val_injective
            rw [h1]; linarith
        · -- `Mset.card > 2 n / 3 ≥ 44 ≥ 4`: apply `exists_weighted_separator_of_radius`!
          push Not at hM_le
          have hM4 : 4 ≤ Mset.card := by
            have : (43 : ℝ) < (Mset.card : ℝ) := by
              have : (65 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn65
              linarith
            exact_mod_cast (by linarith : (4 : ℝ) ≤ (Mset.card : ℝ))
          let G₁ : SimpleGraph ↥(Mset : Set ↥(V₀ : Set V)) := G₀.induce (Mset : Set ↥(V₀ : Set V))
          have hG₁_minor : SimpleGraph.IsMinor G₁ G :=
            (SimpleGraph.isMinor_induce G₀ (Mset : Set ↥(V₀ : Set V))).trans
              (SimpleGraph.isMinor_induce G (V₀ : Set V))
          have hG₁_W : G₁.IsWagnerPlanar := hW.of_isMinor hG₁_minor
          have hr₀_M : r₀ ∈ Mset := by simp [Mset, lvl]; omega
          have hG₁_rad : ∀ x : ↥(Mset : Set ↥(V₀ : Set V)),
              G₁.Reachable ⟨r₀, hr₀_M⟩ x ∧ G₁.dist ⟨r₀, hr₀_M⟩ x ≤ 2 * d := by
            intro x
            obtain ⟨p, hp⟩ := hG₀_conn.exists_walk_length_eq_dist r₀ x.1
            have hp_M : ∀ z ∈ p.support, z ∈ (Mset : Set ↥(V₀ : Set V)) := by
              intro z hz
              have hle : lvl z ≤ (p.takeUntil z hz).length := SimpleGraph.dist_le _
              have hle2 := SimpleGraph.Walk.length_takeUntil_le_length p hz
              have hxlt : lvl x.1 < l₂ := (Finset.mem_filter.mp x.2).2
              simp only [Finset.mem_coe, Mset, Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [lvl] at hle hxlt ⊢
              omega
            let p₁ : G₁.Walk ⟨r₀, hr₀_M⟩ x := p.induce _ hp_M
            refine ⟨⟨p₁⟩, (SimpleGraph.dist_le p₁).trans ?_⟩
            have hxlt : lvl x.1 < l₂ := (Finset.mem_filter.mp x.2).2
            dsimp only [lvl] at hxlt
            rw [SimpleGraph.Walk.length_induce]; omega
          have hcardM : Fintype.card ↥(Mset : Set ↥(V₀ : Set V)) = Mset.card := by
            rw [Fintype.card_subtype]; congr 1; ext x; simp
          obtain ⟨S₁, hS₁_card, hS₁_bal⟩ := exists_weighted_separator_of_radius G₁ hG₁_W
            (by rw [hcardM]; exact hM4) ⟨r₀, hr₀_M⟩ (2 * d)
            hG₁_rad (fun _ => 1) (fun _ => zero_le_one)
          let S : Finset V := S_lay ∪ S₁.image (fun x => x.1.1)
          refine ⟨S, fun C A hA => ?_, ?_⟩
          · let comp : Finset ↥(S : Set V)ᶜ :=
              Finset.univ.filter fun x => (G.induce (S : Set V)ᶜ).connectedComponentMk x = C
            have hA_le : (A.card : ℝ) ≤ (comp.card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card fun x hx =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA x hx⟩)
            refine hA_le.trans ?_
            by_cases hemp : comp = ∅
            · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
            · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
              have hcomp_in : ∀ x ∈ comp, G.Reachable x.1 x₀.1 := fun x hx =>
                (SimpleGraph.ConnectedComponent.exact
                  ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm)).map
                  (SimpleGraph.Embedding.induce (S : Set V)ᶜ).toHom
              by_cases hx0V : x₀.1 ∈ V₀
              · have hall_V₀ : ∀ x ∈ comp, x.1 ∈ V₀ := fun x hx => by
                  simp only [V₀, Finset.mem_filter, Finset.mem_univ, true_and] at hx0V ⊢
                  exact (SimpleGraph.ConnectedComponent.eq.mpr (hcomp_in x hx)).trans hx0V
                have hstep : ∀ {a b : ↥(S : Set V)ᶜ}, (G.induce (S : Set V)ᶜ).Adj a b →
                    ∀ (ha : a.1 ∈ V₀) (hb : b.1 ∈ V₀),
                      (lvl ⟨a.1, ha⟩ < l₂ ↔ lvl ⟨b.1, hb⟩ < l₂) := by
                  intro a b hab ha hb
                  have hne_a : lvl ⟨a.1, ha⟩ ≠ l₂ := fun h =>
                    a.2 (Finset.mem_union_left _ (Finset.mem_image.mpr
                      ⟨⟨a.1, ha⟩, by simp [layer, h], rfl⟩))
                  have hne_b : lvl ⟨b.1, hb⟩ ≠ l₂ := fun h =>
                    b.2 (Finset.mem_union_left _ (Finset.mem_image.mpr
                      ⟨⟨b.1, hb⟩, by simp [layer, h], rfl⟩))
                  have h1 := hlvl_adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab
                  have h2' := hlvl_adj ⟨b.1, hb⟩ ⟨a.1, ha⟩ hab.symm
                  omega
                have hall_iff : ∀ x (hx : x ∈ comp),
                    lvl ⟨x.1, hall_V₀ x hx⟩ < l₂ ↔ lvl ⟨x₀.1, hx0V⟩ < l₂ := by
                  intro x hx
                  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact
                    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm)
                  have hwalk : ∀ {a b : ↥(S : Set V)ᶜ} (w' : (G.induce (S : Set V)ᶜ).Walk a b)
                      (ha : a.1 ∈ V₀) (hb : b.1 ∈ V₀),
                      lvl ⟨a.1, ha⟩ < l₂ ↔ lvl ⟨b.1, hb⟩ < l₂ := by
                    intro a b w'
                    induction w' with
                    | nil => intro _ _; exact Iff.rfl
                    | @cons r s t hrs q ih =>
                      intro hr ht
                      have hs : s.1 ∈ V₀ := by
                        simp only [V₀, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
                        exact (SimpleGraph.ConnectedComponent.eq.mpr
                          (SimpleGraph.Adj.reachable (show G.Adj r.1 s.1 from hrs)).symm).trans hr
                      exact (hstep hrs hr hs).trans (ih hs ht)
                  exact hwalk p (hall_V₀ x hx) hx0V
                have hx0_ne : lvl ⟨x₀.1, hx0V⟩ ≠ l₂ := fun h =>
                  x₀.2 (Finset.mem_union_left _ (Finset.mem_image.mpr
                    ⟨⟨x₀.1, hx0V⟩, by simp [layer, h], rfl⟩))
                rcases lt_or_gt_of_ne hx0_ne with hx0_lt | hx0_gt
                · -- Inside `Mset`: embeds into a component of `G₁.induce S₁ᶜ`!
                  have hx0M : (⟨x₀.1, hx0V⟩ : ↥(V₀ : Set V)) ∈ Mset := by simp [Mset, hx0_lt]
                  have hx0nS₁ : (⟨⟨x₀.1, hx0V⟩, hx0M⟩ : ↥(Mset : Set ↥(V₀ : Set V))) ∉ S₁ :=
                    fun h => x₀.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩))
                  let S₁c : Set ↥(Mset : Set ↥(V₀ : Set V)) := (S₁ : Set _)ᶜ
                  let C₁ := (G₁.induce S₁c).connectedComponentMk ⟨⟨⟨x₀.1, hx0V⟩, hx0M⟩, hx0nS₁⟩
                  have hcard_le : comp.card ≤ (Finset.univ.filter fun y : ↥S₁c =>
                      (G₁.induce S₁c).connectedComponentMk y = C₁).card := by
                    refine Finset.card_le_card_of_injOn
                      (fun x => if hx : x ∈ comp then
                        ⟨⟨⟨x.1, hall_V₀ x hx⟩, by simp [Mset, (hall_iff x hx).mpr hx0_lt]⟩,
                          fun h => x.2 (Finset.mem_union_right _
                            (Finset.mem_image.mpr ⟨_, h, rfl⟩))⟩
                        else ⟨⟨⟨x₀.1, hx0V⟩, hx0M⟩, hx0nS₁⟩) ?_ ?_
                    · intro x hx
                      have hx' : x ∈ comp := Finset.mem_coe.mp hx
                      simp only [hx', ↓reduceDIte, Finset.mem_coe, Finset.mem_filter,
                        Finset.mem_univ, true_and]
                      apply SimpleGraph.ConnectedComponent.eq.mpr
                      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact
                        ((Finset.mem_filter.mp hx').2.trans (Finset.mem_filter.mp hx₀).2.symm)
                      have hlift : ∀ {a b : ↥(S : Set V)ᶜ}
                          (w' : (G.induce (S : Set V)ᶜ).Walk a b)
                          (haV : a.1 ∈ V₀) (hbV : b.1 ∈ V₀)
                          (haM : ⟨a.1, haV⟩ ∈ Mset) (hbM : ⟨b.1, hbV⟩ ∈ Mset)
                          (haS : ⟨⟨a.1, haV⟩, haM⟩ ∉ S₁) (hbS : ⟨⟨b.1, hbV⟩, hbM⟩ ∉ S₁),
                          (G₁.induce S₁c).Reachable
                            ⟨⟨⟨a.1, haV⟩, haM⟩, haS⟩ ⟨⟨⟨b.1, hbV⟩, hbM⟩, hbS⟩ := by
                        intro a b w'
                        induction w' with
                        | nil => intro _ _ _ _ _ _; exact SimpleGraph.Reachable.refl _
                        | @cons r s t hrs q ih =>
                          intro hrV htV hrM htM hrS htS
                          have hsV : s.1 ∈ V₀ := by
                            simp only [V₀, Finset.mem_filter, Finset.mem_univ, true_and] at hrV ⊢
                            exact (SimpleGraph.ConnectedComponent.eq.mpr
                              (SimpleGraph.Adj.reachable
                                (show G.Adj r.1 s.1 from hrs)).symm).trans hrV
                          have hsM : ⟨s.1, hsV⟩ ∈ Mset := by
                            simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hrM ⊢
                            exact (hstep hrs hrV hsV).mp hrM
                          have hsS : ⟨⟨s.1, hsV⟩, hsM⟩ ∉ S₁ := fun h =>
                            s.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩))
                          have hadj1 : (G₁.induce S₁c).Adj
                              ⟨⟨⟨r.1, hrV⟩, hrM⟩, hrS⟩ ⟨⟨⟨s.1, hsV⟩, hsM⟩, hsS⟩ := hrs
                          exact (SimpleGraph.Adj.reachable hadj1).trans
                            (ih hsV htV hsM htM hsS htS)
                      exact hlift p (hall_V₀ x hx') hx0V _ hx0M _ hx0nS₁
                    · intro x₁ hx₁ x₂ hx₂ heq
                      simp only [Finset.mem_coe.mp hx₁, Finset.mem_coe.mp hx₂, ↓reduceDIte] at heq
                      exact Subtype.ext (congrArg (fun y => y.1.1.1) heq)
                  have hbal := hS₁_bal C₁
                    (Finset.univ.filter fun y : ↥S₁c =>
                      (G₁.induce S₁c).connectedComponentMk y = C₁)
                    (fun _ hy => (Finset.mem_filter.mp hy).2)
                  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
                    hcardM] at hbal
                  have hM_le_n : (Mset.card : ℝ) ≤ (n : ℝ) := by
                    have h1 : Mset.card ≤ V₀.card :=
                      (Finset.card_le_univ _).trans_eq (by simp)
                    have h2' : V₀.card ≤ n := Finset.card_le_univ _
                    exact_mod_cast h1.trans h2'
                  have : (comp.card : ℝ) ≤ ((Finset.univ.filter fun y : ↥S₁c =>
                      (G₁.induce S₁c).connectedComponentMk y = C₁).card : ℝ) :=
                    Nat.cast_le.mpr hcard_le
                  linarith
                · -- Above `l₂`: size `≤ 2 n / 3`
                  have hle : comp.card ≤
                      (Finset.univ.filter fun x : ↥(V₀ : Set V) => l₂ < lvl x).card := by
                    have hsub : comp.image Subtype.val ⊆
                        (Finset.univ.filter fun x : ↥(V₀ : Set V) =>
                          l₂ < lvl x).image Subtype.val := by
                      intro v hv; rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
                      have hne : lvl ⟨x.1, hall_V₀ x hx⟩ ≠ l₂ := fun h =>
                        x.2 (Finset.mem_union_left _
                          (Finset.mem_image.mpr ⟨⟨x.1, hall_V₀ x hx⟩, by simp [layer, h], rfl⟩))
                      have hnotlt : ¬ lvl ⟨x.1, hall_V₀ x hx⟩ < l₂ := fun h => by
                        have := (hall_iff x hx).mp h; omega
                      exact Finset.mem_image.mpr ⟨⟨x.1, hall_V₀ x hx⟩, by simp; omega, rfl⟩
                    rw [← Finset.card_image_of_injective comp Subtype.val_injective,
                      ← Finset.card_image_of_injective _ Subtype.val_injective]
                    exact Finset.card_le_card hsub
                  exact (Nat.cast_le.mpr hle).trans habove_le
              · -- Outside `V₀`: size `< n / 3 ≤ 2 n / 3`
                have hsub : comp.image Subtype.val ⊆ V₀ᶜ := by
                  intro v hv; rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
                  simp only [Finset.mem_compl, V₀, Finset.mem_filter, Finset.mem_univ, true_and]
                    at hx0V ⊢
                  intro h; exact hx0V ((SimpleGraph.ConnectedComponent.eq.mpr
                    (hcomp_in x hx).symm).trans h)
                have hle : comp.card ≤ V₀ᶜ.card := by
                  rw [← Finset.card_image_of_injective comp Subtype.val_injective]
                  exact Finset.card_le_card hsub
                rw [Finset.card_compl] at hle
                have hV₀_le : V₀.card ≤ n := Finset.card_le_univ _
                have : (comp.card : ℝ) ≤ (n : ℝ) - (V₀.card : ℝ) := by exact_mod_cast hle
                linarith
          · have hcard : S.card ≤ (layer l₂).card + S₁.card := by
              calc S.card
                  ≤ S_lay.card + (S₁.image (fun x => x.1.1)).card := Finset.card_union_le _ _
                _ ≤ (layer l₂).card + S₁.card := by
                    rw [Finset.card_image_of_injective _ Subtype.val_injective]
                    gcongr; exact Finset.card_image_le
            have hcardR : (S.card : ℝ) ≤ ((layer l₂).card : ℝ) + (S₁.card : ℝ) := by
              exact_mod_cast hcard
            have hS₁R : (S₁.card : ℝ) ≤ 4 * (d : ℝ) + 2 := by
              exact_mod_cast (by omega : S₁.card ≤ 4 * d + 2)
            linarith
      · -- Case 2: `d ≤ l₁`. Slice at BOTH `l₀ ∈ [l₁ - d + 1, l₁]` and `l₂ ∈ [l₁ + 1, l₁ + d]`!
        push Not at hl₁_small
        obtain ⟨l₀, hl₀_mem, hl₀_card⟩ := hex_light (l₁ - d + 1)
        have hl₀_lo : l₁ - d + 1 ≤ l₀ := (Finset.mem_Ico.mp hl₀_mem).1
        have hl₀_hi : l₀ ≤ l₁ := by have := (Finset.mem_Ico.mp hl₀_mem).2; omega
        have hbelow_le : ((Finset.univ.filter fun x : ↥(V₀ : Set V) => lvl x < l₀).card : ℝ) ≤
            2 * (n : ℝ) / 3 := by
          by_cases hl0z : l₀ = 0
          · have hempty : (Finset.univ.filter fun x : ↥(V₀ : Set V) => lvl x < l₀) = ∅ := by
              ext x; simp [hl0z]
            rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
          · have hsub : (Finset.univ.filter fun x : ↥(V₀ : Set V) => lvl x < l₀) ⊆
                belowEq (l₀ - 1) := by
              intro x hx; simp only [belowEq, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              omega
            have h1 := Finset.card_le_card hsub
            have h2' := hl₁_lt (l₀ - 1) (by omega)
            have hV₀_le : V₀.card ≤ n := Finset.card_le_univ _
            have h2n : 2 * (Finset.univ.filter fun x : ↥(V₀ : Set V) => lvl x < l₀).card ≤ n := by
              omega
            have : (2 : ℝ) * ((Finset.univ.filter fun x : ↥(V₀ : Set V) => lvl x < l₀).card : ℝ) ≤
                (n : ℝ) := by exact_mod_cast h2n
            linarith
        let S_lay : Finset V := (layer l₀ ∪ layer l₂).image Subtype.val
        let Mset : Finset ↥(V₀ : Set V) := Finset.univ.filter fun x => l₀ < lvl x ∧ lvl x < l₂
        let B_below : Finset ↥(V₀ : Set V) := belowEq l₀
        have hSlay_card : (S_lay.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
          have h1 : S_lay.card ≤ (layer l₀).card + (layer l₂).card := by
            rw [Finset.card_image_of_injective _ Subtype.val_injective]
            exact Finset.card_union_le _ _
          have h2' : (S_lay.card : ℝ) ≤ ((layer l₀).card : ℝ) + ((layer l₂).card : ℝ) := by
            exact_mod_cast h1
          linarith
        by_cases hM_le : (Mset.card : ℝ) ≤ 2 * (n : ℝ) / 3
        · -- `S_lay` alone is already balanced!
          refine ⟨S_lay, fun C A hA => ?_, by linarith⟩
          let comp : Finset ↥(S_lay : Set V)ᶜ :=
            Finset.univ.filter fun x => (G.induce (S_lay : Set V)ᶜ).connectedComponentMk x = C
          have hA_le : (A.card : ℝ) ≤ (comp.card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card fun x hx =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA x hx⟩)
          refine hA_le.trans ?_
          by_cases hemp : comp = ∅
          · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
          · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
            have hcomp_in : ∀ x ∈ comp, G.Reachable x.1 x₀.1 := fun x hx =>
              (SimpleGraph.ConnectedComponent.exact
                ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm)).map
                (SimpleGraph.Embedding.induce (S_lay : Set V)ᶜ).toHom
            by_cases hx0V : x₀.1 ∈ V₀
            · have hall_V₀ : ∀ x ∈ comp, x.1 ∈ V₀ := fun x hx => by
                simp only [V₀, Finset.mem_filter, Finset.mem_univ, true_and] at hx0V ⊢
                exact (SimpleGraph.ConnectedComponent.eq.mpr (hcomp_in x hx)).trans hx0V
              have hstep_strip : ∀ {a b : ↥(S_lay : Set V)ᶜ},
                  (G.induce (S_lay : Set V)ᶜ).Adj a b →
                  ∀ (ha : a.1 ∈ V₀) (hb : b.1 ∈ V₀),
                    (lvl ⟨a.1, ha⟩ < l₀ ↔ lvl ⟨b.1, hb⟩ < l₀) ∧
                    (lvl ⟨a.1, ha⟩ < l₂ ↔ lvl ⟨b.1, hb⟩ < l₂) := by
                intro a b hab ha hb
                have hne_a0 : lvl ⟨a.1, ha⟩ ≠ l₀ := fun h => a.2 (Finset.mem_image.mpr
                  ⟨⟨a.1, ha⟩, Finset.mem_union_left _ (by simp [layer, h]), rfl⟩)
                have hne_b0 : lvl ⟨b.1, hb⟩ ≠ l₀ := fun h => b.2 (Finset.mem_image.mpr
                  ⟨⟨b.1, hb⟩, Finset.mem_union_left _ (by simp [layer, h]), rfl⟩)
                have hne_a2 : lvl ⟨a.1, ha⟩ ≠ l₂ := fun h => a.2 (Finset.mem_image.mpr
                  ⟨⟨a.1, ha⟩, Finset.mem_union_right _ (by simp [layer, h]), rfl⟩)
                have hne_b2 : lvl ⟨b.1, hb⟩ ≠ l₂ := fun h => b.2 (Finset.mem_image.mpr
                  ⟨⟨b.1, hb⟩, Finset.mem_union_right _ (by simp [layer, h]), rfl⟩)
                have h1 := hlvl_adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab
                have h2' := hlvl_adj ⟨b.1, hb⟩ ⟨a.1, ha⟩ hab.symm
                constructor <;> omega
              have hall_strip : ∀ x (hx : x ∈ comp),
                  (lvl ⟨x.1, hall_V₀ x hx⟩ < l₀ ↔ lvl ⟨x₀.1, hx0V⟩ < l₀) ∧
                  (lvl ⟨x.1, hall_V₀ x hx⟩ < l₂ ↔ lvl ⟨x₀.1, hx0V⟩ < l₂) := by
                intro x hx
                obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact
                  ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm)
                have hwalk : ∀ {a b : ↥(S_lay : Set V)ᶜ} (w' : (G.induce (S_lay : Set V)ᶜ).Walk a b)
                    (ha : a.1 ∈ V₀) (hb : b.1 ∈ V₀),
                    (lvl ⟨a.1, ha⟩ < l₀ ↔ lvl ⟨b.1, hb⟩ < l₀) ∧
                    (lvl ⟨a.1, ha⟩ < l₂ ↔ lvl ⟨b.1, hb⟩ < l₂) := by
                  intro a b w'
                  induction w' with
                  | nil => intro _ _; exact ⟨Iff.rfl, Iff.rfl⟩
                  | @cons r s t hrs q ih =>
                    intro hr ht
                    have hs : s.1 ∈ V₀ := by
                      simp only [V₀, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
                      exact (SimpleGraph.ConnectedComponent.eq.mpr
                        (SimpleGraph.Adj.reachable (show G.Adj r.1 s.1 from hrs)).symm).trans hr
                    exact ⟨(hstep_strip hrs hr hs).1.trans (ih hs ht).1,
                      (hstep_strip hrs hr hs).2.trans (ih hs ht).2⟩
                exact hwalk p (hall_V₀ x hx) hx0V
              have hx0_ne0 : lvl ⟨x₀.1, hx0V⟩ ≠ l₀ := fun h => x₀.2 (Finset.mem_image.mpr
                ⟨⟨x₀.1, hx0V⟩, Finset.mem_union_left _ (by simp [layer, h]), rfl⟩)
              have hx0_ne2 : lvl ⟨x₀.1, hx0V⟩ ≠ l₂ := fun h => x₀.2 (Finset.mem_image.mpr
                ⟨⟨x₀.1, hx0V⟩, Finset.mem_union_right _ (by simp [layer, h]), rfl⟩)
              by_cases hlt0 : lvl ⟨x₀.1, hx0V⟩ < l₀
              · have hle : comp.card ≤
                    (Finset.univ.filter fun x : ↥(V₀ : Set V) => lvl x < l₀).card := by
                  have hsub : comp.image Subtype.val ⊆
                      (Finset.univ.filter fun x : ↥(V₀ : Set V) =>
                        lvl x < l₀).image Subtype.val := by
                    intro v hv; rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
                    exact Finset.mem_image.mpr
                      ⟨⟨x.1, hall_V₀ x hx⟩, by simp [(hall_strip x hx).1.mpr hlt0], rfl⟩
                  rw [← Finset.card_image_of_injective comp Subtype.val_injective,
                    ← Finset.card_image_of_injective _ Subtype.val_injective]
                  exact Finset.card_le_card hsub
                exact (Nat.cast_le.mpr hle).trans hbelow_le
              · by_cases hlt2 : lvl ⟨x₀.1, hx0V⟩ < l₂
                · have hle : comp.card ≤ Mset.card := by
                    have hsub : comp.image Subtype.val ⊆ Mset.image Subtype.val := by
                      intro v hv; rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
                      have hxne0 : lvl ⟨x.1, hall_V₀ x hx⟩ ≠ l₀ := fun h =>
                        x.2 (Finset.mem_image.mpr
                        ⟨⟨x.1, hall_V₀ x hx⟩, Finset.mem_union_left _ (by simp [layer, h]), rfl⟩)
                      have h1 := (hall_strip x hx).1
                      have h2' := (hall_strip x hx).2.mpr hlt2
                      exact Finset.mem_image.mpr ⟨⟨x.1, hall_V₀ x hx⟩, by
                        simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
                    rw [← Finset.card_image_of_injective comp Subtype.val_injective,
                      ← Finset.card_image_of_injective Mset Subtype.val_injective]
                    exact Finset.card_le_card hsub
                  exact (Nat.cast_le.mpr hle).trans hM_le
                · have hle : comp.card ≤
                      (Finset.univ.filter fun x : ↥(V₀ : Set V) => l₂ < lvl x).card := by
                    have hsub : comp.image Subtype.val ⊆
                        (Finset.univ.filter fun x : ↥(V₀ : Set V) =>
                          l₂ < lvl x).image Subtype.val := by
                      intro v hv; rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
                      have hxne2 : lvl ⟨x.1, hall_V₀ x hx⟩ ≠ l₂ := fun h =>
                        x.2 (Finset.mem_image.mpr
                        ⟨⟨x.1, hall_V₀ x hx⟩, Finset.mem_union_right _ (by simp [layer, h]), rfl⟩)
                      have h2' := (hall_strip x hx).2
                      exact Finset.mem_image.mpr ⟨⟨x.1, hall_V₀ x hx⟩, by simp; omega, rfl⟩
                    rw [← Finset.card_image_of_injective comp Subtype.val_injective,
                      ← Finset.card_image_of_injective _ Subtype.val_injective]
                    exact Finset.card_le_card hsub
                  exact (Nat.cast_le.mpr hle).trans habove_le
            · have hsub : comp.image Subtype.val ⊆ V₀ᶜ := by
                intro v hv; rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
                simp only [Finset.mem_compl, V₀, Finset.mem_filter, Finset.mem_univ, true_and]
                  at hx0V ⊢
                intro h; exact hx0V ((SimpleGraph.ConnectedComponent.eq.mpr
                  (hcomp_in x hx).symm).trans h)
              have hle : comp.card ≤ V₀ᶜ.card := by
                rw [← Finset.card_image_of_injective comp Subtype.val_injective]
                exact Finset.card_le_card hsub
              rw [Finset.card_compl] at hle
              have hV₀_le : V₀.card ≤ n := Finset.card_le_univ _
              have : (comp.card : ℝ) ≤ (n : ℝ) - (V₀.card : ℝ) := by exact_mod_cast hle
              linarith
        · -- `Mset.card > 2 n / 3`: contract `B_below` into `none : Option Mset`!
          push Not at hM_le
          have hM4 : 4 ≤ Mset.card := by
            have : (43 : ℝ) < (Mset.card : ℝ) := by
              have : (65 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn65
              linarith
            exact_mod_cast (by linarith : (4 : ℝ) ≤ (Mset.card : ℝ))
          let V₁ := Option ↥(Mset : Set ↥(V₀ : Set V))
          let G₁ : SimpleGraph V₁ :=
            { Adj := fun a b => match a, b with
                | none, none => False
                | none, some y => ∃ u ∈ B_below, G₀.Adj u y.1
                | some x, none => ∃ u ∈ B_below, G₀.Adj x.1 u
                | some x, some y => G₀.Adj x.1 y.1
              symm := ⟨by
                rintro (_ | x) (_ | y) h
                · exact h
                · rcases h with ⟨u, hu, hadj⟩; exact ⟨u, hu, hadj.symm⟩
                · rcases h with ⟨u, hu, hadj⟩; exact ⟨u, hu, hadj.symm⟩
                · exact h.symm⟩
              loopless := ⟨fun a h => by
                cases a with
                | none => exact h
                | some x => exact G₀.loopless.irrefl x.1 h⟩ }
          -- `G₁` is a minor of `G` via `B none = B_below` and `B (some x) = {x}`
          have hG₁_minor : SimpleGraph.IsMinor G₁ G := by
            let Bmod : V₁ → Set V := fun a => match a with
              | none => (fun z : ↥(V₀ : Set V) => z.1) '' (B_below : Set ↥(V₀ : Set V))
              | some x => {x.1.1}
            refine (SimpleGraph.isMinor_iff _ _).mpr
              ⟨Bmod, (SimpleGraph.isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
            · rintro (_ | x)
              · exact ⟨r₀.1, r₀, by simp [B_below, belowEq, lvl], rfl⟩
              · exact ⟨x.1.1, rfl⟩
            · rintro (_ | x)
              · have hrB : r₀ ∈ B_below := by simp [B_below, belowEq, lvl]
                let : Nonempty (Bmod none) := ⟨⟨r₀.1, r₀, hrB, rfl⟩⟩
                refine SimpleGraph.Connected.mk fun a b => ?_
                have hto_r : ∀ z : Bmod none,
                    (G.induce (Bmod none)).Reachable ⟨r₀.1, r₀, hrB, rfl⟩ z := by
                  rintro ⟨v, z, hzB, rfl⟩
                  obtain ⟨p, hp⟩ := hG₀_conn.exists_walk_length_eq_dist r₀ z
                  have hp_B : ∀ u ∈ p.support, u.1 ∈ Bmod none := by
                    intro u hu
                    refine ⟨u, ?_, rfl⟩
                    have h1 : lvl u ≤ (p.takeUntil u hu).length := SimpleGraph.dist_le _
                    have h2' := SimpleGraph.Walk.length_takeUntil_le_length p hu
                    have hzle : lvl z ≤ l₀ := (Finset.mem_filter.mp hzB).2
                    simp only [Finset.mem_coe, B_below, belowEq, Finset.mem_filter, Finset.mem_univ,
                      true_and]
                    dsimp only [lvl] at h1 hzle ⊢
                    omega
                  let fG : G₀ →g G := ⟨Subtype.val, fun h => h⟩
                  exact ⟨(p.map fG).induce (Bmod none) (fun w hw => by
                    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
                    rcases hw with ⟨u, hu, rfl⟩; exact hp_B u hu)⟩
                exact (hto_r a).symm.trans (hto_r b)
              · let : Nonempty (Bmod (some x)) := ⟨⟨x.1.1, rfl⟩⟩
                refine SimpleGraph.Connected.mk fun a b => ?_
                have : a = b := Subtype.ext (a.2.trans b.2.symm)
                subst this; exact SimpleGraph.Reachable.refl _
            · rintro (_ | x) (_ | y) hne
              · exact (hne rfl).elim
              · rw [Set.disjoint_left]; rintro v ⟨u, huB, rfl⟩ hv
                rw [Set.mem_singleton_iff] at hv
                have hueq : u = y.1 := Subtype.ext hv
                have h1 : lvl u ≤ l₀ := (Finset.mem_filter.mp huB).2
                have h2' : l₀ < lvl y.1 := (Finset.mem_filter.mp y.2).2.1
                rw [hueq] at h1; omega
              · rw [Set.disjoint_left]; rintro v hv ⟨u, huB, rfl⟩
                rw [Set.mem_singleton_iff] at hv
                have hueq : u = x.1 := Subtype.ext hv
                have h1 : lvl u ≤ l₀ := (Finset.mem_filter.mp huB).2
                have h2' : l₀ < lvl x.1 := (Finset.mem_filter.mp x.2).2.1
                rw [hueq] at h1; omega
              · rw [Set.disjoint_singleton]
                intro h; exact hne (congrArg some (Subtype.ext (Subtype.ext h)))
            · rintro (_ | x) (_ | y) hadj
              · exact hadj.elim
              · obtain ⟨u, huB, hux⟩ := hadj
                exact ⟨u.1, ⟨u, huB, rfl⟩, y.1.1, rfl, hux⟩
              · obtain ⟨u, huB, hxu⟩ := hadj
                exact ⟨x.1.1, rfl, u.1, ⟨u, huB, rfl⟩, hxu⟩
              · exact ⟨x.1.1, rfl, y.1.1, rfl, hadj⟩
          have hG₁_W : G₁.IsWagnerPlanar := hW.of_isMinor hG₁_minor
          -- Radius of `G₁` from `none` is `≤ 2 * d`
          have hG₁_rad : ∀ a : V₁, G₁.Reachable none a ∧ G₁.dist none a ≤ 2 * d := by
            rintro (_ | x)
            · exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
            · obtain ⟨p, hp⟩ := hG₀_conn.exists_walk_length_eq_dist r₀ x.1
              have hx_lo : l₀ < lvl x.1 := (Finset.mem_filter.mp x.2).2.1
              have hx_hi : lvl x.1 < l₂ := (Finset.mem_filter.mp x.2).2.2
              -- from `x.1` by `1` at each step down to `l₀` (ZERO `exfalso` needed!!)!
              have hstep_down : ∀ (k : ℕ) (y : ↥(V₀ : Set V)) (hy : y ∈ Mset),
                  lvl y - l₀ = k → ∃ q : G₁.Walk none (some ⟨y, hy⟩), q.length ≤ k := by
                intro k
                induction k with
                | zero =>
                  intro y hy hk
                  have := (Finset.mem_filter.mp hy).2.1; omega
                | succ k ih =>
                  intro y hy hk
                  have hyr : y ≠ r₀ := fun h => by
                    have h1 := (Finset.mem_filter.mp hy).2.1
                    dsimp only [lvl] at h1
                    rw [h, SimpleGraph.dist_self] at h1; omega
                  obtain ⟨w, hw⟩ := hG₀_conn.exists_walk_length_eq_dist y r₀
                  cases w with
                  | nil => exact (hyr rfl).elim
                  | @cons _ z _ hyz q' =>
                    have hzlvl : lvl z + 1 = lvl y := by
                      have h1 : lvl z ≤ q'.length := by
                        dsimp only [lvl]; rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le q'
                      have h2' := hlvl_adj z y hyz.symm
                      rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm] at hw
                      dsimp only [lvl] at h1 h2' ⊢
                      omega
                    by_cases hzB : z ∈ B_below
                    · have hadj_ny : G₁.Adj none (some ⟨y, hy⟩) := ⟨z, hzB, hyz.symm⟩
                      exact ⟨.cons hadj_ny .nil, by simp⟩
                    · have hzM : z ∈ Mset := by
                        simp only [B_below, belowEq, Finset.mem_filter, Finset.mem_univ, true_and]
                          at hzB
                        have hylt := (Finset.mem_filter.mp hy).2.2
                        simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
                      obtain ⟨qz, hqz⟩ := ih z hzM (by omega)
                      have hadj_zy : G₁.Adj (some ⟨z, hzM⟩) (some ⟨y, hy⟩) := hyz.symm
                      exact ⟨qz.append (.cons hadj_zy .nil), by
                        rw [SimpleGraph.Walk.length_append]; simp; omega⟩
              obtain ⟨q, hq⟩ := hstep_down (lvl x.1 - l₀) x.1 x.2 rfl
              exact ⟨⟨q⟩, (SimpleGraph.dist_le q).trans (by omega)⟩
          let w₁ : V₁ → ℝ := fun a => match a with | none => 0 | some _ => 1
          have hw₁_nn : ∀ a, 0 ≤ w₁ a := by rintro (_ | x) <;> norm_num [w₁]
          have hw₁_sum : ∑ a : V₁, w₁ a = (Mset.card : ℝ) := by
            rw [Fintype.sum_option]; simp [w₁]
          have hcardM : Fintype.card ↥(Mset : Set ↥(V₀ : Set V)) = Mset.card := by
            rw [Fintype.card_subtype]; congr 1; ext x; simp
          obtain ⟨S₁, hS₁_card, hS₁_bal⟩ := exists_weighted_separator_of_radius G₁ hG₁_W
            (by rw [Fintype.card_option, hcardM]; omega)
            none (2 * d) hG₁_rad w₁ hw₁_nn
          let S₁_V : Finset V := S₁.biUnion fun a => match a with | none => ∅ | some x => {x.1.1}
          let S : Finset V := S_lay ∪ S₁_V
          refine ⟨S, fun C A hA => ?_, ?_⟩
          · let comp : Finset ↥(S : Set V)ᶜ :=
              Finset.univ.filter fun x => (G.induce (S : Set V)ᶜ).connectedComponentMk x = C
            have hA_le : (A.card : ℝ) ≤ (comp.card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card fun x hx =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA x hx⟩)
            refine hA_le.trans ?_
            by_cases hemp : comp = ∅
            · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
            · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
              have hcomp_in : ∀ x ∈ comp, G.Reachable x.1 x₀.1 := fun x hx =>
                (SimpleGraph.ConnectedComponent.exact
                  ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm)).map
                  (SimpleGraph.Embedding.induce (S : Set V)ᶜ).toHom
              by_cases hx0V : x₀.1 ∈ V₀
              · have hall_V₀ : ∀ x ∈ comp, x.1 ∈ V₀ := fun x hx => by
                  simp only [V₀, Finset.mem_filter, Finset.mem_univ, true_and] at hx0V ⊢
                  exact (SimpleGraph.ConnectedComponent.eq.mpr (hcomp_in x hx)).trans hx0V
                have hstep_strip : ∀ {a b : ↥(S : Set V)ᶜ},
                    (G.induce (S : Set V)ᶜ).Adj a b →
                    ∀ (ha : a.1 ∈ V₀) (hb : b.1 ∈ V₀),
                      (lvl ⟨a.1, ha⟩ < l₀ ↔ lvl ⟨b.1, hb⟩ < l₀) ∧
                      (lvl ⟨a.1, ha⟩ < l₂ ↔ lvl ⟨b.1, hb⟩ < l₂) := by
                  intro a b hab ha hb
                  have hne_a0 : lvl ⟨a.1, ha⟩ ≠ l₀ := fun h => a.2 (Finset.mem_union_left _
                    (Finset.mem_image.mpr
                      ⟨⟨a.1, ha⟩, Finset.mem_union_left _ (by simp [layer, h]), rfl⟩))
                  have hne_b0 : lvl ⟨b.1, hb⟩ ≠ l₀ := fun h => b.2 (Finset.mem_union_left _
                    (Finset.mem_image.mpr
                      ⟨⟨b.1, hb⟩, Finset.mem_union_left _ (by simp [layer, h]), rfl⟩))
                  have hne_a2 : lvl ⟨a.1, ha⟩ ≠ l₂ := fun h => a.2 (Finset.mem_union_left _
                    (Finset.mem_image.mpr
                      ⟨⟨a.1, ha⟩, Finset.mem_union_right _ (by simp [layer, h]), rfl⟩))
                  have hne_b2 : lvl ⟨b.1, hb⟩ ≠ l₂ := fun h => b.2 (Finset.mem_union_left _
                    (Finset.mem_image.mpr
                      ⟨⟨b.1, hb⟩, Finset.mem_union_right _ (by simp [layer, h]), rfl⟩))
                  have h1 := hlvl_adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab
                  have h2' := hlvl_adj ⟨b.1, hb⟩ ⟨a.1, ha⟩ hab.symm
                  constructor <;> omega
                have hall_strip : ∀ x (hx : x ∈ comp),
                    (lvl ⟨x.1, hall_V₀ x hx⟩ < l₀ ↔ lvl ⟨x₀.1, hx0V⟩ < l₀) ∧
                    (lvl ⟨x.1, hall_V₀ x hx⟩ < l₂ ↔ lvl ⟨x₀.1, hx0V⟩ < l₂) := by
                  intro x hx
                  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact
                    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm)
                  have hwalk : ∀ {a b : ↥(S : Set V)ᶜ} (w' : (G.induce (S : Set V)ᶜ).Walk a b)
                      (ha : a.1 ∈ V₀) (hb : b.1 ∈ V₀),
                      (lvl ⟨a.1, ha⟩ < l₀ ↔ lvl ⟨b.1, hb⟩ < l₀) ∧
                      (lvl ⟨a.1, ha⟩ < l₂ ↔ lvl ⟨b.1, hb⟩ < l₂) := by
                    intro a b w'
                    induction w' with
                    | nil => intro _ _; exact ⟨Iff.rfl, Iff.rfl⟩
                    | @cons r s t hrs q ih =>
                      intro hr ht
                      have hs : s.1 ∈ V₀ := by
                        simp only [V₀, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
                        exact (SimpleGraph.ConnectedComponent.eq.mpr
                          (SimpleGraph.Adj.reachable (show G.Adj r.1 s.1 from hrs)).symm).trans hr
                      exact ⟨(hstep_strip hrs hr hs).1.trans (ih hs ht).1,
                        (hstep_strip hrs hr hs).2.trans (ih hs ht).2⟩
                  exact hwalk p (hall_V₀ x hx) hx0V
                have hx0_ne0 : lvl ⟨x₀.1, hx0V⟩ ≠ l₀ := fun h => x₀.2 (Finset.mem_union_left _
                  (Finset.mem_image.mpr
                    ⟨⟨x₀.1, hx0V⟩, Finset.mem_union_left _ (by simp [layer, h]), rfl⟩))
                have hx0_ne2 : lvl ⟨x₀.1, hx0V⟩ ≠ l₂ := fun h => x₀.2 (Finset.mem_union_left _
                  (Finset.mem_image.mpr
                    ⟨⟨x₀.1, hx0V⟩, Finset.mem_union_right _ (by simp [layer, h]), rfl⟩))
                by_cases hlt0 : lvl ⟨x₀.1, hx0V⟩ < l₀
                · have hle : comp.card ≤
                      (Finset.univ.filter fun x : ↥(V₀ : Set V) => lvl x < l₀).card := by
                    have hsub : comp.image Subtype.val ⊆
                        (Finset.univ.filter fun x : ↥(V₀ : Set V) =>
                          lvl x < l₀).image Subtype.val := by
                      intro v hv; rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
                      exact Finset.mem_image.mpr
                        ⟨⟨x.1, hall_V₀ x hx⟩, by simp [(hall_strip x hx).1.mpr hlt0], rfl⟩
                    rw [← Finset.card_image_of_injective comp Subtype.val_injective,
                      ← Finset.card_image_of_injective _ Subtype.val_injective]
                    exact Finset.card_le_card hsub
                  exact (Nat.cast_le.mpr hle).trans hbelow_le
                · by_cases hlt2 : lvl ⟨x₀.1, hx0V⟩ < l₂
                  · -- Inside `Mset`: embeds into a component of `G₁.induce S₁ᶜ`!
                    have hx0M : (⟨x₀.1, hx0V⟩ : ↥(V₀ : Set V)) ∈ Mset := by
                      simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
                    have hx0nS₁ : (some ⟨⟨x₀.1, hx0V⟩, hx0M⟩ : V₁) ∉ S₁ := fun h =>
                      x₀.2 (Finset.mem_union_right _
                        (Finset.mem_biUnion.mpr ⟨some ⟨⟨x₀.1, hx0V⟩, hx0M⟩, h, by simp⟩))
                    let C₁ := (G₁.induce (S₁ : Set V₁)ᶜ).connectedComponentMk
                      ⟨some ⟨⟨x₀.1, hx0V⟩, hx0M⟩, hx0nS₁⟩
                    let C₁set : Finset ↥(S₁ : Set V₁)ᶜ := Finset.univ.filter fun y =>
                      (G₁.induce (S₁ : Set V₁)ᶜ).connectedComponentMk y = C₁
                    have hcard_le : (comp.card : ℝ) ≤ ∑ y ∈ C₁set, w₁ y.1 := by
                      let φ : ↥(S : Set V)ᶜ → ↥(S₁ : Set V₁)ᶜ := fun x =>
                        if hx : x ∈ comp then
                          have hxM : (⟨x.1, hall_V₀ x hx⟩ : ↥(V₀ : Set V)) ∈ Mset := by
                            have hxne0 : lvl ⟨x.1, hall_V₀ x hx⟩ ≠ l₀ := fun h =>
                              x.2 (Finset.mem_union_left _ (Finset.mem_image.mpr
                                ⟨⟨x.1, hall_V₀ x hx⟩, Finset.mem_union_left _
                                  (by simp [layer, h]), rfl⟩))
                            have h1 := (hall_strip x hx).1
                            have h2' := (hall_strip x hx).2.mpr hlt2
                            simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
                          ⟨some ⟨⟨x.1, hall_V₀ x hx⟩, hxM⟩, fun h =>
                            x.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                              ⟨some ⟨⟨x.1, hall_V₀ x hx⟩, hxM⟩, h, by simp⟩))⟩
                        else ⟨some ⟨⟨x₀.1, hx0V⟩, hx0M⟩, hx0nS₁⟩
                      have hφ_sub : comp.image φ ⊆ C₁set := by
                        intro y hy
                        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
                        simp only [C₁set, Finset.mem_filter, Finset.mem_univ, true_and, φ, hx,
                          ↓reduceDIte]
                        apply SimpleGraph.ConnectedComponent.eq.mpr
                        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact
                          ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm)
                        have hlift : ∀ {a b : ↥(S : Set V)ᶜ}
                            (w' : (G.induce (S : Set V)ᶜ).Walk a b)
                            (haV : a.1 ∈ V₀) (hbV : b.1 ∈ V₀)
                            (haM : ⟨a.1, haV⟩ ∈ Mset) (hbM : ⟨b.1, hbV⟩ ∈ Mset)
                            (haS : (some ⟨⟨a.1, haV⟩, haM⟩ : V₁) ∉ S₁)
                            (hbS : (some ⟨⟨b.1, hbV⟩, hbM⟩ : V₁) ∉ S₁),
                            (G₁.induce (S₁ : Set V₁)ᶜ).Reachable
                              ⟨some ⟨⟨a.1, haV⟩, haM⟩, haS⟩ ⟨some ⟨⟨b.1, hbV⟩, hbM⟩, hbS⟩ := by
                          intro a b w'
                          induction w' with
                          | nil => intro _ _ _ _ _ _; exact SimpleGraph.Reachable.refl _
                          | @cons r s t hrs q ih =>
                            intro hrV htV hrM htM hrS htS
                            have hsV : s.1 ∈ V₀ := by
                              simp only [V₀, Finset.mem_filter, Finset.mem_univ, true_and] at hrV ⊢
                              exact (SimpleGraph.ConnectedComponent.eq.mpr
                                (SimpleGraph.Adj.reachable
                                  (show G.Adj r.1 s.1 from hrs)).symm).trans hrV
                            have hsM : ⟨s.1, hsV⟩ ∈ Mset := by
                              have hsne0 : lvl ⟨s.1, hsV⟩ ≠ l₀ := fun h =>
                                s.2 (Finset.mem_union_left _ (Finset.mem_image.mpr
                                  ⟨⟨s.1, hsV⟩, Finset.mem_union_left _
                                    (by simp [layer, h]), rfl⟩))
                              have h1 := (hstep_strip hrs hrV hsV).1
                              have h2' := (hstep_strip hrs hrV hsV).2
                              simp only [Mset, Finset.mem_filter, Finset.mem_univ,
                                true_and] at hrM ⊢
                              omega
                            have hsS : (some ⟨⟨s.1, hsV⟩, hsM⟩ : V₁) ∉ S₁ := fun h =>
                              s.2 (Finset.mem_union_right _
                                (Finset.mem_biUnion.mpr ⟨some ⟨⟨s.1, hsV⟩, hsM⟩, h, by simp⟩))
                            have hadj1 : (G₁.induce (S₁ : Set V₁)ᶜ).Adj
                                ⟨some ⟨⟨r.1, hrV⟩, hrM⟩, hrS⟩ ⟨some ⟨⟨s.1, hsV⟩, hsM⟩, hsS⟩ := hrs
                            exact (SimpleGraph.Adj.reachable hadj1).trans
                              (ih hsV htV hsM htM hsS htS)
                        exact hlift p _ _ _ _ _ _
                      have hφ_inj : Set.InjOn φ (comp : Set ↥(S : Set V)ᶜ) := by
                        intro x₁ hx₁ x₂ hx₂ heq
                        simp only [φ, Finset.mem_coe.mp hx₁, Finset.mem_coe.mp hx₂, ↓reduceDIte]
                          at heq
                        have h1 := congrArg Subtype.val heq
                        dsimp only at h1
                        have h2' := Option.some.inj h1
                        exact Subtype.ext (congrArg (fun z => z.1.1) h2')
                      have hsum_img : ∑ y ∈ comp.image φ, w₁ y.1 = (comp.card : ℝ) := by
                        rw [Finset.sum_image hφ_inj]
                        have : ∀ x ∈ comp, w₁ (φ x).1 = 1 := by
                          intro x hx; simp [φ, hx, w₁]
                        rw [Finset.sum_congr rfl this]; simp
                      rw [← hsum_img]
                      exact Finset.sum_le_sum_of_subset_of_nonneg hφ_sub (fun y _ _ => hw₁_nn y.1)
                    have hbal := hS₁_bal C₁ C₁set (fun _ hy => (Finset.mem_filter.mp hy).2)
                    rw [hw₁_sum] at hbal
                    have hM_le_n : (Mset.card : ℝ) ≤ (n : ℝ) := by
                      have h1 : Mset.card ≤ V₀.card :=
                        (Finset.card_le_univ _).trans_eq (by simp)
                      have h2' : V₀.card ≤ n := Finset.card_le_univ _
                      exact_mod_cast h1.trans h2'
                    linarith
                  · -- Above `l₂`: size `≤ 2 n / 3`
                    have hle : comp.card ≤
                        (Finset.univ.filter fun x : ↥(V₀ : Set V) => l₂ < lvl x).card := by
                      have hsub : comp.image Subtype.val ⊆
                          (Finset.univ.filter fun x : ↥(V₀ : Set V) =>
                            l₂ < lvl x).image Subtype.val := by
                        intro v hv; rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
                        have hxne2 : lvl ⟨x.1, hall_V₀ x hx⟩ ≠ l₂ := fun h =>
                          x.2 (Finset.mem_union_left _ (Finset.mem_image.mpr
                            ⟨⟨x.1, hall_V₀ x hx⟩, Finset.mem_union_right _
                              (by simp [layer, h]), rfl⟩))
                        have h2' := (hall_strip x hx).2
                        exact Finset.mem_image.mpr ⟨⟨x.1, hall_V₀ x hx⟩, by simp; omega, rfl⟩
                      rw [← Finset.card_image_of_injective comp Subtype.val_injective,
                        ← Finset.card_image_of_injective _ Subtype.val_injective]
                      exact Finset.card_le_card hsub
                    exact (Nat.cast_le.mpr hle).trans habove_le
              · -- Outside `V₀`: size `< n / 3 ≤ 2 n / 3`
                have hsub : comp.image Subtype.val ⊆ V₀ᶜ := by
                  intro v hv; rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
                  simp only [Finset.mem_compl, V₀, Finset.mem_filter, Finset.mem_univ, true_and]
                    at hx0V ⊢
                  intro h; exact hx0V ((SimpleGraph.ConnectedComponent.eq.mpr
                    (hcomp_in x hx).symm).trans h)
                have hle : comp.card ≤ V₀ᶜ.card := by
                  rw [← Finset.card_image_of_injective comp Subtype.val_injective]
                  exact Finset.card_le_card hsub
                rw [Finset.card_compl] at hle
                have hV₀_le : V₀.card ≤ n := Finset.card_le_univ _
                have : (comp.card : ℝ) ≤ (n : ℝ) - (V₀.card : ℝ) := by exact_mod_cast hle
                linarith
          · have hS₁V_le : S₁_V.card ≤ S₁.card := by
              calc S₁_V.card
                  ≤ ∑ a ∈ S₁, (match a with | none => (∅ : Finset V) | some x => {x.1.1}).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ _a ∈ S₁, (1 : ℕ) := by
                    refine Finset.sum_le_sum fun a _ => ?_
                    cases a <;> simp
                _ = S₁.card := by simp
            have hcard : S.card ≤ S_lay.card + S₁.card :=
              (Finset.card_union_le _ _).trans (Nat.add_le_add_left hS₁V_le _)
            have hcardR : (S.card : ℝ) ≤ (S_lay.card : ℝ) + (S₁.card : ℝ) := by
              exact_mod_cast hcard
            have hS₁R : (S₁.card : ℝ) ≤ 4 * (d : ℝ) + 2 := by
              exact_mod_cast (by omega : S₁.card ≤ 4 * d + 2)
            linarith
    · -- No heavy component (`≤ 2 n / 3` already!): `S = ∅` works!
      push Not at hheavy
      refine ⟨∅, fun C A hA => ?_, by simp⟩
      let comp : Finset ↥((∅ : Finset V) : Set V)ᶜ :=
        Finset.univ.filter fun x => (G.induce ((∅ : Finset V) : Set V)ᶜ).connectedComponentMk x = C
      have hA_le : (A.card : ℝ) ≤ (comp.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA x hx⟩)
      refine hA_le.trans ?_
      by_cases hemp : comp = ∅
      · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
      · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        let C_G := G.connectedComponentMk x₀.1
        have hsub : comp.image Subtype.val ⊆
            Finset.univ.filter fun v : V => G.connectedComponentMk v = C_G := by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hreach := (SimpleGraph.ConnectedComponent.exact
            ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm)).map
            (SimpleGraph.Embedding.induce ((∅ : Finset V) : Set V)ᶜ).toHom
          exact SimpleGraph.ConnectedComponent.eq.mpr hreach
        have hle : comp.card ≤
            (Finset.univ.filter fun v : V => G.connectedComponentMk v = C_G).card := by
          rw [← Finset.card_image_of_injective comp Subtype.val_injective]
          exact Finset.card_le_card hsub
        exact (Nat.cast_le.mpr hle).trans (hheavy C_G)

end

end Papers.arxiv_1809_07214
