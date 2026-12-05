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
import Papers.arxiv_1809_07214.PlanarSeparator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Locality Condition and Planar Local-Search Lemma (Section 2.3)

Formalizes the Mustafa–Ray local-search framework from Section 2.3 of Jana and Pandit (2018):
- `IsHittingSet`, `IsKLocalOptimum`, `SatisfiesLocalityCondition`, `graphNeighborhood`
- `theorem_neighborhood_expansion`: Theorem 3 (`theorem_neighberwood`)
- `lemma_planar_local_search`: Lemma 2 (`lemma_on_ptas`), proved unconditionally under standard
  Lean axioms via `exists_planar_balancedSeparator` (`8 √n` balanced separator).
-/

namespace Papers.arxiv_1809_07214

public section

/-! ### 1. Range-Space Definitions and Theorem 3 (Neighborhood Expansion) -/

/-- A finite set `X` is a hitting set for a family of ranges `F` if every `f ∈ F` intersects `X`. -/
@[expose] def IsHittingSet {V : Type*} (F : Set (Set V)) (X : Finset V) : Prop :=
  ∀ f ∈ F, ∃ x ∈ X, x ∈ f

/-- A `k`-local optimum for the hitting-set problem on range space `(U, F)`: `X ⊆ U` hits `F`, and
replacing any `X' ⊆ X` of size `≤ k` by a strictly smaller `Y ⊆ U` destroys feasibility. -/
@[expose] def IsKLocalOptimum {V : Type*} [DecidableEq V] (U : Set V) (F : Set (Set V))
    (k : ℕ) (X : Finset V) : Prop :=
  (∀ x ∈ X, x ∈ U) ∧ IsHittingSet F X ∧
  ∀ (X' Y : Finset V), X' ⊆ X → (∀ y ∈ Y, y ∈ U) →
    Y.card < X'.card → X'.card ≤ k → ¬ IsHittingSet F ((X \ X') ∪ Y)

/-- The Mustafa–Ray locality condition for a range space `(U, F)`: for any two disjoint hitting
sets `R, B ⊆ U`, there exists a topologically planar bipartite graph `G` on `R ∪ B` such that every
range `f ∈ F` contains both endpoints of some edge of `G`. -/
@[expose] def SatisfiesLocalityCondition {V : Type*} [DecidableEq V]
    (U : Set V) (F : Set (Set V)) : Prop :=
  ∀ R B : Finset V, Disjoint R B →
    (∀ r ∈ R, r ∈ U) → (∀ b ∈ B, b ∈ U) →
    IsHittingSet F R → IsHittingSet F B →
    ∃ G : SimpleGraph ↥(R ∪ B : Finset V),
      G.IsTopologicallyPlanar ∧
      (∀ u v : ↥(R ∪ B : Finset V), G.Adj u v →
        (u.1 ∈ R ∧ v.1 ∈ B) ∨ (u.1 ∈ B ∧ v.1 ∈ R)) ∧
      (∀ f ∈ F, ∃ u v : ↥(R ∪ B : Finset V),
        u.1 ∈ R ∧ u.1 ∈ f ∧ v.1 ∈ B ∧ v.1 ∈ f ∧ G.Adj u v)

/-- The open neighborhood of a vertex subset `W` in a finite simple graph `G`. -/
@[expose] noncomputable def graphNeighborhood {V : Type*} [Fintype V]
    (G : SimpleGraph V) (W : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => ∃ w ∈ W, G.Adj w u

/-- **Theorem 3** (`theorem_neighberwood`, Mustafa–Ray 2010): if `(U, F)` satisfies the locality
condition, `R ⊆ U` is a hitting set, `B ⊆ U` is a `k`-local optimum, and `R ∩ B = ∅`, then there
exists a topologically planar bipartite graph `G` on `R ∪ B` such that every `B' ⊆ B` of size at
most `k` satisfies `|N_G(B')| ≥ |B'|`. -/
theorem theorem_neighborhood_expansion {V : Type*} [DecidableEq V]
    {U : Set V} {F : Set (Set V)} (hloc : SatisfiesLocalityCondition U F)
    {R B : Finset V} {k : ℕ}
    (hdisj : Disjoint R B) (hRU : ∀ r ∈ R, r ∈ U) (hRhit : IsHittingSet F R)
    (hBloc : IsKLocalOptimum U F k B) :
    ∃ G : SimpleGraph ↥(R ∪ B : Finset V),
      G.IsTopologicallyPlanar ∧
      (∀ u v : ↥(R ∪ B : Finset V), G.Adj u v →
        (u.1 ∈ R ∧ v.1 ∈ B) ∨ (u.1 ∈ B ∧ v.1 ∈ R)) ∧
      (∀ B' : Finset ↥(R ∪ B : Finset V),
        (∀ x ∈ B', x.1 ∈ B) → B'.card ≤ k →
        B'.card ≤ (graphNeighborhood G B').card) := by
  classical
  obtain ⟨G, hplan, hbip, hedge⟩ := hloc R B hdisj hRU hBloc.1 hRhit hBloc.2.1
  refine ⟨G, hplan, hbip, ?_⟩
  intro B' hB'sub hB'card
  by_contra hlt
  push Not at hlt
  let N := graphNeighborhood G B'
  let X' : Finset V := B'.image Subtype.val
  let Y : Finset V := N.image Subtype.val
  have hX'card : X'.card = B'.card := Finset.card_image_of_injective B' Subtype.val_injective
  have hYcard : Y.card = N.card := Finset.card_image_of_injective N Subtype.val_injective
  have hX'sub : X' ⊆ B := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    exact hB'sub x hx
  have hYU : ∀ y ∈ Y, y ∈ U := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    have huN : ∃ w ∈ B', G.Adj w u := by
      simpa [N, graphNeighborhood] using hu
    obtain ⟨w, hw, hadj⟩ := huN
    have hwB : w.1 ∈ B := hB'sub w hw
    rcases hbip w u hadj with ⟨hwR, _⟩ | ⟨_, huR⟩
    · exact (Finset.disjoint_left.mp hdisj hwR hwB).elim
    · exact hRU u.1 huR
  have hhit : IsHittingSet F ((B \ X') ∪ Y) := by
    intro f hf
    obtain ⟨u, v, huR, huf, hvB, hvf, hadj⟩ := hedge f hf
    by_cases hvX : v.1 ∈ X'
    · rcases Finset.mem_image.mp hvX with ⟨w, hwB', hweq⟩
      have hwu : G.Adj w u := by
        have : w = v := Subtype.ext hweq
        rw [this]
        exact hadj.symm
      have huN : u ∈ N := by
        simp only [N, graphNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨w, hwB', hwu⟩
      exact ⟨u.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ huN), huf⟩
    · exact ⟨v.1, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvB, hvX⟩), hvf⟩
  exact hBloc.2.2 X' Y hX'sub hYU (by dsimp only [N] at hYcard; omega) (by omega) hhit

/-! ### 2. Lemma 2: Planar Local-Search Bound via Balanced Separators -/

/-- Threshold parameter `k₀ = (100 · 8)² = 640000` for `lemma_planar_local_search`. -/
@[expose] def planarLocalSearchThreshold : ℕ := 640000

/-- Constant `c = 160 · 8 = 1280` in the `1 + c / √k` approximation ratio of Lemma 2. -/
@[expose] def planarLocalSearchConst : ℝ := 1280

/-- Numerical value of `planarLocalSearchConst`. -/
theorem planarLocalSearchConst_eq : planarLocalSearchConst = 1280 := rfl

private lemma isTopologicallyPlanar_induce {V : Type*} {G : SimpleGraph V}
    (hplan : G.IsTopologicallyPlanar) (S : Set V) : (G.induce S).IsTopologicallyPlanar := by
  obtain ⟨ν, γ, hD⟩ := SimpleGraph.isTopologicallyPlanar_iff.mp hplan
  refine SimpleGraph.isTopologicallyPlanar_iff.mpr
    ⟨fun x => ν x.1, fun u v h => γ h, SimpleGraph.isPlanarDrawing_iff.mpr
      ⟨hD.injective_vertex.comp Subtype.val_injective,
       fun u v h => hD.injective_arc h,
       fun u v h => hD.range_symm h,
       fun u v h w => hD.vertex_notMem_image_Ioo h w.1,
       fun u v u' v' h h' hne => hD.disjoint_image_Ioo h h' fun heq => hne ?_⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Subtype.ext h1, Subtype.ext h2]
  · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]

private lemma finset_two_way_partition {α : Type*} [DecidableEq α] (w : α → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (S : Finset α) (hw0 : ∀ x ∈ S, 0 ≤ w x) (hwle : ∀ x ∈ S, w x ≤ 2 * M / 3)
    (hsum : ∑ x ∈ S, w x ≤ M) :
    ∃ S₁ S₂ : Finset α, Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S ∧
      ∑ x ∈ S₁, w x ≤ 2 * M / 3 ∧ ∑ x ∈ S₂, w x ≤ 2 * M / 3 := by
  by_cases hheavy : ∃ x ∈ S, M / 3 < w x
  · obtain ⟨x, hxS, hwx⟩ := hheavy
    refine ⟨{x}, S.erase x, Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x S),
      Finset.insert_erase hxS, ?_, ?_⟩
    · simp only [Finset.sum_singleton]; exact hwle x hxS
    · have hadd := Finset.add_sum_erase S w hxS
      linarith
  · push Not at hheavy
    revert hheavy hw0 hwle hsum
    induction S using Finset.induction_on with
    | empty =>
      intro _ _ _ _
      refine ⟨∅, ∅, Finset.disjoint_empty_left _, rfl, by simp; linarith, by simp; linarith⟩
    | @insert a s ha ih =>
      intro hw0 hwle hsum hheavy
      have hwa0 : 0 ≤ w a := hw0 a (Finset.mem_insert_self a s)
      have hwa3 : w a ≤ M / 3 := hheavy a (Finset.mem_insert_self a s)
      have hsum_ins : w a + ∑ x ∈ s, w x ≤ M := by
        rwa [Finset.sum_insert ha] at hsum
      obtain ⟨S₁, S₂, hdisj, hunion, h1, h2⟩ := ih
        (fun x hx => hw0 x (Finset.mem_insert_of_mem hx))
        (fun x hx => hwle x (Finset.mem_insert_of_mem hx))
        (by linarith)
        (fun x hx => hheavy x (Finset.mem_insert_of_mem hx))
      have h12 : ∑ x ∈ S₁, w x + ∑ x ∈ S₂, w x = ∑ x ∈ s, w x := by
        rw [← Finset.sum_union hdisj, hunion]
      have haS₁ : a ∉ S₁ := fun h => ha (hunion ▸ Finset.mem_union_left S₂ h)
      have haS₂ : a ∉ S₂ := fun h => ha (hunion ▸ Finset.mem_union_right S₁ h)
      by_cases hcmp : ∑ x ∈ S₁, w x ≤ ∑ x ∈ S₂, w x
      · refine ⟨insert a S₁, S₂, Finset.disjoint_insert_left.mpr ⟨haS₂, hdisj⟩, ?_, ?_, h2⟩
        · rw [Finset.insert_union, hunion]
        · rw [Finset.sum_insert haS₁]; linarith
      · refine ⟨S₁, insert a S₂, Finset.disjoint_insert_right.mpr ⟨haS₁, hdisj⟩, ?_, h1, ?_⟩
        · rw [Finset.union_insert, hunion]
        · rw [Finset.sum_insert haS₂]; linarith

private noncomputable def interiorFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (W : Finset V) : Finset V := by
  classical
  exact W.filter fun v => ∀ u, G.Adj v u → u ∈ W

private noncomputable def localPotential (k m : ℕ) : ℝ :=
  if m ≤ k then 0 else 320 * (m : ℝ) / Real.sqrt (k : ℝ) - 80 * Real.sqrt (m : ℝ)

private lemma localPotential_step {k m m₁ m₂ s : ℕ}
    (hk : planarLocalSearchThreshold ≤ k) (hmk : k < m)
    (hs : (s : ℝ) ≤ 8 * Real.sqrt (m : ℝ))
    (hsum : m₁ + m₂ = m + s)
    (hm₁lo : (m : ℝ) / 3 ≤ (m₁ : ℝ)) (hm₁hi : (m₁ : ℝ) ≤ 7 * (m : ℝ) / 10)
    (hm₂lo : (m : ℝ) / 3 ≤ (m₂ : ℝ)) (hm₂hi : (m₂ : ℝ) ≤ 7 * (m : ℝ) / 10) :
    (s : ℝ) + localPotential k m₁ + localPotential k m₂ ≤ localPotential k m := by
  have hk_real : (640000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrtk_ge : (800 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have hsq : (800 : ℝ) = Real.sqrt (640000 : ℝ) := by
      rw [show (640000 : ℝ) = 800 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    exact Real.sqrt_le_sqrt hk_real
  have hsqrtk_pos : (0 : ℝ) < Real.sqrt (k : ℝ) := by linarith
  have hm_gt_k : (k : ℝ) < (m : ℝ) := by exact_mod_cast hmk
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hsqrtm_ge_sqrtk : Real.sqrt (k : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hm_gt_k.le
  have hsqrtm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := by linarith
  have hdiv_ge : Real.sqrt (m : ℝ) ≤ (m : ℝ) / Real.sqrt (k : ℝ) := by
    rw [le_div_iff₀ hsqrtk_pos]
    calc Real.sqrt (m : ℝ) * Real.sqrt (k : ℝ)
        ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := by gcongr
      _ = (m : ℝ) := Real.mul_self_sqrt hm_nonneg
  have hnot_m : ¬ m ≤ k := Nat.not_le.mpr hmk
  unfold localPotential
  simp only [hnot_m, ↓reduceIte]
  split_ifs with h₁ h₂
  · have h320 : 320 * Real.sqrt (m : ℝ) ≤ 320 * (m : ℝ) / Real.sqrt (k : ℝ) := by
      rw [mul_div_assoc]; linarith
    linarith
  · have hdiff : 3 * (m : ℝ) / 10 ≤ (m : ℝ) - (m₂ : ℝ) := by linarith
    have hfrac : 96 * Real.sqrt (m : ℝ) ≤ 320 * ((m : ℝ) - (m₂ : ℝ)) / Real.sqrt (k : ℝ) := by
      have h1 : 96 * ((m : ℝ) / Real.sqrt (k : ℝ)) ≤
          320 * ((m : ℝ) - (m₂ : ℝ)) / Real.sqrt (k : ℝ) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have hinv : 0 ≤ (Real.sqrt (k : ℝ))⁻¹ := inv_nonneg.mpr hsqrtk_pos.le
        nlinarith
      linarith
    have hsqrt2_nonneg : (0 : ℝ) ≤ Real.sqrt (m₂ : ℝ) := Real.sqrt_nonneg _
    have hsub_eq : 320 * (m : ℝ) / Real.sqrt (k : ℝ) - 320 * (m₂ : ℝ) / Real.sqrt (k : ℝ) =
        320 * ((m : ℝ) - (m₂ : ℝ)) / Real.sqrt (k : ℝ) := by ring
    linarith
  · have hdiff : 3 * (m : ℝ) / 10 ≤ (m : ℝ) - (m₁ : ℝ) := by linarith
    have hfrac : 96 * Real.sqrt (m : ℝ) ≤ 320 * ((m : ℝ) - (m₁ : ℝ)) / Real.sqrt (k : ℝ) := by
      have h1 : 96 * ((m : ℝ) / Real.sqrt (k : ℝ)) ≤
          320 * ((m : ℝ) - (m₁ : ℝ)) / Real.sqrt (k : ℝ) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have hinv : 0 ≤ (Real.sqrt (k : ℝ))⁻¹ := inv_nonneg.mpr hsqrtk_pos.le
        nlinarith
      linarith
    have hsqrt1_nonneg : (0 : ℝ) ≤ Real.sqrt (m₁ : ℝ) := Real.sqrt_nonneg _
    have hsub_eq : 320 * (m : ℝ) / Real.sqrt (k : ℝ) - 320 * (m₁ : ℝ) / Real.sqrt (k : ℝ) =
        320 * ((m : ℝ) - (m₁ : ℝ)) / Real.sqrt (k : ℝ) := by ring
    linarith
  · have hsumR : (m₁ : ℝ) + (m₂ : ℝ) = (m : ℝ) + (s : ℝ) := by exact_mod_cast hsum
    have hmul_div : 320 * (s : ℝ) / Real.sqrt (k : ℝ) ≤ (s : ℝ) := by
      rw [div_le_iff₀ hsqrtk_pos]
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      nlinarith
    have hsqrt_sum : 5 * Real.sqrt (m : ℝ) / 4 ≤ Real.sqrt (m₁ : ℝ) + Real.sqrt (m₂ : ℝ) := by
      have hsq1 : (m₁ : ℝ) = Real.sqrt (m₁ : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg m₁)).symm
      have hsq2 : (m₂ : ℝ) = Real.sqrt (m₂ : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg m₂)).symm
      have hprod : (m : ℝ) / 3 ≤ Real.sqrt (m₁ : ℝ) * Real.sqrt (m₂ : ℝ) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg m₁)]
        have h1 : ((m : ℝ) / 3) ^ 2 ≤ (m₁ : ℝ) * (m₂ : ℝ) := by nlinarith
        calc (m : ℝ) / 3 = Real.sqrt (((m : ℝ) / 3) ^ 2) :=
              (Real.sqrt_sq (by linarith)).symm
          _ ≤ Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := Real.sqrt_le_sqrt h1
      have hsq_ge : (5 * Real.sqrt (m : ℝ) / 4) ^ 2 ≤
          (Real.sqrt (m₁ : ℝ) + Real.sqrt (m₂ : ℝ)) ^ 2 := by
        have hsqm : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_nonneg
        have h1 : (Real.sqrt (m₁ : ℝ) + Real.sqrt (m₂ : ℝ)) ^ 2 =
            (m₁ : ℝ) + (m₂ : ℝ) + 2 * (Real.sqrt (m₁ : ℝ) * Real.sqrt (m₂ : ℝ)) := by
          nlinarith [hsq1, hsq2]
        have h2 : (5 * Real.sqrt (m : ℝ) / 4) ^ 2 = 25 * (m : ℝ) / 16 := by
          nlinarith [hsqm]
        have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        nlinarith only [h1, h2, hsumR, hprod, hs0]
      nlinarith only [hsq_ge, Real.sqrt_nonneg (m : ℝ), Real.sqrt_nonneg (m₁ : ℝ),
        Real.sqrt_nonneg (m₂ : ℝ)]
    have hcomb : 320 * (m₁ : ℝ) / Real.sqrt (k : ℝ) + 320 * (m₂ : ℝ) / Real.sqrt (k : ℝ) -
        320 * (m : ℝ) / Real.sqrt (k : ℝ) = 320 * (s : ℝ) / Real.sqrt (k : ℝ) := by
      rw [← add_div, ← sub_div]; congr 1; linarith
    linarith

/-- **Lemma 2** (`lemma_on_ptas`, Mustafa–Ray 2010): let `G` be a topologically planar bipartite
graph partitioned into disjoint sets `R` and `B` such that every `B' ⊆ B` with `|B'| ≤ k` (for
`k ≥ planarLocalSearchThreshold`) satisfies `|N_G(B')| ≥ |B'|`. Then
`|B| ≤ (1 + planarLocalSearchConst / √k) · |R|`. -/
theorem lemma_planar_local_search {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R B : Finset V) (k : ℕ)
    (hplan : G.IsTopologicallyPlanar)
    (hdisj : Disjoint R B) (hcover : R ∪ B = Finset.univ)
    (hbip : ∀ u v : V, G.Adj u v → (u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R))
    (hk : planarLocalSearchThreshold ≤ k)
    (hexp : ∀ B' : Finset V, B' ⊆ B → B'.card ≤ k →
      B'.card ≤ (graphNeighborhood G B').card) :
    (B.card : ℝ) ≤ (1 + planarLocalSearchConst / Real.sqrt (k : ℝ)) * (R.card : ℝ) := by
  classical
  have hmain : ∀ n : ℕ, ∀ W : Finset V, W.card = n →
      (((interiorFinset G W) ∩ B).card : ℝ) ≤ ((W ∩ R).card : ℝ) + localPotential k W.card := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro W hWn
      by_cases hnk : W.card ≤ k
      · unfold localPotential
        simp only [hnk, ↓reduceIte, add_zero]
        let B' := interiorFinset G W ∩ B
        have hB'sub : B' ⊆ B := Finset.inter_subset_right
        have hB'card : B'.card ≤ k := by
          have h1 : B'.card ≤ (interiorFinset G W).card :=
            Finset.card_le_card Finset.inter_subset_left
          have h2 : (interiorFinset G W).card ≤ W.card := by
            unfold interiorFinset; exact Finset.card_filter_le _ _
          omega
        have hNsub : graphNeighborhood G B' ⊆ W ∩ R := by
          intro u hu
          simp only [graphNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          obtain ⟨w, hwB', hadj⟩ := hu
          have hwint : w ∈ interiorFinset G W := (Finset.mem_inter.mp hwB').1
          have hwB : w ∈ B := (Finset.mem_inter.mp hwB').2
          have huW : u ∈ W := by
            unfold interiorFinset at hwint
            exact (Finset.mem_filter.mp hwint).2 u hadj
          have huR : u ∈ R := by
            rcases hbip w u hadj with ⟨hwR, _⟩ | ⟨_, huR⟩
            · exact (Finset.disjoint_left.mp hdisj hwR hwB).elim
            · exact huR
          exact Finset.mem_inter.mpr ⟨huW, huR⟩
        have hle : B'.card ≤ (W ∩ R).card :=
          (hexp B' hB'sub hB'card).trans (Finset.card_le_card hNsub)
        exact_mod_cast hle
      · have hkm : k < W.card := Nat.lt_of_not_le hnk
        let H := G.induce (W : Set V)
        have hplanH : H.IsTopologicallyPlanar := isTopologicallyPlanar_induce hplan (W : Set V)
        obtain ⟨S₀, hbal, hS₀card⟩ := exists_planar_balancedSeparator H hplanH
        let S : Finset V := S₀.map ⟨Subtype.val, Subtype.val_injective⟩
        have hSW : S ⊆ W := by
          intro v hv
          rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩
          exact x.2
        have hScard_eq : S.card = S₀.card := Finset.card_map _
        have hFcardW : Fintype.card ↥(W : Set V) = W.card := Fintype.card_coe W
        have hScard_le : (S.card : ℝ) ≤ 8 * Real.sqrt (W.card : ℝ) := by
          rw [hScard_eq]; rw [hFcardW] at hS₀card; exact hS₀card
        let Rset : Set ↥(W : Set V) := (S₀ : Set ↥(W : Set V))ᶜ
        let Hrem := H.induce Rset
        have : Fintype Hrem.ConnectedComponent := Fintype.ofFinite _
        let compVerts : Hrem.ConnectedComponent → Finset V := fun C =>
          (Finset.univ.filter fun x : ↥Rset => Hrem.connectedComponentMk x = C).image
            (fun x => x.1.1)
        have hcomp_card : ∀ C : Hrem.ConnectedComponent,
            ((compVerts C).card : ℝ) ≤ 2 * (W.card : ℝ) / 3 := by
          intro C
          have hCbal := hbal C
            (Finset.univ.filter fun x : ↥Rset => Hrem.connectedComponentMk x = C)
            (fun _ hx => (Finset.mem_filter.mp hx).2)
          rw [hFcardW] at hCbal
          have hinj : Function.Injective (fun x : ↥Rset => x.1.1) :=
            Subtype.val_injective.comp Subtype.val_injective
          rw [Finset.card_image_of_injective _ hinj]
          exact hCbal
        have hcomp_disj : ∀ C₁ C₂ : Hrem.ConnectedComponent, C₁ ≠ C₂ →
            Disjoint (compVerts C₁) (compVerts C₂) := by
          intro C₁ C₂ hne
          rw [Finset.disjoint_left]
          intro v hv₁ hv₂
          rcases Finset.mem_image.mp hv₁ with ⟨x₁, hx₁, rfl⟩
          rcases Finset.mem_image.mp hv₂ with ⟨x₂, hx₂, heq⟩
          have hxeq : x₁ = x₂ := Subtype.ext (Subtype.ext heq.symm)
          rw [Finset.mem_filter] at hx₁ hx₂
          exact hne (hx₁.2.symm.trans (hxeq ▸ hx₂.2))
        have hcomp_union : Finset.univ.biUnion compVerts = W \ S := by
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
            Finset.mem_image, Finset.mem_filter, compVerts]
          constructor
          · rintro ⟨C, x, _, rfl⟩
            refine ⟨x.1.2, ?_⟩
            intro hvS
            rcases Finset.mem_map.mp hvS with ⟨y, hyS₀, hyeq⟩
            have hxy : x.1 = y := Subtype.ext hyeq.symm
            exact x.2 (hxy ▸ hyS₀)
          · rintro ⟨hvW, hvS⟩
            have hvnotS₀ : (⟨v, hvW⟩ : ↥(W : Set V)) ∉ S₀ := fun h =>
              hvS (Finset.mem_map.mpr ⟨⟨v, hvW⟩, h, rfl⟩)
            let x : ↥Rset := ⟨⟨v, hvW⟩, hvnotS₀⟩
            exact ⟨Hrem.connectedComponentMk x, x, rfl, rfl⟩
        have hsum_comp :
            ∑ C : Hrem.ConnectedComponent, ((compVerts C).card : ℝ) ≤ (W.card : ℝ) := by
          have hnat : ∑ C : Hrem.ConnectedComponent, (compVerts C).card = (W \ S).card := by
            rw [← hcomp_union, Finset.card_biUnion]
            intro C₁ _ C₂ _ hne; exact hcomp_disj C₁ C₂ hne
          have hle : (W \ S).card ≤ W.card := Finset.card_le_card Finset.sdiff_subset
          exact_mod_cast (hnat.le.trans hle)
        obtain ⟨Cs₁, Cs₂, hCs_disj, hCs_union, hCs₁_sum, hCs₂_sum⟩ :=
          finset_two_way_partition (fun C : Hrem.ConnectedComponent => ((compVerts C).card : ℝ))
            (Nat.cast_nonneg W.card) Finset.univ
            (fun C _ => Nat.cast_nonneg _) (fun C _ => hcomp_card C) hsum_comp
        let V₁ : Finset V := Cs₁.biUnion compVerts
        let V₂ : Finset V := Cs₂.biUnion compVerts
        have hV₁_card : (V₁.card : ℝ) ≤ 2 * (W.card : ℝ) / 3 := by
          have hnat : V₁.card = ∑ C ∈ Cs₁, (compVerts C).card :=
            Finset.card_biUnion (fun C₁ _ C₂ _ hne => hcomp_disj C₁ C₂ hne)
          rw [hnat, Nat.cast_sum]; exact hCs₁_sum
        have hV₂_card : (V₂.card : ℝ) ≤ 2 * (W.card : ℝ) / 3 := by
          have hnat : V₂.card = ∑ C ∈ Cs₂, (compVerts C).card :=
            Finset.card_biUnion (fun C₁ _ C₂ _ hne => hcomp_disj C₁ C₂ hne)
          rw [hnat, Nat.cast_sum]; exact hCs₂_sum
        have hV₁V₂_disj : Disjoint V₁ V₂ := by
          rw [Finset.disjoint_left]
          intro v hv₁ hv₂
          rcases Finset.mem_biUnion.mp hv₁ with ⟨C₁, hC₁, hvC₁⟩
          rcases Finset.mem_biUnion.mp hv₂ with ⟨C₂, hC₂, hvC₂⟩
          have hne : C₁ ≠ C₂ := fun h =>
            Finset.disjoint_left.mp hCs_disj hC₁ (h ▸ hC₂)
          exact Finset.disjoint_left.mp (hcomp_disj C₁ C₂ hne) hvC₁ hvC₂
        have hV₁V₂_union : V₁ ∪ V₂ = W \ S := by
          rw [← hcomp_union, ← hCs_union]
          ext x; simp only [V₁, V₂, Finset.mem_union, Finset.mem_biUnion]
          constructor
          · rintro (⟨C, hC, hx⟩ | ⟨C, hC, hx⟩)
            · exact ⟨C, Or.inl hC, hx⟩
            · exact ⟨C, Or.inr hC, hx⟩
          · rintro ⟨C, hC | hC, hx⟩
            · exact Or.inl ⟨C, hC, hx⟩
            · exact Or.inr ⟨C, hC, hx⟩
        have hV₁S_disj : Disjoint V₁ S := by
          refine Disjoint.mono_left (b := W \ S) ?_ Finset.sdiff_disjoint
          rw [← hV₁V₂_union]; exact Finset.subset_union_left
        have hV₂S_disj : Disjoint V₂ S := by
          refine Disjoint.mono_left (b := W \ S) ?_ Finset.sdiff_disjoint
          rw [← hV₁V₂_union]; exact Finset.subset_union_right
        have hno_edge : ∀ u ∈ V₁, ∀ v ∈ V₂, ¬ G.Adj u v := by
          intro u hu v hv hadj
          rcases Finset.mem_biUnion.mp hu with ⟨C₁, hC₁, huC₁⟩
          rcases Finset.mem_biUnion.mp hv with ⟨C₂, hC₂, hvC₂⟩
          rcases Finset.mem_image.mp huC₁ with ⟨x₁, hx₁, rfl⟩
          rcases Finset.mem_image.mp hvC₂ with ⟨x₂, hx₂, rfl⟩
          rw [Finset.mem_filter] at hx₁ hx₂
          have hadj_rem : Hrem.Adj x₁ x₂ := hadj
          have heqC : C₁ = C₂ := by
            rw [← hx₁.2, ← hx₂.2]
            exact SimpleGraph.ConnectedComponent.eq.mpr hadj_rem.reachable
          exact Finset.disjoint_left.mp hCs_disj hC₁ (heqC ▸ hC₂)
        let W₁ : Finset V := V₁ ∪ S
        let W₂ : Finset V := V₂ ∪ S
        have hW₁_union_W₂ : W₁ ∪ W₂ = W := by
          calc W₁ ∪ W₂ = (V₁ ∪ V₂) ∪ S := by
                ext x; simp only [W₁, W₂, Finset.mem_union]; tauto
            _ = (W \ S) ∪ S := by rw [hV₁V₂_union]
            _ = W := Finset.sdiff_union_of_subset hSW
        have hW₁_inter_W₂ : W₁ ∩ W₂ = S := by
          ext x
          simp only [W₁, W₂, Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h1, h2 | h2⟩
            · exact (Finset.disjoint_left.mp hV₁V₂_disj h1 h2).elim
            · exact h2
            · exact h1
            · exact h1
          · intro hS; exact ⟨Or.inr hS, Or.inr hS⟩
        have hW₁_card : W₁.card = V₁.card + S.card := Finset.card_union_of_disjoint hV₁S_disj
        have hW₂_card : W₂.card = V₂.card + S.card := Finset.card_union_of_disjoint hV₂S_disj
        have hsum_m : W₁.card + W₂.card = W.card + S.card := by
          have := Finset.card_union_add_card_inter W₁ W₂
          rw [hW₁_union_W₂, hW₁_inter_W₂] at this
          omega
        have hm_gt : (640000 : ℝ) < (W.card : ℝ) := by
          have h1 : planarLocalSearchThreshold < W.card := lt_of_le_of_lt hk hkm
          exact_mod_cast h1
        have hsqrtm_gt : (800 : ℝ) < Real.sqrt (W.card : ℝ) := by
          have hsq : (800 : ℝ) = Real.sqrt (640000 : ℝ) := by
            rw [show (640000 : ℝ) = 800 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [hsq]
          exact Real.sqrt_lt_sqrt (by norm_num) hm_gt
        have hS_le_pct : (S.card : ℝ) ≤ (W.card : ℝ) / 100 := by
          have h1 : 8 * Real.sqrt (W.card : ℝ) ≤ (W.card : ℝ) / 100 := by
            have hsq : Real.sqrt (W.card : ℝ) * Real.sqrt (W.card : ℝ) = (W.card : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg W.card)
            nlinarith
          linarith
        have hm₁_hi : (W₁.card : ℝ) ≤ 7 * (W.card : ℝ) / 10 := by
          rw [hW₁_card, Nat.cast_add]; linarith
        have hm₂_hi : (W₂.card : ℝ) ≤ 7 * (W.card : ℝ) / 10 := by
          rw [hW₂_card, Nat.cast_add]; linarith
        have hm₁_lo : (W.card : ℝ) / 3 ≤ (W₁.card : ℝ) := by
          have h1 : (W₁.card : ℝ) + (W₂.card : ℝ) = (W.card : ℝ) + (S.card : ℝ) := by
            exact_mod_cast hsum_m
          rw [hW₂_card, Nat.cast_add] at h1
          linarith
        have hm₂_lo : (W.card : ℝ) / 3 ≤ (W₂.card : ℝ) := by
          have h1 : (W₁.card : ℝ) + (W₂.card : ℝ) = (W.card : ℝ) + (S.card : ℝ) := by
            exact_mod_cast hsum_m
          rw [hW₁_card, Nat.cast_add] at h1
          linarith
        have hm₁_lt : W₁.card < n := by
          rw [← hWn]
          have : (W₁.card : ℝ) < (W.card : ℝ) := by linarith
          exact_mod_cast this
        have hm₂_lt : W₂.card < n := by
          rw [← hWn]
          have : (W₂.card : ℝ) < (W.card : ℝ) := by linarith
          exact_mod_cast this
        have hIH₁ := ih W₁.card hm₁_lt W₁ rfl
        have hIH₂ := ih W₂.card hm₂_lt W₂ rfl
        have hint_sub : interiorFinset G W ∩ B ⊆
            (interiorFinset G W₁ ∩ B) ∪ (interiorFinset G W₂ ∩ B) ∪ (S ∩ B) := by
          intro v hv
          rcases Finset.mem_inter.mp hv with ⟨hvint, hvB⟩
          unfold interiorFinset at hvint
          rcases Finset.mem_filter.mp hvint with ⟨hvW, hvadj⟩
          by_cases hvS : v ∈ S
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvS, hvB⟩)
          · have hvdiff : v ∈ V₁ ∪ V₂ := hV₁V₂_union ▸ Finset.mem_sdiff.mpr ⟨hvW, hvS⟩
            rcases Finset.mem_union.mp hvdiff with hv₁ | hv₂
            · apply Finset.mem_union_left
              apply Finset.mem_union_left
              refine Finset.mem_inter.mpr ⟨?_, hvB⟩
              unfold interiorFinset
              refine Finset.mem_filter.mpr ⟨Finset.mem_union_left S hv₁, fun u hadj => ?_⟩
              have huW := hvadj u hadj
              by_cases huS : u ∈ S
              · exact Finset.mem_union_right V₁ huS
              · rcases Finset.mem_union.mp
                  (hV₁V₂_union ▸ Finset.mem_sdiff.mpr ⟨huW, huS⟩) with hu₁ | hu₂
                · exact Finset.mem_union_left S hu₁
                · exact (hno_edge v hv₁ u hu₂ hadj).elim
            · apply Finset.mem_union_left
              apply Finset.mem_union_right
              refine Finset.mem_inter.mpr ⟨?_, hvB⟩
              unfold interiorFinset
              refine Finset.mem_filter.mpr ⟨Finset.mem_union_left S hv₂, fun u hadj => ?_⟩
              have huW := hvadj u hadj
              by_cases huS : u ∈ S
              · exact Finset.mem_union_right V₂ huS
              · rcases Finset.mem_union.mp
                  (hV₁V₂_union ▸ Finset.mem_sdiff.mpr ⟨huW, huS⟩) with hu₁ | hu₂
                · exact (hno_edge u hu₁ v hv₂ hadj.symm).elim
                · exact Finset.mem_union_left S hu₂
        have hint_card : (interiorFinset G W ∩ B).card ≤
            (interiorFinset G W₁ ∩ B).card + (interiorFinset G W₂ ∩ B).card + (S ∩ B).card := by
          calc (interiorFinset G W ∩ B).card
              ≤ ((interiorFinset G W₁ ∩ B) ∪ (interiorFinset G W₂ ∩ B) ∪ (S ∩ B)).card :=
                Finset.card_le_card hint_sub
            _ ≤ ((interiorFinset G W₁ ∩ B) ∪ (interiorFinset G W₂ ∩ B)).card + (S ∩ B).card :=
                Finset.card_union_le _ _
            _ ≤ (interiorFinset G W₁ ∩ B).card + (interiorFinset G W₂ ∩ B).card + (S ∩ B).card := by
                gcongr; exact Finset.card_union_le _ _
        have hR_sum : (W₁ ∩ R).card + (W₂ ∩ R).card = (W ∩ R).card + (S ∩ R).card := by
          have h1 := Finset.card_union_add_card_inter (W₁ ∩ R) (W₂ ∩ R)
          have hun : (W₁ ∩ R) ∪ (W₂ ∩ R) = W ∩ R := by
            rw [← Finset.union_inter_distrib_right, hW₁_union_W₂]
          have hin : (W₁ ∩ R) ∩ (W₂ ∩ R) = S ∩ R := by
            ext x; simp only [Finset.mem_inter]
            constructor
            · rintro ⟨⟨h1, hR⟩, ⟨h2, _⟩⟩
              exact ⟨hW₁_inter_W₂ ▸ Finset.mem_inter.mpr ⟨h1, h2⟩, hR⟩
            · rintro ⟨hS, hR⟩
              have h12 := Finset.mem_inter.mp (hW₁_inter_W₂.symm ▸ hS)
              exact ⟨⟨h12.1, hR⟩, ⟨h12.2, hR⟩⟩
          rw [hun, hin] at h1; omega
        have hS_split : (S ∩ R).card + (S ∩ B).card = S.card := by
          have h1 : Disjoint (S ∩ R) (S ∩ B) :=
            hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
          have h2 : (S ∩ R) ∪ (S ∩ B) = S := by
            rw [← Finset.inter_union_distrib_left, hcover, Finset.inter_univ]
          rw [← Finset.card_union_of_disjoint h1, h2]
        have hpot := localPotential_step hk hkm hScard_le hsum_m hm₁_lo hm₁_hi hm₂_lo hm₂_hi
        have hint_cardR : ((interiorFinset G W ∩ B).card : ℝ) ≤
            ((interiorFinset G W₁ ∩ B).card : ℝ) + ((interiorFinset G W₂ ∩ B).card : ℝ) +
            ((S ∩ B).card : ℝ) := by exact_mod_cast hint_card
        have hR_sumR : ((W₁ ∩ R).card : ℝ) + ((W₂ ∩ R).card : ℝ) =
            ((W ∩ R).card : ℝ) + ((S ∩ R).card : ℝ) := by exact_mod_cast hR_sum
        have hS_splitR : ((S ∩ R).card : ℝ) + ((S ∩ B).card : ℝ) = (S.card : ℝ) := by
          exact_mod_cast hS_split
        linarith
  have huniv := hmain (Fintype.card V) Finset.univ (by simp)
  have hint_univ : interiorFinset G Finset.univ = Finset.univ := by
    ext v; simp [interiorFinset]
  rw [hint_univ, Finset.univ_inter, Finset.univ_inter, Finset.card_univ] at huniv
  have hVcard : Fintype.card V = R.card + B.card := by
    rw [← Finset.card_univ, ← hcover, Finset.card_union_of_disjoint hdisj]
  have hk_real : (640000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrtk_ge : (800 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have hsq : (800 : ℝ) = Real.sqrt (640000 : ℝ) := by
      rw [show (640000 : ℝ) = 800 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    exact Real.sqrt_le_sqrt hk_real
  have hsqrtk_pos : (0 : ℝ) < Real.sqrt (k : ℝ) := by linarith
  by_cases hVk : Fintype.card V ≤ k
  · unfold localPotential at huniv
    simp only [hVk, ↓reduceIte, add_zero] at huniv
    unfold planarLocalSearchConst
    have hnonneg : (0 : ℝ) ≤ 1280 / Real.sqrt (k : ℝ) := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) R.card]
  · unfold localPotential at huniv
    simp only [hVk, ↓reduceIte] at huniv
    set δ : ℝ := 320 / Real.sqrt (k : ℝ) with hδ_def
    have hδ0 : 0 ≤ δ := by positivity
    have hδ_le : δ ≤ 2 / 5 := by
      rw [hδ_def, div_le_iff₀ hsqrtk_pos]; linarith
    have h1 : (B.card : ℝ) ≤ (R.card : ℝ) + δ * ((R.card : ℝ) + (B.card : ℝ)) := by
      have hVcardR : (Fintype.card V : ℝ) = (R.card : ℝ) + (B.card : ℝ) := by
        exact_mod_cast hVcard
      have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_nonneg _
      have hmul : 320 * (Fintype.card V : ℝ) / Real.sqrt (k : ℝ) =
          δ * ((R.card : ℝ) + (B.card : ℝ)) := by
        rw [hδ_def, hVcardR]; ring
      linarith
    have h1mδ : 0 < 1 - δ := by linarith
    have h4δ : planarLocalSearchConst / Real.sqrt (k : ℝ) = 4 * δ := by
      unfold planarLocalSearchConst; rw [hδ_def]; ring
    rw [h4δ]
    have hpoly : 1 + δ ≤ (1 - δ) * (1 + 4 * δ) := by nlinarith only [hδ0, hδ_le]
    have hkey : (1 - δ) * (B.card : ℝ) ≤ (1 - δ) * ((1 + 4 * δ) * (R.card : ℝ)) := by
      have hR0 : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg R.card
      nlinarith only [h1, hpoly, hR0]
    exact le_of_mul_le_mul_left hkey h1mδ

end

end Papers.arxiv_1809_07214
