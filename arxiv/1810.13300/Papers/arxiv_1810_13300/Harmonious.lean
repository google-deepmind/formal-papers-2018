module

public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import Papers.arxiv_1810_13300.Defs

/-!
# The Harmonious and $k$-Harmonious Polynomials

Formalization of the harmonious polynomial $\chi_{\mathrm{harm}}(G, \lambda)$ and the
$k$-harmonious polynomial $h_k(G, \lambda)$, their polynomiality over $\mathbb{Z}$, and the proof
that both are weakly distinguishing graph polynomials, following Sections 1 and 6 of
Johann A. Makowsky and Vsevolod Rakita, *On Weakly Distinguishing Graph Polynomials*,
Discrete Mathematics & Theoretical Computer Science 21(1) (2019), arXiv:1810.13300
(`DP3polFinal.tex`; source distributed under CC0 1.0,
`https://creativecommons.org/publicdomain/zero/1.0/`).

## Main declarations

- **Proper & harmonious colorings**:
  - `IsProperColoring` and API
  - `IsHarmoniousColoring`, `isHarmoniousColoring_iff_card_edgeFinset`,
    `isHarmoniousColoring_iff_induce_subsingleton`,
    `isHarmoniousColoring_iff_induce_ncard`, and API
- **Harmonious polynomial $\chi_{\mathrm{harm}}(G, \lambda)$**:
  - `harmoniousSurjCount`, `harmoniousPoly`,
    `harmoniousPoly_eval_nat`, `harmoniousPoly_congr`,
    `isGraphPolynomial_harmoniousPoly`
  - `isHarmoniousColoring_injective_of_hasCommonCliqueExt`,
    `isHarmoniousColoring_iff_injective_of_hasCommonCliqueExt`,
    `harmoniousPoly_eq_fallingFactorial_of_hasCommonCliqueExt`
  - `theorem_harmonious`, `theorem_harmonious_almostAll`,
    `theorem_harmonious_almostAllUnlabeled`
- **$k$-Harmonious colorings & polynomial $h_k(G, \lambda)$**:
  - `IsKHarmoniousColoring`, `isKHarmoniousColoring_iff_forall_colorSet`,
    `isKHarmoniousColoring_two_iff`, and API
  - `kHarmoniousSurjCount`, `kHarmoniousPoly`,
    `kHarmoniousPoly_eval_nat`, `kHarmoniousPoly_two`,
    `kHarmoniousPoly_congr`, `isGraphPolynomial_kHarmoniousPoly`
  - `lemma_commonCliqueExt_almostAll`, `lemma_commonCliqueExt_erdosRenyi`
  - `isKHarmoniousColoring_injective_of_hasCommonCliqueExt`,
    `kHarmoniousPoly_eq_fallingFactorial_of_hasCommonCliqueExt`
  - `theorem_kHarmonious`, `theorem_kHarmonious_almostAll`,
    `theorem_kHarmonious_almostAllUnlabeled`
  - Witnesses: `isPMate_harmoniousPoly_top_deleteEdge_fin_four`,
    `isPMate_kHarmoniousPoly_three_top_deleteEdge_fin_five`,
    `not_isHarmoniousColoring_completeBipartiteNat`

## Source correspondence

Formalizes Section 1 (Theorem 4, lines 196–204) and Section 6 (Definitions 8–9, Theorem 4,
Lemmas 11–12, and Theorem 13, lines 470–579) of `DP3polFinal.tex` (all declarations in
`namespace Papers.arxiv_1810_13300`).
-/

public section

namespace Papers.arxiv_1810_13300

open SimpleGraph

open Filter
open scoped Topology

section ProperAndHarmoniousColoring

variable {V W : Type*}

/-- A vertex coloring `f : V → Fin m` of a simple graph `G` is **proper** if adjacent vertices
receive distinct colors. -/
@[expose]
def IsProperColoring (G : SimpleGraph V) {m : ℕ} (f : V → Fin m) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v

/-- Definitional unfolding lemma for `IsProperColoring`. -/
theorem isProperColoring_def (G : SimpleGraph V) {m : ℕ} (f : V → Fin m) :
    IsProperColoring G f = (∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v) := rfl

/-- Characterization of `IsProperColoring`. -/
@[simp, grind =]
theorem isProperColoring_iff (G : SimpleGraph V) {m : ℕ} (f : V → Fin m) :
    IsProperColoring G f ↔ ∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v := Iff.rfl

/-- Adjacent vertices receive distinct colors under a proper coloring. -/
theorem IsProperColoring.ne_of_adj {G : SimpleGraph V} {m : ℕ} {f : V → Fin m}
    (hf : IsProperColoring G f) {u v : V} (hadj : G.Adj u v) : f u ≠ f v :=
  hf hadj

private lemma isProperColoring_comp_inj_iff {G : SimpleGraph V} {m₁ m₂ : ℕ}
    {f : V → Fin m₁} {g : Fin m₁ → Fin m₂} (hg : Function.Injective g) :
    IsProperColoring G (g ∘ f) ↔ IsProperColoring G f :=
  ⟨fun h _ _ hadj heq ↦ h hadj (congrArg g heq), fun h _ _ hadj heq ↦ h hadj (hg heq)⟩

/-- Any injective vertex coloring is proper. -/
theorem IsProperColoring.of_injective {G : SimpleGraph V} {m : ℕ} {f : V → Fin m}
    (hf : Function.Injective f) : IsProperColoring G f :=
  fun _ _ hadj heq ↦ G.ne_of_adj hadj (hf heq)

/-- Post-composing a proper coloring with an injective map yields a proper coloring. -/
theorem IsProperColoring.comp_inj {G : SimpleGraph V} {m₁ m₂ : ℕ} {f : V → Fin m₁}
    (hf : IsProperColoring G f) {g : Fin m₁ → Fin m₂} (hg : Function.Injective g) :
    IsProperColoring G (g ∘ f) :=
  (isProperColoring_comp_inj_iff hg).mpr hf

/-- Transporting a proper coloring along a graph isomorphism. -/
theorem IsProperColoring.of_iso {G : SimpleGraph V} {H : SimpleGraph W} {m : ℕ}
    {f : V → Fin m} (hf : IsProperColoring G f) (e : G ≃g H) :
    IsProperColoring H (f ∘ e.symm) :=
  fun _ _ hadj ↦ hf (e.symm.map_adj_iff.mpr hadj)

/-- A coloring `f : V → Fin m` of a simple graph `G` is **harmonious** if it is proper and every
unordered pair of colors `{i, j}` appears on at most one edge of `G`. -/
@[expose]
def IsHarmoniousColoring (G : SimpleGraph V) {m : ℕ} (f : V → Fin m) : Prop :=
  IsProperColoring G f ∧
    ∀ i j : Fin m, ({e ∈ G.edgeSet | ∀ v ∈ e, f v = i ∨ f v = j}).Subsingleton

/-- Definitional unfolding lemma for `IsHarmoniousColoring`. -/
theorem isHarmoniousColoring_def (G : SimpleGraph V) {m : ℕ} (f : V → Fin m) :
    IsHarmoniousColoring G f =
      (IsProperColoring G f ∧
        ∀ i j : Fin m, ({e ∈ G.edgeSet | ∀ v ∈ e, f v = i ∨ f v = j}).Subsingleton) := rfl

/-- Characterization of `IsHarmoniousColoring`. -/
@[simp, grind =]
theorem isHarmoniousColoring_iff (G : SimpleGraph V) {m : ℕ} (f : V → Fin m) :
    IsHarmoniousColoring G f ↔
      IsProperColoring G f ∧
        ∀ i j : Fin m, ({e ∈ G.edgeSet | ∀ v ∈ e, f v = i ∨ f v = j}).Subsingleton := Iff.rfl

/-- Characterization of `IsHarmoniousColoring` via `Finset.card` on `G.edgeFinset`. -/
theorem isHarmoniousColoring_iff_card_edgeFinset {G : SimpleGraph V} [Fintype G.edgeSet]
    [DecidableEq V] {m : ℕ} (f : V → Fin m) :
    IsHarmoniousColoring G f ↔
      IsProperColoring G f ∧
        ∀ i j : Fin m,
          (G.edgeFinset.filter fun e ↦ ∀ v ∈ e.toFinset, f v = i ∨ f v = j).card ≤ 1 := by
  classical
  refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ ?_
  have heq :
      {e ∈ G.edgeSet | ∀ v ∈ e, f v = i ∨ f v = j} =
        ((G.edgeFinset.filter fun e ↦ ∀ v ∈ e.toFinset, f v = i ∨ f v = j) : Set (Sym2 V)) := by
    ext e
    simp [SimpleGraph.mem_edgeFinset, Sym2.mem_toFinset]
  rw [heq]
  exact ⟨fun h ↦ Finset.card_le_one.mpr fun _ ha _ hb ↦ h ha hb,
    fun h _ ha _ hb ↦ Finset.card_le_one.mp h _ ha _ hb⟩

private lemma image_edgeSet_induce_color_pair (G : SimpleGraph V) {m : ℕ} (f : V → Fin m)
    (i j : Fin m) :
    Sym2.map (Subtype.val : {v : V | f v = i ∨ f v = j} → V) ''
        (G.induce {v : V | f v = i ∨ f v = j}).edgeSet =
      {e ∈ G.edgeSet | ∀ v ∈ e, f v = i ∨ f v = j} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Set.mem_image, mem_edgeSet, induce_adj, Sym2.exists, Sym2.map_mk,
      Set.mem_ofPred_eq, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hadj, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, ha, hb⟩
      · exact ⟨hadj.symm, hb, ha⟩
    · rintro ⟨hadj, hu, hv⟩
      exact ⟨⟨u, hu⟩, ⟨v, hv⟩, hadj, rfl⟩

/-- Characterization of `IsHarmoniousColoring` via subsingleton edge sets of the
induced subgraphs $G[f^{-1}(i) \cup f^{-1}(j)]$. -/
theorem isHarmoniousColoring_iff_induce_subsingleton (G : SimpleGraph V) {m : ℕ} (f : V → Fin m) :
    IsHarmoniousColoring G f ↔
      IsProperColoring G f ∧
        ∀ i j : Fin m, (G.induce {v : V | f v = i ∨ f v = j}).edgeSet.Subsingleton := by
  refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ ?_
  have himg := image_edgeSet_induce_color_pair G f i j
  have hinj : Function.Injective (Sym2.map (Subtype.val : {v : V | f v = i ∨ f v = j} → V)) :=
    Sym2.map.injective Subtype.val_injective
  constructor
  · intro hSub
    rw [← himg] at hSub
    exact Set.subsingleton_of_image hinj _ hSub
  · intro hSub
    rw [← himg]
    exact hSub.image _

/-- Characterization of `IsHarmoniousColoring` on finite graphs via the edge count
of the induced subgraph $G[f^{-1}(i) \cup f^{-1}(j)]$. -/
theorem isHarmoniousColoring_iff_induce_ncard [Finite V] (G : SimpleGraph V) {m : ℕ}
    (f : V → Fin m) :
    IsHarmoniousColoring G f ↔
      IsProperColoring G f ∧
        ∀ i j : Fin m, (G.induce {v : V | f v = i ∨ f v = j}).edgeSet.ncard ≤ 1 := by
  rw [isHarmoniousColoring_iff_induce_subsingleton]
  refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ ?_
  exact (Set.ncard_le_one (Set.toFinite _)).symm

private lemma harmoniousSet_empty_of_notMem_range {G : SimpleGraph V} {m₁ m₂ : ℕ}
    {f : V → Fin m₁} {g : Fin m₁ → Fin m₂} (hg : Function.Injective g) (hf : IsProperColoring G f)
    {i' j' : Fin m₂} (hi : ¬ ∃ i, g i = i') :
    {e ∈ G.edgeSet | ∀ v ∈ e, (g ∘ f) v = i' ∨ (g ∘ f) v = j'} = ∅ := by
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro he hmem
  induction e using Sym2.ind with
  | _ u v =>
    have hu : (g ∘ f) u = i' ∨ (g ∘ f) u = j' := hmem u (Sym2.mem_mk_left u v)
    have hv : (g ∘ f) v = i' ∨ (g ∘ f) v = j' := hmem v (Sym2.mem_mk_right u v)
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact hi ⟨f u, hu⟩
    · exact hi ⟨f u, hu⟩
    · exact hi ⟨f v, hv⟩
    · exact hf he (hg (hu.trans hv.symm))

private lemma isHarmoniousColoring_comp_inj_iff {G : SimpleGraph V} {m₁ m₂ : ℕ}
    {f : V → Fin m₁} {g : Fin m₁ → Fin m₂} (hg : Function.Injective g) :
    IsHarmoniousColoring G (g ∘ f) ↔ IsHarmoniousColoring G f := by
  rw [isHarmoniousColoring_iff, isHarmoniousColoring_iff, isProperColoring_comp_inj_iff hg]
  refine and_congr_right fun hf ↦ ⟨fun h i j ↦ ?_, fun h i' j' ↦ ?_⟩
  · have hsub : {e ∈ G.edgeSet | ∀ v ∈ e, f v = i ∨ f v = j} =
        {e ∈ G.edgeSet | ∀ v ∈ e, (g ∘ f) v = g i ∨ (g ∘ f) v = g j} := by
      ext e
      simp [hg.eq_iff]
    rw [hsub]
    exact h (g i) (g j)
  · by_cases hi : ∃ i, g i = i'
    · obtain ⟨i, rfl⟩ := hi
      by_cases hj : ∃ j, g j = j'
      · obtain ⟨j, rfl⟩ := hj
        have hsub : {e ∈ G.edgeSet | ∀ v ∈ e, (g ∘ f) v = g i ∨ (g ∘ f) v = g j} =
            {e ∈ G.edgeSet | ∀ v ∈ e, f v = i ∨ f v = j} := by
          ext e
          simp [hg.eq_iff]
        rw [hsub]
        exact h i j
      · have hemp : {e ∈ G.edgeSet | ∀ v ∈ e, (g ∘ f) v = g i ∨ (g ∘ f) v = j'} = ∅ := by
          rw [show {e ∈ G.edgeSet | ∀ v ∈ e, (g ∘ f) v = g i ∨ (g ∘ f) v = j'} =
              {e ∈ G.edgeSet | ∀ v ∈ e, (g ∘ f) v = j' ∨ (g ∘ f) v = g i} by
            ext e; simp [or_comm]]
          exact harmoniousSet_empty_of_notMem_range hg hf hj
        rw [hemp]
        exact Set.subsingleton_empty
    · rw [harmoniousSet_empty_of_notMem_range hg hf hi (j' := j')]
      exact Set.subsingleton_empty

/-- Any injective coloring of a graph is harmonious. -/
theorem IsHarmoniousColoring.of_injective {G : SimpleGraph V} {m : ℕ} {f : V → Fin m}
    (hf : Function.Injective f) : IsHarmoniousColoring G f := by
  refine ⟨IsProperColoring.of_injective hf, fun i j e₁ he₁ e₂ he₂ ↦ ?_⟩
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      rcases he₁ with ⟨h1, hm1⟩
      rcases he₂ with ⟨h2, hm2⟩
      have hne1 : u₁ ≠ v₁ := G.ne_of_adj h1
      have hne2 : u₂ ≠ v₂ := G.ne_of_adj h2
      have hu1 := hm1 u₁ (Sym2.mem_mk_left u₁ v₁)
      have hv1 := hm1 v₁ (Sym2.mem_mk_right u₁ v₁)
      have hu2 := hm2 u₂ (Sym2.mem_mk_left u₂ v₂)
      have hv2 := hm2 v₂ (Sym2.mem_mk_right u₂ v₂)
      have hfne1 : f u₁ ≠ f v₁ := hf.ne hne1
      rcases hu1 with hu1 | hu1 <;> rcases hv1 with hv1 | hv1
      · exact False.elim (hfne1 (hu1.trans hv1.symm))
      · rcases hu2 with hu2 | hu2 <;> rcases hv2 with hv2 | hv2
        · exact False.elim (hf.ne hne2 (hu2.trans hv2.symm))
        · rw [hf (hu1.trans hu2.symm), hf (hv1.trans hv2.symm)]
        · rw [hf (hu1.trans hv2.symm), hf (hv1.trans hu2.symm), Sym2.eq_swap]
        · exact False.elim (hf.ne hne2 (hu2.trans hv2.symm))
      · rcases hu2 with hu2 | hu2 <;> rcases hv2 with hv2 | hv2
        · exact False.elim (hf.ne hne2 (hu2.trans hv2.symm))
        · rw [hf (hu1.trans hv2.symm), hf (hv1.trans hu2.symm), Sym2.eq_swap]
        · rw [hf (hu1.trans hu2.symm), hf (hv1.trans hv2.symm)]
        · exact False.elim (hf.ne hne2 (hu2.trans hv2.symm))
      · exact False.elim (hfne1 (hu1.trans hv1.symm))

/-- Post-composing a harmonious coloring with an injective map yields a harmonious coloring. -/
theorem IsHarmoniousColoring.comp_inj {G : SimpleGraph V} {m₁ m₂ : ℕ} {f : V → Fin m₁}
    (hf : IsHarmoniousColoring G f) {g : Fin m₁ → Fin m₂} (hg : Function.Injective g) :
    IsHarmoniousColoring G (g ∘ f) :=
  (isHarmoniousColoring_comp_inj_iff hg).mpr hf

private lemma isHarmoniousColoring_comp_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {m : ℕ} (f : W → Fin m) :
    IsHarmoniousColoring G (f ∘ e) ↔ IsHarmoniousColoring H f := by
  rw [isHarmoniousColoring_iff, isHarmoniousColoring_iff]
  have hprop : IsProperColoring G (f ∘ e) ↔ IsProperColoring H f :=
    ⟨fun h u v hadj ↦ h (e.symm.map_adj_iff.mpr hadj) |> fun hne ↦ by
      simpa using hne, fun h u v hadj ↦ h (e.map_adj_iff.mpr hadj)⟩
  rw [hprop]
  refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ ?_
  have himg : Sym2.map (e : V → W) '' {ed ∈ G.edgeSet | ∀ v ∈ ed, (f ∘ e) v = i ∨ (f ∘ e) v = j} =
      {ed ∈ H.edgeSet | ∀ w ∈ ed, f w = i ∨ f w = j} := by
    ext ed
    induction ed using Sym2.ind with
    | _ w₁ w₂ =>
      simp only [Set.mem_image, Set.mem_ofPred_eq, mem_edgeSet, Sym2.mem_iff,
        forall_eq_or_imp, forall_eq]
      constructor
      · rintro ⟨ed', ⟨hed', hmem'⟩, heq⟩
        induction ed' using Sym2.ind with
        | _ u v =>
          rw [Sym2.map_mk] at heq
          have hu : f (e u) = i ∨ f (e u) = j := hmem' u (Sym2.mem_mk_left u v)
          have hv : f (e v) = i ∨ f (e v) = j := hmem' v (Sym2.mem_mk_right u v)
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨e.map_adj_iff.mpr hed', hu, hv⟩
          · exact ⟨e.map_adj_iff.mpr hed'.symm, hv, hu⟩
      · rintro ⟨hadj, hw₁, hw₂⟩
        refine ⟨s(e.symm w₁, e.symm w₂), ⟨e.symm.map_adj_iff.mpr hadj, ?_⟩, by simp⟩
        simp only [Sym2.mem_iff, Function.comp_apply, forall_eq_or_imp, forall_eq,
          e.apply_symm_apply]
        exact ⟨hw₁, hw₂⟩
  have hinj : Function.Injective (Sym2.map (e : V → W)) := Sym2.map.injective e.injective
  constructor
  · intro hSub
    rw [← himg]
    exact hSub.image _
  · intro hSub
    rw [← himg] at hSub
    exact Set.subsingleton_of_image hinj _ hSub

/-- Transporting a harmonious coloring along a graph isomorphism. -/
theorem IsHarmoniousColoring.of_iso {G : SimpleGraph V} {H : SimpleGraph W} {m : ℕ}
    {f : V → Fin m} (hf : IsHarmoniousColoring G f) (e : G ≃g H) :
    IsHarmoniousColoring H (f ∘ e.symm) :=
  (isHarmoniousColoring_comp_iso_iff e.symm f).mpr hf

end ProperAndHarmoniousColoring

section SharedFallingPolyHelpers

private lemma factorial_dvd_surjCount {V : Type*} (P : ∀ {m : ℕ}, (V → Fin m) → Prop)
    (hcomp : ∀ {m₁ m₂ : ℕ} {f : V → Fin m₁} {g : Fin m₁ → Fin m₂},
      Function.Injective g → (P (g ∘ f) ↔ P f))
    (r : ℕ) :
    r.factorial ∣ Nat.card {f : V → Fin r // Function.Surjective f ∧ P f} := by
  let X := {f : V → Fin r // Function.Surjective f ∧ P f}
  let act : MulAction (Equiv.Perm (Fin r)) X :=
    { smul := fun σ f ↦ ⟨σ ∘ f.1, σ.surjective.comp f.2.1, (hcomp σ.injective).mpr f.2.2⟩
      one_smul := fun _ ↦ Subtype.ext rfl
      mul_smul := fun _ _ _ ↦ Subtype.ext rfl }
  have hstab : ∀ f : X, @MulAction.stabilizer (Equiv.Perm (Fin r)) X _ act f = ⊥ := fun f ↦ by
    rw [Subgroup.eq_bot_iff_forall]
    intro σ hσ
    rw [@MulAction.mem_stabilizer_iff _ _ _ act] at hσ
    refine Equiv.Perm.ext fun y ↦ ?_
    obtain ⟨v, rfl⟩ := f.2.1 y
    have hval : σ ∘ f.1 = f.1 := congrArg Subtype.val hσ
    exact congrArg (fun g : V → Fin r ↦ g v) hval
  have heq := @MulAction.selfEquivOrbitsQuotientProd (Equiv.Perm (Fin r)) X _ act hstab
  refine ⟨Nat.card (Quotient (@MulAction.orbitRel (Equiv.Perm (Fin r)) X _ act)), ?_⟩
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin r)),
    Fintype.card_perm, Fintype.card_fin, mul_comm]

private lemma natCard_surj_congr {V : Type*} (P : ∀ {m : ℕ}, (V → Fin m) → Prop)
    {a b : ℕ} (h : a = b) :
    Nat.card {g : V → Fin a // Function.Surjective g ∧ P g} =
      Nat.card {g : V → Fin b // Function.Surjective g ∧ P g} := by
  subst h; rfl

private lemma natCard_eq_sum_surjCount_mul_choose {V : Type*} [Fintype V]
    (P : ∀ {m : ℕ}, (V → Fin m) → Prop)
    (hcomp : ∀ {m₁ m₂ : ℕ} {f : V → Fin m₁} {g : Fin m₁ → Fin m₂},
      Function.Injective g → (P (g ∘ f) ↔ P f))
    (m : ℕ) :
    Nat.card {f : V → Fin m // P f} =
      ∑ r ∈ Finset.range (Fintype.card V + 1),
        Nat.card {g : V → Fin r // Function.Surjective g ∧ P g} * m.choose r := by
  classical
  let Idx := {S : Finset (Fin m) // S.card ≤ Fintype.card V}
  have heq_sigma : {f : V → Fin m // P f} ≃
      Σ S : Idx, {g : V → Fin S.1.card // Function.Surjective g ∧ P g} :=
    { toFun := fun f ↦
        let S : Finset (Fin m) := Finset.univ.image f.1
        have hSle : S.card ≤ Fintype.card V :=
          Finset.card_image_le.trans_eq Finset.card_univ
        let φ : Fin S.card ≃o S := S.orderIsoOfFin rfl
        let g : V → Fin S.card := fun v ↦
          φ.symm ⟨f.1 v, Finset.mem_image_of_mem f.1 (Finset.mem_univ v)⟩
        have hcomp_eq : (S.orderEmbOfFin rfl) ∘ g = f.1 := by
          funext v
          exact congrArg Subtype.val (φ.apply_symm_apply
            ⟨f.1 v, Finset.mem_image_of_mem f.1 (Finset.mem_univ v)⟩)
        have hg_surj : Function.Surjective g := fun j ↦ by
          obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (φ j).2
          refine ⟨v, ?_⟩
          have hsub : (⟨f.1 v, Finset.mem_image_of_mem f.1 (Finset.mem_univ v)⟩ : S) = φ j :=
            Subtype.ext hv
          dsimp only [g]
          rw [hsub, φ.symm_apply_apply]
        have hg_P : P g := (hcomp (S.orderEmbOfFin rfl).injective).mp (hcomp_eq.symm ▸ f.2)
        ⟨⟨S, hSle⟩, ⟨g, hg_surj, hg_P⟩⟩
      invFun := fun ⟨S, g⟩ ↦
        ⟨(S.1.orderEmbOfFin rfl) ∘ g.1,
          (hcomp (S.1.orderEmbOfFin rfl).injective).mpr g.2.2⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun v ↦
        congrArg Subtype.val (((Finset.univ.image f.1).orderIsoOfFin rfl).apply_symm_apply
          ⟨f.1 v, Finset.mem_image_of_mem f.1 (Finset.mem_univ v)⟩)
      right_inv := by
        rintro ⟨⟨S, hSle⟩, ⟨g, hgs, hgP⟩⟩
        have hS' : Finset.univ.image ((S.orderEmbOfFin rfl) ∘ g) = S := by
          have himg : Finset.univ.image g = Finset.univ := by
            ext j; simp [hgs j]
          rw [← Finset.image_image, himg, Finset.image_orderEmbOfFin_univ]
        refine Sigma.ext (Subtype.ext hS') ?_
        have hheq : ∀ (S' : Finset (Fin m)) (h' : S' = S)
            (g' : V → Fin S'.card) (hg' : Function.Surjective g' ∧ P g')
            (hpt : ∀ v, (S'.orderEmbOfFin rfl) (g' v) = (S.orderEmbOfFin rfl) (g v)),
            HEq (⟨g', hg'⟩ : {g' : V → Fin S'.card // Function.Surjective g' ∧ P g'})
              (⟨g, hgs, hgP⟩ : {g : V → Fin S.card // Function.Surjective g ∧ P g}) := by
          rintro S' rfl g' hg' hpt
          rw [heq_iff_eq]
          exact Subtype.ext (funext fun v ↦ (S'.orderEmbOfFin rfl).injective (hpt v))
        refine hheq _ hS' _ _ fun v ↦ ?_
        exact congrArg Subtype.val
          (((Finset.univ.image ((S.orderEmbOfFin rfl) ∘ g)).orderIsoOfFin rfl).apply_symm_apply
            ⟨(S.orderEmbOfFin rfl) (g v),
              Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩) }
  let U : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card ≤ Fintype.card V)
  have hmaps : ∀ S ∈ U, S.card ∈ Finset.range (Fintype.card V + 1) := fun S hS ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2)
  rw [Nat.card_congr heq_sigma, ← Fintype.card_eq_nat_card, Fintype.card_sigma]
  have hfib_card : ∀ S : Idx,
      Fintype.card {g : V → Fin S.1.card // Function.Surjective g ∧ P g} =
        Nat.card {g : V → Fin S.1.card // Function.Surjective g ∧ P g} :=
    fun _ ↦ Fintype.card_eq_nat_card
  simp_rw [hfib_card]
  rw [← Finset.sum_subtype U (fun _ ↦ by simp [U])
    (fun S : Finset (Fin m) ↦ Nat.card {g : V → Fin S.card // Function.Surjective g ∧ P g})]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ Fintype.card V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hcongr : ∑ S ∈ U.filter (fun S ↦ S.card = r),
        Nat.card {g : V → Fin S.card // Function.Surjective g ∧ P g} =
      ∑ _S ∈ U.filter (fun S ↦ S.card = r),
        Nat.card {g : V → Fin r // Function.Surjective g ∧ P g} :=
    Finset.sum_congr rfl fun S hS ↦
      natCard_surj_congr P (Finset.mem_filter.mp hS).2
  have hfilt : (U.filter fun S ↦ S.card = r) = (Finset.univ : Finset (Fin m)).powersetCard r := by
    ext S
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hrle, h⟩⟩
  rw [hcongr, hfilt, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, mul_comm]

private lemma fallingPoly_eval_nat {V : Type*} [Fintype V]
    (P : ∀ {m : ℕ}, (V → Fin m) → Prop)
    (hcomp : ∀ {m₁ m₂ : ℕ} {f : V → Fin m₁} {g : Fin m₁ → Fin m₂},
      Function.Injective g → (P (g ∘ f) ↔ P f))
    (m : ℕ) :
    (∑ r ∈ Finset.range (Fintype.card V + 1),
      Polynomial.C ((Nat.card {g : V → Fin r // Function.Surjective g ∧ P g} /
          r.factorial : ℕ) : ℤ) *
        ∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℤ))).eval (m : ℤ) =
      (Nat.card {f : V → Fin m // P f} : ℤ) := by
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  have hterm : ∀ r ∈ Finset.range (Fintype.card V + 1),
      ((Nat.card {g : V → Fin r // Function.Surjective g ∧ P g} / r.factorial : ℕ) : ℤ) *
        ∏ j ∈ Finset.range r, ((m : ℤ) - (j : ℤ)) =
      ((Nat.card {g : V → Fin r // Function.Surjective g ∧ P g} * m.choose r : ℕ) : ℤ) := by
    intro r _
    rw [Finset.prod_range_natCast_sub, ← Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_factorial_mul_choose, ← Nat.cast_mul]
    congr 1
    have hdvd := factorial_dvd_surjCount P hcomp r
    calc (Nat.card {g : V → Fin r // Function.Surjective g ∧ P g} / r.factorial) *
          (r.factorial * m.choose r)
        = (Nat.card {g : V → Fin r // Function.Surjective g ∧ P g} / r.factorial * r.factorial) *
            m.choose r := by ring
      _ = Nat.card {g : V → Fin r // Function.Surjective g ∧ P g} * m.choose r := by
            rw [Nat.div_mul_cancel hdvd]
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, natCard_eq_sum_surjCount_mul_choose P hcomp m]

private lemma fallingPoly_eq_prod_of_iff_injective {V : Type*} [Fintype V]
    (P : ∀ {m : ℕ}, (V → Fin m) → Prop)
    (hcomp : ∀ {m₁ m₂ : ℕ} {f : V → Fin m₁} {g : Fin m₁ → Fin m₂},
      Function.Injective g → (P (g ∘ f) ↔ P f))
    (hinj : ∀ {m : ℕ} (f : V → Fin m), P f ↔ Function.Injective f) :
    (∑ r ∈ Finset.range (Fintype.card V + 1),
      Polynomial.C ((Nat.card {g : V → Fin r // Function.Surjective g ∧ P g} /
          r.factorial : ℕ) : ℤ) *
        ∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℤ))) =
      ∏ j ∈ Finset.range (Fintype.card V), (Polynomial.X - Polynomial.C (j : ℤ)) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have hnat : ∀ m : ℕ,
      (∑ r ∈ Finset.range (Fintype.card V + 1),
        Polynomial.C ((Nat.card {g : V → Fin r // Function.Surjective g ∧ P g} /
            r.factorial : ℕ) : ℤ) *
          ∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℤ))).eval (m : ℤ) =
        (∏ j ∈ Finset.range (Fintype.card V),
          (Polynomial.X - Polynomial.C (j : ℤ))).eval (m : ℤ) := by
    intro m
    rw [fallingPoly_eval_nat P hcomp m]
    have hcard : Nat.card {f : V → Fin m // P f} = m.descFactorial (Fintype.card V) := by
      have heq : {f : V → Fin m // P f} ≃ (V ↪ Fin m) :=
        { toFun := fun f ↦ ⟨f.1, (hinj f.1).mp f.2⟩
          invFun := fun f ↦ ⟨f.1, (hinj f.1).mpr f.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
        Fintype.card_fin]
    rw [hcard]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Finset.prod_range_natCast_sub, ← Nat.descFactorial_eq_prod_range]
  refine (Set.infinite_range_of_injective Nat.cast_injective).mono fun x hx ↦ ?_
  rcases hx with ⟨m, rfl⟩
  exact hnat m

private lemma surjCount_congr_of_equiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H)
    {P : ∀ {m : ℕ}, (V → Fin m) → Prop} {Q : ∀ {m : ℕ}, (W → Fin m) → Prop}
    (hPQ : ∀ {m : ℕ} (f : W → Fin m), Q f ↔ P (f ∘ e)) (r : ℕ) :
    Nat.card {f : V → Fin r // Function.Surjective f ∧ P f} =
      Nat.card {f : W → Fin r // Function.Surjective f ∧ Q f} := by
  refine Nat.card_congr
    { toFun := fun f ↦ ⟨f.1 ∘ e.symm, f.2.1.comp e.symm.surjective,
        (hPQ (f.1 ∘ e.symm)).mpr (by simpa [Function.comp_assoc] using f.2.2)⟩
      invFun := fun g ↦ ⟨g.1 ∘ e, g.2.1.comp e.surjective, (hPQ g.1).mp g.2.2⟩
      left_inv := fun f ↦ Subtype.ext (funext fun v ↦ by simp)
      right_inv := fun g ↦ Subtype.ext (funext fun w ↦ by simp) }

private lemma tendsto_unlabeledGraphCount_atTop :
    Tendsto (fun n ↦ (unlabeledGraphCount n : ℝ)) atTop atTop := by
  have hbound : ∀ n ≥ 5, n * n.factorial ≤ 2 ^ n.choose 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have h4m : 4 * m ≤ 2 ^ m := by
        clear ih
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ k hk ihk =>
          calc 4 * (k + 1) ≤ 2 * (4 * k) := by omega
            _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ihk
            _ = 2 ^ (k + 1) := by ring
      have hsq : (m + 1) ^ 2 ≤ m * 2 ^ m := by
        calc (m + 1) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = m * (4 * m) := by ring
          _ ≤ m * 2 ^ m := Nat.mul_le_mul_left m h4m
      have hch : (m + 1).choose 2 = m.choose 2 + m := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      calc (m + 1) * (m + 1).factorial = (m + 1) ^ 2 * m.factorial := by
            rw [Nat.factorial_succ]; ring
        _ ≤ (m * 2 ^ m) * m.factorial := Nat.mul_le_mul_right m.factorial hsq
        _ = 2 ^ m * (m * m.factorial) := by ring
        _ ≤ 2 ^ m * 2 ^ m.choose 2 := Nat.mul_le_mul_left (2 ^ m) ih
        _ = 2 ^ (m + 1).choose 2 := by rw [hch, add_comm, pow_add]
  have hdiv_atTop :
      Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 5] with n hn
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [le_div_iff₀ hfac]
    exact_mod_cast hbound n hn
  exact isEquivalent_unlabeledGraphCount.symm.tendsto_atTop hdiv_atTop

private lemma weaklyDistinguishing_of_almostAll_orderInvariant
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ} (hP : IsGraphPolynomial P)
    {C : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (hC_iso : ∀ {n : ℕ} {G H : SimpleGraph (Fin n)}, G ≃g H → (C G ↔ C H))
    (hC_aa : AlmostAll C)
    (hP_inv : ∀ {n : ℕ} {G H : SimpleGraph (Fin n)}, C G → C H → P G = P H) :
    WeaklyDistinguishing P := by
  rw [weaklyDistinguishing_iff]
  have hC_aaU : AlmostAllUnlabeled (liftUnlabeled C) :=
    almostAllUnlabeled_of_almostAll hC_iso hC_aa
  have hU_le : ∀ n : ℕ, uniqueGraphInCount P C n ≤ 1 := fun n ↦ by
    classical
    rw [uniqueGraphInCount_def, unlabeledCount_def, ← Fintype.card_eq_nat_card]
    refine Fintype.card_le_one_iff_subsingleton.mpr ⟨fun ⟨x₁, hx₁U, hx₁C⟩ ⟨x₂, hx₂U, hx₂C⟩ ↦ ?_⟩
    refine Subtype.ext ?_
    induction x₁ using Quotient.inductionOn with
    | _ G₁ =>
      induction x₂ using Quotient.inductionOn with
      | _ G₂ =>
        have hU₁ : IsPUnique P G₁ :=
          (liftUnlabeled_mk (fun e ↦ Iso.isPUnique_iff hP e) G₁).mp hx₁U
        have hC₁ : C G₁ := (liftUnlabeled_mk hC_iso G₁).mp hx₁C
        have hC₂ : C G₂ := (liftUnlabeled_mk hC_iso G₂).mp hx₂C
        exact Quotient.sound ((isoSetoid_iff G₁ G₂).mpr (hU₁ n G₂ (hP_inv hC₁ hC₂)))
  have hsplit : ∀ n : ℕ,
      (uniqueGraphCount P n : ℝ) / (unlabeledGraphCount n : ℝ) ≤
        1 / (unlabeledGraphCount n : ℝ) +
          (1 - (unlabeledCount (liftUnlabeled C) n : ℝ) / (unlabeledGraphCount n : ℝ)) := by
    intro n
    have hsplit_nat := unlabeledCount_inter_add_sdiff
      (liftUnlabeled (fun G ↦ IsPUnique P G)) (liftUnlabeled C) n
    have hnot_add := unlabeledCount_add_not (liftUnlabeled C) n
    have h1 : uniqueGraphInCount P C n =
        unlabeledCount (fun x ↦ liftUnlabeled (fun G ↦ IsPUnique P G) x ∧ liftUnlabeled C x) n :=
      rfl
    have h2 : unlabeledCount
        (fun x ↦ liftUnlabeled (fun G ↦ IsPUnique P G) x ∧ ¬ liftUnlabeled C x) n ≤
        unlabeledCount (fun x ↦ ¬ liftUnlabeled C x) n :=
      unlabeledCount_mono fun _ h ↦ h.2
    have hle_nat : uniqueGraphCount P n ≤ 1 + unlabeledCount (fun x ↦ ¬ liftUnlabeled C x) n := by
      rw [uniqueGraphCount_def, ← hsplit_nat, ← h1]
      exact Nat.add_le_add (hU_le n) h2
    have hu_pos : (0 : ℝ) < (unlabeledGraphCount n : ℝ) :=
      Nat.cast_pos.mpr (unlabeledGraphCount_pos n)
    have hsum_real : (unlabeledCount (liftUnlabeled C) n : ℝ) +
        (unlabeledCount (fun x ↦ ¬ liftUnlabeled C x) n : ℝ) =
        (unlabeledGraphCount n : ℝ) := by
      exact_mod_cast hnot_add
    have hle_real : (uniqueGraphCount P n : ℝ) ≤
        1 + ((unlabeledGraphCount n : ℝ) - (unlabeledCount (liftUnlabeled C) n : ℝ)) := by
      have : (uniqueGraphCount P n : ℝ) ≤
          1 + (unlabeledCount (fun x ↦ ¬ liftUnlabeled C x) n : ℝ) := by
        exact_mod_cast hle_nat
      linarith
    rw [div_le_iff₀ hu_pos]
    calc (uniqueGraphCount P n : ℝ)
        ≤ 1 + ((unlabeledGraphCount n : ℝ) - (unlabeledCount (liftUnlabeled C) n : ℝ)) := hle_real
      _ = (1 / (unlabeledGraphCount n : ℝ) +
            (1 - (unlabeledCount (liftUnlabeled C) n : ℝ) / (unlabeledGraphCount n : ℝ))) *
            (unlabeledGraphCount n : ℝ) := by
          field_simp [hu_pos.ne']
  have hlim1 : Tendsto (fun n ↦ 1 / (unlabeledGraphCount n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_unlabeledGraphCount_atTop
  have hlim2 : Tendsto
      (fun n ↦ 1 - (unlabeledCount (liftUnlabeled C) n : ℝ) / (unlabeledGraphCount n : ℝ))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (almostAllUnlabeled_iff.mp hC_aaU)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hlim1.add hlim2)
    (Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall hsplit)

end SharedFallingPolyHelpers

section HarmoniousPolynomial

variable {V W : Type*}

/-- The number of surjective harmonious `r`-colorings of a finite simple graph `G`. -/
@[expose]
noncomputable def harmoniousSurjCount (G : SimpleGraph V) [Fintype V] (r : ℕ) : ℕ :=
  let _ : Fintype {f : V → Fin r // Function.Surjective f ∧ IsHarmoniousColoring G f} := by
    classical exact Fintype.ofFinite _
  Fintype.card {f : V → Fin r // Function.Surjective f ∧ IsHarmoniousColoring G f}

/-- Definitional unfolding lemma for `harmoniousSurjCount`. -/
theorem harmoniousSurjCount_def (G : SimpleGraph V) [Fintype V] (r : ℕ) :
    harmoniousSurjCount G r =
      Nat.card {f : V → Fin r // Function.Surjective f ∧ IsHarmoniousColoring G f} := by
  dsimp only [harmoniousSurjCount]
  rw [Fintype.card_eq_nat_card]

/-- `r!` divides `harmoniousSurjCount G r` because `Equiv.Perm (Fin r)` acts freely on
surjective harmonious `r`-colorings of `G`. -/
theorem factorial_dvd_harmoniousSurjCount (G : SimpleGraph V) [Fintype V] (r : ℕ) :
    r.factorial ∣ harmoniousSurjCount G r := by
  rw [harmoniousSurjCount_def]
  exact factorial_dvd_surjCount (IsHarmoniousColoring G)
    (fun hg ↦ isHarmoniousColoring_comp_inj_iff hg) r

/-- The **harmonious polynomial** $\chi_{\mathrm{harm}}(G, X) \in \mathbb{Z}[X]$ of a finite
simple graph `G`. -/
@[expose]
noncomputable def harmoniousPoly (G : SimpleGraph V) [Fintype V] : Polynomial ℤ :=
  ∑ r ∈ Finset.range (Fintype.card V + 1),
    Polynomial.C ((harmoniousSurjCount G r / r.factorial : ℕ) : ℤ) *
      ∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℤ))

/-- Definitional unfolding lemma for `harmoniousPoly`. -/
theorem harmoniousPoly_def (G : SimpleGraph V) [Fintype V] :
    harmoniousPoly G =
      ∑ r ∈ Finset.range (Fintype.card V + 1),
        Polynomial.C ((harmoniousSurjCount G r / r.factorial : ℕ) : ℤ) *
          ∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℤ)) := rfl

/-- Evaluating `harmoniousPoly G` at a natural number `m` counts the harmonious `m`-colorings
of `G`. -/
theorem harmoniousPoly_eval_nat (G : SimpleGraph V) [Fintype V] (m : ℕ) :
    (harmoniousPoly G).eval (m : ℤ) =
      (Nat.card {f : V → Fin m // IsHarmoniousColoring G f} : ℤ) := by
  rw [harmoniousPoly_def]
  simp_rw [harmoniousSurjCount_def]
  exact fallingPoly_eval_nat (IsHarmoniousColoring G)
    (fun hg ↦ isHarmoniousColoring_comp_inj_iff hg) m

/-- Isomorphic finite simple graphs have equal harmonious polynomials. -/
theorem harmoniousPoly_congr [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : harmoniousPoly G = harmoniousPoly H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  rw [harmoniousPoly_def, harmoniousPoly_def, hcard]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcnt : harmoniousSurjCount G r = harmoniousSurjCount H r := by
    rw [harmoniousSurjCount_def, harmoniousSurjCount_def]
    exact surjCount_congr_of_equiv e (fun f ↦ (isHarmoniousColoring_comp_iso_iff e f).symm) r
  rw [hcnt]

/-- The harmonious polynomial defines a graph polynomial on `SimpleGraph (Fin n)`. -/
theorem isGraphPolynomial_harmoniousPoly :
    IsGraphPolynomial (fun {n} (G : SimpleGraph (Fin n)) ↦ harmoniousPoly G) :=
  fun ⟨e⟩ ↦ harmoniousPoly_congr e

/-- If `G` satisfies `HasCommonCliqueExt 1`, then every harmonious coloring of `G` is
injective. -/
theorem isHarmoniousColoring_injective_of_hasCommonCliqueExt {G : SimpleGraph V}
    (hG : G.HasCommonCliqueExt 1) {m : ℕ} {f : V → Fin m} (hf : IsHarmoniousColoring G f) :
    Function.Injective f := by
  intro u v huv
  by_contra hne
  obtain ⟨S, hScard, huS, hvS, hcU, hcV⟩ := hG u v
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hScard
  have huw_ne : u ≠ w := fun h ↦ huS (h ▸ Finset.mem_singleton_self w)
  have hvw_ne : v ≠ w := fun h ↦ hvS (h ▸ Finset.mem_singleton_self w)
  have huw : G.Adj u w :=
    hcU (Set.mem_insert u _) (Set.mem_insert_of_mem u (Finset.mem_singleton_self w)) huw_ne
  have hvw : G.Adj v w :=
    hcV (Set.mem_insert v _) (Set.mem_insert_of_mem v (Finset.mem_singleton_self w)) hvw_ne
  have he_ne : s(u, w) ≠ s(v, w) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact hvw_ne rfl
  have hmem1 : s(u, w) ∈ {e ∈ G.edgeSet | ∀ x ∈ e, f x = f u ∨ f x = f w} := by
    refine ⟨huw, fun x hx ↦ ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hmem2 : s(v, w) ∈ {e ∈ G.edgeSet | ∀ x ∈ e, f x = f u ∨ f x = f w} := by
    refine ⟨hvw, fun x hx ↦ ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact Or.inl huv.symm
    · exact Or.inr rfl
  exact he_ne (hf.2 (f u) (f w) hmem1 hmem2)

/-- For a graph satisfying `HasCommonCliqueExt 1`, a coloring is harmonious if and only if it is
injective. -/
theorem isHarmoniousColoring_iff_injective_of_hasCommonCliqueExt {G : SimpleGraph V}
    (hG : G.HasCommonCliqueExt 1) {m : ℕ} (f : V → Fin m) :
    IsHarmoniousColoring G f ↔ Function.Injective f :=
  ⟨isHarmoniousColoring_injective_of_hasCommonCliqueExt hG, IsHarmoniousColoring.of_injective⟩

/-- If a finite graph `G` satisfies `HasCommonCliqueExt 1`, then its harmonious polynomial equals
the falling factorial $\prod_{j=0}^{|V|-1} (X - j)$. -/
theorem harmoniousPoly_eq_fallingFactorial_of_hasCommonCliqueExt [Fintype V] {G : SimpleGraph V}
    (hG : G.HasCommonCliqueExt 1) :
    harmoniousPoly G =
      ∏ j ∈ Finset.range (Fintype.card V), (Polynomial.X - Polynomial.C (j : ℤ)) := by
  rw [harmoniousPoly_def]
  simp_rw [harmoniousSurjCount_def]
  exact fallingPoly_eq_prod_of_iff_injective (IsHarmoniousColoring G)
    (fun hg ↦ isHarmoniousColoring_comp_inj_iff hg)
    (isHarmoniousColoring_iff_injective_of_hasCommonCliqueExt hG)

/-- The harmonious polynomial $\chi_{\mathrm{harm}}$ is weakly distinguishing. -/
theorem theorem_harmonious :
    WeaklyDistinguishing (fun {n} (G : SimpleGraph (Fin n)) ↦ harmoniousPoly G) :=
  weaklyDistinguishing_of_almostAll_orderInvariant isGraphPolynomial_harmoniousPoly
    (fun e ↦ e.hasCommonCliqueExt_iff 1) (almostAll_hasCommonCliqueExt 1)
    fun hG₁ hG₂ ↦ (harmoniousPoly_eq_fallingFactorial_of_hasCommonCliqueExt hG₁).trans
      (harmoniousPoly_eq_fallingFactorial_of_hasCommonCliqueExt hG₂).symm

/-- Almost all labeled simple graphs have a $\chi_{\mathrm{harm}}$-mate. -/
theorem theorem_harmonious_almostAll :
    AlmostAll (fun {n} (G : SimpleGraph (Fin n)) ↦
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        IsPMate (fun {k} (K : SimpleGraph (Fin k)) ↦ harmoniousPoly K) G H) :=
  (weaklyDistinguishing_iff_almostAll_hasPMate isGraphPolynomial_harmoniousPoly).mp
    theorem_harmonious

/-- Almost all unlabeled simple graphs have a $\chi_{\mathrm{harm}}$-mate. -/
theorem theorem_harmonious_almostAllUnlabeled :
    AlmostAllUnlabeled (liftUnlabeled (fun {n} (G : SimpleGraph (Fin n)) ↦
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        IsPMate (fun {k} (K : SimpleGraph (Fin k)) ↦ harmoniousPoly K) G H)) :=
  (weaklyDistinguishing_iff_almostAllUnlabeled_hasPMate isGraphPolynomial_harmoniousPoly).mp
    theorem_harmonious

private lemma hasCommonCliqueExt_top_deleteEdge (k : ℕ) :
    ((⊤ : SimpleGraph (Fin (k + 3))).deleteEdges {s(0, 1)}).HasCommonCliqueExt k := by
  classical
  intro u v
  let bad : Fin (k + 3) := if u = 0 ∨ v = 0 then 1 else 0
  have hle : k ≤ (Finset.univ \ {u, v, bad}).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h3 : ({u, v, bad} : Finset (Fin (k + 3))).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
  have hnot_bad : bad ∉ S := fun h ↦
    (Finset.mem_sdiff.mp (hSsub h)).2 (by simp)
  have huS : u ∉ S := fun h ↦ (Finset.mem_sdiff.mp (hSsub h)).2 (by simp)
  have hvS : v ∉ S := fun h ↦ (Finset.mem_sdiff.mp (hSsub h)).2 (by simp)
  have h01_ne : (0 : Fin (k + 3)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hclique : ∀ w : Fin (k + 3), (w = u ∨ w = v) →
      ((⊤ : SimpleGraph (Fin (k + 3))).deleteEdges {s(0, 1)}).IsClique (insert w (S : Set _)) := by
    intro w hw x hx y hy hxy
    rw [deleteEdges_adj, top_adj]
    refine ⟨hxy, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or, not_and]
    have havoid : ¬ (0 ∈ insert w (S : Set (Fin (k + 3))) ∧
        1 ∈ insert w (S : Set (Fin (k + 3)))) := by
      rintro ⟨h0, h1⟩
      rcases h0 with h0w | h0S <;> rcases h1 with h1w | h1S
      · exact h01_ne (h0w.trans h1w.symm)
      · rcases hw with rfl | rfl
        · exact hnot_bad (by simpa [bad, h0w.symm] using h1S)
        · exact hnot_bad (by simpa [bad, h0w.symm] using h1S)
      · by_cases huv0 : u = 0 ∨ v = 0
        · rcases huv0 with rfl | rfl
          · rcases hw with rfl | rfl
            · exact h01_ne h1w.symm
            · exact huS h0S
          · rcases hw with rfl | rfl
            · exact hvS h0S
            · exact h01_ne h1w.symm
        · have hbad : bad = 0 := by simp [bad, huv0]
          exact hnot_bad (hbad ▸ h0S)
      · by_cases huv0 : u = 0 ∨ v = 0
        · exact hnot_bad (by simpa [bad, huv0] using h1S)
        · exact hnot_bad (by simpa [bad, huv0] using h0S)
    refine ⟨fun hx0 hy1 ↦ havoid ⟨hx0 ▸ hx, hy1 ▸ hy⟩,
      fun hx1 hy0 ↦ havoid ⟨hy0 ▸ hy, hx1 ▸ hx⟩⟩
  exact ⟨S, hScard, huS, hvS, hclique u (Or.inl rfl), hclique v (Or.inr rfl)⟩

private lemma not_iso_top_deleteEdge (n : ℕ) (hn : 2 ≤ n) :
    ¬ Nonempty ((⊤ : SimpleGraph (Fin n)) ≃g
      ((⊤ : SimpleGraph (Fin n)).deleteEdges {s(⟨0, by omega⟩, ⟨1, by omega⟩)})) := by
  classical
  rintro ⟨e⟩
  have hcard : (⊤ : SimpleGraph (Fin n)).edgeFinset.card =
      ((⊤ : SimpleGraph (Fin n)).deleteEdges {s(⟨0, by omega⟩, ⟨1, by omega⟩)}).edgeFinset.card :=
    e.card_edgeFinset_eq
  let e01 : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
  have h01_mem : e01 ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    rw [mem_edgeFinset, mem_edgeSet, top_adj]
    intro h
    have := congrArg Fin.val h
    simp at this
  have hdel : ((⊤ : SimpleGraph (Fin n)).deleteEdges {e01}).edgeFinset =
      (⊤ : SimpleGraph (Fin n)).edgeFinset.erase e01 := by
    ext ed
    simp [mem_edgeFinset, edgeSet_deleteEdges, Finset.mem_erase, and_comm]
  rw [hdel, Finset.card_erase_of_mem h01_mem] at hcard
  have hpos : 0 < (⊤ : SimpleGraph (Fin n)).edgeFinset.card :=
    Finset.card_pos.mpr ⟨_, h01_mem⟩
  omega

/-- Concrete non-isomorphic $\chi_{\mathrm{harm}}$-mates on `Fin 4`: $K_4$ and $K_4 - e$ both
satisfy `HasCommonCliqueExt 1` and share the falling-factorial harmonious polynomial. -/
theorem isPMate_harmoniousPoly_top_deleteEdge_fin_four :
    IsPMate (fun {n} (G : SimpleGraph (Fin n)) ↦ harmoniousPoly G)
      (⊤ : SimpleGraph (Fin 4))
      ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}) := by
  refine ⟨?_, not_iso_top_deleteEdge 4 (by decide)⟩
  dsimp only
  rw [harmoniousPoly_eq_fallingFactorial_of_hasCommonCliqueExt
      (hasCommonCliqueExt_top_of_lt (by decide : 1 + 1 < Fintype.card (Fin 4))),
    harmoniousPoly_eq_fallingFactorial_of_hasCommonCliqueExt
      (hasCommonCliqueExt_top_deleteEdge 1)]

end HarmoniousPolynomial

section KHarmoniousColoring

variable {V W : Type*}

/-- A vertex coloring `f : V → Fin m` of a simple graph `G` is **`k`-harmonious** if it is
proper and every `k`-element subset of colors appears as the image of at most one `k`-clique of
`G`. -/
@[expose]
def IsKHarmoniousColoring (G : SimpleGraph V) (k : ℕ) {m : ℕ} (f : V → Fin m) : Prop :=
  IsProperColoring G f ∧
    ∀ ⦃A B : Finset V⦄, G.IsNClique k A → G.IsNClique k B → A.image f = B.image f → A = B

/-- Definitional unfolding lemma for `IsKHarmoniousColoring`. -/
theorem isKHarmoniousColoring_def (G : SimpleGraph V) (k : ℕ) {m : ℕ} (f : V → Fin m) :
    IsKHarmoniousColoring G k f =
      (IsProperColoring G f ∧
        ∀ ⦃A B : Finset V⦄, G.IsNClique k A → G.IsNClique k B → A.image f = B.image f → A = B) :=
  rfl

/-- Characterization of `IsKHarmoniousColoring`. -/
@[simp, grind =]
theorem isKHarmoniousColoring_iff (G : SimpleGraph V) (k : ℕ) {m : ℕ} (f : V → Fin m) :
    IsKHarmoniousColoring G k f ↔
      IsProperColoring G f ∧
        ∀ ⦃A B : Finset V⦄, G.IsNClique k A → G.IsNClique k B → A.image f = B.image f → A = B :=
  Iff.rfl

private lemma card_image_isNClique {G : SimpleGraph V} {k m : ℕ} {f : V → Fin m}
    (hf : IsProperColoring G f) {A : Finset V} (hA : G.IsNClique k A) :
    (A.image f).card = k := by
  rw [Finset.card_image_of_injOn, hA.card_eq]
  intro u hu v hv huv
  by_contra hne
  exact hf (hA.isClique hu hv hne) huv

/-- Characterization of `IsKHarmoniousColoring` on finite graphs: every `k`-element
color subset appears as the color set of at most one `k`-clique of `G`. -/
theorem isKHarmoniousColoring_iff_forall_colorSet [Finite V] (G : SimpleGraph V) (k : ℕ)
    {m : ℕ} (f : V → Fin m) :
    IsKHarmoniousColoring G k f ↔
      IsProperColoring G f ∧
        ∀ S : Finset (Fin m), S.card = k →
          ({A : Finset V | G.IsNClique k A ∧ A.image f = S}).ncard ≤ 1 := by
  rw [isKHarmoniousColoring_iff]
  refine and_congr_right fun hf ↦ ⟨fun h S _ ↦ ?_, fun h A B hA hB heq ↦ ?_⟩
  · refine (Set.ncard_le_one (Set.toFinite _)).mpr fun A hA B hB ↦ ?_
    exact h hA.1 hB.1 (hA.2.trans hB.2.symm)
  · have hsub := (Set.ncard_le_one (Set.toFinite _)).mp
      (h (A.image f) (card_image_isNClique hf hA))
    exact hsub A ⟨hA, rfl⟩ B ⟨hB, heq.symm⟩

private lemma image_pair_eq_of_proper [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {f : V → Fin m} (hf : IsProperColoring G f) {u v : V} (hadj : G.Adj u v) {i j : Fin m}
    (hu : f u = i ∨ f u = j) (hv : f v = i ∨ f v = j) :
    ({u, v} : Finset V).image f = {i, j} := by
  have hne : f u ≠ f v := hf hadj
  ext c
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact False.elim (hne (hu.trans hv.symm))
  · constructor
    · rintro ⟨w, rfl | rfl, rfl⟩ <;> simp [hu, hv]
    · rintro (rfl | rfl); exacts [⟨u, Or.inl rfl, hu⟩, ⟨v, Or.inr rfl, hv⟩]
  · constructor
    · rintro ⟨w, rfl | rfl, rfl⟩ <;> simp [hu, hv]
    · rintro (rfl | rfl); exacts [⟨v, Or.inr rfl, hv⟩, ⟨u, Or.inl rfl, hu⟩]
  · exact False.elim (hne (hu.trans hv.symm))

/-- For any simple graph, `2`-harmonious colorings coincide with harmonious colorings. -/
theorem isKHarmoniousColoring_two_iff (G : SimpleGraph V) {m : ℕ} (f : V → Fin m) :
    IsKHarmoniousColoring G 2 f ↔ IsHarmoniousColoring G f := by
  classical
  rw [isKHarmoniousColoring_iff, isHarmoniousColoring_iff]
  refine and_congr_right fun hf ↦ ⟨fun h i j e₁ he₁ e₂ he₂ ↦ ?_, fun h A B hA hB heq ↦ ?_⟩
  · induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        rcases he₁ with ⟨hadj1, hmem1⟩
        rcases he₂ with ⟨hadj2, hmem2⟩
        have hc1 : G.IsNClique 2 {u₁, v₁} := by
          rw [isNClique_iff, Finset.card_pair (G.ne_of_adj hadj1)]
          refine ⟨fun x hx y hy hxy ↦ ?_, rfl⟩
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact False.elim (hxy rfl)
          · exact hadj1
          · exact hadj1.symm
          · exact False.elim (hxy rfl)
        have hc2 : G.IsNClique 2 {u₂, v₂} := by
          rw [isNClique_iff, Finset.card_pair (G.ne_of_adj hadj2)]
          refine ⟨fun x hx y hy hxy ↦ ?_, rfl⟩
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact False.elim (hxy rfl)
          · exact hadj2
          · exact hadj2.symm
          · exact False.elim (hxy rfl)
        have himg1 := image_pair_eq_of_proper hf hadj1
          (hmem1 u₁ (Sym2.mem_mk_left u₁ v₁)) (hmem1 v₁ (Sym2.mem_mk_right u₁ v₁))
        have himg2 := image_pair_eq_of_proper hf hadj2
          (hmem2 u₂ (Sym2.mem_mk_left u₂ v₂)) (hmem2 v₂ (Sym2.mem_mk_right u₂ v₂))
        have hset : ({u₁, v₁} : Finset V) = {u₂, v₂} := h hc1 hc2 (himg1.trans himg2.symm)
        have hu₁ : u₁ = u₂ ∨ u₁ = v₂ := by
          simpa [Finset.ext_iff] using (Finset.ext_iff.mp hset u₁).mp (Finset.mem_insert_self u₁ _)
        have hv₁ : v₁ = u₂ ∨ v₁ = v₂ := by
          simpa [Finset.ext_iff] using (Finset.ext_iff.mp hset v₁).mp
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁))
        have hne1 : u₁ ≠ v₁ := G.ne_of_adj hadj1
        rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
        · exact False.elim (hne1 rfl)
        · rfl
        · exact Sym2.eq_swap
        · exact False.elim (hne1 rfl)
  · obtain ⟨u₁, v₁, hne1, rfl⟩ := Finset.card_eq_two.mp hA.card_eq
    obtain ⟨u₂, v₂, hne2, rfl⟩ := Finset.card_eq_two.mp hB.card_eq
    have hadj1 : G.Adj u₁ v₁ :=
      hA.isClique (Finset.mem_insert_self u₁ _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)) hne1
    have hadj2 : G.Adj u₂ v₂ :=
      hB.isClique (Finset.mem_insert_self u₂ _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)) hne2
    have himg2 : ({u₂, v₂} : Finset V).image f = {f u₁, f v₁} := by
      rw [← heq]
      ext c
      simp
    have hu₂ : f u₂ = f u₁ ∨ f u₂ = f v₁ := by
      have hm := (Finset.ext_iff.mp himg2 (f u₂)).mp
        (Finset.mem_image_of_mem f (Finset.mem_insert_self u₂ _))
      simpa using hm
    have hv₂ : f v₂ = f u₁ ∨ f v₂ = f v₁ := by
      have hm := (Finset.ext_iff.mp himg2 (f v₂)).mp
        (Finset.mem_image_of_mem f (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)))
      simpa using hm
    have hmem1 : s(u₁, v₁) ∈ {e ∈ G.edgeSet | ∀ x ∈ e, f x = f u₁ ∨ f x = f v₁} := by
      refine ⟨hadj1, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hmem2 : s(u₂, v₂) ∈ {e ∈ G.edgeSet | ∀ x ∈ e, f x = f u₁ ∨ f x = f v₁} := by
      refine ⟨hadj2, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hu₂
      · exact hv₂
    have he_eq : s(u₁, v₁) = s(u₂, v₂) := h (f u₁) (f v₁) hmem1 hmem2
    rcases Sym2.eq_iff.mp he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Finset.pair_comm u₁ v₁

private lemma isKHarmoniousColoring_comp_inj_iff {G : SimpleGraph V} {k m₁ m₂ : ℕ}
    {f : V → Fin m₁} {g : Fin m₁ → Fin m₂} (hg : Function.Injective g) :
    IsKHarmoniousColoring G k (g ∘ f) ↔ IsKHarmoniousColoring G k f := by
  classical
  rw [isKHarmoniousColoring_iff, isKHarmoniousColoring_iff, isProperColoring_comp_inj_iff hg]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h A B hA hB heq
    apply h hA hB
    rw [← Finset.image_image, ← Finset.image_image, heq]
  · intro h A B hA hB heq
    apply h hA hB
    rw [← Finset.image_image, ← Finset.image_image] at heq
    exact Finset.image_injective hg heq

/-- Any injective coloring of a graph is `k`-harmonious for every `k`. -/
theorem IsKHarmoniousColoring.of_injective {G : SimpleGraph V} {k m : ℕ} {f : V → Fin m}
    (hf : Function.Injective f) : IsKHarmoniousColoring G k f :=
  ⟨IsProperColoring.of_injective hf, fun _ _ _ _ heq ↦ Finset.image_injective hf heq⟩

/-- Post-composing a `k`-harmonious coloring with an injective map yields a `k`-harmonious
coloring. -/
theorem IsKHarmoniousColoring.comp_inj {G : SimpleGraph V} {k m₁ m₂ : ℕ} {f : V → Fin m₁}
    (hf : IsKHarmoniousColoring G k f) {g : Fin m₁ → Fin m₂} (hg : Function.Injective g) :
    IsKHarmoniousColoring G k (g ∘ f) :=
  (isKHarmoniousColoring_comp_inj_iff hg).mpr hf

private lemma isNClique_map_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {A : Finset V} (hA : G.IsNClique k A) :
    H.IsNClique k (A.map e.toEquiv.toEmbedding) := by
  refine ⟨fun u hu v hv huv ↦ ?_, by simp [hA.card_eq]⟩
  rw [Finset.coe_map, Set.mem_image] at hu hv
  obtain ⟨u', hu', rfl⟩ := hu
  obtain ⟨v', hv', rfl⟩ := hv
  exact e.map_adj_iff.mpr (hA.isClique hu' hv' fun heq' ↦ huv (congrArg e heq'))

private lemma isKHarmoniousColoring_comp_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) {m : ℕ} (f : W → Fin m) :
    IsKHarmoniousColoring G k (f ∘ e) ↔ IsKHarmoniousColoring H k f := by
  classical
  rw [isKHarmoniousColoring_iff, isKHarmoniousColoring_iff]
  have hprop : IsProperColoring G (f ∘ e) ↔ IsProperColoring H f :=
    ⟨fun h u v hadj ↦ by simpa using h (e.symm.map_adj_iff.mpr hadj),
      fun h u v hadj ↦ h (e.map_adj_iff.mpr hadj)⟩
  rw [hprop]
  refine and_congr_right fun _ ↦ ⟨fun h A B hA hB heq ↦ ?_, fun h A B hA hB heq ↦ ?_⟩
  · have hA' := isNClique_map_iso e.symm hA
    have hB' := isNClique_map_iso e.symm hB
    have heq' : (A.map e.symm.toEquiv.toEmbedding).image (f ∘ e) =
        (B.map e.symm.toEquiv.toEmbedding).image (f ∘ e) := by
      have hmap : ∀ C : Finset W,
          (C.map e.symm.toEquiv.toEmbedding).image (f ∘ e) = C.image f := fun C ↦ by
        ext c
        simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
          Function.comp_apply]
        exact ⟨fun ⟨a, ⟨b, hb, hab⟩, hc⟩ ↦ ⟨b, hb, by simpa [← hab] using hc⟩,
          fun ⟨b, hb, hc⟩ ↦ ⟨e.symm b, ⟨b, hb, rfl⟩, by simpa using hc⟩⟩
      rw [hmap A, hmap B, heq]
    exact Finset.map_injective e.symm.toEquiv.toEmbedding (h hA' hB' heq')
  · have hA' := isNClique_map_iso e hA
    have hB' := isNClique_map_iso e hB
    have heq' : (A.map e.toEquiv.toEmbedding).image f =
        (B.map e.toEquiv.toEmbedding).image f := by
      have hmap : ∀ C : Finset V,
          (C.map e.toEquiv.toEmbedding).image f = C.image (f ∘ e) := fun C ↦ by
        ext c
        simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
          Function.comp_apply]
        exact ⟨fun ⟨a, ⟨b, hb, hab⟩, hc⟩ ↦ ⟨b, hb, hab ▸ hc⟩,
          fun ⟨b, hb, hc⟩ ↦ ⟨e b, ⟨b, hb, rfl⟩, hc⟩⟩
      rw [hmap A, hmap B, heq]
    exact Finset.map_injective e.toEquiv.toEmbedding (h hA' hB' heq')

/-- Transporting a `k`-harmonious coloring along a graph isomorphism. -/
theorem IsKHarmoniousColoring.of_iso {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}
    {f : V → Fin m} (hf : IsKHarmoniousColoring G k f) (e : G ≃g H) :
    IsKHarmoniousColoring H k (f ∘ e.symm) :=
  (isKHarmoniousColoring_comp_iso_iff e.symm k f).mpr hf

end KHarmoniousColoring

section KHarmoniousPolynomial

variable {V W : Type*}

/-- The number of surjective `k`-harmonious `r`-colorings of a finite simple graph `G`. -/
@[expose]
noncomputable def kHarmoniousSurjCount (k : ℕ) (G : SimpleGraph V) [Fintype V] (r : ℕ) : ℕ :=
  let _ : Fintype {f : V → Fin r // Function.Surjective f ∧ IsKHarmoniousColoring G k f} := by
    classical exact Fintype.ofFinite _
  Fintype.card {f : V → Fin r // Function.Surjective f ∧ IsKHarmoniousColoring G k f}

/-- Definitional unfolding lemma for `kHarmoniousSurjCount`. -/
theorem kHarmoniousSurjCount_def (k : ℕ) (G : SimpleGraph V) [Fintype V] (r : ℕ) :
    kHarmoniousSurjCount k G r =
      Nat.card {f : V → Fin r // Function.Surjective f ∧ IsKHarmoniousColoring G k f} := by
  dsimp only [kHarmoniousSurjCount]
  rw [Fintype.card_eq_nat_card]

/-- `r!` divides `kHarmoniousSurjCount k G r` because `Equiv.Perm (Fin r)` acts freely on
surjective `k`-harmonious `r`-colorings of `G`. -/
theorem factorial_dvd_kHarmoniousSurjCount (k : ℕ) (G : SimpleGraph V) [Fintype V] (r : ℕ) :
    r.factorial ∣ kHarmoniousSurjCount k G r := by
  rw [kHarmoniousSurjCount_def]
  exact factorial_dvd_surjCount (IsKHarmoniousColoring G k)
    (fun hg ↦ isKHarmoniousColoring_comp_inj_iff hg) r

/-- The **`k`-harmonious polynomial** $h_k(G, X) \in \mathbb{Z}[X]$ of a finite simple graph
`G`. -/
@[expose]
noncomputable def kHarmoniousPoly (k : ℕ) (G : SimpleGraph V) [Fintype V] : Polynomial ℤ :=
  ∑ r ∈ Finset.range (Fintype.card V + 1),
    Polynomial.C ((kHarmoniousSurjCount k G r / r.factorial : ℕ) : ℤ) *
      ∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℤ))

/-- Definitional unfolding lemma for `kHarmoniousPoly`. -/
theorem kHarmoniousPoly_def (k : ℕ) (G : SimpleGraph V) [Fintype V] :
    kHarmoniousPoly k G =
      ∑ r ∈ Finset.range (Fintype.card V + 1),
        Polynomial.C ((kHarmoniousSurjCount k G r / r.factorial : ℕ) : ℤ) *
          ∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℤ)) := rfl

/-- Evaluating `kHarmoniousPoly k G` at a natural number `m` counts the `k`-harmonious
`m`-colorings of `G`. -/
theorem kHarmoniousPoly_eval_nat (k : ℕ) (G : SimpleGraph V) [Fintype V] (m : ℕ) :
    (kHarmoniousPoly k G).eval (m : ℤ) =
      (Nat.card {f : V → Fin m // IsKHarmoniousColoring G k f} : ℤ) := by
  rw [kHarmoniousPoly_def]
  simp_rw [kHarmoniousSurjCount_def]
  exact fallingPoly_eval_nat (IsKHarmoniousColoring G k)
    (fun hg ↦ isKHarmoniousColoring_comp_inj_iff hg) m

/-- For `k = 2`, the `k`-harmonious polynomial coincides with the harmonious polynomial
$\chi_{\mathrm{harm}}(G, X)$. -/
theorem kHarmoniousPoly_two (G : SimpleGraph V) [Fintype V] :
    kHarmoniousPoly 2 G = harmoniousPoly G := by
  rw [kHarmoniousPoly_def, harmoniousPoly_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcnt : kHarmoniousSurjCount 2 G r = harmoniousSurjCount G r := by
    rw [kHarmoniousSurjCount_def, harmoniousSurjCount_def]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun f ↦
      and_congr_right fun _ ↦ isKHarmoniousColoring_two_iff G f)
  rw [hcnt]

/-- Isomorphic finite simple graphs have equal `k`-harmonious polynomials. -/
theorem kHarmoniousPoly_congr (k : ℕ) [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    kHarmoniousPoly k G = kHarmoniousPoly k H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  rw [kHarmoniousPoly_def, kHarmoniousPoly_def, hcard]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcnt : kHarmoniousSurjCount k G r = kHarmoniousSurjCount k H r := by
    rw [kHarmoniousSurjCount_def, kHarmoniousSurjCount_def]
    exact surjCount_congr_of_equiv e (fun f ↦ (isKHarmoniousColoring_comp_iso_iff e k f).symm) r
  rw [hcnt]

/-- For every `k : ℕ`, the `k`-harmonious polynomial defines a graph polynomial on
`SimpleGraph (Fin n)`. -/
theorem isGraphPolynomial_kHarmoniousPoly (k : ℕ) :
    IsGraphPolynomial (fun {n} (G : SimpleGraph (Fin n)) ↦ kHarmoniousPoly k G) :=
  fun ⟨e⟩ ↦ kHarmoniousPoly_congr k e

/-- Almost all labeled simple graphs satisfy the common-neighbor `k`-clique extension property
`HasCommonCliqueExt k`. -/
theorem lemma_commonCliqueExt_almostAll (k : ℕ) :
    AlmostAll (fun {n} (G : SimpleGraph (Fin n)) ↦ G.HasCommonCliqueExt k) :=
  almostAll_hasCommonCliqueExt k

/-- For every `k : ℕ` and `p ∈ (0, 1)`, the Erdős–Rényi random graph $G(n, p)$ satisfies
`HasCommonCliqueExt k` with probability tending to `1` as `n → ∞`. -/
theorem lemma_commonCliqueExt_erdosRenyi (k : ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) p).real {G | G.HasCommonCliqueExt k})
      atTop (nhds 1) :=
  ProbabilityTheory.tendsto_erdosRenyiMeasure_hasCommonCliqueExt k hp0 hp1

/-- For `1 ≤ k`, if `G` satisfies `HasCommonCliqueExt (k - 1)` (in particular if `G` satisfies
`HasCommonCliqueExt k`), then every `k`-harmonious coloring of `G` is injective. -/
theorem isKHarmoniousColoring_injective_of_hasCommonCliqueExt {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (hG : G.HasCommonCliqueExt (k - 1)) {m : ℕ} {f : V → Fin m}
    (hf : IsKHarmoniousColoring G k f) :
    Function.Injective f := by
  classical
  intro u v huv
  by_contra hne
  obtain ⟨S, hScard, huS, hvS, hcU, hcV⟩ := hG u v
  have hA : G.IsNClique k (insert u S) := by
    refine ⟨by simpa only [Finset.coe_insert] using hcU, ?_⟩
    rw [Finset.card_insert_of_notMem huS, hScard]
    omega
  have hB : G.IsNClique k (insert v S) := by
    refine ⟨by simpa only [Finset.coe_insert] using hcV, ?_⟩
    rw [Finset.card_insert_of_notMem hvS, hScard]
    omega
  have himg : (insert u S).image f = (insert v S).image f := by
    rw [Finset.image_insert, Finset.image_insert, huv]
  have heq : insert u S = insert v S := hf.2 hA hB himg
  have huB : u ∈ insert v S := heq ▸ Finset.mem_insert_self u S
  rcases Finset.mem_insert.mp huB with rfl | huS'
  · exact hne rfl
  · exact huS huS'

/-- For `1 ≤ k` and a graph `G` satisfying `HasCommonCliqueExt (k - 1)`, a coloring is
`k`-harmonious if and only if it is injective. -/
theorem isKHarmoniousColoring_iff_injective_of_hasCommonCliqueExt {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (hG : G.HasCommonCliqueExt (k - 1)) {m : ℕ} (f : V → Fin m) :
    IsKHarmoniousColoring G k f ↔ Function.Injective f :=
  ⟨isKHarmoniousColoring_injective_of_hasCommonCliqueExt hk hG, IsKHarmoniousColoring.of_injective⟩

/-- For `1 ≤ k`, if a finite graph `G` satisfies `HasCommonCliqueExt (k - 1)`, then its
`k`-harmonious polynomial equals the falling factorial $\prod_{j=0}^{|V|-1} (X - j)$. -/
theorem kHarmoniousPoly_eq_fallingFactorial_of_hasCommonCliqueExt [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (hG : G.HasCommonCliqueExt (k - 1)) :
    kHarmoniousPoly k G =
      ∏ j ∈ Finset.range (Fintype.card V), (Polynomial.X - Polynomial.C (j : ℤ)) := by
  rw [kHarmoniousPoly_def]
  simp_rw [kHarmoniousSurjCount_def]
  exact fallingPoly_eq_prod_of_iff_injective (IsKHarmoniousColoring G k)
    (fun hg ↦ isKHarmoniousColoring_comp_inj_iff hg)
    (isKHarmoniousColoring_iff_injective_of_hasCommonCliqueExt hk hG)

/-- For every `1 ≤ k`, the `k`-harmonious polynomial $h_k$ is weakly distinguishing. -/
theorem theorem_kHarmonious {k : ℕ} (hk : 1 ≤ k) :
    WeaklyDistinguishing (fun {n} (G : SimpleGraph (Fin n)) ↦ kHarmoniousPoly k G) :=
  weaklyDistinguishing_of_almostAll_orderInvariant (isGraphPolynomial_kHarmoniousPoly k)
    (fun e ↦ e.hasCommonCliqueExt_iff (k - 1)) (lemma_commonCliqueExt_almostAll (k - 1))
    fun hG₁ hG₂ ↦ (kHarmoniousPoly_eq_fallingFactorial_of_hasCommonCliqueExt hk hG₁).trans
      (kHarmoniousPoly_eq_fallingFactorial_of_hasCommonCliqueExt hk hG₂).symm

/-- For every `1 ≤ k`, almost all labeled simple graphs have an $h_k$-mate. -/
theorem theorem_kHarmonious_almostAll {k : ℕ} (hk : 1 ≤ k) :
    AlmostAll (fun {n} (G : SimpleGraph (Fin n)) ↦
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        IsPMate (fun {r} (K : SimpleGraph (Fin r)) ↦ kHarmoniousPoly k K) G H) :=
  (weaklyDistinguishing_iff_almostAll_hasPMate (isGraphPolynomial_kHarmoniousPoly k)).mp
    (theorem_kHarmonious hk)

/-- For every `1 ≤ k`, almost all unlabeled simple graphs have an $h_k$-mate. -/
theorem theorem_kHarmonious_almostAllUnlabeled {k : ℕ} (hk : 1 ≤ k) :
    AlmostAllUnlabeled (liftUnlabeled (fun {n} (G : SimpleGraph (Fin n)) ↦
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        IsPMate (fun {r} (K : SimpleGraph (Fin r)) ↦ kHarmoniousPoly k K) G H)) :=
  (weaklyDistinguishing_iff_almostAllUnlabeled_hasPMate (isGraphPolynomial_kHarmoniousPoly k)).mp
    (theorem_kHarmonious hk)

/-- Concrete non-isomorphic $h_3$-mates on `Fin 5`: $K_5$ and $K_5 - e$ both satisfy
`HasCommonCliqueExt 2` and share the falling-factorial $3$-harmonious polynomial. -/
theorem isPMate_kHarmoniousPoly_three_top_deleteEdge_fin_five :
    IsPMate (fun {n} (G : SimpleGraph (Fin n)) ↦ kHarmoniousPoly 3 G)
      (⊤ : SimpleGraph (Fin 5))
      ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)}) := by
  refine ⟨?_, not_iso_top_deleteEdge 5 (by decide)⟩
  dsimp only
  rw [kHarmoniousPoly_eq_fallingFactorial_of_hasCommonCliqueExt (by decide : 1 ≤ 3)
      (hasCommonCliqueExt_top_of_lt (by decide : 2 + 1 < Fintype.card (Fin 5))),
    kHarmoniousPoly_eq_fallingFactorial_of_hasCommonCliqueExt (by decide : 1 ≤ 3)
      (hasCommonCliqueExt_top_deleteEdge 2)]

/-- Infinite-graph consistency check: on $K_{\mathbb{N},\mathbb{N}}$,
the canonical proper 2-coloring `Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)` fails `IsHarmoniousColoring`. -/
theorem not_isHarmoniousColoring_completeBipartiteNat :
    let K : SimpleGraph (ℕ ⊕ ℕ) :=
      { Adj := fun u v ↦ (u.isLeft ∧ v.isRight) ∨ (v.isLeft ∧ u.isRight)
        symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
        loopless := ⟨fun x h ↦ by rcases x with a | b <;> simp at h⟩ }
    ¬ IsHarmoniousColoring K (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) : ℕ ⊕ ℕ → Fin 2) := by
  intro K h
  have h1 : s(Sum.inl 0, Sum.inr 0) ∈
      {e ∈ K.edgeSet | ∀ v ∈ e, Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1) v = 0 ∨
        Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1) v = 1} := by
    refine ⟨Or.inl ⟨rfl, rfl⟩, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
  have h2 : s(Sum.inl 0, Sum.inr 1) ∈
      {e ∈ K.edgeSet | ∀ v ∈ e, Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1) v = 0 ∨
        Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1) v = 1} := by
    refine ⟨Or.inl ⟨rfl, rfl⟩, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
  have heq := h.2 0 1 h1 h2
  rcases Sym2.eq_iff.mp heq with ⟨_, h01⟩ | ⟨h01, _⟩ <;> simp at h01

end KHarmoniousPolynomial

end Papers.arxiv_1810_13300
