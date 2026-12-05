module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weicai Wu, Shouchuan Zhang, Zhengtang Tan,
   "The relationship between graphs and Nichols braided Lie algebras", arXiv:1810.05951,
   https://arxiv.org/abs/1810.05951v1. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_05951.Defs
public import Papers.arxiv_1810_05951.GraphCutDefs

/-!
# Augmented Dynkin Graph $\Gamma_a(V)$ and Nichols Lie Algebra $\mathfrak{L}^-(V)$

Formalization of Section 2 (`main.tex`, lines 171–197):

1. **Bracket Trees**: `BracketTree I` representing binary parenthesizations of `lieBracketMinus`
   over sequences of generators `h_1, ..., h_m`, with `BracketTree.leaves`,
   `BracketTree.leafSupport`, `BracketTree.evalMinus`, and `BracketTree.evalMinusSpace`.
2. **Generator-pair commutation and Proposition `7.5`(i)–(ii)**:
   - Disconnected monomials `u` and `v` in `augmentedDynkinGraph q` commute and satisfy
     `lieBracketMinus u v = 0` (`proposition_7_5_i`).
   - Word-level disconnectedness between nonempty words `l₁` and `l₂` implies their products and
     ordinary Lie brackets commute/vanish (`proposition_7_5_i_list`, `evalMinus_eq_zero_of_*`).
   - Any nontrivial parenthesized `lieBracketMinus` bracket tree (`BracketTree.node L R`,
     matching `2 ≤ leaves.length`) whose leaf support `leafSupport t` is either disconnected in
     `augmentedDynkinGraph q` or of cardinality `1` evaluates to `0` (`proposition_7_5_ii`).
3. **Coordinate-free `BraidedNicholsAlgebra F V` transport** (`proposition_7_5_i_space`,
   `proposition_7_5_ii_space`) and a **joint non-vacuity witness** on `Fin 3` over `ℚ`
   (`augmentedDynkin_finThree_nonvacuity_witness`).

## Main declarations

- `Papers.arxiv_1810_05951.BracketTree`
- `Papers.arxiv_1810_05951.BracketTree.leaves`
- `Papers.arxiv_1810_05951.BracketTree.leafSupport`
- `Papers.arxiv_1810_05951.BracketTree.evalMinus`
- `Papers.arxiv_1810_05951.BracketTree.evalMinusSpace`
- `Papers.arxiv_1810_05951.ι_comm_of_not_augmentedDynkinGraph_adj`
- `Papers.arxiv_1810_05951.proposition_7_5_i`
- `Papers.arxiv_1810_05951.proposition_7_5_ii`
- `Papers.arxiv_1810_05951.proposition_7_5_i_space`
- `Papers.arxiv_1810_05951.proposition_7_5_ii_space`
- `Papers.arxiv_1810_05951.augmentedDynkin_finThree_nonvacuity_witness`

## Source correspondence

- `main.tex` (`arXiv:1810.05951`): Section 2 (`lines 171–197`),
  Proposition `7.5`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_1810_05951/Errata.lean` for the
parenthetical gloss `p_{x_i, x_j} = 1` in Proposition `7.5`(i) (`main.tex` line 177).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1810_05951

open NicholsAlgebra

/-! ### 1. Binary bracket trees for `lieBracketMinus` -/

/-- Binary parenthesization tree representing an iterated `lieBracketMinus` bracketing of leaf
generators indexed by `I`. -/
inductive BracketTree (I : Type*) : Type _
  | leaf (i : I) : BracketTree I
  | node (left right : BracketTree I) : BracketTree I

namespace BracketTree

/-- Underlying list of generator indices (from left to right) of a `BracketTree`. -/
def leaves {I : Type*} : BracketTree I → List I
  | leaf i => [i]
  | node left right => left.leaves ++ right.leaves

@[simp]
theorem leaves_leaf {I : Type*} (i : I) : (leaf i).leaves = [i] := rfl

@[simp]
theorem leaves_node {I : Type*} (left right : BracketTree I) :
    (node left right).leaves = left.leaves ++ right.leaves := rfl

theorem leaves_ne_nil {I : Type*} (t : BracketTree I) : t.leaves ≠ [] := by
  cases t with
  | leaf i => simp
  | node left right =>
    intro h
    rw [leaves_node, List.append_eq_nil_iff] at h
    exact leaves_ne_nil left h.1

/-- The finite set of generator indices appearing as leaves in a `BracketTree`. -/
def leafSupport {I : Type*} [DecidableEq I] (t : BracketTree I) : Finset I :=
  t.leaves.toFinset

@[simp]
theorem leafSupport_leaf {I : Type*} [DecidableEq I] (i : I) :
    (leaf i).leafSupport = {i} := by
  simp [leafSupport]

@[simp]
theorem leafSupport_node {I : Type*} [DecidableEq I] (left right : BracketTree I) :
    (node left right).leafSupport = left.leafSupport ∪ right.leafSupport := by
  simp [leafSupport, List.toFinset_append]

theorem leafSupport_nonempty {I : Type*} [DecidableEq I] (t : BracketTree I) :
    t.leafSupport.Nonempty := by
  cases t with
  | leaf i => simp
  | node left right =>
    rw [leafSupport_node]
    obtain ⟨x, hx⟩ := leafSupport_nonempty left
    exact ⟨x, Finset.mem_union_left _ hx⟩

/-- Evaluates a `BracketTree` inside `NicholsAlgebra q` using `[x, y]⁻ = y * x - x * y`. -/
noncomputable def evalMinus {I R : Type*} [CommRing R] (q : Matrix I I R) :
    BracketTree I → NicholsAlgebra q
  | leaf i => ι q i
  | node left right => lieBracketMinus (R := R) (left.evalMinus q) (right.evalMinus q)

@[simp]
theorem evalMinus_leaf {I R : Type*} [CommRing R] (q : Matrix I I R) (i : I) :
    (leaf i).evalMinus q = ι q i := rfl

@[simp]
theorem evalMinus_node {I R : Type*} [CommRing R] (q : Matrix I I R)
    (left right : BracketTree I) :
    (node left right).evalMinus q =
      lieBracketMinus (R := R) (left.evalMinus q) (right.evalMinus q) := rfl

theorem evalMinus_mem_lieSubalgebraMinus {I R : Type*} [CommRing R] (q : Matrix I I R)
    (t : BracketTree I) : t.evalMinus q ∈ lieSubalgebraMinus q := by
  induction t with
  | leaf i => exact ι_mem_lieSubalgebraMinus q i
  | node left right ihL ihR => exact lieBracketMinus_mem_lieSubalgebraMinus q ihL ihR

/-- Evaluates a `BracketTree` inside `BraidedNicholsAlgebra F V` relative to basis `b` using
`[x, y]⁻ = y * x - x * y`. -/
noncomputable def evalMinusSpace {I F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [BraidedVectorSpace F V] (b : Module.Basis I F V) :
    BracketTree I → BraidedNicholsAlgebra F V
  | leaf i => BraidedNicholsAlgebra.ι F V (b i)
  | node left right =>
      lieBracketMinus (R := F) (left.evalMinusSpace b) (right.evalMinusSpace b)

@[simp]
theorem evalMinusSpace_leaf {I F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [BraidedVectorSpace F V] (b : Module.Basis I F V) (i : I) :
    (leaf i).evalMinusSpace b = BraidedNicholsAlgebra.ι F V (b i) := rfl

@[simp]
theorem evalMinusSpace_node {I F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [BraidedVectorSpace F V] (b : Module.Basis I F V) (left right : BracketTree I) :
    (node left right).evalMinusSpace b =
      lieBracketMinus (R := F) (left.evalMinusSpace b) (right.evalMinusSpace b) := rfl

theorem equivDiagonalNichols_evalMinusSpace {I F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [BraidedVectorSpace F V] (b : Module.Basis I F V) (q : Matrix I I F)
    (hdiag : IsDiagonalBraiding b q) (t : BracketTree I) :
    BraidedNicholsAlgebra.equivDiagonalNichols b q hdiag (t.evalMinusSpace b) =
      t.evalMinus q := by
  induction t with
  | leaf i =>
    simp [evalMinusSpace, evalMinus]
  | node left right ihL ihR =>
    simp [evalMinusSpace, evalMinus, lieBracketMinus_apply, ihL, ihR]

theorem evalMinusSpace_mem_lieSubalgebraMinusSpace {I F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [BraidedVectorSpace F V] (b : Module.Basis I F V) (t : BracketTree I) :
    t.evalMinusSpace b ∈ lieSubalgebraMinusSpace F V := by
  induction t with
  | leaf i => exact ι_mem_lieSubalgebraMinusSpace (b i)
  | node left right ihL ihR =>
    exact lieBracketMinus_mem_lieSubalgebraMinusSpace ihL ihR

end BracketTree

/-! ### 2. Generator commutation and Proposition `7.5`(i)–(ii) on `NicholsAlgebra` -/

section AugmentedCommutation

variable {I R : Type*} [CommRing R]

private lemma not_augmented_adj_data (q : Matrix I I R) {i j : I}
    (hnadj : ¬ (augmentedDynkinGraph q).Adj i j) :
    i = j ∨ (q i j = 1 ∧ q j i = 1) := by
  rw [augmentedDynkinGraph_adj] at hnadj
  by_cases hij : i = j
  · exact Or.inl hij
  · right
    by_contra hnot
    apply hnadj
    refine ⟨hij, ?_⟩
    by_contra h1
    push Not at h1
    exact hnot h1

/-- If `i` and `j` are not adjacent in `augmentedDynkinGraph q`, then `ι q i` and `ι q j`
commute in `NicholsAlgebra q` (covering both `i = j` and `i ≠ j`). -/
theorem ι_comm_of_not_augmentedDynkinGraph_adj (q : Matrix I I R) {i j : I}
    (hnadj : ¬ (augmentedDynkinGraph q).Adj i j) :
    ι q i * ι q j = ι q j * ι q i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rcases not_augmented_adj_data q hnadj with h | ⟨hqij, _⟩
    · exact False.elim (hij h)
    · have hn_diag : ¬ (diagramGraph q).Adj i j := fun h ↦
        hnadj (diagramGraph_le_augmentedDynkinGraph q h)
      have hcomm := (mul_ι_eq_smul_comm_iff_not_adj q hij).mpr hn_diag
      simpa [hqij, one_smul] using hcomm

private lemma list_prod_ι_comm_of_not_adj_list (q : Matrix I I R) {l₁ l₂ : List I}
    (hno : ∀ i ∈ l₁, ∀ j ∈ l₂, ¬ (augmentedDynkinGraph q).Adj i j) :
    (l₁.map (ι q)).prod * (l₂.map (ι q)).prod =
      (l₂.map (ι q)).prod * (l₁.map (ι q)).prod := by
  have hsingle : ∀ (a : I) (m : List I), (∀ j ∈ m, ¬ (augmentedDynkinGraph q).Adj a j) →
      ι q a * (m.map (ι q)).prod = (m.map (ι q)).prod * ι q a := by
    intro a m hm
    induction m with
    | nil => simp
    | cons b m ih =>
      have hcomm := ι_comm_of_not_augmentedDynkinGraph_adj q (hm b (List.mem_cons_self ..))
      have ih' := ih fun j hj ↦ hm j (List.mem_cons_of_mem b hj)
      rw [List.map_cons, List.prod_cons, ← mul_assoc, hcomm, mul_assoc, ih', ← mul_assoc]
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    have ha : ∀ j ∈ l₂, ¬ (augmentedDynkinGraph q).Adj a j :=
      fun j hj ↦ hno a (List.mem_cons_self ..) j hj
    have hl₁ : ∀ i ∈ l₁, ∀ j ∈ l₂, ¬ (augmentedDynkinGraph q).Adj i j :=
      fun i hi j hj ↦ hno i (List.mem_cons_of_mem a hi) j hj
    rw [List.map_cons, List.prod_cons, mul_assoc, ih hl₁, ← mul_assoc,
      hsingle a l₂ ha, mul_assoc]

/-- Word-level form of Proposition `7.5`(i): if every letter of `l₁` is non-adjacent in
`augmentedDynkinGraph q` to every letter of `l₂`, then their products commute and
`lieBracketMinus` vanishes. -/
theorem lieBracketMinus_list_prod_eq_zero_of_not_adj (q : Matrix I I R) {l₁ l₂ : List I}
    (hno : ∀ i ∈ l₁, ∀ j ∈ l₂, ¬ (augmentedDynkinGraph q).Adj i j) :
    lieBracketMinus (R := R) (l₁.map (ι q)).prod (l₂.map (ι q)).prod = 0 := by
  rw [lieBracketMinus_apply, list_prod_ι_comm_of_not_adj_list q hno, sub_self]

/-- **Proposition `7.5`(i)** (, `main.tex` line 177): if monomials `u` and `v` are
disconnected in `augmentedDynkinGraph q` (`AreMonomialsDisconnected q u v`), then `u * v = v * u`
and hence `lieBracketMinus u v = 0`. -/
theorem proposition_7_5_i (q : Matrix I I R) {u v : NicholsAlgebra q}
    (hu : IsMonomial q u) (hv : IsMonomial q v)
    (hdisj : AreMonomialsDisconnected q u v) :
    lieBracketMinus (R := R) u v = 0 := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  by_cases hv0 : v = 0
  · subst hv0; simp
  classical
  rcases hu with ⟨l₁, rfl⟩
  rcases hv with ⟨l₂, rfl⟩
  have hno : ∀ i ∈ l₁, ∀ j ∈ l₂, ¬ (augmentedDynkinGraph q).Adj i j := fun i hi j hj ↦ by
    have hi' : i ∈ monomialSupport q (l₁.map (ι q)).prod := by
      rw [monomialSupport_list_prod q hu0, List.mem_toFinset]; exact hi
    have hj' : j ∈ monomialSupport q (l₂.map (ι q)).prod := by
      rw [monomialSupport_list_prod q hv0, List.mem_toFinset]; exact hj
    exact hdisj i hi' j hj'
  exact lieBracketMinus_list_prod_eq_zero_of_not_adj q hno

private noncomputable def evalSpanSupportSubmodule (q : Matrix I I R) (S : Finset I) :
    Submodule R (NicholsAlgebra q) :=
  Submodule.span R { x : NicholsAlgebra q | ∃ l : List I, (∀ i ∈ l, i ∈ S) ∧
    x = (l.map (ι q)).prod }

private lemma evalMinus_mem_evalSpanSupport (q : Matrix I I R) (t : BracketTree I)
    [DecidableEq I] :
    t.evalMinus q ∈ evalSpanSupportSubmodule q t.leafSupport := by
  induction t with
  | leaf i =>
    refine Submodule.subset_span ⟨[i], fun j hj ↦ ?_, by simp⟩
    simp only [List.mem_singleton] at hj
    subst hj
    simp
  | node left right ihL ihR =>
    have hmul_mem : ∀ {x y : NicholsAlgebra q} {A B : Finset I},
        x ∈ evalSpanSupportSubmodule q A → y ∈ evalSpanSupportSubmodule q B →
        x * y ∈ evalSpanSupportSubmodule q (A ∪ B) := fun {x y A B} hx hy ↦ by
      refine Submodule.span_induction
        (p := fun w _ ↦ w * y ∈ evalSpanSupportSubmodule q (A ∪ B))
        ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
        (fun r a _ ha ↦ by rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hx
      rintro w₁ ⟨l₁, hl₁, rfl⟩
      refine Submodule.span_induction
        (p := fun z _ ↦ (l₁.map (ι q)).prod * z ∈ evalSpanSupportSubmodule q (A ∪ B))
        ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
        (fun r a _ ha ↦ by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ r ha) hy
      rintro w₂ ⟨l₂, hl₂, rfl⟩
      refine Submodule.subset_span ⟨l₁ ++ l₂, fun i hi ↦ ?_,
        by simp [List.map_append, List.prod_append]⟩
      rcases List.mem_append.mp hi with hi₁ | hi₂
      · exact Finset.mem_union_left _ (hl₁ i hi₁)
      · exact Finset.mem_union_right _ (hl₂ i hi₂)
    rw [BracketTree.evalMinus_node, lieBracketMinus_apply, BracketTree.leafSupport_node]
    have hRL : right.evalMinus q * left.evalMinus q ∈
        evalSpanSupportSubmodule q (left.leafSupport ∪ right.leafSupport) := by
      have hRL' := hmul_mem ihR ihL
      rwa [Finset.union_comm] at hRL'
    exact (evalSpanSupportSubmodule q _).sub_mem hRL (hmul_mem ihL ihR)

private lemma lieBracketMinus_eq_zero_of_mem_evalSpanSupport (q : Matrix I I R)
    {A B : Finset I} (hno : ∀ i ∈ A, ∀ j ∈ B, ¬ (augmentedDynkinGraph q).Adj i j)
    {x y : NicholsAlgebra q} (hx : x ∈ evalSpanSupportSubmodule q A)
    (hy : y ∈ evalSpanSupportSubmodule q B) :
    lieBracketMinus (R := R) x y = 0 := by
  refine Submodule.span_induction (p := fun w _ ↦ lieBracketMinus (R := R) w y = 0)
    ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
    (fun r a _ ha ↦ by rw [map_smul, LinearMap.smul_apply, ha, smul_zero]) hx
  rintro w₁ ⟨l₁, hl₁, rfl⟩
  refine Submodule.span_induction
    (p := fun z _ ↦ lieBracketMinus (R := R) (l₁.map (ι q)).prod z = 0)
    ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun r a _ ha ↦ by rw [map_smul, ha, smul_zero]) hy
  rintro w₂ ⟨l₂, hl₂, rfl⟩
  exact lieBracketMinus_list_prod_eq_zero_of_not_adj q fun i hi j hj ↦ hno i (hl₁ i hi) j (hl₂ j hj)

/-- **Proposition `7.5`(ii)** (, `main.tex` line 179): for any nontrivial
parenthesization tree `t = BracketTree.node L R` (equivalently `2 ≤ t.leaves.length`), if its
leaf support `t.leafSupport` is either disconnected in `augmentedDynkinGraph q` or has cardinality
`1`, then `t.evalMinus q = 0`. -/
theorem proposition_7_5_ii (q : Matrix I I R) (t : BracketTree I) [DecidableEq I]
    (hnt : 2 ≤ t.leaves.length)
    (hcond : ¬ IsInducedConnected (augmentedDynkinGraph q) t.leafSupport ∨
      t.leafSupport.card = 1) :
    t.evalMinus q = 0 := by
  induction t with
  | leaf i => simp at hnt
  | node left right ihL ihR =>
    rw [BracketTree.evalMinus_node]
    by_cases hcard1 : (BracketTree.node left right).leafSupport.card = 1
    · have hL_sub : left.leafSupport ⊆ (BracketTree.node left right).leafSupport := by
        rw [BracketTree.leafSupport_node]; exact Finset.subset_union_left
      have hR_sub : right.leafSupport ⊆ (BracketTree.node left right).leafSupport := by
        rw [BracketTree.leafSupport_node]; exact Finset.subset_union_right
      have hno : ∀ i ∈ left.leafSupport, ∀ j ∈ right.leafSupport,
          ¬ (augmentedDynkinGraph q).Adj i j := fun i hi j hj hadj ↦ by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
        have hiz : i = z := Finset.mem_singleton.mp (hz ▸ hL_sub hi)
        have hjz : j = z := Finset.mem_singleton.mp (hz ▸ hR_sub hj)
        exact hadj.ne (hiz.trans hjz.symm)
      exact lieBracketMinus_eq_zero_of_mem_evalSpanSupport q hno
        (evalMinus_mem_evalSpanSupport q left) (evalMinus_mem_evalSpanSupport q right)
    · have hnotconn : ¬ IsInducedConnected (augmentedDynkinGraph q)
          (BracketTree.node left right).leafSupport := hcond.resolve_right hcard1
      by_cases hL1 : left.leaves.length = 1
      · by_cases hR1 : right.leaves.length = 1
        · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hL1
          obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hR1
          have hLa : left = BracketTree.leaf a := by
            cases left with
            | leaf x =>
              rw [BracketTree.leaves_leaf, List.cons.injEq] at ha
              rw [ha.1]
            | node l1 l2 =>
              have hne1 := BracketTree.leaves_ne_nil l1
              have hne2 := BracketTree.leaves_ne_nil l2
              have hge : 2 ≤ (BracketTree.node l1 l2).leaves.length := by
                rw [BracketTree.leaves_node, List.length_append]
                have h1 : 1 ≤ l1.leaves.length := List.length_pos_of_ne_nil hne1
                have h2 : 1 ≤ l2.leaves.length := List.length_pos_of_ne_nil hne2
                omega
              omega
          have hRb : right = BracketTree.leaf b := by
            cases right with
            | leaf x =>
              rw [BracketTree.leaves_leaf, List.cons.injEq] at hb
              rw [hb.1]
            | node r1 r2 =>
              have hne1 := BracketTree.leaves_ne_nil r1
              have hne2 := BracketTree.leaves_ne_nil r2
              have hge : 2 ≤ (BracketTree.node r1 r2).leaves.length := by
                rw [BracketTree.leaves_node, List.length_append]
                have h1 : 1 ≤ r1.leaves.length := List.length_pos_of_ne_nil hne1
                have h2 : 1 ≤ r2.leaves.length := List.length_pos_of_ne_nil hne2
                omega
              omega
          subst hLa hRb
          have hnadj : ¬ (augmentedDynkinGraph q).Adj a b := fun hadj ↦ by
            apply hnotconn
            have : Nonempty ((BracketTree.node (BracketTree.leaf a)
                (BracketTree.leaf b)).leafSupport : Set I) := ⟨⟨a, by simp⟩⟩
            refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
            have ha_mem : a ∈ (BracketTree.node (BracketTree.leaf a)
                (BracketTree.leaf b)).leafSupport := by simp
            have hb_mem : b ∈ (BracketTree.node (BracketTree.leaf a)
                (BracketTree.leaf b)).leafSupport := by simp
            have hbridge : ((augmentedDynkinGraph q).induce
                ((BracketTree.node (BracketTree.leaf a)
                  (BracketTree.leaf b)).leafSupport : Set I)).Reachable
                ⟨a, ha_mem⟩ ⟨b, hb_mem⟩ := SimpleGraph.Adj.reachable hadj
            have hto_a : ∀ (x : I) (hx : x ∈ (BracketTree.node (BracketTree.leaf a)
                (BracketTree.leaf b)).leafSupport),
                ((augmentedDynkinGraph q).induce
                  ((BracketTree.node (BracketTree.leaf a)
                    (BracketTree.leaf b)).leafSupport : Set I)).Reachable
                  ⟨x, hx⟩ ⟨a, ha_mem⟩ := fun x hx ↦ by
              simp only [BracketTree.leafSupport_node, BracketTree.leafSupport_leaf,
                Finset.mem_union, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact SimpleGraph.Reachable.refl _
              · exact hbridge.symm
            exact (hto_a u hu).trans (hto_a v hv).symm
          rw [BracketTree.evalMinus_leaf, BracketTree.evalMinus_leaf, lieBracketMinus_apply,
            ι_comm_of_not_augmentedDynkinGraph_adj q hnadj, sub_self]
        · have hR2 : 2 ≤ right.leaves.length := by
            have hpos := List.length_pos_of_ne_nil (BracketTree.leaves_ne_nil right)
            omega
          by_cases hRc : IsInducedConnected (augmentedDynkinGraph q) right.leafSupport
          · have hL_conn : IsInducedConnected (augmentedDynkinGraph q) left.leafSupport := by
              obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hL1
              have hsupp : left.leafSupport = {a} := by
                simp [BracketTree.leafSupport, ha]
              rw [hsupp]
              exact isInducedConnected_singleton _ a
            rcases isInducedConnected_union_or_disjoint hL_conn hRc with hconn_union | hdisj
            · rw [← BracketTree.leafSupport_node] at hconn_union
              exact False.elim (hnotconn hconn_union)
            · have hno : ∀ i ∈ left.leafSupport, ∀ j ∈ right.leafSupport,
                  ¬ (augmentedDynkinGraph q).Adj i j := fun i hi j hj ↦ (hdisj i hi j hj).2
              exact lieBracketMinus_eq_zero_of_mem_evalSpanSupport q hno
                (evalMinus_mem_evalSpanSupport q left) (evalMinus_mem_evalSpanSupport q right)
          · have hR0 : right.evalMinus q = 0 := ihR hR2 (Or.inl hRc)
            rw [hR0, map_zero]
      · have hL2 : 2 ≤ left.leaves.length := by
          have hpos := List.length_pos_of_ne_nil (BracketTree.leaves_ne_nil left)
          omega
        by_cases hLc : IsInducedConnected (augmentedDynkinGraph q) left.leafSupport
        · by_cases hR1 : right.leaves.length = 1
          · have hRc : IsInducedConnected (augmentedDynkinGraph q) right.leafSupport := by
              obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hR1
              have hsupp : right.leafSupport = {b} := by
                simp [BracketTree.leafSupport, hb]
              rw [hsupp]
              exact isInducedConnected_singleton _ b
            rcases isInducedConnected_union_or_disjoint hLc hRc with hconn_union | hdisj
            · rw [← BracketTree.leafSupport_node] at hconn_union
              exact False.elim (hnotconn hconn_union)
            · have hno : ∀ i ∈ left.leafSupport, ∀ j ∈ right.leafSupport,
                  ¬ (augmentedDynkinGraph q).Adj i j := fun i hi j hj ↦ (hdisj i hi j hj).2
              exact lieBracketMinus_eq_zero_of_mem_evalSpanSupport q hno
                (evalMinus_mem_evalSpanSupport q left) (evalMinus_mem_evalSpanSupport q right)
          · have hR2 : 2 ≤ right.leaves.length := by
              have hpos := List.length_pos_of_ne_nil (BracketTree.leaves_ne_nil right)
              omega
            by_cases hRc : IsInducedConnected (augmentedDynkinGraph q) right.leafSupport
            · rcases isInducedConnected_union_or_disjoint hLc hRc with hconn_union | hdisj
              · rw [← BracketTree.leafSupport_node] at hconn_union
                exact False.elim (hnotconn hconn_union)
              · have hno : ∀ i ∈ left.leafSupport, ∀ j ∈ right.leafSupport,
                    ¬ (augmentedDynkinGraph q).Adj i j := fun i hi j hj ↦ (hdisj i hi j hj).2
                exact lieBracketMinus_eq_zero_of_mem_evalSpanSupport q hno
                  (evalMinus_mem_evalSpanSupport q left) (evalMinus_mem_evalSpanSupport q right)
            · have hR0 : right.evalMinus q = 0 := ihR hR2 (Or.inl hRc)
              rw [hR0, map_zero]
        · have hL0 : left.evalMinus q = 0 := ihL hL2 (Or.inl hLc)
          rw [hL0, map_zero, LinearMap.zero_apply]

end AugmentedCommutation

/-! ### 3. Coordinate-free transport to `BraidedNicholsAlgebra F V` -/

section BraidedSpaceProp75

variable {I F V : Type*} [Field F] [AddCommGroup V] [Module F V] [BraidedVectorSpace F V]

/-- **Proposition `7.5`(i)** transported to `BraidedNicholsAlgebra F V` under a diagonal basis `b`
with braiding matrix `q`. -/
theorem proposition_7_5_i_space (b : Module.Basis I F V) (q : Matrix I I F)
    (hdiag : IsDiagonalBraiding b q) {u v : BraidedNicholsAlgebra F V}
    (hu : IsMonomial q (BraidedNicholsAlgebra.equivDiagonalNichols b q hdiag u))
    (hv : IsMonomial q (BraidedNicholsAlgebra.equivDiagonalNichols b q hdiag v))
    (hdisj : AreMonomialsDisconnected q
      (BraidedNicholsAlgebra.equivDiagonalNichols b q hdiag u)
      (BraidedNicholsAlgebra.equivDiagonalNichols b q hdiag v)) :
    lieBracketMinus (R := F) u v = 0 := by
  let e := BraidedNicholsAlgebra.equivDiagonalNichols b q hdiag
  apply e.injective
  rw [map_zero]
  have he : e (lieBracketMinus (R := F) u v) = lieBracketMinus (R := F) (e u) (e v) := by
    simp [lieBracketMinus_apply]
  rw [he]
  exact proposition_7_5_i q hu hv hdisj

/-- **Proposition `7.5`(ii)** transported to `BraidedNicholsAlgebra F V` under a diagonal basis `b`
with braiding matrix `q`. -/
theorem proposition_7_5_ii_space (b : Module.Basis I F V) (q : Matrix I I F)
    (hdiag : IsDiagonalBraiding b q) (t : BracketTree I) [DecidableEq I]
    (hnt : 2 ≤ t.leaves.length)
    (hcond : ¬ IsInducedConnected (augmentedDynkinGraph q) t.leafSupport ∨
      t.leafSupport.card = 1) :
    t.evalMinusSpace b = 0 := by
  let e := BraidedNicholsAlgebra.equivDiagonalNichols b q hdiag
  apply e.injective
  rw [map_zero, BracketTree.equivDiagonalNichols_evalMinusSpace]
  exact proposition_7_5_ii q t hnt hcond

end BraidedSpaceProp75

/-! ### 4. Joint intended-domain non-vacuity witness -/

section NonVacuity

/-- Concrete non-degenerate intended-domain witness (`Fin 3` over `ℚ`) verifying all hypotheses of
Proposition `7.5`(i)–(ii) simultaneously: vertices `0` and `1` are joined by an edge in
`augmentedDynkinGraph` (`q 0 1 = 2`, `q 1 0 = 1/2`), vertex `2` is isolated (`q _ 2 = 1`,
`q 2 _ = 1`), `[x_0 x_1, x_2]⁻ = 0` by (i), and any nontrivial bracketing over `{0, 2}` vanishes by
(ii). -/
theorem augmentedDynkin_finThree_nonvacuity_witness :
    let q : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then (2 : ℚ)
        else if i = 1 ∧ j = 0 then (1 / 2 : ℚ)
        else 1
    let u : NicholsAlgebra q := ι q 0 * ι q 1
    let v : NicholsAlgebra q := ι q 2
    let t : BracketTree (Fin 3) :=
      BracketTree.node (BracketTree.leaf 0) (BracketTree.leaf 2)
    (augmentedDynkinGraph q).Adj 0 1 ∧
      ¬ (augmentedDynkinGraph q).Adj 0 2 ∧
      ¬ (augmentedDynkinGraph q).Adj 1 2 ∧
      u ≠ 0 ∧ v ≠ 0 ∧
      AreMonomialsDisconnected q u v ∧
      lieBracketMinus (R := ℚ) u v = 0 ∧
      2 ≤ t.leaves.length ∧
      ¬ IsInducedConnected (augmentedDynkinGraph q) t.leafSupport ∧
      t.evalMinus q = 0 := by
  intro q u v t
  have h01 : (augmentedDynkinGraph q).Adj 0 1 := by
    rw [augmentedDynkinGraph_adj]
    refine ⟨by decide, Or.inl ?_⟩
    simp [q]
  have hn02 : ¬ (augmentedDynkinGraph q).Adj 0 2 := by
    rw [augmentedDynkinGraph_adj]
    rintro ⟨_, h | h⟩ <;> simp [q] at h
  have hn12 : ¬ (augmentedDynkinGraph q).Adj 1 2 := by
    rw [augmentedDynkinGraph_adj]
    rintro ⟨_, h | h⟩ <;> simp [q] at h
  have hu_ne : u ≠ 0 := by
    intro h0
    have hmk : mk q (FreeAlgebra.ι ℚ (0 : Fin 3) * FreeAlgebra.ι ℚ 1) = 0 := by
      simpa [u, ← mk_ι, map_mul] using h0
    rw [mk_eq_zero_iff] at hmk
    have hsd := hmk [1, 0]
    simp [skewDeriv_mul, skewDeriv_ι_self, skewDeriv_ι_of_ne] at hsd
  have hv_ne : v ≠ 0 := by
    intro h0
    have hmk : mk q (FreeAlgebra.ι ℚ (2 : Fin 3)) = 0 := by
      simpa [v, ← mk_ι] using h0
    rw [mk_eq_zero_iff] at hmk
    have hsd := hmk [2]
    simp [skewDeriv_ι_self] at hsd
  have hdisj : AreMonomialsDisconnected q u v := by
    have hu_eq : u = (([0, 1] : List (Fin 3)).map (ι q)).prod := by simp [u]
    have hv_eq : v = (([2] : List (Fin 3)).map (ι q)).prod := by simp [v]
    intro i hi j hj
    rw [hu_eq, monomialSupport_list_prod q (hu_eq ▸ hu_ne)] at hi
    rw [hv_eq, monomialSupport_list_prod q (hv_eq ▸ hv_ne)] at hj
    have hj2 : j = 2 := by simpa using hj
    subst hj2
    have hi01 : i = 0 ∨ i = 1 := by simpa using hi
    rcases hi01 with rfl | rfl
    · exact hn02
    · exact hn12
  have ht_notconn : ¬ IsInducedConnected (augmentedDynkinGraph q) t.leafSupport := by
    intro hconn
    have h0mem : (0 : Fin 3) ∈ t.leafSupport := by simp [t]
    have h2mem : (2 : Fin 3) ∈ t.leafSupport := by simp [t]
    obtain ⟨w⟩ := hconn.preconnected ⟨0, h0mem⟩ ⟨2, h2mem⟩
    cases w with
    | @cons _ z _ hadj _ =>
      have hadj' : (augmentedDynkinGraph q).Adj 0 z.1 := hadj
      have hz_mem : z.1 = 0 ∨ z.1 = 2 := by simpa [t] using z.2
      rcases hz_mem with hz0 | hz2
      · exact hadj'.ne hz0.symm
      · exact hn02 (hz2 ▸ hadj')
  have h75i := proposition_7_5_i q ⟨[0, 1], by simp [u]⟩ ⟨[2], by simp [v]⟩ hdisj
  have h75ii := proposition_7_5_ii q t (by simp [t]) (Or.inl ht_notconn)
  exact ⟨h01, hn02, hn12, hu_ne, hv_ne, hdisj, h75i, by simp [t], ht_notconn, h75ii⟩

end NonVacuity

end Papers.arxiv_1810_05951
