module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Aleks Kissinger, Fabio Zanasi,
   "Causal Inference by String Diagram Surgery", arXiv:1811.08338 (v1),
   https://arxiv.org/abs/1811.08338. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_08338.WordOps

/-!
# Observational Joint String Diagrams and Factorization (`arXiv:1811.08338v1`, Section 3)

Inductive construction of the global observational string diagram `jointDiagram` along any
topological ordering `σ` of an ordered DAG `G`, coupon-avoidance proofs, and verification that its
`FinStoch` interpretation equals `ProbabilityTheory.bayesianJointDist` and satisfies
`ProbabilityTheory.HasBayesianFactorization`.

## Main declarations

- `Papers.arxiv_1811_08338.couponEval`: generating morphism of `Syn G` typed over
  `wordEval (synOf G) (G.parents v)`.
- `Papers.arxiv_1811_08338.prefixDiagram`, `Papers.arxiv_1811_08338.jointDiagram`:
  inductive syntactic string diagram for the observational distribution of `G`.
- `Papers.arxiv_1811_08338.avoidsCoupon_jointDiagram`: generator-avoidance theorem for
  `jointDiagram`.
- `Papers.arxiv_1811_08338.jointState`, `Papers.arxiv_1811_08338.jointDist`:
  `FinStoch` state and probability distribution induced by `jointDiagram`.
- `Papers.arxiv_1811_08338.jointDist_eq_bayesianJointDist`,
  `Papers.arxiv_1811_08338.hasBayesianFactorization_jointDist`,
  `Papers.arxiv_1811_08338.isProbDist_jointDist`: chain-rule factorization and Markov validity.

## Source correspondence

`causal-strings.tex` (`arXiv:1811.08338v1`):
- Section 3 (`lines 602-665`): global joint diagram construction and
  `P(V_G) = ∏_{A ∈ V_G} P(A | Pa(A))`.
-/

public section

universe u w

namespace Papers.arxiv_1811_08338

open CategoryTheory PaperLib.CategoryTheory
open MonoidalCategory BraidedCategory ComonObj CopyDiscardCategory
open ProbabilityTheory
open scoped NNReal BigOperators

section JointDiagramConstruction

variable {V : Type u}

/-- Generating morphism of `Syn G` for vertex `v`, typed over
`wordEval (synOf G) (G.parents v)`. -/
@[expose] def couponEval (G : OrderedDAG V) (v : V) :
    wordEval (synOf G) (G.parents v) ⟶ synOf G v :=
  eqToHom ((projectObj_wordFM (synOf G) (G.parents v)).symm.trans
    (FreeCDU.projectObj_of (S := dagSig G) ((dagSig G).src v))) ≫
    FreeCDU.coupon (S := dagSig G) v

lemma avoidsCoupon_couponEval (G : OrderedDAG V) {P : V → Prop} {v : V} (hv : P v) :
    FreeCDU.AvoidsCoupon (S := dagSig G) P (couponEval G v) :=
  FreeCDU.avoidsCoupon_comp (avoidsCoupon_eqToHom P _)
    (FreeCDU.avoidsCoupon_coupon (S := dagSig G) (P := P) hv)

lemma toCDUFunctor_map_couponEval {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (v : V) :
    bn.toCDUFunctor.map (couponEval G v) =
      eqToHom (bn.toCDUFunctor_obj_wordEval (G.parents v)) ≫ bn.cpt v := by
  refine (bn.toCDUFunctor.map_comp _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) (CategoryTheory.eqToHom_map bn.toCDUFunctor _)
    (bn.toCDUFunctor_map_coupon v)).trans ?_
  exact eqToHom_trans_assoc _ _ _

variable [Fintype V]

/-- Prefix of the first `m` vertices in a topological ordering `σ : Fin (Fintype.card V) ≃ V`. -/
@[expose] def prefixVerts (σ : Fin (Fintype.card V) ≃ V) (m : ℕ) : List V :=
  (List.ofFn σ).take m

@[simp] lemma prefixVerts_zero (σ : Fin (Fintype.card V) ≃ V) : prefixVerts σ 0 = [] := by
  simp [prefixVerts]

lemma prefixVerts_card (σ : Fin (Fintype.card V) ≃ V) :
    prefixVerts σ (Fintype.card V) = List.ofFn σ := by
  simp [prefixVerts]

lemma prefixVerts_succ (σ : Fin (Fintype.card V) ≃ V) {m : ℕ} (hm : m < Fintype.card V) :
    prefixVerts σ (m + 1) = prefixVerts σ m ++ [σ ⟨m, hm⟩] := by
  have hlt : m < (List.ofFn σ).length := by simpa using hm
  simp [prefixVerts, List.take_add_one, List.getElem?_eq_getElem hlt]

lemma mem_prefixVerts_iff (σ : Fin (Fintype.card V) ≃ V) (m : ℕ) (w : V) :
    w ∈ prefixVerts σ m ↔ (σ.symm w).1 < m := by
  simp only [prefixVerts, List.mem_take_iff_getElem, List.length_ofFn, List.getElem_ofFn]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa using Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
  · intro hlt
    exact ⟨(σ.symm w).1, lt_min hlt (σ.symm w).2, by simp⟩

lemma parents_subset_prefixVerts (G : OrderedDAG V) (σ : Fin (Fintype.card V) ≃ V)
    (hord : G.digraph.IsTopologicalOrdering σ) {m : ℕ} (hm : m < Fintype.card V) (w : V)
    (hw : w ∈ G.parents (σ ⟨m, hm⟩)) : w ∈ prefixVerts σ m := by
  rw [mem_prefixVerts_iff]
  have hlt := G.acyclic.isTopologicalOrdering_iff_adj_imp_lt.mp hord ((G.mem_parents_iff _ _).mp hw)
  simpa [Fin.lt_def] using hlt

variable [DecidableEq V]

/-- Inductive prefix of the observational joint string diagram along the first `m` vertices of a
topological ordering `σ` of `G`. -/
@[expose] def prefixDiagram (G : OrderedDAG V) (σ : Fin (Fintype.card V) ≃ V)
    (hord : G.digraph.IsTopologicalOrdering σ) :
    ∀ (m : ℕ), m ≤ Fintype.card V → (𝟙_ (Syn G) ⟶ wordEval (synOf G) (prefixVerts σ m))
  | 0, _ => 𝟙 (𝟙_ (Syn G))
  | m + 1, hm =>
    let v := σ ⟨m, hm⟩
    let L := prefixVerts σ m
    prefixDiagram G σ hord m (Nat.le_of_lt hm) ≫ Δ[wordEval (synOf G) L] ≫
      (𝟙 (wordEval (synOf G) L) ⊗ₘ
        (extractWord (synOf G) L (G.parents v) (parents_subset_prefixVerts G σ hord hm) ≫
          couponEval G v)) ≫
      (wordAppendSingletonIso (synOf G) L v).hom ≫
      eqToHom (congrArg (wordEval (synOf G)) (prefixVerts_succ σ hm).symm)

/-- The observational joint string diagram `𝟙_ (Syn G) ⟶ ⨂_i σ(i)` of an ordered DAG `G`
along a topological ordering `σ`. -/
@[expose] def jointDiagram (G : OrderedDAG V) (σ : Fin (Fintype.card V) ≃ V)
    (hord : G.digraph.IsTopologicalOrdering σ) :
    𝟙_ (Syn G) ⟶ wordEval (synOf G) (List.ofFn σ) :=
  prefixDiagram G σ hord (Fintype.card V) le_rfl ≫
    eqToHom (congrArg (wordEval (synOf G)) (prefixVerts_card σ))

theorem avoidsCoupon_prefixDiagram (G : OrderedDAG V) (σ : Fin (Fintype.card V) ≃ V)
    (hord : G.digraph.IsTopologicalOrdering σ) {P : V → Prop} :
    ∀ (m : ℕ) (hm : m ≤ Fintype.card V),
      (∀ i : Fin (Fintype.card V), i.1 < m → P (σ i)) →
      FreeCDU.AvoidsCoupon (S := dagSig G) P (prefixDiagram G σ hord m hm)
  | 0, _, _ => by
    dsimp only [prefixDiagram]
    exact FreeCDU.avoidsCoupon_id P (𝟙_ (Syn G))
  | m + 1, hm, hP => by
    dsimp only [prefixDiagram]
    exact FreeCDU.avoidsCoupon_comp
      (avoidsCoupon_prefixDiagram G σ hord m (Nat.le_of_lt hm)
        (fun i hi ↦ hP i (Nat.lt_succ_of_lt hi)))
      (FreeCDU.avoidsCoupon_comp
        (FreeCDU.avoidsCoupon_comul P (wordEval (synOf G) (prefixVerts σ m)))
        (FreeCDU.avoidsCoupon_comp
          (FreeCDU.avoidsCoupon_tensorHom
            (FreeCDU.avoidsCoupon_id P (wordEval (synOf G) (prefixVerts σ m)))
            (FreeCDU.avoidsCoupon_comp (avoidsCoupon_extractWord G P _ _ _)
              (avoidsCoupon_couponEval G (hP ⟨m, hm⟩ (Nat.lt_succ_self m)))))
          (FreeCDU.avoidsCoupon_comp (avoidsCoupon_wordAppendSingletonIso G P _ _)
            (avoidsCoupon_eqToHom P _))))

theorem avoidsCoupon_jointDiagram (G : OrderedDAG V) (σ : Fin (Fintype.card V) ≃ V)
    (hord : G.digraph.IsTopologicalOrdering σ) {P : V → Prop} (hP : ∀ v : V, P v) :
    FreeCDU.AvoidsCoupon (S := dagSig G) P (jointDiagram G σ hord) :=
  FreeCDU.avoidsCoupon_comp
    (avoidsCoupon_prefixDiagram G σ hord (Fintype.card V) le_rfl (fun i _ ↦ hP (σ i)))
    (avoidsCoupon_eqToHom P _)

/-- Joint state in `FinStoch` obtained by interpreting `jointDiagram G σ hord` via
`bn.toCDUFunctor`. -/
noncomputable def jointState {G : OrderedDAG V} (bn : FiniteBayesianNetwork.{u, w} G)
    (σ : Fin (Fintype.card V) ≃ V) (hord : G.digraph.IsTopologicalOrdering σ) :
    𝟙_ FinStoch.{w} ⟶ wordEval bn.stateSpace (List.ofFn σ) :=
  bn.toCDUFunctor.map (jointDiagram G σ hord) ≫
    eqToHom (bn.toCDUFunctor_obj_wordEval (List.ofFn σ))

/-- Unfolding formula for `jointState`. -/
lemma jointState_def {G : OrderedDAG V} (bn : FiniteBayesianNetwork.{u, w} G)
    (σ : Fin (Fintype.card V) ≃ V) (hord : G.digraph.IsTopologicalOrdering σ) :
    jointState bn σ hord =
      bn.toCDUFunctor.map (jointDiagram G σ hord) ≫
        eqToHom (bn.toCDUFunctor_obj_wordEval (List.ofFn σ)) := by rfl

/-- Real-valued joint probability distribution on vertex configurations `∀ v, bn.stateSpace v`
extracted from `jointState bn σ hord`. -/
noncomputable def jointDist {G : OrderedDAG V} (bn : FiniteBayesianNetwork.{u, w} G)
    (σ : Fin (Fintype.card V) ≃ V) (hord : G.digraph.IsTopologicalOrdering σ)
    (x : ∀ v : V, (bn.stateSpace v).toType) : ℝ :=
  ((jointState bn σ hord).toMat.val (wordTuple bn.stateSpace x (List.ofFn σ)) PUnit.unit : ℝ)

/-- Unfolding formula for `jointDist`. -/
lemma jointDist_def {G : OrderedDAG V} (bn : FiniteBayesianNetwork.{u, w} G)
    (σ : Fin (Fintype.card V) ≃ V) (hord : G.digraph.IsTopologicalOrdering σ)
    (x : ∀ v : V, (bn.stateSpace v).toType) :
    jointDist bn σ hord x =
      ((jointState bn σ hord).toMat.val
        (wordTuple bn.stateSpace x (List.ofFn σ)) PUnit.unit : ℝ) := by rfl

private noncomputable def prefixState {G : OrderedDAG V} (bn : FiniteBayesianNetwork.{u, w} G)
    (σ : Fin (Fintype.card V) ≃ V) (hord : G.digraph.IsTopologicalOrdering σ)
    (m : ℕ) (hm : m ≤ Fintype.card V) :
    𝟙_ FinStoch.{w} ⟶ wordEval bn.stateSpace (prefixVerts σ m) :=
  bn.toCDUFunctor.map (prefixDiagram G σ hord m hm) ≫
    eqToHom (bn.toCDUFunctor_obj_wordEval (prefixVerts σ m))

private lemma prefixDiagram_step_state {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (σ : Fin (Fintype.card V) ≃ V)
    (hord : G.digraph.IsTopologicalOrdering σ) {m : ℕ} (hm : m < Fintype.card V) :
    let v := σ ⟨m, hm⟩
    let L := prefixVerts σ m
    let chan : wordEval bn.stateSpace L ⟶ bn.stateSpace v :=
      extractWord bn.stateSpace L (G.parents v) (parents_subset_prefixVerts G σ hord hm) ≫
        bn.cpt v
    prefixState bn σ hord (m + 1) hm =
      prefixState bn σ hord m (Nat.le_of_lt hm) ≫ Δ[wordEval bn.stateSpace L] ≫
        (𝟙 (wordEval bn.stateSpace L) ⊗ₘ chan) ≫
        (wordAppendSingletonIso bn.stateSpace L v).hom ≫
        eqToHom (congrArg (wordEval bn.stateSpace) (prefixVerts_succ σ hm).symm) := by
  intro v L chan
  have hL := bn.toCDUFunctor_obj_wordEval L
  let s : 𝟙_ FinStoch.{w} ⟶ bn.toCDUFunctor.obj (wordEval (synOf G) L) :=
    bn.toCDUFunctor.map (prefixDiagram G σ hord m (Nat.le_of_lt hm))
  let ext : bn.toCDUFunctor.obj (wordEval (synOf G) L) ⟶
      bn.toCDUFunctor.obj (wordEval (synOf G) (G.parents v)) :=
    bn.toCDUFunctor.map (extractWord (synOf G) L (G.parents v)
      (parents_subset_prefixVerts G σ hord hm))
  let cptM : bn.toCDUFunctor.obj (wordEval (synOf G) (G.parents v)) ⟶ bn.stateSpace v :=
    bn.toCDUFunctor.map (couponEval G v)
  let appM : bn.toCDUFunctor.obj (wordEval (synOf G) L) ⊗ bn.stateSpace v ⟶
      bn.toCDUFunctor.obj (wordEval (synOf G) (L ++ [v])) :=
    bn.toCDUFunctor.map (wordAppendSingletonIso (synOf G) L v).hom
  have hmap : bn.toCDUFunctor.map (prefixDiagram G σ hord (m + 1) hm) =
      s ≫ Δ[bn.toCDUFunctor.obj (wordEval (synOf G) L)] ≫
        (𝟙 (bn.toCDUFunctor.obj (wordEval (synOf G) L)) ⊗ₘ (ext ≫ cptM)) ≫ appM ≫
        bn.toCDUFunctor.map
          (eqToHom (congrArg (wordEval (synOf G)) (prefixVerts_succ σ hm).symm)) :=
    (bn.toCDUFunctor.map_comp _ _).trans (congrArg (s ≫ ·)
      ((bn.toCDUFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) (toCDUFunctor_map_comul bn _)
        ((bn.toCDUFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·)
          ((toCDUFunctor_map_tensor bn _ _).trans (congrArg₂ MonoidalCategory.tensorHom
            (bn.toCDUFunctor.map_id _) (bn.toCDUFunctor.map_comp _ _)))
          (bn.toCDUFunctor.map_comp _ _))))))
  have hchan : ext ≫ cptM = eqToHom hL ≫ chan :=
    (congrArg (ext ≫ ·) (toCDUFunctor_map_couponEval bn v)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ bn.cpt v)
          (toCDUFunctor_map_extractWord bn L (G.parents v) _)).trans
          (Category.assoc _ _ _)))
  have happ : appM ≫ eqToHom (bn.toCDUFunctor_obj_wordEval (L ++ [v])) =
      eqToHom (congrArg (· ⊗ bn.stateSpace v) hL) ≫
        (wordAppendSingletonIso bn.stateSpace L v).hom :=
    toCDUFunctor_map_wordAppendSingletonIso bn L v
  have hs : s ≫ eqToHom hL = prefixState bn σ hord m (Nat.le_of_lt hm) := rfl
  have heq_succ : bn.toCDUFunctor.map (eqToHom (congrArg (wordEval (synOf G))
        (prefixVerts_succ σ hm).symm)) ≫
      eqToHom (bn.toCDUFunctor_obj_wordEval (prefixVerts σ (m + 1))) =
      eqToHom (bn.toCDUFunctor_obj_wordEval (L ++ [v])) ≫
        eqToHom (congrArg (wordEval bn.stateSpace) (prefixVerts_succ σ hm).symm) := by
    rw [CategoryTheory.eqToHom_map, eqToHom_trans, eqToHom_trans]
  have heq_app : eqToHom (congrArg (· ⊗ bn.stateSpace v) hL) =
      eqToHom hL ⊗ₘ 𝟙 (bn.stateSpace v) :=
    (congrArg eqToHom (Subsingleton.elim _ _)).trans
      ((eqToHom_tensorHom_eq hL (rfl : bn.stateSpace v = bn.stateSpace v)).symm.trans
        (congrArg (eqToHom hL ⊗ₘ ·) (eqToHom_refl _ _)))
  have htens_rhs :
      (𝟙 (bn.toCDUFunctor.obj (wordEval (synOf G) L)) ⊗ₘ (ext ≫ cptM)) ≫
        (eqToHom hL ⊗ₘ 𝟙 (bn.stateSpace v)) =
      (eqToHom hL ⊗ₘ eqToHom hL) ≫ (𝟙 (wordEval bn.stateSpace L) ⊗ₘ chan) := by
    rw [hchan, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
      Category.comp_id]
  have hL_eq : Δ[bn.toCDUFunctor.obj (wordEval (synOf G) L)] ≫
      (eqToHom hL ⊗ₘ eqToHom hL) = eqToHom hL ≫ Δ[wordEval bn.stateSpace L] :=
    (eqToHom_comul_eq hL).symm
  have htail_rhs :
      Δ[bn.toCDUFunctor.obj (wordEval (synOf G) L)] ≫
          (𝟙 (bn.toCDUFunctor.obj (wordEval (synOf G) L)) ⊗ₘ (ext ≫ cptM)) ≫ appM ≫
          eqToHom (bn.toCDUFunctor_obj_wordEval (L ++ [v])) =
      eqToHom hL ≫ Δ[wordEval bn.stateSpace L] ≫
        (𝟙 (wordEval bn.stateSpace L) ⊗ₘ chan) ≫
        (wordAppendSingletonIso bn.stateSpace L v).hom := by
    rw [happ, heq_app,
      ← Category.assoc (_ ⊗ₘ (ext ≫ cptM)) (eqToHom hL ⊗ₘ 𝟙 (bn.stateSpace v)),
      htens_rhs, Category.assoc (eqToHom hL ⊗ₘ eqToHom hL), ← Category.assoc Δ[_], hL_eq,
      Category.assoc]
  have hmid :
      (s ≫ Δ[bn.toCDUFunctor.obj (wordEval (synOf G) L)] ≫
          (𝟙 (bn.toCDUFunctor.obj (wordEval (synOf G) L)) ⊗ₘ (ext ≫ cptM)) ≫ appM ≫
          bn.toCDUFunctor.map
            (eqToHom (congrArg (wordEval (synOf G)) (prefixVerts_succ σ hm).symm))) ≫
        eqToHom (bn.toCDUFunctor_obj_wordEval (prefixVerts σ (m + 1))) =
      s ≫ Δ[bn.toCDUFunctor.obj (wordEval (synOf G) L)] ≫
        (𝟙 (bn.toCDUFunctor.obj (wordEval (synOf G) L)) ⊗ₘ (ext ≫ cptM)) ≫ appM ≫
        eqToHom (bn.toCDUFunctor_obj_wordEval (L ++ [v])) ≫
        eqToHom (congrArg (wordEval bn.stateSpace) (prefixVerts_succ σ hm).symm) := by
    simp only [Category.assoc, heq_succ]
  have hfinal :
      s ≫ Δ[bn.toCDUFunctor.obj (wordEval (synOf G) L)] ≫
        (𝟙 (bn.toCDUFunctor.obj (wordEval (synOf G) L)) ⊗ₘ (ext ≫ cptM)) ≫ appM ≫
        eqToHom (bn.toCDUFunctor_obj_wordEval (L ++ [v])) ≫
        eqToHom (congrArg (wordEval bn.stateSpace) (prefixVerts_succ σ hm).symm) =
      prefixState bn σ hord m (Nat.le_of_lt hm) ≫ Δ[wordEval bn.stateSpace L] ≫
        (𝟙 (wordEval bn.stateSpace L) ⊗ₘ chan) ≫
        (wordAppendSingletonIso bn.stateSpace L v).hom ≫
        eqToHom (congrArg (wordEval bn.stateSpace) (prefixVerts_succ σ hm).symm) := by
    rw [← Category.assoc appM, ← Category.assoc (_ ⊗ₘ (ext ≫ cptM)), ← Category.assoc Δ[_],
      htail_rhs]
    simp only [Category.assoc]
    rw [← Category.assoc s (eqToHom hL), hs]
  exact (congrArg (· ≫ _) hmap).trans (hmid.trans hfinal)

omit [Fintype V] [DecidableEq V] in
private lemma comp_eqToHom_wordTuple_val (fo : V → FinStoch.{w}) (x : ∀ v, fo v)
    {l₁ l₂ : List V} (h : l₁ = l₂) (s : 𝟙_ FinStoch.{w} ⟶ wordEval fo l₂) :
    (s ≫ eqToHom (congrArg (wordEval fo) h.symm)).toMat.val (wordTuple fo x l₁) PUnit.unit =
      s.toMat.val (wordTuple fo x l₂) PUnit.unit := by
  subst h; simp

private lemma prefixState_val {G : OrderedDAG V} (bn : FiniteBayesianNetwork.{u, w} G)
    (σ : Fin (Fintype.card V) ≃ V) (hord : G.digraph.IsTopologicalOrdering σ)
    (x : ∀ v : V, (bn.stateSpace v).toType) :
    ∀ (m : ℕ) (hm : m ≤ Fintype.card V),
      (prefixState bn σ hord m hm).toMat.val
          (wordTuple bn.stateSpace x (prefixVerts σ m)) PUnit.unit =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.1 < m),
          (bn.cpt (σ i)).toMat.val (x (σ i)) (wordTuple bn.stateSpace x (G.parents (σ i)))
  | 0, hm => by
    let s0 : 𝟙_ FinStoch.{w} ⟶ wordEval bn.stateSpace [] := 𝟙 (𝟙_ FinStoch.{w})
    have h0 : prefixState bn σ hord 0 hm =
        s0 ≫ eqToHom (congrArg (wordEval bn.stateSpace) (prefixVerts_zero σ).symm) := by
      dsimp only [prefixState, prefixDiagram]
      exact (congrArg (· ≫ _) (bn.toCDUFunctor.map_id (𝟙_ (Syn G)))).trans
        (congrArg₂ (· ≫ ·) rfl (congrArg eqToHom (Subsingleton.elim _ _)))
    have hval : (prefixState bn σ hord 0 hm).toMat.val
          (wordTuple bn.stateSpace x (prefixVerts σ 0)) PUnit.unit = 1 := by
      rw [h0, comp_eqToHom_wordTuple_val bn.stateSpace x (prefixVerts_zero σ) s0]
      change (𝟙 (𝟙_ FinStoch.{w}) : 𝟙_ FinStoch.{w} ⟶ 𝟙_ FinStoch.{w}).toMat.val
        PUnit.unit PUnit.unit = 1
      rw [FinStoch.id_val]; simp
    simp [hval]
  | m + 1, hm => by
    have hm_lt : m < Fintype.card V := hm
    have ih := prefixState_val bn σ hord x m (Nat.le_of_lt hm_lt)
    let v := σ ⟨m, hm_lt⟩
    let L := prefixVerts σ m
    let chan := extractWord bn.stateSpace L (G.parents v)
      (parents_subset_prefixVerts G σ hord hm_lt) ≫ bn.cpt v
    rw [prefixDiagram_step_state bn σ hord hm_lt]
    simp only [← Category.assoc]
    rw [comp_eqToHom_wordTuple_val bn.stateSpace x (prefixVerts_succ σ hm_lt),
      wordAppendSingletonIso_hom_eq_ofEquiv, ← wordAppendEquiv_wordTuple bn.stateSpace x L v,
      finStoch_comp_ofEquiv_state_val, Category.assoc (prefixState bn σ hord m _),
      FinStoch.state_copy_tensor_val, ih]
    have hchan_val : chan.toMat.val (x v) (wordTuple bn.stateSpace x L) =
        (bn.cpt v).toMat.val (x v) (wordTuple bn.stateSpace x (G.parents v)) := by
      dsimp only [chan]
      rw [FinStoch.comp_val]
      simp_rw [extractWord_wordTuple_val]
      simp [mul_ite]
    rw [hchan_val]
    have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.1 < m + 1) =
        insert ⟨m, hm_lt⟩ (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.1 < m)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      omega
    rw [hfilt, Finset.prod_insert (by simp), mul_comm]

/-- Interpretation of `jointDiagram G σ hord` in `FinStoch` equals `bayesianJointDist`
(`P(V_G) = ∏ A, P(A | Pa(A))`). -/
theorem jointDist_eq_bayesianJointDist {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (σ : Fin (Fintype.card V) ≃ V)
    (hord : G.digraph.IsTopologicalOrdering σ) :
    jointDist bn σ hord = bayesianJointDist G.digraph bn.toCPT := by
  funext x
  have hjs : jointState bn σ hord =
      prefixState bn σ hord (Fintype.card V) le_rfl ≫
        eqToHom (congrArg (wordEval bn.stateSpace) (prefixVerts_card σ)) := by
    let f : 𝟙_ FinStoch.{w} ⟶
        bn.toCDUFunctor.obj (wordEval (synOf G) (prefixVerts σ (Fintype.card V))) :=
      bn.toCDUFunctor.map (prefixDiagram G σ hord (Fintype.card V) le_rfl)
    have hmap : bn.toCDUFunctor.map (jointDiagram G σ hord) =
        f ≫ eqToHom (congrArg (fun X ↦ bn.toCDUFunctor.obj X)
          (congrArg (wordEval (synOf G)) (prefixVerts_card σ))) :=
      (bn.toCDUFunctor.map_comp _ _).trans (congrArg (f ≫ ·) (CategoryTheory.eqToHom_map _ _))
    refine (congrArg (· ≫ _) hmap).trans ?_
    change (f ≫ eqToHom _) ≫ eqToHom _ = (f ≫ eqToHom _) ≫ eqToHom _
    rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_trans]
  have hval := prefixState_val bn σ hord x (Fintype.card V) le_rfl
  have hjs_val : (jointState bn σ hord).toMat.val
        (wordTuple bn.stateSpace x (List.ofFn σ)) PUnit.unit =
      (prefixState bn σ hord (Fintype.card V) le_rfl).toMat.val
        (wordTuple bn.stateSpace x (prefixVerts σ (Fintype.card V))) PUnit.unit := by
    rw [hjs]
    exact comp_eqToHom_wordTuple_val bn.stateSpace x (prefixVerts_card σ).symm _
  have hprod : (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.1 < Fintype.card V),
        ((bn.cpt (σ i)).toMat.val (x (σ i)) (wordTuple bn.stateSpace x (G.parents (σ i))) : ℝ)) =
      ∏ v : V, bn.toCPT v (fun w ↦ x w.1) (x v) := by
    have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.1 < Fintype.card V) =
        Finset.univ := by ext i; simp
    rw [hfilt]
    exact Fintype.prod_equiv σ _ _ fun i ↦ by
      simp [FiniteBayesianNetwork.toCPT_apply, evalParentTuple_restrict]
  dsimp only [jointDist]
  rw [hjs_val, hval, NNReal.coe_prod]
  exact hprod.trans (bayesianJointDist_apply G.digraph bn.toCPT x).symm

/-- Every `FiniteBayesianNetwork` joint state diagram satisfies `HasBayesianFactorization`. -/
theorem hasBayesianFactorization_jointDist {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (σ : Fin (Fintype.card V) ≃ V)
    (hord : G.digraph.IsTopologicalOrdering σ) :
    HasBayesianFactorization (α := fun v ↦ (bn.stateSpace v).toType)
      G.digraph (jointDist bn σ hord) :=
  ⟨bn.toCPT, bn.toIsCondProbTableFamily, jointDist_eq_bayesianJointDist bn σ hord⟩

/-- `jointDist bn σ hord` is a valid probability distribution over vertex configurations. -/
theorem isProbDist_jointDist {G : OrderedDAG V} (bn : FiniteBayesianNetwork.{u, w} G)
    (σ : Fin (Fintype.card V) ≃ V) (hord : G.digraph.IsTopologicalOrdering σ) :
    IsProbDist (jointDist bn σ hord) :=
  (hasBayesianFactorization_jointDist bn σ hord).isProbDist G.acyclic

end JointDiagramConstruction

end Papers.arxiv_1811_08338
