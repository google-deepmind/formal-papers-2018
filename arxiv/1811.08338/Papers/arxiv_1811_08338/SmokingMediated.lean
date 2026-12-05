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

public import Papers.arxiv_1811_08338.Surgery
public import Papers.arxiv_1811_08338.CombDisintegration

/-!
# Mediated Smoking Model and Front-Door Identifiability (`arXiv:1811.08338v1`, Sections 4, 7)

Formalization of the mediated smoking-tar-cancer model (`H → S → T → C`, `H → C`) from Section 4
(Eq. (8)) and its symbolic comb factorisation, surgical identifiability, and Pearl front-door
formula from Section 7 (Eq. (14)) of *Causal Inference by String Diagram Surgery*
(`arXiv:1811.08338v1`), under standard Lean axioms.

## Main declarations

- Mediated smoking model (Section 4, Eq. (8)): `SmokingMediatedNode`, `smokingMediatedOrder`,
  `smokingMediatedDAG`, `smokingMediatedOrder_isTopological`, `smokingMediatedBN`,
  `smokingObsDiag`, `smokingObsState`, `smokingObsState_eq_diagram`,
  `smokingObsState_eq_map_smokingObsDiag`.
- Comb factorisation and causal identifiability (Section 7, Eq. (14)): `smokingCombF`,
  `isCombTwo_smokingCombF`, `smokingObsState_eq_combComposeB`, `smokingCutState`,
  `smokingCutState_eq_replace`, `smokingCutState_eq_diagram`, `smokingCutState_eq_map_synCut`,
  `cutCombS`, `isCombTwo_cutCombS`, `smokingCutState_eq_cut_comb`, `smokingCutState_identifiable`,
  `smokingCutState_frontDoor_val`, `smokingCutState_frontDoor_doubleDisint_val`.

## Source correspondence

`causal-strings.tex` (`arXiv:1811.08338v1`):
- Section 4 (`lines 828-868`, Eq. (8), `figures/smoking-hidden-2.tikz`): `SmokingMediatedNode`,
  `smokingMediatedDAG`, `smokingMediatedBN`, `smokingObsDiag`, `smokingObsState`,
  `smokingObsState_eq_diagram`, `smokingObsState_eq_map_smokingObsDiag`.
- Section 7 (`lines 1141-1170`, `figures/smoking-hidden-factor.tikz`, Eq. (14),
  `figures/cut-derivation.tikz`): `smokingCombF`, `smokingObsState_eq_combComposeB`,
  `smokingCutState`, `cutCombS`, `smokingCutState_eq_cut_comb`, `smokingCutState_identifiable`,
  `smokingCutState_frontDoor_val`, `smokingCutState_frontDoor_doubleDisint_val`.
-/

public section

universe w

namespace Papers.arxiv_1811_08338

open CategoryTheory MonoidalCategory BraidedCategory ComonObj CopyDiscardCategory
open ProbabilityTheory
open scoped NNReal BigOperators

/-! ### 1. Section 4 (Eq. (8)): Mediated Smoking Model (`H → S → T → C`, `H → C`) -/

section MediatedSmoking

/-- Vertices of the mediated smoking-cancer causal DAG (`H → S → T → C`, `H → C`). -/
inductive SmokingMediatedNode : Type
  | H
  | S
  | T
  | C
  deriving DecidableEq, Inhabited

instance : Fintype SmokingMediatedNode where
  elems := ⟨([SmokingMediatedNode.H, SmokingMediatedNode.S, SmokingMediatedNode.T,
    SmokingMediatedNode.C] : List SmokingMediatedNode), by decide⟩
  complete x := by cases x <;> decide

/-- Topological ordering `[.H, .S, .T, .C]` of `SmokingMediatedNode`. -/
@[expose, reducible] def smokingMediatedOrder :
    Fin (Fintype.card SmokingMediatedNode) ≃ SmokingMediatedNode where
  toFun | 0 => .H | 1 => .S | 2 => .T | 3 => .C
  invFun | .H => 0 | .S => 1 | .T => 2 | .C => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by cases x <;> rfl

@[simp] theorem smokingMediatedOrder_zero : smokingMediatedOrder 0 = .H := rfl
@[simp] theorem smokingMediatedOrder_one : smokingMediatedOrder 1 = .S := rfl
@[simp] theorem smokingMediatedOrder_two : smokingMediatedOrder 2 = .T := rfl
@[simp] theorem smokingMediatedOrder_three : smokingMediatedOrder 3 = .C := rfl

private lemma list_ofFn_smokingMediatedOrder :
    List.ofFn smokingMediatedOrder = [.H, .S, .T, .C] := rfl

/-- Ordered DAG for the mediated smoking model (`H → S`, `S → T`, `T → C`, `H → C`). In
`figures/smoking-hidden-2.tikz`, node `C` receives `T` on the left and `H` on the right. -/
@[expose] def smokingMediatedDAG : OrderedDAG SmokingMediatedNode where
  digraph := ⟨fun u v ↦
    (u = .H ∧ v = .S) ∨ (u = .S ∧ v = .T) ∨ (u = .T ∧ v = .C) ∨ (u = .H ∧ v = .C)⟩
  acyclic := by
    rw [Digraph.isAcyclic_iff_isLoopless_and_exists_isTopologicalOrdering]
    refine ⟨fun v hv ↦ by cases v <;> simp at hv, smokingMediatedOrder, ?_⟩
    intro i j hij hadj
    rw [Fin.lt_def] at hij
    fin_cases i <;> fin_cases j <;> simp_all [smokingMediatedOrder]
  parents | .H => [] | .S => [.H] | .T => [.S] | .C => [.T, .H]
  parents_nodup v := by cases v <;> simp
  mem_parents_iff v w := by cases v <;> cases w <;> simp

/-- `smokingMediatedOrder` is a topological ordering of `smokingMediatedDAG`. -/
theorem smokingMediatedOrder_isTopological :
    smokingMediatedDAG.digraph.IsTopologicalOrdering smokingMediatedOrder := by
  intro i j hij hadj
  rw [Fin.lt_def] at hij
  fin_cases i <;> fin_cases j <;> simp_all [smokingMediatedDAG, smokingMediatedOrder]

/-- Construct a `FiniteBayesianNetwork smokingMediatedDAG` from `h : 𝟙_ FinStoch ⟶ H`,
`s : H ⟶ S`, `t : S ⟶ T`, and `c : T ⊗ H ⟶ C`. -/
@[expose, reducible] def smokingMediatedBN (H S T C : FinStoch.{w})
    (h : 𝟙_ FinStoch.{w} ⟶ H) (s : H ⟶ S) (t : S ⟶ T) (c : T ⊗ H ⟶ C) :
    FiniteBayesianNetwork smokingMediatedDAG where
  stateSpace | .H => H | .S => S | .T => T | .C => C
  cpt | .H => h | .S => s | .T => t | .C => c

@[simp] theorem smokingMediatedBN_stateSpace_H (H S T C : FinStoch.{w})
    (h : 𝟙_ FinStoch.{w} ⟶ H) (s : H ⟶ S) (t : S ⟶ T) (c : T ⊗ H ⟶ C) :
    (smokingMediatedBN H S T C h s t c).stateSpace .H = H := rfl

@[simp] theorem smokingMediatedBN_stateSpace_S (H S T C : FinStoch.{w})
    (h : 𝟙_ FinStoch.{w} ⟶ H) (s : H ⟶ S) (t : S ⟶ T) (c : T ⊗ H ⟶ C) :
    (smokingMediatedBN H S T C h s t c).stateSpace .S = S := rfl

@[simp] theorem smokingMediatedBN_stateSpace_T (H S T C : FinStoch.{w})
    (h : 𝟙_ FinStoch.{w} ⟶ H) (s : H ⟶ S) (t : S ⟶ T) (c : T ⊗ H ⟶ C) :
    (smokingMediatedBN H S T C h s t c).stateSpace .T = T := rfl

@[simp] theorem smokingMediatedBN_stateSpace_C (H S T C : FinStoch.{w})
    (h : 𝟙_ FinStoch.{w} ⟶ H) (s : H ⟶ S) (t : S ⟶ T) (c : T ⊗ H ⟶ C) :
    (smokingMediatedBN H S T C h s t c).stateSpace .C = C := rfl

/-- Syntactic string diagram in `Syn smokingMediatedDAG` representing the observed `(S, T, C)`
marginal of `figures/smoking-hidden-2.tikz` (Eq. (8)). -/
@[expose] def smokingObsDiag :
    𝟙_ (Syn smokingMediatedDAG) ⟶
      synOf smokingMediatedDAG .S ⊗
        synOf smokingMediatedDAG .T ⊗ synOf smokingMediatedDAG .C :=
  let H := synOf smokingMediatedDAG .H
  let S := synOf smokingMediatedDAG .S
  let T := synOf smokingMediatedDAG .T
  couponEval smokingMediatedDAG .H ≫ Δ[H] ≫
    (couponEval smokingMediatedDAG .S ⊗ₘ 𝟙 H) ≫ (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫
    (S ◁ (couponEval smokingMediatedDAG .T ⊗ₘ 𝟙 H)) ≫ (S ◁ (Δ[T] ▷ H)) ≫
    (S ◁ (α_ T T H).hom) ≫ (S ◁ (T ◁ couponEval smokingMediatedDAG .C))

/-- Observed marginal state on `(S, T, C)` obtained by discarding latent variable `H`. -/
@[expose] noncomputable def smokingObsState
    (bn : FiniteBayesianNetwork.{0, w} smokingMediatedDAG) :
    𝟙_ FinStoch.{w} ⟶ bn.stateSpace .S ⊗ bn.stateSpace .T ⊗ bn.stateSpace .C :=
  jointState bn smokingMediatedOrder smokingMediatedOrder_isTopological ≫
    (ε[bn.stateSpace .H] ⊗ₘ 𝟙 (bn.stateSpace .S ⊗ bn.stateSpace .T ⊗ bn.stateSpace .C)) ≫
    (λ_ (bn.stateSpace .S ⊗ bn.stateSpace .T ⊗ bn.stateSpace .C)).hom

/-- Definitional unfolding of `smokingObsState`. -/
theorem smokingObsState_def (bn : FiniteBayesianNetwork.{0, w} smokingMediatedDAG) :
    smokingObsState bn =
      jointState bn smokingMediatedOrder smokingMediatedOrder_isTopological ≫
        (ε[bn.stateSpace .H] ⊗ₘ
          𝟙 (bn.stateSpace .S ⊗ bn.stateSpace .T ⊗ bn.stateSpace .C)) ≫
        (λ_ (bn.stateSpace .S ⊗ bn.stateSpace .T ⊗ bn.stateSpace .C)).hom := rfl

private lemma eqToHom_comp_self {C : Type*} [Category C] {X : C} (h : X = X) {Y : C}
    (f : X ⟶ Y) : eqToHom h ≫ f = f := by
  rw [eqToHom_refl, Category.id_comp]

private lemma eqToHom_comp_eqToHom_self {C : Type*} [Category C] {X Y : C}
    (h0 : X = X) (h1 : Y = Y) (f : X ⟶ Y) :
    eqToHom h0 ≫ f ≫ eqToHom h1 = f := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma finStoch_sum_tensor {X Y : FinStoch.{w}} {M : Type*} [AddCommMonoid M]
    (f : ↥(X ⊗ Y) → M) :
    (∑ p : ↥(X ⊗ Y), f p) = ∑ x : X, ∑ y : Y, f (x, y) :=
  Fintype.sum_prod_type f

private lemma comp_tensor_val {W X Y Z : FinStoch.{w}} (f : W ⟶ X ⊗ Y) (g : X ⊗ Y ⟶ Z)
    (z : Z) (w : W) :
    (f ≫ g).toMat.val z w = ∑ x : X, ∑ y : Y, g.toMat.val z (x, y) * f.toMat.val (x, y) w :=
  (FinStoch.comp_val f g z w).trans (Fintype.sum_prod_type _)

private lemma smokingObsState_val_bn (bn : FiniteBayesianNetwork.{0, w} smokingMediatedDAG)
    (s₀ : bn.stateSpace .S) (t₀ : bn.stateSpace .T) (c₀ : bn.stateSpace .C)
    (u : ↥(𝟙_ FinStoch.{w})) :
    (smokingObsState bn).toMat.val (s₀, (t₀, c₀)) u =
      ∑ h₀ : bn.stateSpace .H,
        (bn.cpt .H).toMat.val h₀ PUnit.unit *
          (bn.cpt .S).toMat.val s₀ h₀ *
          (bn.cpt .T).toMat.val t₀ s₀ *
          (bn.cpt .C).toMat.val c₀ (t₀, h₀) := by
  obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
  let js : 𝟙_ FinStoch.{w} ⟶
      bn.stateSpace .H ⊗ (bn.stateSpace .S ⊗ bn.stateSpace .T ⊗ bn.stateSpace .C) :=
    jointState bn smokingMediatedOrder smokingMediatedOrder_isTopological
  change (js ≫ (ε[bn.stateSpace .H] ⊗ₘ
      𝟙 (bn.stateSpace .S ⊗ bn.stateSpace .T ⊗ bn.stateSpace .C)) ≫
    (λ_ (bn.stateSpace .S ⊗ bn.stateSpace .T ⊗ bn.stateSpace .C)).hom).toMat.val
      (s₀, (t₀, c₀)) PUnit.unit = _
  rw [comp_tensor_val]
  have hdisc : ∀ (h₀ : bn.stateSpace .H)
      (stc : ↥(bn.stateSpace .S ⊗ bn.stateSpace .T ⊗ bn.stateSpace .C)),
      ((ε[bn.stateSpace .H] ⊗ₘ
          𝟙 (bn.stateSpace .S ⊗ bn.stateSpace .T ⊗ bn.stateSpace .C)) ≫
        (λ_ (bn.stateSpace .S ⊗ bn.stateSpace .T ⊗ bn.stateSpace .C)).hom).toMat.val
          (s₀, (t₀, c₀)) (h₀, stc) =
        if stc = (s₀, (t₀, c₀)) then 1 else 0 := fun h₀ stc ↦ by
    rw [finStoch_discard_left_val, FinStoch.id_val]
    by_cases hstc : (s₀, (t₀, c₀)) = stc
    · subst hstc; simp
    · have hstc' : stc ≠ (s₀, (t₀, c₀)) := Ne.symm hstc
      simp [hstc, hstc']
  simp_rw [hdisc, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun h₀ _ ↦ ?_
  let x : ∀ v : SmokingMediatedNode, (bn.stateSpace v).toType :=
    fun | .H => h₀ | .S => s₀ | .T => t₀ | .C => c₀
  have hj := congrArg (· x)
    (jointDist_eq_bayesianJointDist bn smokingMediatedOrder smokingMediatedOrder_isTopological)
  rw [jointDist_def, bayesianJointDist_apply] at hj
  have hprod : (∏ v : SmokingMediatedNode, bn.toCPT v (fun w ↦ x w.1) (x v)) =
      ((bn.cpt .H).toMat.val h₀ PUnit.unit : ℝ) *
        ((bn.cpt .S).toMat.val s₀ h₀ : ℝ) *
        ((bn.cpt .T).toMat.val t₀ s₀ : ℝ) *
        ((bn.cpt .C).toMat.val c₀ (t₀, h₀) : ℝ) :=
    (Fintype.prod_equiv smokingMediatedOrder.symm _
      (fun i ↦ bn.toCPT (smokingMediatedOrder i) (fun w ↦ x w.1) (x (smokingMediatedOrder i)))
      (fun v ↦ by cases v <;> rfl)).trans (Fin.prod_univ_four _)
  have hreal : (js.toMat.val (h₀, (s₀, (t₀, c₀))) PUnit.unit : ℝ) =
      ((bn.cpt .H).toMat.val h₀ PUnit.unit : ℝ) *
        ((bn.cpt .S).toMat.val s₀ h₀ : ℝ) *
        ((bn.cpt .T).toMat.val t₀ s₀ : ℝ) *
        ((bn.cpt .C).toMat.val c₀ (t₀, h₀) : ℝ) := hj.trans hprod
  exact NNReal.coe_injective hreal

/-- Entrywise formula for `smokingObsState (smokingMediatedBN H S T C h s t c)`. -/
@[simp] theorem smokingObsState_val (H S T C : FinStoch.{w})
    (h : 𝟙_ FinStoch.{w} ⟶ H) (s : H ⟶ S) (t : S ⟶ T) (c : T ⊗ H ⟶ C)
    (s₀ : S) (t₀ : T) (c₀ : C) (u : ↥(𝟙_ FinStoch.{w})) :
    (smokingObsState (smokingMediatedBN H S T C h s t c)).toMat.val (s₀, (t₀, c₀)) u =
      ∑ h₀ : H, h.toMat.val h₀ PUnit.unit * s.toMat.val s₀ h₀ * t.toMat.val t₀ s₀ *
        c.toMat.val c₀ (t₀, h₀) :=
  smokingObsState_val_bn (smokingMediatedBN H S T C h s t c) s₀ t₀ c₀ u

private lemma chan_copy_assoc_val {X Y Z : FinStoch.{w}} (f : X ⟶ Y)
    (y₁ y₂ : Y) (z' : Z) (x : X) (z : Z) :
    ((f ⊗ₘ 𝟙 Z) ≫ (Δ[Y] ▷ Z) ≫ (α_ Y Y Z).hom).toMat.val (y₁, (y₂, z')) (x, z) =
      if y₁ = y₂ ∧ z' = z then f.toMat.val y₁ x else 0 := by
  have h1 : (f ⊗ₘ 𝟙 Z) ≫ (Δ[Y] ▷ Z) = (f ≫ Δ[Y]) ⊗ₘ 𝟙 Z := by
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id]
  rw [← Category.assoc, h1, finStoch_associator_hom_eq_ofEquiv, FinStoch.comp_toMat,
    FinStoch.ofEquiv_toMat, MatNNReal.comp_ofEquiv_val]
  change ((f ≫ Δ[Y]) ⊗ₘ 𝟙 Z).toMat.val ((y₁, y₂), z') (x, z) = _
  rw [FinStoch.tensorHom_toMat, MatNNReal.tensorHom_val, FinStoch.id_val, FinStoch.comp_val]
  have hcomul : ∀ y : Y, (Δ[Y]).toMat.val (y₁, y₂) y * f.toMat.val y x =
      if y = y₁ then (if y₁ = y₂ then f.toMat.val y₁ x else 0) else 0 := fun y ↦ by
    rw [FinStoch.comul_toMat, MatNNReal.comul_val]
    by_cases hy1 : y = y₁ <;> by_cases hy2 : y₁ = y₂
    · subst hy1 hy2; simp
    · subst hy1; simp [hy2]
    · simp [hy1]
    · simp [hy1]
  simp_rw [hcomul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hy : y₁ = y₂ <;> by_cases hz : z' = z <;> simp [hy, hz]

private lemma smokingObsState_eq_diagram_bn
    (bn : FiniteBayesianNetwork.{0, w} smokingMediatedDAG) :
    let H := bn.stateSpace .H
    let S := bn.stateSpace .S
    let T := bn.stateSpace .T
    smokingObsState bn =
      bn.cpt .H ≫ Δ[H] ≫ (bn.cpt .S ⊗ₘ 𝟙 H) ≫ (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫
        (S ◁ (bn.cpt .T ⊗ₘ 𝟙 H)) ≫ (S ◁ (Δ[T] ▷ H)) ≫ (S ◁ (α_ T T H).hom) ≫
        (S ◁ (T ◁ bn.cpt .C)) := by
  intro H S T
  let C := bn.stateSpace .C
  let h : 𝟙_ FinStoch.{w} ⟶ H := bn.cpt .H
  let s : H ⟶ S := bn.cpt .S
  let t : S ⟶ T := bn.cpt .T
  let c : T ⊗ H ⟶ C := bn.cpt .C
  refine FinStoch.hom_ext fun ⟨(s₀ : S), ⟨(t₀ : T), (c₀ : C)⟩⟩ u ↦ ?_
  obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
  have hobs := smokingObsState_val_bn bn s₀ t₀ c₀ PUnit.unit
  let rblock : S ⊗ H ⟶ T ⊗ C := ((t ⊗ₘ 𝟙 H) ≫ (Δ[T] ▷ H) ≫ (α_ T T H).hom) ≫ (T ◁ c)
  have hright_block : ∀ (s₂ : S) (h₂ : H),
      rblock.toMat.val (t₀, c₀) (s₂, h₂) =
        t.toMat.val t₀ s₂ * c.toMat.val c₀ (t₀, h₂) := fun s₂ h₂ ↦ by
    rw [comp_tensor_val]
    simp_rw [finStoch_sum_tensor, FinStoch.whiskerLeft_toMat, MatNNReal.whiskerLeft_val,
      chan_copy_assoc_val]
    simp [ite_and, ite_mul, mul_ite, mul_comm]
  let mid : H ⊗ H ⟶ S ⊗ T ⊗ C :=
    (s ⊗ₘ 𝟙 H) ≫ (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫
      (S ◁ (t ⊗ₘ 𝟙 H)) ≫ (S ◁ (Δ[T] ▷ H)) ≫ (S ◁ (α_ T T H).hom) ≫ (S ◁ (T ◁ c))
  have hmid : ∀ h₀ : H,
      mid.toMat.val (s₀, (t₀, c₀)) (h₀, h₀) =
        s.toMat.val s₀ h₀ * (t.toMat.val t₀ s₀ * c.toMat.val c₀ (t₀, h₀)) := fun h₀ ↦ by
    have hreassoc : mid = ((s ⊗ₘ 𝟙 H) ≫ (Δ[S] ▷ H) ≫ (α_ S S H).hom) ≫ (S ◁ rblock) := by
      simp only [mid, rblock, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hreassoc, comp_tensor_val]
    simp_rw [finStoch_sum_tensor, FinStoch.whiskerLeft_toMat, MatNNReal.whiskerLeft_val,
      chan_copy_assoc_val]
    simp [ite_and, ite_mul, mul_ite, hright_block, mul_comm]
  have hcopy : ∀ h₀ : H,
      (Δ[H] ≫ mid).toMat.val (s₀, (t₀, c₀)) h₀ =
        s.toMat.val s₀ h₀ * (t.toMat.val t₀ s₀ * c.toMat.val c₀ (t₀, h₀)) := fun h₀ ↦ by
    rw [comp_tensor_val]
    have hterm : ∀ h₁ h₂ : H,
        mid.toMat.val (s₀, (t₀, c₀)) (h₁, h₂) * (Δ[H]).toMat.val (h₁, h₂) h₀ =
          if h₁ = h₀ then (if h₂ = h₀ then mid.toMat.val (s₀, (t₀, c₀)) (h₁, h₂) else 0)
          else 0 := by
      intro h₁ h₂
      rw [FinStoch.comul_toMat, MatNNReal.comul_val]
      by_cases hh1 : h₀ = h₁ <;> by_cases hh2 : h₀ = h₂
      · subst hh1 hh2; simp
      · subst hh1; simp [hh2, Ne.symm hh2]
      · simp [hh1, Ne.symm hh1]
      · simp [hh1, Ne.symm hh1]
    simp_rw [hterm]
    simp [hmid h₀]
  have hrhs : (h ≫ Δ[H] ≫ mid).toMat.val (s₀, (t₀, c₀)) PUnit.unit =
      ∑ h₀ : H, h.toMat.val h₀ PUnit.unit * s.toMat.val s₀ h₀ * t.toMat.val t₀ s₀ *
        c.toMat.val c₀ (t₀, h₀) := by
    rw [FinStoch.comp_val]
    refine Finset.sum_congr rfl fun h₀ _ ↦ ?_
    rw [hcopy h₀]
    ring
  exact hobs.trans hrhs.symm

/-- String-diagram form of `smokingObsState` matching Eq. (8)
(`figures/smoking-hidden-2.tikz`). -/
theorem smokingObsState_eq_diagram (H S T C : FinStoch.{w})
    (h : 𝟙_ FinStoch.{w} ⟶ H) (s : H ⟶ S) (t : S ⟶ T) (c : T ⊗ H ⟶ C) :
    smokingObsState (smokingMediatedBN H S T C h s t c) =
      h ≫ Δ[H] ≫ (s ⊗ₘ 𝟙 H) ≫ (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫
        (S ◁ (t ⊗ₘ 𝟙 H)) ≫ (S ◁ (Δ[T] ▷ H)) ≫ (S ◁ (α_ T T H).hom) ≫
        (S ◁ (T ◁ c)) :=
  smokingObsState_eq_diagram_bn (smokingMediatedBN H S T C h s t c)

private lemma toCDUFunctor_map_whiskerLeft (bn : FiniteBayesianNetwork.{0, w} smokingMediatedDAG)
    (X : Syn smokingMediatedDAG) {Y Z : Syn smokingMediatedDAG} (f : Y ⟶ Z) :
    bn.toCDUFunctor.map (X ◁ f) = bn.toCDUFunctor.obj X ◁ bn.toCDUFunctor.map f := by
  have h : bn.toCDUFunctor.map (X ◁ f) =
      𝟙 (bn.toCDUFunctor.obj X ⊗ bn.toCDUFunctor.obj Y) ≫
        (bn.toCDUFunctor.obj X ◁ bn.toCDUFunctor.map f) ≫
        𝟙 (bn.toCDUFunctor.obj X ⊗ bn.toCDUFunctor.obj Z) := by
    have h' := Functor.Monoidal.map_whiskerLeft bn.toCDUFunctor X f
    rwa [bn.toCDUFunctor_δ, bn.toCDUFunctor_μ] at h'
  rwa [Category.id_comp, Category.comp_id] at h

private lemma toCDUFunctor_map_whiskerRight (bn : FiniteBayesianNetwork.{0, w} smokingMediatedDAG)
    {X Y : Syn smokingMediatedDAG} (f : X ⟶ Y) (Z : Syn smokingMediatedDAG) :
    bn.toCDUFunctor.map (f ▷ Z) = bn.toCDUFunctor.map f ▷ bn.toCDUFunctor.obj Z := by
  have h : bn.toCDUFunctor.map (f ▷ Z) =
      𝟙 (bn.toCDUFunctor.obj X ⊗ bn.toCDUFunctor.obj Z) ≫
        (bn.toCDUFunctor.map f ▷ bn.toCDUFunctor.obj Z) ≫
        𝟙 (bn.toCDUFunctor.obj Y ⊗ bn.toCDUFunctor.obj Z) := by
    have h' := Functor.Monoidal.map_whiskerRight bn.toCDUFunctor f Z
    rwa [bn.toCDUFunctor_δ, bn.toCDUFunctor_μ] at h'
  rwa [Category.id_comp, Category.comp_id] at h

/-- Interpreting the syntactic diagram `smokingObsDiag` through `bn.toCDUFunctor` recovers
`smokingObsState bn`. -/
theorem smokingObsState_eq_map_smokingObsDiag
    (bn : FiniteBayesianNetwork.{0, w} smokingMediatedDAG) :
    smokingObsState bn = bn.toCDUFunctor.map smokingObsDiag := by
  have hcH : bn.toCDUFunctor.map (couponEval smokingMediatedDAG .H) =
      (bn.cpt .H : 𝟙_ FinStoch.{w} ⟶ bn.stateSpace .H) :=
    (toCDUFunctor_map_couponEval bn .H).trans (eqToHom_comp_self _ _)
  have hcS : bn.toCDUFunctor.map (couponEval smokingMediatedDAG .S) =
      (bn.cpt .S : bn.stateSpace .H ⟶ bn.stateSpace .S) :=
    (toCDUFunctor_map_couponEval bn .S).trans (eqToHom_comp_self _ _)
  have hcT : bn.toCDUFunctor.map (couponEval smokingMediatedDAG .T) =
      (bn.cpt .T : bn.stateSpace .S ⟶ bn.stateSpace .T) :=
    (toCDUFunctor_map_couponEval bn .T).trans (eqToHom_comp_self _ _)
  have hcC : bn.toCDUFunctor.map (couponEval smokingMediatedDAG .C) =
      (bn.cpt .C : bn.stateSpace .T ⊗ bn.stateSpace .H ⟶ bn.stateSpace .C) :=
    (toCDUFunctor_map_couponEval bn .C).trans (eqToHom_comp_self _ _)
  let H := bn.stateSpace .H
  let S := bn.stateSpace .S
  let T := bn.stateSpace .T
  let sH := synOf smokingMediatedDAG .H
  let sS := synOf smokingMediatedDAG .S
  let sT := synOf smokingMediatedDAG .T
  have hm2 : bn.toCDUFunctor.map (couponEval smokingMediatedDAG .S ⊗ₘ 𝟙 sH) =
      bn.cpt .S ⊗ₘ 𝟙 H :=
    (toCDUFunctor_map_tensor bn _ _).trans
      (congrArg₂ MonoidalCategory.tensorHom hcS (bn.toCDUFunctor.map_id sH))
  have hm3 : bn.toCDUFunctor.map (Δ[sS] ▷ sH) = Δ[S] ▷ H :=
    (toCDUFunctor_map_whiskerRight bn _ sH).trans (congrArg (· ▷ H) (toCDUFunctor_map_comul bn sS))
  have hm5 : bn.toCDUFunctor.map (sS ◁ (couponEval smokingMediatedDAG .T ⊗ₘ 𝟙 sH)) =
      S ◁ (bn.cpt .T ⊗ₘ 𝟙 H) :=
    (toCDUFunctor_map_whiskerLeft bn sS _).trans (congrArg (S ◁ ·)
      ((toCDUFunctor_map_tensor bn _ _).trans
        (congrArg₂ MonoidalCategory.tensorHom hcT (bn.toCDUFunctor.map_id sH))))
  have hm6 : bn.toCDUFunctor.map (sS ◁ (Δ[sT] ▷ sH)) = S ◁ (Δ[T] ▷ H) :=
    (toCDUFunctor_map_whiskerLeft bn sS _).trans (congrArg (S ◁ ·)
      ((toCDUFunctor_map_whiskerRight bn _ sH).trans
        (congrArg (· ▷ H) (toCDUFunctor_map_comul bn sT))))
  have hm7 : bn.toCDUFunctor.map (sS ◁ (α_ sT sT sH).hom) = S ◁ (α_ T T H).hom :=
    (toCDUFunctor_map_whiskerLeft bn sS _).trans
      (congrArg (S ◁ ·) (toCDUFunctor_map_associator bn sT sT sH))
  have hm8 : bn.toCDUFunctor.map (sS ◁ (sT ◁ couponEval smokingMediatedDAG .C)) =
      S ◁ (T ◁ bn.cpt .C) :=
    (toCDUFunctor_map_whiskerLeft bn sS _).trans (congrArg (S ◁ ·)
      ((toCDUFunctor_map_whiskerLeft bn sT _).trans (congrArg (T ◁ ·) hcC)))
  have htail_map : bn.toCDUFunctor.map
      ((sS ◁ (couponEval smokingMediatedDAG .T ⊗ₘ 𝟙 sH)) ≫ (sS ◁ (Δ[sT] ▷ sH)) ≫
        (sS ◁ (α_ sT sT sH).hom) ≫ (sS ◁ (sT ◁ couponEval smokingMediatedDAG .C))) =
      (S ◁ (bn.cpt .T ⊗ₘ 𝟙 H)) ≫ (S ◁ (Δ[T] ▷ H)) ≫ (S ◁ (α_ T T H).hom) ≫
        (S ◁ (T ◁ bn.cpt .C)) :=
    (bn.toCDUFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) hm5
      ((bn.toCDUFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) hm6
        ((bn.toCDUFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) hm7 hm8)))))
  have hm4 : bn.toCDUFunctor.map (α_ sS sS sH).hom = (α_ S S H).hom :=
    toCDUFunctor_map_associator bn sS sS sH
  have hmap : bn.toCDUFunctor.map smokingObsDiag =
      bn.cpt .H ≫ Δ[H] ≫ (bn.cpt .S ⊗ₘ 𝟙 H) ≫ (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫
        (S ◁ (bn.cpt .T ⊗ₘ 𝟙 H)) ≫ (S ◁ (Δ[T] ▷ H)) ≫ (S ◁ (α_ T T H).hom) ≫
        (S ◁ (T ◁ bn.cpt .C)) :=
    (bn.toCDUFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) hcH
      ((bn.toCDUFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) (toCDUFunctor_map_comul bn sH)
        ((bn.toCDUFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) hm2
          ((bn.toCDUFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) hm3
            ((bn.toCDUFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) hm4 htail_map)))))))))
  exact (smokingObsState_eq_diagram_bn bn).trans hmap.symm

end MediatedSmoking

/-! ### 2. Section 7: Comb Factorisation and Causal Identifiability -/

section MediatedCombAndIdentifiability

/-- The `2`-comb `T ⟶ S ⊗ C` obtained by isolating `t : S ⟶ T` from the mediated smoking
network (`figures/smoking-hidden-factor.tikz`). -/
@[expose] noncomputable def smokingCombF {H S T C : FinStoch.{w}}
    (h : 𝟙_ FinStoch.{w} ⟶ H) (s : H ⟶ S) (c : T ⊗ H ⟶ C) : T ⟶ S ⊗ C :=
  (λ_ T).inv ≫ ((h ≫ Δ[H] ≫ (s ⊗ₘ 𝟙 H)) ⊗ₘ 𝟙 T) ≫
    (α_ S H T).hom ≫ (S ◁ (β_ H T).hom) ≫ (S ◁ c)

/-- Definitional unfolding of `smokingCombF`. -/
theorem smokingCombF_def {H S T C : FinStoch.{w}}
    (h : 𝟙_ FinStoch.{w} ⟶ H) (s : H ⟶ S) (c : T ⊗ H ⟶ C) :
    smokingCombF h s c =
      (λ_ T).inv ≫ ((h ≫ Δ[H] ≫ (s ⊗ₘ 𝟙 H)) ⊗ₘ 𝟙 T) ≫
        (α_ S H T).hom ≫ (S ◁ (β_ H T).hom) ≫ (S ◁ c) := rfl

private lemma leftUnitor_inv_comp_val {B X : FinStoch.{w}} (f : 𝟙_ FinStoch.{w} ⊗ B ⟶ X)
    (x : X) (b : B) :
    ((λ_ B).inv ≫ f).toMat.val x b = f.toMat.val x (PUnit.unit, b) := by
  have h : (λ_ B).inv = FinStoch.ofEquiv (Equiv.punitProd B).symm := by
    apply FinStoch.toMat_injective; apply MatNNReal.hom_ext; intro ⟨⟨⟩, y⟩ y'
    have hiff : (y' = y) ↔ (Equiv.punitProd B).symm y' = (PUnit.unit, y) :=
      ⟨by rintro rfl; rfl, fun h ↦ congrArg Prod.snd h⟩
    simp only [FinStoch.leftUnitor_inv_toMat, MatNNReal.leftUnitor_inv_val,
      FinStoch.ofEquiv_toMat, MatNNReal.ofEquiv_val, hiff]; convert rfl
  rw [h, FinStoch.comp_toMat, FinStoch.ofEquiv_toMat, MatNNReal.ofEquiv_comp_val]
  rfl

/-- Entrywise formula for `smokingCombF`. -/
@[simp] theorem smokingCombF_val {H S T C : FinStoch.{w}}
    (h : 𝟙_ FinStoch.{w} ⟶ H) (s : H ⟶ S) (c : T ⊗ H ⟶ C)
    (s₀ : S) (c₀ : C) (t₀ : T) :
    (smokingCombF h s c).toMat.val (s₀, c₀) t₀ =
      ∑ h₀ : H, h.toMat.val h₀ PUnit.unit * s.toMat.val s₀ h₀ * c.toMat.val c₀ (t₀, h₀) := by
  have hfront : ∀ (s₁ : S) (h₁ : H),
      (h ≫ Δ[H] ≫ (s ⊗ₘ 𝟙 H)).toMat.val (s₁, h₁) PUnit.unit =
        h.toMat.val h₁ PUnit.unit * s.toMat.val s₁ h₁ := fun s₁ h₁ ↦ by
    rw [FinStoch.comp_val]
    simp_rw [finStoch_comul_tensor_val, FinStoch.id_val]
    simp [mul_comm]
  have hleft : ∀ (s₁ : S) (h₁ : H) (t₁ : T),
      ((λ_ T).inv ≫ ((h ≫ Δ[H] ≫ (s ⊗ₘ 𝟙 H)) ⊗ₘ 𝟙 T)).toMat.val ((s₁, h₁), t₁) t₀ =
        if t₁ = t₀ then h.toMat.val h₁ PUnit.unit * s.toMat.val s₁ h₁ else 0 := fun s₁ h₁ t₁ ↦ by
    rw [leftUnitor_inv_comp_val, FinStoch.tensorHom_toMat, MatNNReal.tensorHom_val,
      FinStoch.id_val, hfront]
    simp
  have htail : ∀ (s₁ : S) (h₁ : H) (t₁ : T),
      ((α_ S H T).hom ≫ (S ◁ (β_ H T).hom) ≫ (S ◁ c)).toMat.val (s₀, c₀) ((s₁, h₁), t₁) =
        if s₀ = s₁ then c.toMat.val c₀ (t₁, h₁) else 0 := fun s₁ h₁ t₁ ↦ by
    rw [← MonoidalCategory.whiskerLeft_comp, finStoch_associator_hom_eq_ofEquiv,
      FinStoch.comp_toMat, FinStoch.ofEquiv_toMat, MatNNReal.ofEquiv_comp_val]
    change (S ◁ ((β_ H T).hom ≫ c)).toMat.val (s₀, c₀) (s₁, (h₁, t₁)) = _
    rw [FinStoch.whiskerLeft_toMat, MatNNReal.whiskerLeft_val]
    by_cases hs : s₀ = s₁
    · subst hs
      simp only [↓reduceIte, finStoch_braiding_hom_eq_ofEquiv, FinStoch.comp_toMat,
        FinStoch.ofEquiv_toMat, MatNNReal.ofEquiv_comp_val]
      rfl
    · simp [hs]
  have hreassoc : smokingCombF h s c =
      ((λ_ T).inv ≫ ((h ≫ Δ[H] ≫ (s ⊗ₘ 𝟙 H)) ⊗ₘ 𝟙 T)) ≫
        ((α_ S H T).hom ≫ (S ◁ (β_ H T).hom) ≫ (S ◁ c)) := by
    simp only [smokingCombF, Category.assoc]
  rw [hreassoc, comp_tensor_val]
  simp_rw [finStoch_sum_tensor, htail, hleft]
  simp [ite_mul, mul_ite, eq_comm, mul_comm]

/-- `smokingCombF h s c` is a `2`-comb (`S`-marginal equals `h ≫ s`). -/
theorem isCombTwo_smokingCombF {H S T C : FinStoch.{w}}
    (h : 𝟙_ FinStoch.{w} ⟶ H) (s : H ⟶ S) (c : T ⊗ H ⟶ C) :
    IsCombTwo (smokingCombF h s c) := by
  rw [isCombTwo_iff]
  refine ⟨h ≫ s, fun s₀ t₀ ↦ ?_⟩
  simp_rw [smokingCombF_val]
  rw [Finset.sum_comm, FinStoch.comp_toMat, MatNNReal.comp_val]
  refine Finset.sum_congr rfl fun h₀ _ ↦ ?_
  rw [← Finset.mul_sum, c.colSum_eq_one (t₀, h₀), mul_one, mul_comm]

/-- The observational state `smokingObsState (smokingMediatedBN H S T C h s t c)` factors as
`combComposeB` of `smokingCombF h s c` and `t` (`figures/smoking-hidden-factor.tikz`). -/
theorem smokingObsState_eq_combComposeB {H S T C : FinStoch.{w}}
    (h : 𝟙_ FinStoch.{w} ⟶ H) (s : H ⟶ S) (t : S ⟶ T) (c : T ⊗ H ⟶ C) :
    smokingObsState (smokingMediatedBN H S T C h s t c) =
      combComposeB (smokingCombF h s c) (isCombTwo_smokingCombF h s c) t := by
  refine FinStoch.hom_ext fun ⟨s₀, ⟨t₀, c₀⟩⟩ u ↦ ?_
  obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
  rw [smokingObsState_val, combComposeB_val, smokingCombF_val, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h₀ _ ↦ ?_
  ring

/-- Interventional observed state on `(S, T, C)` after cutting `S` in `smokingMediatedDAG`. -/
@[expose] noncomputable def smokingCutState
    (bn : FiniteBayesianNetwork.{0, w} smokingMediatedDAG) :
    𝟙_ FinStoch.{w} ⟶ bn.stateSpace .S ⊗ bn.stateSpace .T ⊗ bn.stateSpace .C :=
  smokingObsState (bn.cut .S)

/-- Definitional unfolding of `smokingCutState`. -/
theorem smokingCutState_def (bn : FiniteBayesianNetwork.{0, w} smokingMediatedDAG) :
    smokingCutState bn = smokingObsState (bn.cut .S) := rfl

private lemma smokingObsState_cpt_eq {S₀ : SmokingMediatedNode → FinStoch.{w}}
    (c₁ c₂ : ∀ v, wordEval S₀ (smokingMediatedDAG.parents v) ⟶ S₀ v) (h : c₁ = c₂) :
    smokingObsState (⟨S₀, c₁⟩ : FiniteBayesianNetwork smokingMediatedDAG) =
      smokingObsState (⟨S₀, c₂⟩ : FiniteBayesianNetwork smokingMediatedDAG) := by
  subst h; rfl

/-- Post-cut state replaces `s : H ⟶ S` with `ε[H] ≫ CDUCategory.uniform S`. -/
theorem smokingCutState_eq_replace (H S T C : FinStoch.{w})
    (h : 𝟙_ FinStoch.{w} ⟶ H) (s : H ⟶ S) (t : S ⟶ T) (c : T ⊗ H ⟶ C) :
    smokingCutState (smokingMediatedBN H S T C h s t c) =
      h ≫ Δ[H] ≫ ((ε[H] ≫ CDUCategory.uniform S) ⊗ₘ 𝟙 H) ≫ (Δ[S] ▷ H) ≫
        (α_ S S H).hom ≫ (S ◁ (t ⊗ₘ 𝟙 H)) ≫ (S ◁ (Δ[T] ▷ H)) ≫
        (S ◁ (α_ T T H).hom) ≫ (S ◁ (T ◁ c)) := by
  have hcpt : ((smokingMediatedBN H S T C h s t c).cut .S).cpt =
      (smokingMediatedBN H S T C h (ε[H] ≫ CDUCategory.uniform S) t c).cpt := by
    funext v
    cases v
    · simp [smokingMediatedBN, smokingMediatedDAG]
    · simp [smokingMediatedBN, smokingMediatedDAG]; rfl
    · simp [smokingMediatedBN, smokingMediatedDAG]
    · simp [smokingMediatedBN, smokingMediatedDAG]
  rw [smokingCutState_def]
  exact (smokingObsState_cpt_eq _ _ hcpt).trans
    (smokingObsState_eq_diagram H S T C h (ε[H] ≫ CDUCategory.uniform S) t c)

/-- Post-cut state simplifies via `ComonObj.comul_counit` so `H` flows directly alongside
`CDUCategory.uniform S` (matching the rightmost diagram of `figures/cut-derivation.tikz`). -/
theorem smokingCutState_eq_diagram (H S T C : FinStoch.{w})
    (h : 𝟙_ FinStoch.{w} ⟶ H) (s : H ⟶ S) (t : S ⟶ T) (c : T ⊗ H ⟶ C) :
    smokingCutState (smokingMediatedBN H S T C h s t c) =
      (λ_ (𝟙_ FinStoch.{w})).inv ≫ (CDUCategory.uniform S ⊗ₘ h) ≫ (Δ[S] ▷ H) ≫
        (α_ S S H).hom ≫ (S ◁ (t ⊗ₘ 𝟙 H)) ≫ (S ◁ (Δ[T] ▷ H)) ≫
        (S ◁ (α_ T T H).hom) ≫ (S ◁ (T ◁ c)) := by
  have hcounit_left : Δ[H] ≫ (ε[H] ▷ H) = (λ_ H).inv := by
    calc Δ[H] ≫ (ε[H] ▷ H)
      _ = (Δ[H] ≫ (β_ H H).hom) ≫ (ε[H] ▷ H) := by rw [IsCommComonObj.comul_comm]
      _ = Δ[H] ≫ (H ◁ ε[H]) ≫ (β_ H (𝟙_ FinStoch.{w})).hom := by
        rw [Category.assoc, BraidedCategory.braiding_naturality_right]
      _ = (ρ_ H).inv ≫ (β_ H (𝟙_ FinStoch.{w})).hom := by
        rw [← Category.assoc, ComonObj.comul_counit]
      _ = (λ_ H).inv := by simp
  have hfront : h ≫ Δ[H] ≫ ((ε[H] ≫ CDUCategory.uniform S) ⊗ₘ 𝟙 H) =
      (λ_ (𝟙_ FinStoch.{w})).inv ≫ (CDUCategory.uniform S ⊗ₘ h) := by
    calc h ≫ Δ[H] ≫ ((ε[H] ≫ CDUCategory.uniform S) ⊗ₘ 𝟙 H)
      _ = h ≫ (Δ[H] ≫ (ε[H] ▷ H)) ≫ (CDUCategory.uniform S ▷ H) := by
        rw [tensorHom_id, MonoidalCategory.comp_whiskerRight, Category.assoc]
      _ = h ≫ (λ_ H).inv ≫ (CDUCategory.uniform S ▷ H) := by rw [hcounit_left]
      _ = ((λ_ (𝟙_ FinStoch.{w})).inv ≫ (𝟙_ FinStoch.{w} ◁ h)) ≫
            (CDUCategory.uniform S ▷ H) := by
        rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality]
      _ = (λ_ (𝟙_ FinStoch.{w})).inv ≫ (CDUCategory.uniform S ⊗ₘ h) := by
        rw [Category.assoc, ← tensorHom_def']
  have htail :
      h ≫ Δ[H] ≫ ((ε[H] ≫ CDUCategory.uniform S) ⊗ₘ 𝟙 H) ≫
          (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫ (S ◁ (t ⊗ₘ 𝟙 H)) ≫ (S ◁ (Δ[T] ▷ H)) ≫
          (S ◁ (α_ T T H).hom) ≫ (S ◁ (T ◁ c)) =
        (λ_ (𝟙_ FinStoch.{w})).inv ≫ (CDUCategory.uniform S ⊗ₘ h) ≫
          (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫ (S ◁ (t ⊗ₘ 𝟙 H)) ≫ (S ◁ (Δ[T] ▷ H)) ≫
          (S ◁ (α_ T T H).hom) ≫ (S ◁ (T ◁ c)) := by
    have ha :
        h ≫ Δ[H] ≫ ((ε[H] ≫ CDUCategory.uniform S) ⊗ₘ 𝟙 H) ≫
            (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫ (S ◁ (t ⊗ₘ 𝟙 H)) ≫ (S ◁ (Δ[T] ▷ H)) ≫
            (S ◁ (α_ T T H).hom) ≫ (S ◁ (T ◁ c)) =
          (h ≫ Δ[H] ≫ ((ε[H] ≫ CDUCategory.uniform S) ⊗ₘ 𝟙 H)) ≫
            (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫ (S ◁ (t ⊗ₘ 𝟙 H)) ≫ (S ◁ (Δ[T] ▷ H)) ≫
            (S ◁ (α_ T T H).hom) ≫ (S ◁ (T ◁ c)) := by
      simp only [Category.assoc]
    exact ha.trans ((congrArg (· ≫ (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫ (S ◁ (t ⊗ₘ 𝟙 H)) ≫
      (S ◁ (Δ[T] ▷ H)) ≫ (S ◁ (α_ T T H).hom) ≫ (S ◁ (T ◁ c))) hfront).trans
      (by simp only [Category.assoc]))
  exact (smokingCutState_eq_replace H S T C h s t c).trans htail

/-- `smokingCutState bn` agrees with interpreting the surgically modified syntactic diagram
`(synCut smokingMediatedDAG .S).map smokingObsDiag` under `bn.toCDUFunctor`. -/
theorem smokingCutState_eq_map_synCut
    (bn : FiniteBayesianNetwork.{0, w} smokingMediatedDAG) :
    smokingCutState bn =
      bn.toCDUFunctor.map ((synCut smokingMediatedDAG .S).map smokingObsDiag) := by
  have hsub : ∀ (F : Syn smokingMediatedDAG ⥤ FinStoch.{w})
      (_hF : F = synCut smokingMediatedDAG .S ⋙ bn.toCDUFunctor)
      (h0 : F.obj (𝟙_ (Syn smokingMediatedDAG)) = 𝟙_ FinStoch.{w})
      (h1 : F.obj (synOf smokingMediatedDAG .S ⊗ synOf smokingMediatedDAG .T ⊗
        synOf smokingMediatedDAG .C) =
        bn.stateSpace .S ⊗ bn.stateSpace .T ⊗ bn.stateSpace .C),
      eqToHom h0.symm ≫ F.map smokingObsDiag ≫ eqToHom h1 =
        bn.toCDUFunctor.map ((synCut smokingMediatedDAG .S).map smokingObsDiag) := by
    rintro F rfl h0 h1
    exact eqToHom_comp_eqToHom_self h0.symm h1 _
  rw [smokingCutState_def, smokingObsState_eq_map_smokingObsDiag (bn.cut .S)]
  exact (Category.id_comp _).symm.trans ((congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm).trans
    (hsub (bn.cut .S).toCDUFunctor (bn.cut_toCDUFunctor .S) rfl rfl))

/-- Cut operation on the `S`-output wire of a `2`-comb `f : T ⟶ S ⊗ C`: discards `S` and
replaces it by `CDUCategory.uniform S` (Eq. (14)). -/
@[expose] noncomputable def cutCombS {S T C : FinStoch.{w}} (f : T ⟶ S ⊗ C) : T ⟶ S ⊗ C :=
  f ≫ ((ε[S] ≫ CDUCategory.uniform S) ⊗ₘ 𝟙 C)

/-- Definitional unfolding of `cutCombS`. -/
theorem cutCombS_def {S T C : FinStoch.{w}} (f : T ⟶ S ⊗ C) :
    cutCombS f = f ≫ ((ε[S] ≫ CDUCategory.uniform S) ⊗ₘ 𝟙 C) := rfl

/-- Entrywise formula for `cutCombS f`. -/
@[simp] theorem cutCombS_val {S T C : FinStoch.{w}} (f : T ⟶ S ⊗ C)
    (s₀ : S) (c₀ : C) (t₀ : T) :
    (cutCombS f).toMat.val (s₀, c₀) t₀ =
      (Fintype.card S : ℝ≥0)⁻¹ * ∑ s' : S, f.toMat.val (s', c₀) t₀ := by
  let q : S ⟶ S := ε[S] ≫ CDUCategory.uniform S
  have hunif : ∀ s' : S, q.toMat.val s₀ s' = (Fintype.card S : ℝ≥0)⁻¹ := fun s' ↦ by
    dsimp only [q]
    rw [FinStoch.comp_val, Fintype.sum_unique]
    simp [Subsingleton.elim (default : ↥(𝟙_ FinStoch.{w})) PUnit.unit,
      FinStoch.counit_toMat, MatNNReal.counit_val,
      FinStoch.uniform_toMat, MatNNReal.uniform_val]
  change (f ≫ (q ⊗ₘ 𝟙 C)).toMat.val (s₀, c₀) t₀ = _
  rw [comp_tensor_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  have hterm : ∀ c' : C,
      (q ⊗ₘ 𝟙 C).toMat.val (s₀, c₀) (s', c') * f.toMat.val (s', c') t₀ =
        if c' = c₀ then (Fintype.card S : ℝ≥0)⁻¹ * f.toMat.val (s', c₀) t₀ else 0 := fun c' ↦ by
    rw [FinStoch.tensorHom_toMat, MatNNReal.tensorHom_val, FinStoch.id_val, hunif]
    by_cases hc : c' = c₀
    · subst hc; simp
    · simp [hc, Ne.symm hc]
  simp_rw [hterm]
  simp

/-- `cutCombS` preserves the `2`-comb property. -/
theorem isCombTwo_cutCombS {S T C : FinStoch.{w}} {f : T ⟶ S ⊗ C}
    (hf : IsCombTwo f) : IsCombTwo (cutCombS f) := by
  rw [isCombTwo_iff] at hf ⊢
  rcases hf with ⟨f', hf'⟩
  refine ⟨CDUCategory.uniform S, fun s₀ t₀ ↦ ?_⟩
  simp_rw [cutCombS_val]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum : ∑ s' : S, ∑ c₀ : C, f.toMat.val (s', c₀) t₀ = 1 := by
    simp_rw [hf']
    exact f'.colSum_eq_one PUnit.unit
  rw [hsum, mul_one, FinStoch.uniform_toMat, MatNNReal.uniform_val]

private lemma cutCombS_smokingCombF {H S T C : FinStoch.{w}}
    (h : 𝟙_ FinStoch.{w} ⟶ H) (s : H ⟶ S) (c : T ⊗ H ⟶ C) :
    cutCombS (smokingCombF h s c) = smokingCombF h (ε[H] ≫ CDUCategory.uniform S) c := by
  refine FinStoch.hom_ext fun ⟨(s₀ : S), (c₀ : C)⟩ t₀ ↦ ?_
  have hunif : ∀ h₀ : H,
      (ε[H] ≫ CDUCategory.uniform S).toMat.val s₀ h₀ = (Fintype.card S : ℝ≥0)⁻¹ := fun h₀ ↦ by
    rw [FinStoch.comp_val, Fintype.sum_unique]
    simp [Subsingleton.elim (default : ↥(𝟙_ FinStoch.{w})) PUnit.unit,
      FinStoch.counit_toMat, MatNNReal.counit_val,
      FinStoch.uniform_toMat, MatNNReal.uniform_val]
  rw [cutCombS_val, smokingCombF_val]
  simp_rw [smokingCombF_val, hunif]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₀ _ ↦ ?_
  calc (Fintype.card S : ℝ≥0)⁻¹ *
        ∑ s' : S, h.toMat.val h₀ PUnit.unit * s.toMat.val s' h₀ * c.toMat.val c₀ (t₀, h₀)
    _ = (Fintype.card S : ℝ≥0)⁻¹ *
          ((h.toMat.val h₀ PUnit.unit * c.toMat.val c₀ (t₀, h₀)) *
            ∑ s' : S, s.toMat.val s' h₀) := by
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ ↦ by ring
    _ = h.toMat.val h₀ PUnit.unit * (Fintype.card S : ℝ≥0)⁻¹ * c.toMat.val c₀ (t₀, h₀) := by
      rw [s.colSum_eq_one h₀, mul_one]; ring

private lemma combComposeB_congr {A B C : FinStoch.{w}} {f₁ f₂ : B ⟶ A ⊗ C}
    {hf₁ : IsCombTwo f₁} {hf₂ : IsCombTwo f₂} {g₁ g₂ : A ⟶ B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) :
    combComposeB f₁ hf₁ g₁ = combComposeB f₂ hf₂ g₂ := by
  subst hf hg; rfl

private lemma smokingObsState_eq_combComposeB_bn
    (bn : FiniteBayesianNetwork.{0, w} smokingMediatedDAG) :
    smokingObsState bn =
      combComposeB (smokingCombF (bn.cpt .H) (bn.cpt .S) (bn.cpt .C))
        (isCombTwo_smokingCombF (bn.cpt .H) (bn.cpt .S) (bn.cpt .C)) (bn.cpt .T) := by
  refine FinStoch.hom_ext
    fun ⟨(s₀ : bn.stateSpace .S), ⟨(t₀ : bn.stateSpace .T), (c₀ : bn.stateSpace .C)⟩⟩ u ↦ ?_
  obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
  refine (smokingObsState_val_bn bn s₀ t₀ c₀ PUnit.unit).trans (Eq.symm ?_)
  refine (combComposeB_val _ _ _ s₀ t₀ c₀ PUnit.unit).trans ?_
  refine ((congrArg (· * _) (smokingCombF_val _ _ _ s₀ c₀ t₀)).trans
    (Finset.sum_mul _ _ _)).trans ?_
  refine Finset.sum_congr rfl fun h₀ _ ↦ ?_
  change (bn.cpt .H).toMat.val h₀ PUnit.unit * (bn.cpt .S).toMat.val s₀ h₀ *
      (bn.cpt .C).toMat.val c₀ (t₀, h₀) * (bn.cpt .T).toMat.val t₀ s₀ =
    (bn.cpt .H).toMat.val h₀ PUnit.unit * (bn.cpt .S).toMat.val s₀ h₀ *
      (bn.cpt .T).toMat.val t₀ s₀ * (bn.cpt .C).toMat.val c₀ (t₀, h₀)
  ring

private lemma smokingCutState_eq_cut_comb_bn
    (bn : FiniteBayesianNetwork.{0, w} smokingMediatedDAG) :
    smokingCutState bn =
      combComposeB (cutCombS (smokingCombF (bn.cpt .H) (bn.cpt .S) (bn.cpt .C)))
        (isCombTwo_cutCombS (isCombTwo_smokingCombF (bn.cpt .H) (bn.cpt .S) (bn.cpt .C)))
        (bn.cpt .T) := by
  have hcH : (bn.cut .S).cpt .H = bn.cpt .H := bn.cut_cpt_ne (by decide)
  have hcS : (bn.cut .S).cpt .S = ε[bn.stateSpace .H] ≫ CDUCategory.uniform (bn.stateSpace .S) :=
    bn.cut_cpt_self .S
  have hcT : (bn.cut .S).cpt .T = bn.cpt .T := bn.cut_cpt_ne (by decide)
  have hcC : (bn.cut .S).cpt .C = bn.cpt .C := bn.cut_cpt_ne (by decide)
  have hobs : smokingObsState (bn.cut .S) =
      combComposeB
        (smokingCombF (bn.cpt .H)
          (ε[bn.stateSpace .H] ≫ CDUCategory.uniform (bn.stateSpace .S)) (bn.cpt .C))
        (isCombTwo_smokingCombF (bn.cpt .H)
          (ε[bn.stateSpace .H] ≫ CDUCategory.uniform (bn.stateSpace .S)) (bn.cpt .C))
        (bn.cpt .T) := by
    refine FinStoch.hom_ext
      fun ⟨(s₀ : bn.stateSpace .S), ⟨(t₀ : bn.stateSpace .T), (c₀ : bn.stateSpace .C)⟩⟩ u ↦ ?_
    obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
    refine (smokingObsState_val_bn (bn.cut .S) s₀ t₀ c₀ PUnit.unit).trans (Eq.symm ?_)
    refine (combComposeB_val _ _ _ s₀ t₀ c₀ PUnit.unit).trans ?_
    refine ((congrArg (· * _) (smokingCombF_val _ _ _ s₀ c₀ t₀)).trans
      (Finset.sum_mul _ _ _)).trans ?_
    refine Finset.sum_congr rfl fun h₀ _ ↦ ?_
    have h1 := congrArg (fun f ↦ f.toMat.val h₀ PUnit.unit) hcH
    have h2 := congrArg (fun f ↦ f.toMat.val s₀ h₀) hcS
    have h3 := congrArg (fun f ↦ f.toMat.val t₀ s₀) hcT
    have h4 := congrArg (fun f ↦ f.toMat.val c₀ (t₀, h₀)) hcC
    exact (mul_right_comm _ _ _).trans
      (congrArg₂ (· * ·)
        (congrArg₂ (· * ·) (congrArg₂ (· * ·) h1.symm h2.symm) h3.symm) h4.symm)
  rw [smokingCutState_def, hobs]
  exact combComposeB_congr (cutCombS_smokingCombF (bn.cpt .H) (bn.cpt .S) (bn.cpt .C)).symm rfl

/-- Post-cut interventional state equals recomposing `cutCombS (smokingCombF h s c)` with `t`
(Eq. (14), `figures/cut-derivation.tikz`). -/
theorem smokingCutState_eq_cut_comb {H S T C : FinStoch.{w}}
    (h : 𝟙_ FinStoch.{w} ⟶ H) (s : H ⟶ S) (t : S ⟶ T) (c : T ⊗ H ⟶ C) :
    smokingCutState (smokingMediatedBN H S T C h s t c) =
      combComposeB (cutCombS (smokingCombF h s c))
        (isCombTwo_cutCombS (isCombTwo_smokingCombF h s c)) t :=
  smokingCutState_eq_cut_comb_bn (smokingMediatedBN H S T C h s t c)

/-- Causal identifiability in the mediated smoking model (Section 7): for any Bayesian network on
`smokingMediatedDAG` with full-support observational distribution `ω = smokingObsState bn`, the
interventional distribution `smokingCutState bn` is uniquely determined by `ω` via comb
disintegration and `cutCombS`. -/
theorem smokingCutState_identifiable
    (bn : FiniteBayesianNetwork.{0, w} smokingMediatedDAG)
    (hω : FinStoch.FullSupport (smokingObsState bn)) :
    smokingCutState bn =
      combComposeB (cutCombS (combDisintFstB (smokingObsState bn) hω))
        (isCombTwo_cutCombS (combDisintFstB_isCombTwo _ hω))
        (combDisintSndB (smokingObsState bn) hω) := by
  let ω := smokingObsState bn
  have hobs : ω = combComposeB (smokingCombF (bn.cpt .H) (bn.cpt .S) (bn.cpt .C))
      (isCombTwo_smokingCombF (bn.cpt .H) (bn.cpt .S) (bn.cpt .C)) (bn.cpt .T) :=
    smokingObsState_eq_combComposeB_bn bn
  obtain ⟨_, _, huniq⟩ := thm_comb_unique_extraction ω hω
  have h₁ := huniq
    (⟨smokingCombF (bn.cpt .H) (bn.cpt .S) (bn.cpt .C),
      isCombTwo_smokingCombF (bn.cpt .H) (bn.cpt .S) (bn.cpt .C)⟩, bn.cpt .T) hobs
  have h₂ := huniq
    (⟨combDisintFstB ω hω, combDisintFstB_isCombTwo ω hω⟩, combDisintSndB ω hω)
    (combComposeB_combDisint ω hω).symm
  have heq := h₁.trans h₂.symm
  obtain ⟨hf_eq, hg_eq⟩ := Prod.mk.inj heq
  have hf_val : smokingCombF (bn.cpt .H) (bn.cpt .S) (bn.cpt .C) = combDisintFstB ω hω :=
    congrArg Subtype.val hf_eq
  rw [smokingCutState_eq_cut_comb_bn bn]
  exact combComposeB_congr (congrArg cutCombS hf_val) hg_eq

/-- Pearl's front-door formula (comb-disintegration form): entrywise evaluation of
`smokingCutState bn` purely from `smokingObsState bn`. -/
theorem smokingCutState_frontDoor_val
    (bn : FiniteBayesianNetwork.{0, w} smokingMediatedDAG)
    (hω : FinStoch.FullSupport (smokingObsState bn))
    (s₀ : bn.stateSpace .S) (t₀ : bn.stateSpace .T) (c₀ : bn.stateSpace .C) :
    (smokingCutState bn).toMat.val (s₀, (t₀, c₀)) PUnit.unit =
      (Fintype.card (bn.stateSpace .S) : ℝ≥0)⁻¹ *
        ((combDisintSndB (smokingObsState bn) hω).toMat.val t₀ s₀ *
          ∑ s' : bn.stateSpace .S,
            (combDisintFstB (smokingObsState bn) hω).toMat.val (s', c₀) t₀) := by
  rw [smokingCutState_identifiable bn hω, combComposeB_val, cutCombS_val]
  ring

/-- Pearl's explicit front-door formula in terms of observational marginals and conditionals:
`P_cut(s₀, t₀, c₀) = |S|⁻¹ * P(t₀ | s₀) * ∑ s', P(s') * P(c₀ | s', t₀)`. -/
theorem smokingCutState_frontDoor_doubleDisint_val
    (bn : FiniteBayesianNetwork.{0, w} smokingMediatedDAG)
    (hω : FinStoch.FullSupport (smokingObsState bn))
    (s₀ : bn.stateSpace .S) (t₀ : bn.stateSpace .T) (c₀ : bn.stateSpace .C) :
    (smokingCutState bn).toMat.val (s₀, (t₀, c₀)) PUnit.unit =
      (Fintype.card (bn.stateSpace .S) : ℝ≥0)⁻¹ *
        ((combDisintSndB (smokingObsState bn) hω).toMat.val t₀ s₀ *
          ∑ s' : bn.stateSpace .S,
            (FinStoch.marginalFst (smokingObsState bn)).toMat.val s' PUnit.unit *
              (doubleDisintChanC (smokingObsState bn) hω).toMat.val c₀ (s', t₀)) := by
  rw [smokingCutState_frontDoor_val bn hω s₀ t₀ c₀]
  congr 2
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [combDisintFstB_val, combDisintSndB_val, doubleDisintChanC_val, div_div_eq_mul_div,
    mul_comm, ← mul_div_assoc]

/-- Non-vacuity witness: the uniform binary network on `smokingMediatedDAG` satisfies
`FinStoch.FullSupport (smokingObsState bn)`. -/
theorem smokingMediated_uniform_fullSupport :
    let B := FinStoch.of (Fin 2)
    let bn := smokingMediatedBN B B B B (CDUCategory.uniform B)
      (ε[B] ≫ CDUCategory.uniform B) (ε[B] ≫ CDUCategory.uniform B)
      (ε[B ⊗ B] ≫ CDUCategory.uniform B)
    FinStoch.FullSupport (smokingObsState bn) := by
  intro B bn ⟨(s₀ : B), ⟨(t₀ : B), (c₀ : B)⟩⟩ u
  rw [smokingObsState_val]
  have huB : ∀ h₀ : B, (CDUCategory.uniform B).toMat.val h₀ PUnit.unit = (2 : ℝ≥0)⁻¹ := by
    intro h₀
    rw [FinStoch.uniform_toMat, MatNNReal.uniform_val]
    have hcard : Fintype.card B = 2 := Fintype.card_fin 2
    rw [hcard]; norm_num
  have hunif1 : ∀ (x₀ x : B),
      (ε[B] ≫ CDUCategory.uniform B).toMat.val x₀ x = (2 : ℝ≥0)⁻¹ := fun x₀ x ↦ by
    rw [FinStoch.comp_val, Fintype.sum_unique]
    simp only [Subsingleton.elim (default : ↥(𝟙_ FinStoch.{0})) PUnit.unit,
      FinStoch.counit_toMat, MatNNReal.counit_val, mul_one, huB x₀]
  have hunif2 : ∀ (x₀ t' h' : B),
      (ε[B ⊗ B] ≫ CDUCategory.uniform B).toMat.val x₀ (t', h') = (2 : ℝ≥0)⁻¹ := fun x₀ t' h' ↦ by
    rw [FinStoch.comp_val, Fintype.sum_unique]
    have hc : (ε[B ⊗ B]).toMat.val PUnit.unit (t', h') = 1 := by
      have hcol := (ε[B ⊗ B]).colSum_eq_one (t', h')
      rwa [Fintype.sum_unique,
        Subsingleton.elim (default : ↥(𝟙_ FinStoch.{0})) PUnit.unit] at hcol
    simp only [Subsingleton.elim (default : ↥(𝟙_ FinStoch.{0})) PUnit.unit, hc, mul_one, huB x₀]
  simp_rw [huB, hunif1, hunif2]
  have hsum : (∑ _ : B, (2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹) = (8 : ℝ≥0)⁻¹ := by
    change (∑ _ : Fin 2, (2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹) = _
    rw [Fin.sum_univ_two]
    norm_num
  rw [hsum]
  norm_num

end MediatedCombAndIdentifiability

end Papers.arxiv_1811_08338
