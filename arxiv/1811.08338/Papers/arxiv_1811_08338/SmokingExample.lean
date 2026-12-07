module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Aleks Kissinger, Fabio Zanasi,
   "Causal Inference by String Diagram Surgery", arXiv:1811.08338 (v2),
   https://arxiv.org/abs/1811.08338. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_08338.Surgery
public import Papers.arxiv_1811_08338.CombDisintegration

/-!
# The Smoking Scenarios: Naive and Confounded Models (`arXiv:1811.08338v2`, Section 4)

Formalization of Section 4 (Eqs. (5)–(7)) of *Causal Inference by String Diagram Surgery*
(`arXiv:1811.08338v2`), constructing the naive smoking-cancer network (`S → C`) and the
latent-confounder network (`H → S, H → C, S → C`) together with the non-identifiability theorem
under standard Lean axioms.

## Main declarations

- Naive smoking model (`S → C`): `NaiveSmokingNode`, `naiveSmokingDAG`, `naiveSmokingBN`,
  `naiveSmokingC`, `naiveSmoking_disintChannel`, `naiveSmoking_cut_disintChannel`.
- Confounded smoking model (`H → S, H → C, S → C`): `LatentSmokingNode`, `latentSmokingDAG`,
  `latentSmokingBN`, `latentObsState`, `latentCutState`, `latentSmoking_nonidentifiable`.

## Source correspondence

`causal-strings.tex` (`arXiv:1811.08338v2`):
- Section 4, naive model (`lines 747-780`, Eq. (5), `figures/smoking-disint.tikz`)
- Section 4, latent-confounder model (`lines 781-834`, Eqs. (6)–(7),
  `figures/smoking-with-latent*.tikz`)
-/

public section

universe w

namespace Papers.arxiv_1811_08338

open CategoryTheory MonoidalCategory BraidedCategory ComonObj CopyDiscardCategory
open ProbabilityTheory
open scoped NNReal BigOperators

/-! ### 1. Binary Channel Helpers -/

section BinaryHelpers

private def mkBitChan (p00 p01 p10 p11 : ℝ≥0)
    (h0 : p00 + p10 = 1) (h1 : p01 + p11 = 1) :
    FinStoch.of (Fin 2) ⟶ FinStoch.of (Fin 2) where
  toMat := ⟨Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => p00
    | 0, 1 => p01
    | 1, 0 => p10
    | 1, 1 => p11⟩
  colSum_eq_one j := by
    change ∑ i : Fin 2,
      (match i, j with | 0, 0 => p00 | 0, 1 => p01 | 1, 0 => p10 | 1, 1 => p11) = 1
    fin_cases j
    · simpa [Fin.sum_univ_two] using h0
    · simpa [Fin.sum_univ_two] using h1

private lemma mkBitChan_val (p00 p01 p10 p11 : ℝ≥0) (h0 : p00 + p10 = 1) (h1 : p01 + p11 = 1) :
    (mkBitChan p00 p01 p10 p11 h0 h1).toMat.val (0 : Fin 2) (0 : Fin 2) = p00 ∧
    (mkBitChan p00 p01 p10 p11 h0 h1).toMat.val (0 : Fin 2) (1 : Fin 2) = p01 ∧
    (mkBitChan p00 p01 p10 p11 h0 h1).toMat.val (1 : Fin 2) (0 : Fin 2) = p10 ∧
    (mkBitChan p00 p01 p10 p11 h0 h1).toMat.val (1 : Fin 2) (1 : Fin 2) = p11 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma uniform_bit_val (x : Fin 2) (u : ↥(𝟙_ FinStoch.{0})) :
    (CDUCategory.uniform (FinStoch.of (Fin 2))).toMat.val x u = (2 : ℝ≥0)⁻¹ := by
  rw [FinStoch.uniform_toMat, MatNNReal.uniform_val]
  have h : Fintype.card (FinStoch.of (Fin 2)) = 2 := Fintype.card_fin 2
  rw [h]; norm_num

private lemma counit_uniform_bit_val (x y : Fin 2) :
    (ε[FinStoch.of (Fin 2)] ≫ CDUCategory.uniform (FinStoch.of (Fin 2))).toMat.val x y =
      (2 : ℝ≥0)⁻¹ := by
  rw [FinStoch.comp_val]
  change ∑ u : ↥(𝟙_ MatNNReal.{0}),
    (CDUCategory.uniform (FinStoch.of (Fin 2))).toMat.val x u *
      (ε[FinStoch.of (Fin 2)]).toMat.val u y = _
  rw [MatNNReal.sum_punit, FinStoch.counit_toMat, MatNNReal.counit_val, mul_one]
  exact uniform_bit_val x PUnit.unit

private lemma discard_left_bit_comp (f : FinStoch.of (Fin 2) ⟶ FinStoch.of (Fin 2))
    (c : FinStoch.of (Fin 2)) (ab : ↥(FinStoch.of (Fin 2) ⊗ FinStoch.of (Fin 2))) :
    ((ε[FinStoch.of (Fin 2)] ⊗ₘ 𝟙 (FinStoch.of (Fin 2))) ≫
      (λ_ (FinStoch.of (Fin 2))).hom ≫ f).toMat.val c ab = f.toMat.val c ab.2 := by
  rcases ab with ⟨a, b⟩
  rw [← Category.assoc, FinStoch.comp_val]
  have hstep : ∀ x : FinStoch.of (Fin 2),
      ((ε[FinStoch.of (Fin 2)] ⊗ₘ 𝟙 (FinStoch.of (Fin 2))) ≫
        (λ_ (FinStoch.of (Fin 2))).hom).toMat.val x (a, b) =
        if x = b then 1 else 0 := fun x ↦ by
    rw [finStoch_discard_left_val, FinStoch.id_val]
  simp_rw [hstep]
  simp

private lemma discard_right_bit_comp (f : FinStoch.of (Fin 2) ⟶ FinStoch.of (Fin 2))
    (c : FinStoch.of (Fin 2)) (ab : ↥(FinStoch.of (Fin 2) ⊗ FinStoch.of (Fin 2))) :
    ((𝟙 (FinStoch.of (Fin 2)) ⊗ₘ ε[FinStoch.of (Fin 2)]) ≫
      (ρ_ (FinStoch.of (Fin 2))).hom ≫ f).toMat.val c ab = f.toMat.val c ab.1 := by
  rcases ab with ⟨a, b⟩
  rw [← Category.assoc, FinStoch.comp_val]
  have hstep : ∀ x : FinStoch.of (Fin 2),
      ((𝟙 (FinStoch.of (Fin 2)) ⊗ₘ ε[FinStoch.of (Fin 2)]) ≫
        (ρ_ (FinStoch.of (Fin 2))).hom).toMat.val x (a, b) =
        if x = a then 1 else 0 :=
    fun x ↦ finStoch_discard_right_val (A := FinStoch.of (Fin 2)) (B := FinStoch.of (Fin 2)) x a b
  simp_rw [hstep]
  simp

end BinaryHelpers

/-! ### 2. Section 4 (Eq. (5)): Naive Smoking Model (`S → C`) -/

section NaiveSmoking

/-- Vertices of the naive smoking-cancer causal DAG (`S → C`). -/
inductive NaiveSmokingNode : Type
  | S
  | C
  deriving DecidableEq, Inhabited

instance : Fintype NaiveSmokingNode where
  elems := ⟨([NaiveSmokingNode.S, NaiveSmokingNode.C] : List NaiveSmokingNode), by decide⟩
  complete x := by cases x <;> decide

/-- Topological ordering `[.S, .C]` of `NaiveSmokingNode`. -/
@[expose, reducible] def naiveSmokingOrder :
    Fin (Fintype.card NaiveSmokingNode) ≃ NaiveSmokingNode where
  toFun | 0 => .S | 1 => .C
  invFun | .S => 0 | .C => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by cases x <;> rfl

@[simp] theorem naiveSmokingOrder_zero : naiveSmokingOrder 0 = .S := rfl
@[simp] theorem naiveSmokingOrder_one : naiveSmokingOrder 1 = .C := rfl

private lemma list_ofFn_naiveSmokingOrder :
    List.ofFn naiveSmokingOrder = [.S, .C] := rfl

/-- Ordered DAG for the naive smoking model `S → C`. -/
@[expose] def naiveSmokingDAG : OrderedDAG NaiveSmokingNode where
  digraph := ⟨fun u v ↦ u = .S ∧ v = .C⟩
  acyclic := by
    rw [Digraph.isAcyclic_iff_isLoopless_and_exists_isTopologicalOrdering]
    refine ⟨fun v hv ↦ by cases v <;> simp at hv, naiveSmokingOrder, ?_⟩
    intro i j hij hadj
    fin_cases i <;> fin_cases j <;> simp_all [naiveSmokingOrder]
  parents | .S => [] | .C => [.S]
  parents_nodup v := by cases v <;> simp
  mem_parents_iff v w := by cases v <;> cases w <;> simp

theorem naiveSmokingOrder_isTopological :
    naiveSmokingDAG.digraph.IsTopologicalOrdering naiveSmokingOrder := by
  intro i j hij hadj
  fin_cases i <;> fin_cases j <;> simp_all [naiveSmokingDAG, naiveSmokingOrder]

/-- Construct a `FiniteBayesianNetwork naiveSmokingDAG` from prior `s : 𝟙_ FinStoch ⟶ S`
and conditional channel `c : S ⟶ C`. -/
@[expose, reducible] def naiveSmokingBN {S C : FinStoch.{w}} (s : 𝟙_ FinStoch.{w} ⟶ S)
    (c : S ⟶ C) : FiniteBayesianNetwork naiveSmokingDAG where
  stateSpace | .S => S | .C => C
  cpt | .S => s | .C => c

@[simp] theorem naiveSmokingBN_stateSpace_S {S C : FinStoch.{w}} (s : 𝟙_ FinStoch.{w} ⟶ S)
    (c : S ⟶ C) : (naiveSmokingBN s c).stateSpace .S = S := rfl

@[simp] theorem naiveSmokingBN_stateSpace_C {S C : FinStoch.{w}} (s : 𝟙_ FinStoch.{w} ⟶ S)
    (c : S ⟶ C) : (naiveSmokingBN s c).stateSpace .C = C := rfl

private lemma comp_eqToHom_val {X Y Z : FinStoch.{w}} (f : X ⟶ Y) (h : Y = Z)
    (y : Y) (z : Z) (hyz : HEq y z) (u : X) :
    (f ≫ eqToHom h).toMat.val z u = f.toMat.val y u := by
  subst h
  obtain rfl := eq_of_heq hyz
  simp

private lemma fullSupport_of_eq {X Y : FinStoch.{w}} {f : 𝟙_ FinStoch.{w} ⟶ X}
    {g : 𝟙_ FinStoch.{w} ⟶ Y} (hdom : X = Y) (hfg : f ≫ eqToHom hdom = g)
    (hf : FinStoch.FullSupport f) : FinStoch.FullSupport g := by
  subst hdom
  rw [eqToHom_refl, Category.comp_id] at hfg
  subst hfg
  exact hf

/-- Joint observational state of `naiveSmokingBN s c` equals `s ≫ Δ[S] ≫ (𝟙 S ⊗ₘ c)`. -/
theorem naiveSmoking_jointState {S C : FinStoch.{w}} (s : 𝟙_ FinStoch.{w} ⟶ S) (c : S ⟶ C) :
    jointState (naiveSmokingBN s c) naiveSmokingOrder naiveSmokingOrder_isTopological =
      s ≫ Δ[S] ≫ (𝟙 S ⊗ₘ c) := by
  have hdom :
      wordEval (naiveSmokingBN s c).stateSpace (List.ofFn naiveSmokingOrder) = S ⊗ C := by
    rw [list_ofFn_naiveSmokingOrder]
    rfl
  have hcomp :
      jointState (naiveSmokingBN s c) naiveSmokingOrder naiveSmokingOrder_isTopological ≫
          eqToHom hdom =
        s ≫ Δ[S] ≫ (𝟙 S ⊗ₘ c) := by
    apply FinStoch.hom_ext
    intro ⟨a, b⟩ u
    obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
    let x : ∀ v : NaiveSmokingNode, ((naiveSmokingBN s c).stateSpace v).toType :=
      fun | .S => a | .C => b
    have hj := congrArg (· x)
      (jointDist_eq_bayesianJointDist (naiveSmokingBN s c) naiveSmokingOrder
        naiveSmokingOrder_isTopological)
    rw [jointDist_def, bayesianJointDist_apply] at hj
    have hprod : (∏ v : NaiveSmokingNode, (naiveSmokingBN s c).toCPT v (fun w ↦ x w.1) (x v)) =
        (s.toMat.val a PUnit.unit : ℝ) * (c.toMat.val b a : ℝ) := by
      let e : NaiveSmokingNode ≃ Fin 2 :=
        { toFun | .S => 0 | .C => 1
          invFun | 0 => .S | 1 => .C
          left_inv v := by cases v <;> rfl
          right_inv i := by fin_cases i <;> rfl }
      rw [Fintype.prod_equiv e _
        (fun i ↦ (naiveSmokingBN s c).toCPT (e.symm i) (fun w ↦ x w.1) (x (e.symm i)))
        (fun v ↦ by cases v <;> rfl), Fin.prod_univ_two]
      simp [e, x, FiniteBayesianNetwork.toCPT_apply, evalParentTuple_def, naiveSmokingBN,
        naiveSmokingDAG]
    have hy : wordTuple (naiveSmokingBN s c).stateSpace x (List.ofFn naiveSmokingOrder) =
        (a, b) := rfl
    have heq_y := comp_eqToHom_val
      (jointState (naiveSmokingBN s c) naiveSmokingOrder naiveSmokingOrder_isTopological)
      hdom (wordTuple (naiveSmokingBN s c).stateSpace x (List.ofFn naiveSmokingOrder))
      (a, b) (heq_of_eq hy) PUnit.unit
    have hval : ((jointState (naiveSmokingBN s c) naiveSmokingOrder
          naiveSmokingOrder_isTopological ≫ eqToHom hdom).toMat.val (a, b) PUnit.unit : ℝ) =
        (s.toMat.val a PUnit.unit : ℝ) * (c.toMat.val b a : ℝ) := by
      rw [heq_y]
      exact hj.trans hprod
    rw [FinStoch.state_copy_tensor_val]
    exact NNReal.coe_injective hval
  exact (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (eqToHom_refl _ hdom).symm).trans hcomp)

/-- Disintegrating a full-support observational state of `naiveSmokingBN s c` recovers `c`
(and marginal `s`). -/
theorem naiveSmoking_disintChannel {S C : FinStoch.{w}} (s : 𝟙_ FinStoch.{w} ⟶ S) (c : S ⟶ C)
    (hω : FinStoch.FullSupport
      (jointState (naiveSmokingBN s c) naiveSmokingOrder naiveSmokingOrder_isTopological)) :
    FinStoch.disintChannel
        (jointState (naiveSmokingBN s c) naiveSmokingOrder naiveSmokingOrder_isTopological) hω =
      c ∧
      FinStoch.marginalFst
        (jointState (naiveSmokingBN s c) naiveSmokingOrder naiveSmokingOrder_isTopological) =
      s := by
  have h := disint_stoch_components hω (naiveSmoking_jointState s c)
  exact ⟨h.2.symm, h.1.symm⟩

/-- Explicit stochastic matrix `c = ![![0.9, 0.7], ![0.1, 0.3]]` from Section 4 (Eq. (5)). -/
noncomputable def naiveSmokingC : FinStoch.of (Fin 2) ⟶ FinStoch.of (Fin 2) :=
  mkBitChan (9/10) (7/10) (1/10) (3/10) (by norm_num) (by norm_num)

theorem naiveSmokingC_val :
    naiveSmokingC.toMat.val (0 : Fin 2) (0 : Fin 2) = 9 / 10 ∧
    naiveSmokingC.toMat.val (0 : Fin 2) (1 : Fin 2) = 7 / 10 ∧
    naiveSmokingC.toMat.val (1 : Fin 2) (0 : Fin 2) = 1 / 10 ∧
    naiveSmokingC.toMat.val (1 : Fin 2) (1 : Fin 2) = 3 / 10 :=
  mkBitChan_val _ _ _ _ _ _

theorem naiveSmokingC_smoker_ratio :
    3 * naiveSmokingC.toMat.val (1 : Fin 2) (0 : Fin 2) =
      naiveSmokingC.toMat.val (1 : Fin 2) (1 : Fin 2) := by
  rw [naiveSmokingC_val.2.2.1, naiveSmokingC_val.2.2.2]
  norm_num

theorem naiveSmokingC_fullSupport : FinStoch.FullSupport naiveSmokingC := by
  intro (y : Fin 2) (x : Fin 2)
  fin_cases y <;> fin_cases x <;>
    simp [naiveSmokingC_val.1, naiveSmokingC_val.2.1, naiveSmokingC_val.2.2.1,
      naiveSmokingC_val.2.2.2]

private lemma naiveSmoking_jointState_cpt_eq {S₀ : NaiveSmokingNode → FinStoch.{w}}
    (c₁ c₂ : ∀ v, wordEval S₀ (naiveSmokingDAG.parents v) ⟶ S₀ v) (h : c₁ = c₂) :
    jointState (⟨S₀, c₁⟩ : FiniteBayesianNetwork naiveSmokingDAG) naiveSmokingOrder
        naiveSmokingOrder_isTopological =
      jointState (⟨S₀, c₂⟩ : FiniteBayesianNetwork naiveSmokingDAG) naiveSmokingOrder
        naiveSmokingOrder_isTopological := by
  subst h; rfl

/-- Cutting `S` in `naiveSmokingBN s c` replaces the prior `s` by `CDUCategory.uniform S` while
leaving the conditional channel `c` unchanged. -/
theorem naiveSmoking_cut_jointState {S C : FinStoch.{w}} (s : 𝟙_ FinStoch.{w} ⟶ S) (c : S ⟶ C) :
    jointState ((naiveSmokingBN s c).cut .S) naiveSmokingOrder naiveSmokingOrder_isTopological =
      CDUCategory.uniform S ≫ Δ[S] ≫ (𝟙 S ⊗ₘ c) := by
  have hcpt : ((naiveSmokingBN s c).cut .S).cpt =
      (naiveSmokingBN (CDUCategory.uniform S) c).cpt := by
    funext v
    cases v
    · rw [FiniteBayesianNetwork.cut_cpt_self]
      dsimp only [naiveSmokingBN, naiveSmokingDAG]
      simp only [wordEval_nil]
      have heps : ε[𝟙_ FinStoch.{w}] = 𝟙 (𝟙_ FinStoch.{w}) :=
        (Category.id_comp _).symm.trans (discarding_final (𝟙 (𝟙_ FinStoch.{w})))
      exact (congrArg (· ≫ CDUCategory.uniform S) heps).trans (Category.id_comp _)
    · rw [FiniteBayesianNetwork.cut_cpt_ne _ (by decide)]
  exact (naiveSmoking_jointState_cpt_eq _ _ hcpt).trans
    (naiveSmoking_jointState (CDUCategory.uniform S) c)

/-- Full support of the observational joint state of `naiveSmokingBN s c` implies full support of
the post-cut state and preserves `disintChannel = c`. -/
theorem naiveSmoking_cut_disintChannel {S C : FinStoch.{w}} (s : 𝟙_ FinStoch.{w} ⟶ S)
    (c : S ⟶ C)
    (hω : FinStoch.FullSupport
      (jointState (naiveSmokingBN s c) naiveSmokingOrder naiveSmokingOrder_isTopological)) :
    ∃ hcut : FinStoch.FullSupport
        (jointState ((naiveSmokingBN s c).cut .S) naiveSmokingOrder
          naiveSmokingOrder_isTopological),
      FinStoch.disintChannel
        (jointState ((naiveSmokingBN s c).cut .S) naiveSmokingOrder
          naiveSmokingOrder_isTopological) hcut = c := by
  have hobs : FinStoch.FullSupport (s ≫ Δ[S] ≫ (𝟙 S ⊗ₘ c)) :=
    fullSupport_of_eq rfl ((Category.comp_id _).trans (naiveSmoking_jointState s c)) hω
  have hc : FinStoch.FullSupport c := by
    intro b a
    have h := hobs (a, b) PUnit.unit
    rw [FinStoch.state_copy_tensor_val] at h
    exact right_ne_zero_of_mul h
  have hcut_rhs : FinStoch.FullSupport (CDUCategory.uniform S ≫ Δ[S] ≫ (𝟙 S ⊗ₘ c)) := by
    intro ⟨a, b⟩ u
    obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
    rw [FinStoch.state_copy_tensor_val]
    exact mul_ne_zero (FinStoch.fullSupport_uniform S a PUnit.unit) (hc b a)
  have hcut : FinStoch.FullSupport
      (jointState ((naiveSmokingBN s c).cut .S) naiveSmokingOrder
        naiveSmokingOrder_isTopological) :=
    fullSupport_of_eq rfl ((Category.comp_id _).trans (naiveSmoking_cut_jointState s c).symm)
      hcut_rhs
  refine ⟨hcut, ?_⟩
  exact (disint_stoch_components hcut (naiveSmoking_cut_jointState s c)).2.symm

end NaiveSmoking

/-! ### 3. Section 4 (Eqs. (6)–(7)): Latent Common Cause Model (`H → S, H → C, S → C`) -/

section LatentSmoking

/-- Vertices of the smoking model with latent common cause `H → S, H → C, S → C`. -/
inductive LatentSmokingNode : Type
  | H
  | S
  | C
  deriving DecidableEq, Inhabited

instance : Fintype LatentSmokingNode where
  elems := ⟨([LatentSmokingNode.H, LatentSmokingNode.S, LatentSmokingNode.C] :
    List LatentSmokingNode), by decide⟩
  complete x := by cases x <;> decide

/-- Topological ordering `[.H, .S, .C]` of `LatentSmokingNode`. -/
@[expose, reducible] def latentSmokingOrder :
    Fin (Fintype.card LatentSmokingNode) ≃ LatentSmokingNode where
  toFun | 0 => .H | 1 => .S | 2 => .C
  invFun | .H => 0 | .S => 1 | .C => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by cases x <;> rfl

@[simp] theorem latentSmokingOrder_zero : latentSmokingOrder 0 = .H := rfl
@[simp] theorem latentSmokingOrder_one : latentSmokingOrder 1 = .S := rfl
@[simp] theorem latentSmokingOrder_two : latentSmokingOrder 2 = .C := rfl

private lemma list_ofFn_latentSmokingOrder :
    List.ofFn latentSmokingOrder = [.H, .S, .C] := rfl

/-- Ordered DAG for the smoking model with latent common cause (`H → S`, `H → C`, `S → C`). -/
@[expose] def latentSmokingDAG : OrderedDAG LatentSmokingNode where
  digraph := ⟨fun u v ↦ (u = .H ∧ v = .S) ∨ (u = .H ∧ v = .C) ∨ (u = .S ∧ v = .C)⟩
  acyclic := by
    rw [Digraph.isAcyclic_iff_isLoopless_and_exists_isTopologicalOrdering]
    refine ⟨fun v hv ↦ by cases v <;> simp at hv, latentSmokingOrder, ?_⟩
    intro i j hij hadj
    rw [Fin.lt_def] at hij
    fin_cases i <;> fin_cases j <;> simp_all [latentSmokingOrder]
  parents | .H => [] | .S => [.H] | .C => [.S, .H]
  parents_nodup v := by cases v <;> simp
  mem_parents_iff v w := by cases v <;> cases w <;> simp

theorem latentSmokingOrder_isTopological :
    latentSmokingDAG.digraph.IsTopologicalOrdering latentSmokingOrder := by
  intro i j hij hadj
  rw [Fin.lt_def] at hij
  fin_cases i <;> fin_cases j <;> simp_all [latentSmokingDAG, latentSmokingOrder]

/-- Construct a `FiniteBayesianNetwork latentSmokingDAG` from `h : 𝟙_ FinStoch ⟶ H`,
`s : H ⟶ S`, and `c : S ⊗ H ⟶ C`. -/
@[expose, reducible] def latentSmokingBN (H S C : FinStoch.{w}) (h : 𝟙_ FinStoch.{w} ⟶ H)
    (s : H ⟶ S) (c : S ⊗ H ⟶ C) : FiniteBayesianNetwork latentSmokingDAG where
  stateSpace | .H => H | .S => S | .C => C
  cpt | .H => h | .S => s | .C => c

@[simp] theorem latentSmokingBN_stateSpace_H (H S C : FinStoch.{w}) (h : 𝟙_ FinStoch.{w} ⟶ H)
    (s : H ⟶ S) (c : S ⊗ H ⟶ C) : (latentSmokingBN H S C h s c).stateSpace .H = H := rfl

@[simp] theorem latentSmokingBN_stateSpace_S (H S C : FinStoch.{w}) (h : 𝟙_ FinStoch.{w} ⟶ H)
    (s : H ⟶ S) (c : S ⊗ H ⟶ C) : (latentSmokingBN H S C h s c).stateSpace .S = S := rfl

@[simp] theorem latentSmokingBN_stateSpace_C (H S C : FinStoch.{w}) (h : 𝟙_ FinStoch.{w} ⟶ H)
    (s : H ⟶ S) (c : S ⊗ H ⟶ C) : (latentSmokingBN H S C h s c).stateSpace .C = C := rfl

/-- Observed marginal state on `(S, C)` obtained by discarding latent variable `H`. -/
@[expose] noncomputable def latentObsState (bn : FiniteBayesianNetwork.{0, w} latentSmokingDAG) :
    𝟙_ FinStoch.{w} ⟶ bn.stateSpace .S ⊗ bn.stateSpace .C :=
  jointState bn latentSmokingOrder latentSmokingOrder_isTopological ≫
    (ε[bn.stateSpace .H] ⊗ₘ 𝟙 (bn.stateSpace .S ⊗ bn.stateSpace .C)) ≫
    (λ_ (bn.stateSpace .S ⊗ bn.stateSpace .C)).hom

theorem latentObsState_def (bn : FiniteBayesianNetwork.{0, w} latentSmokingDAG) :
    latentObsState bn =
      jointState bn latentSmokingOrder latentSmokingOrder_isTopological ≫
        (ε[bn.stateSpace .H] ⊗ₘ 𝟙 (bn.stateSpace .S ⊗ bn.stateSpace .C)) ≫
        (λ_ (bn.stateSpace .S ⊗ bn.stateSpace .C)).hom := rfl

private lemma finStoch_sum_tensor {X Y : FinStoch.{w}} {M : Type*} [AddCommMonoid M]
    (f : ↥(X ⊗ Y) → M) :
    (∑ p : ↥(X ⊗ Y), f p) = ∑ x : X, ∑ y : Y, f (x, y) :=
  Fintype.sum_prod_type f

private lemma comp_tensor_val {W X Y Z : FinStoch.{w}} (f : W ⟶ X ⊗ Y) (g : X ⊗ Y ⟶ Z)
    (z : Z) (w : W) :
    (f ≫ g).toMat.val z w = ∑ x : X, ∑ y : Y, g.toMat.val z (x, y) * f.toMat.val (x, y) w :=
  (FinStoch.comp_val f g z w).trans (Fintype.sum_prod_type _)

/-- Entrywise formula for `latentObsState (latentSmokingBN H S C h s c)`. -/
@[simp] theorem latentObsState_val (H S C : FinStoch.{w}) (h : 𝟙_ FinStoch.{w} ⟶ H)
    (s : H ⟶ S) (c : S ⊗ H ⟶ C) (s₀ : S) (c₀ : C) (u : ↥(𝟙_ FinStoch.{w})) :
    (latentObsState (latentSmokingBN H S C h s c)).toMat.val (s₀, c₀) u =
      ∑ h₀ : H, h.toMat.val h₀ PUnit.unit * s.toMat.val s₀ h₀ * c.toMat.val c₀ (s₀, h₀) := by
  obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
  let bn := latentSmokingBN H S C h s c
  let js : 𝟙_ FinStoch.{w} ⟶ H ⊗ (S ⊗ C) :=
    jointState bn latentSmokingOrder latentSmokingOrder_isTopological
  change (js ≫ (ε[H] ⊗ₘ 𝟙 (S ⊗ C)) ≫ (λ_ (S ⊗ C)).hom).toMat.val (s₀, c₀) PUnit.unit = _
  rw [comp_tensor_val]
  have hdisc : ∀ (h₀ : H) (sc : ↥(S ⊗ C)),
      ((ε[H] ⊗ₘ 𝟙 (S ⊗ C)) ≫ (λ_ (S ⊗ C)).hom).toMat.val (s₀, c₀) (h₀, sc) =
        if sc = (s₀, c₀) then 1 else 0 := fun h₀ sc ↦ by
    rw [finStoch_discard_left_val, FinStoch.id_val]
    by_cases hsc : (s₀, c₀) = sc
    · subst hsc; simp
    · have hsc' : sc ≠ (s₀, c₀) := Ne.symm hsc
      simp [hsc, hsc']
  simp_rw [hdisc, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun h₀ _ ↦ ?_
  let x : ∀ v : LatentSmokingNode, (bn.stateSpace v).toType :=
    fun | .H => h₀ | .S => s₀ | .C => c₀
  have hj := congrArg (· x)
    (jointDist_eq_bayesianJointDist bn latentSmokingOrder latentSmokingOrder_isTopological)
  rw [jointDist_def, bayesianJointDist_apply] at hj
  have hprod : (∏ v : LatentSmokingNode, bn.toCPT v (fun w ↦ x w.1) (x v)) =
      (h.toMat.val h₀ PUnit.unit : ℝ) * (s.toMat.val s₀ h₀ : ℝ) *
        (c.toMat.val c₀ (s₀, h₀) : ℝ) :=
    (Fintype.prod_equiv latentSmokingOrder.symm _
      (fun i ↦ bn.toCPT (latentSmokingOrder i) (fun w ↦ x w.1) (x (latentSmokingOrder i)))
      (fun v ↦ by cases v <;> rfl)).trans (Fin.prod_univ_three _)
  have hreal : (js.toMat.val (h₀, (s₀, c₀)) PUnit.unit : ℝ) =
      (h.toMat.val h₀ PUnit.unit : ℝ) * (s.toMat.val s₀ h₀ : ℝ) *
        (c.toMat.val c₀ (s₀, h₀) : ℝ) := hj.trans hprod
  exact NNReal.coe_injective hreal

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

/-- String-diagram form of `latentObsState` matching Eq. (6)
(`figures/smoking-with-latent.tikz`). -/
theorem latentObsState_eq_diagram (H S C : FinStoch.{w}) (h : 𝟙_ FinStoch.{w} ⟶ H)
    (s : H ⟶ S) (c : S ⊗ H ⟶ C) :
    latentObsState (latentSmokingBN H S C h s c) =
      h ≫ Δ[H] ≫ (s ⊗ₘ 𝟙 H) ≫ (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫ (S ◁ c) := by
  refine FinStoch.hom_ext fun ⟨(s₀ : S), (c₀ : C)⟩ u ↦ ?_
  obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
  have hobs :
      (latentObsState (latentSmokingBN H S C h s c)).toMat.val (s₀, c₀) PUnit.unit =
        ∑ h₀ : H, h.toMat.val h₀ PUnit.unit * s.toMat.val s₀ h₀ * c.toMat.val c₀ (s₀, h₀) :=
    latentObsState_val H S C h s c s₀ c₀ PUnit.unit
  let mid : H ⊗ H ⟶ S ⊗ C := (s ⊗ₘ 𝟙 H) ≫ (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫ (S ◁ c)
  have hmid : ∀ h₀ : H,
      mid.toMat.val (s₀, c₀) (h₀, h₀) = s.toMat.val s₀ h₀ * c.toMat.val c₀ (s₀, h₀) := fun h₀ ↦ by
    have hreassoc : mid = ((s ⊗ₘ 𝟙 H) ≫ (Δ[S] ▷ H) ≫ (α_ S S H).hom) ≫ (S ◁ c) := by
      simp only [mid, Category.assoc]
    rw [hreassoc, comp_tensor_val]
    simp_rw [finStoch_sum_tensor, FinStoch.whiskerLeft_toMat, MatNNReal.whiskerLeft_val,
      chan_copy_assoc_val]
    simp [ite_and, ite_mul, mul_ite, mul_comm]
  have hcopy : ∀ h₀ : H,
      (Δ[H] ≫ mid).toMat.val (s₀, c₀) h₀ = s.toMat.val s₀ h₀ * c.toMat.val c₀ (s₀, h₀) :=
    fun h₀ ↦ by
      rw [comp_tensor_val]
      have hterm : ∀ h₁ h₂ : H, mid.toMat.val (s₀, c₀) (h₁, h₂) * (Δ[H]).toMat.val (h₁, h₂) h₀ =
          if h₁ = h₀ then (if h₂ = h₀ then mid.toMat.val (s₀, c₀) (h₁, h₂) else 0) else 0 := by
        intro h₁ h₂
        rw [FinStoch.comul_toMat, MatNNReal.comul_val]
        by_cases hh1 : h₀ = h₁ <;> by_cases hh2 : h₀ = h₂
        · subst hh1 hh2; simp
        · subst hh1; simp [hh2, Ne.symm hh2]
        · simp [hh1, Ne.symm hh1]
        · simp [hh1, Ne.symm hh1]
      simp_rw [hterm]
      simp [hmid h₀]
  have hrhs : (h ≫ Δ[H] ≫ mid).toMat.val (s₀, c₀) PUnit.unit =
      ∑ h₀ : H, h.toMat.val h₀ PUnit.unit * s.toMat.val s₀ h₀ * c.toMat.val c₀ (s₀, h₀) := by
    rw [FinStoch.comp_val]
    refine Finset.sum_congr rfl fun h₀ _ ↦ ?_
    rw [hcopy h₀, mul_comm, mul_assoc]
  exact hobs.trans hrhs.symm

/-- Interventional observed state on `(S, C)` after cutting `S` in `latentSmokingBN`. -/
@[expose] noncomputable def latentCutState (bn : FiniteBayesianNetwork.{0, w} latentSmokingDAG) :
    𝟙_ FinStoch.{w} ⟶ bn.stateSpace .S ⊗ bn.stateSpace .C :=
  latentObsState (bn.cut .S)

theorem latentCutState_def (bn : FiniteBayesianNetwork.{0, w} latentSmokingDAG) :
    latentCutState bn = latentObsState (bn.cut .S) := rfl

private lemma latentObsState_cpt_eq {S₀ : LatentSmokingNode → FinStoch.{w}}
    (c₁ c₂ : ∀ v, wordEval S₀ (latentSmokingDAG.parents v) ⟶ S₀ v) (h : c₁ = c₂) :
    latentObsState (⟨S₀, c₁⟩ : FiniteBayesianNetwork latentSmokingDAG) =
      latentObsState (⟨S₀, c₂⟩ : FiniteBayesianNetwork latentSmokingDAG) := by
  subst h; rfl

/-- Post-cut state replaces `s : H ⟶ S` by `ε[H] ≫ CDUCategory.uniform S`. -/
theorem latentCutState_eq_replace (H S C : FinStoch.{w}) (h : 𝟙_ FinStoch.{w} ⟶ H)
    (s : H ⟶ S) (c : S ⊗ H ⟶ C) :
    latentCutState (latentSmokingBN H S C h s c) =
      h ≫ Δ[H] ≫ ((ε[H] ≫ CDUCategory.uniform S) ⊗ₘ 𝟙 H) ≫
        (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫ (S ◁ c) := by
  have hcpt : ((latentSmokingBN H S C h s c).cut .S).cpt =
      (latentSmokingBN H S C h (ε[H] ≫ CDUCategory.uniform S) c).cpt := by
    funext v
    cases v
    · simp [latentSmokingBN, latentSmokingDAG]
    · simp [latentSmokingBN, latentSmokingDAG]; rfl
    · simp [latentSmokingBN, latentSmokingDAG]
  rw [latentCutState_def]
  exact (latentObsState_cpt_eq _ _ hcpt).trans
    (latentObsState_eq_diagram H S C h (ε[H] ≫ CDUCategory.uniform S) c)

/-- Post-cut state simplifies via `ComonObj.comul_counit` so `H` flows directly into `c`
alongside `CDUCategory.uniform S` (`figures/smoking-with-latent-cut.tikz`). -/
theorem latentCutState_eq_diagram (H S C : FinStoch.{w}) (h : 𝟙_ FinStoch.{w} ⟶ H)
    (s : H ⟶ S) (c : S ⊗ H ⟶ C) :
    latentCutState (latentSmokingBN H S C h s c) =
      (λ_ (𝟙_ FinStoch.{w})).inv ≫ (CDUCategory.uniform S ⊗ₘ h) ≫
        (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫ (S ◁ c) := by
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
          (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫ (S ◁ c) =
        (λ_ (𝟙_ FinStoch.{w})).inv ≫ (CDUCategory.uniform S ⊗ₘ h) ≫
          (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫ (S ◁ c) := by
    have ha :
        h ≫ Δ[H] ≫ ((ε[H] ≫ CDUCategory.uniform S) ⊗ₘ 𝟙 H) ≫
            (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫ (S ◁ c) =
          (h ≫ Δ[H] ≫ ((ε[H] ≫ CDUCategory.uniform S) ⊗ₘ 𝟙 H)) ≫
            (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫ (S ◁ c) := by
      simp only [Category.assoc]
    exact ha.trans ((congrArg (· ≫ (Δ[S] ▷ H) ≫ (α_ S S H).hom ≫ (S ◁ c)) hfront).trans
      (by simp only [Category.assoc]))
  exact (latentCutState_eq_replace H S C h s c).trans htail

private noncomputable def latentSmokingBN1S : FinStoch.of (Fin 2) ⟶ FinStoch.of (Fin 2) :=
  mkBitChan (4/5) (1/5) (1/5) (4/5) (by norm_num) (by norm_num)

private lemma latentSmokingBN1S_val :
    latentSmokingBN1S.toMat.val (0 : Fin 2) (0 : Fin 2) = 4 / 5 ∧
    latentSmokingBN1S.toMat.val (0 : Fin 2) (1 : Fin 2) = 1 / 5 ∧
    latentSmokingBN1S.toMat.val (1 : Fin 2) (0 : Fin 2) = 1 / 5 ∧
    latentSmokingBN1S.toMat.val (1 : Fin 2) (1 : Fin 2) = 4 / 5 :=
  mkBitChan_val _ _ _ _ _ _

private noncomputable def latentSmokingBN1Q : FinStoch.of (Fin 2) ⟶ FinStoch.of (Fin 2) :=
  mkBitChan (29/30) (19/30) (1/30) (11/30) (by norm_num) (by norm_num)

private lemma latentSmokingBN1Q_val :
    latentSmokingBN1Q.toMat.val (0 : Fin 2) (0 : Fin 2) = 29 / 30 ∧
    latentSmokingBN1Q.toMat.val (0 : Fin 2) (1 : Fin 2) = 19 / 30 ∧
    latentSmokingBN1Q.toMat.val (1 : Fin 2) (0 : Fin 2) = 1 / 30 ∧
    latentSmokingBN1Q.toMat.val (1 : Fin 2) (1 : Fin 2) = 11 / 30 :=
  mkBitChan_val _ _ _ _ _ _

/-- Confounded network `bn₁` matching Section 4's observational `(S, C)` distribution where
smoking has zero direct causal effect (`C` depends only on `H`). -/
noncomputable def latentSmokingBN₁ : FiniteBayesianNetwork latentSmokingDAG :=
  latentSmokingBN (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
    (CDUCategory.uniform (FinStoch.of (Fin 2)))
    latentSmokingBN1S
    ((ε[FinStoch.of (Fin 2)] ⊗ₘ 𝟙 (FinStoch.of (Fin 2))) ≫
      (λ_ (FinStoch.of (Fin 2))).hom ≫ latentSmokingBN1Q)

/-- Causal network `bn₂` matching the exact same observational `(S, C)` distribution where
smoking directly causes cancer (`naiveSmokingC`) and `H` is inactive. -/
noncomputable def latentSmokingBN₂ : FiniteBayesianNetwork latentSmokingDAG :=
  latentSmokingBN (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
    (CDUCategory.uniform (FinStoch.of (Fin 2)))
    (ε[FinStoch.of (Fin 2)] ≫ CDUCategory.uniform (FinStoch.of (Fin 2)))
    ((𝟙 (FinStoch.of (Fin 2)) ⊗ₘ ε[FinStoch.of (Fin 2)]) ≫
      (ρ_ (FinStoch.of (Fin 2))).hom ≫ naiveSmokingC)

private lemma latentSmokingBN1_cpt_H :
    FinStoch.FullSupport (CDUCategory.uniform (FinStoch.of (Fin 2))) :=
  FinStoch.fullSupport_uniform (FinStoch.of (Fin 2))

private lemma latentSmokingBN1_cpt_S : FinStoch.FullSupport latentSmokingBN1S := by
  intro (y : Fin 2) (x : Fin 2)
  fin_cases y <;> fin_cases x <;>
    simp [latentSmokingBN1S_val.1, latentSmokingBN1S_val.2.1, latentSmokingBN1S_val.2.2.1,
      latentSmokingBN1S_val.2.2.2]

private lemma latentSmokingBN1_cpt_C :
    FinStoch.FullSupport
      ((ε[FinStoch.of (Fin 2)] ⊗ₘ 𝟙 (FinStoch.of (Fin 2))) ≫
        (λ_ (FinStoch.of (Fin 2))).hom ≫ latentSmokingBN1Q) := by
  intro (y : Fin 2) ⟨(x₁ : Fin 2), (x₂ : Fin 2)⟩
  rw [discard_left_bit_comp]
  fin_cases y <;> fin_cases x₂ <;>
    simp [latentSmokingBN1Q_val.1, latentSmokingBN1Q_val.2.1, latentSmokingBN1Q_val.2.2.1,
      latentSmokingBN1Q_val.2.2.2]

private lemma latentSmokingBN2_cpt_S :
    FinStoch.FullSupport (ε[FinStoch.of (Fin 2)] ≫ CDUCategory.uniform (FinStoch.of (Fin 2))) := by
  intro (y : Fin 2) (x : Fin 2)
  rw [counit_uniform_bit_val]
  norm_num

private lemma latentSmokingBN2_cpt_C :
    FinStoch.FullSupport
      ((𝟙 (FinStoch.of (Fin 2)) ⊗ₘ ε[FinStoch.of (Fin 2)]) ≫
        (ρ_ (FinStoch.of (Fin 2))).hom ≫ naiveSmokingC) := by
  intro (y : Fin 2) ⟨(x₁ : Fin 2), (x₂ : Fin 2)⟩
  rw [discard_right_bit_comp]
  exact naiveSmokingC_fullSupport y x₁

theorem latentSmokingBN₁_fullSupport :
    ∀ v : LatentSmokingNode, FinStoch.FullSupport (latentSmokingBN₁.cpt v) := by
  intro v
  rw [latentSmokingBN₁]
  cases v
  · exact latentSmokingBN1_cpt_H
  · exact latentSmokingBN1_cpt_S
  · exact latentSmokingBN1_cpt_C

theorem latentSmokingBN₂_fullSupport :
    ∀ v : LatentSmokingNode, FinStoch.FullSupport (latentSmokingBN₂.cpt v) := by
  intro v
  rw [latentSmokingBN₂]
  cases v
  · exact latentSmokingBN1_cpt_H
  · exact latentSmokingBN2_cpt_S
  · exact latentSmokingBN2_cpt_C

private lemma latentObsState_bit_val (h : 𝟙_ FinStoch.{0} ⟶ FinStoch.of (Fin 2))
    (s : FinStoch.of (Fin 2) ⟶ FinStoch.of (Fin 2))
    (c : FinStoch.of (Fin 2) ⊗ FinStoch.of (Fin 2) ⟶ FinStoch.of (Fin 2))
    (s₀ c₀ : Fin 2) :
    ((latentObsState (latentSmokingBN (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
        (FinStoch.of (Fin 2)) h s c)).toMat.val (s₀, c₀) PUnit.unit : ℝ) =
      ∑ h₀ : Fin 2, (h.toMat.val h₀ PUnit.unit : ℝ) * (s.toMat.val s₀ h₀ : ℝ) *
        (c.toMat.val c₀ (s₀, h₀) : ℝ) := by
  have h1 := congrArg ((↑) : ℝ≥0 → ℝ)
    (latentObsState_val (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
      h s c s₀ c₀ PUnit.unit)
  simpa only [NNReal.coe_sum, NNReal.coe_mul] using h1

private lemma latentObsState_bn₁_eq_bn₂_aux :
    latentObsState
        (latentSmokingBN (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
          (CDUCategory.uniform (FinStoch.of (Fin 2))) latentSmokingBN1S
          ((ε[FinStoch.of (Fin 2)] ⊗ₘ 𝟙 (FinStoch.of (Fin 2))) ≫
            (λ_ (FinStoch.of (Fin 2))).hom ≫ latentSmokingBN1Q)) =
      latentObsState
        (latentSmokingBN (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
          (CDUCategory.uniform (FinStoch.of (Fin 2)))
          (ε[FinStoch.of (Fin 2)] ≫ CDUCategory.uniform (FinStoch.of (Fin 2)))
          ((𝟙 (FinStoch.of (Fin 2)) ⊗ₘ ε[FinStoch.of (Fin 2)]) ≫
            (ρ_ (FinStoch.of (Fin 2))).hom ≫ naiveSmokingC)) := by
  refine FinStoch.hom_ext fun (sc : Fin 2 × Fin 2) u ↦ ?_
  rcases sc with ⟨s₀, c₀⟩
  obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
  apply NNReal.coe_injective
  rw [latentObsState_bit_val, latentObsState_bit_val]
  simp only [uniform_bit_val, counit_uniform_bit_val, discard_left_bit_comp,
    discard_right_bit_comp, Fin.sum_univ_two]
  fin_cases s₀ <;> fin_cases c₀ <;>
    simp [latentSmokingBN1S_val.1, latentSmokingBN1S_val.2.1, latentSmokingBN1S_val.2.2.1,
      latentSmokingBN1S_val.2.2.2, latentSmokingBN1Q_val.1, latentSmokingBN1Q_val.2.1,
      latentSmokingBN1Q_val.2.2.1, latentSmokingBN1Q_val.2.2.2, naiveSmokingC_val.1,
      naiveSmokingC_val.2.1, naiveSmokingC_val.2.2.1, naiveSmokingC_val.2.2.2] <;>
    norm_num

private lemma latentObsState_bn₁_fullSupport_aux :
    FinStoch.FullSupport
      (latentObsState
        (latentSmokingBN (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
          (CDUCategory.uniform (FinStoch.of (Fin 2))) latentSmokingBN1S
          ((ε[FinStoch.of (Fin 2)] ⊗ₘ 𝟙 (FinStoch.of (Fin 2))) ≫
            (λ_ (FinStoch.of (Fin 2))).hom ≫ latentSmokingBN1Q))) := by
  intro (sc : Fin 2 × Fin 2) u
  rcases sc with ⟨s₀, c₀⟩
  obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
  intro hzero
  have hval := latentObsState_bit_val (CDUCategory.uniform (FinStoch.of (Fin 2)))
    latentSmokingBN1S ((ε[FinStoch.of (Fin 2)] ⊗ₘ 𝟙 (FinStoch.of (Fin 2))) ≫
      (λ_ (FinStoch.of (Fin 2))).hom ≫ latentSmokingBN1Q) s₀ c₀
  have hzero' :
      ((latentObsState (latentSmokingBN (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
        (FinStoch.of (Fin 2)) (CDUCategory.uniform (FinStoch.of (Fin 2))) latentSmokingBN1S
        ((ε[FinStoch.of (Fin 2)] ⊗ₘ 𝟙 (FinStoch.of (Fin 2))) ≫
          (λ_ (FinStoch.of (Fin 2))).hom ≫ latentSmokingBN1Q))).toMat.val
        (s₀, c₀) PUnit.unit : ℝ) = 0 := congrArg ((↑) : ℝ≥0 → ℝ) hzero
  rw [hval] at hzero'
  simp only [uniform_bit_val, discard_left_bit_comp, Fin.sum_univ_two] at hzero'
  fin_cases s₀ <;> fin_cases c₀ <;>
    simp [latentSmokingBN1S_val.1, latentSmokingBN1S_val.2.1, latentSmokingBN1S_val.2.2.1,
      latentSmokingBN1S_val.2.2.2, latentSmokingBN1Q_val.1, latentSmokingBN1Q_val.2.1,
      latentSmokingBN1Q_val.2.2.1, latentSmokingBN1Q_val.2.2.2] at hzero' <;>
    norm_num at hzero'

private lemma latentCutState_bn₁_ne_bn₂_aux :
    latentCutState
        (latentSmokingBN (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
          (CDUCategory.uniform (FinStoch.of (Fin 2))) latentSmokingBN1S
          ((ε[FinStoch.of (Fin 2)] ⊗ₘ 𝟙 (FinStoch.of (Fin 2))) ≫
            (λ_ (FinStoch.of (Fin 2))).hom ≫ latentSmokingBN1Q)) ≠
      latentCutState
        (latentSmokingBN (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
          (CDUCategory.uniform (FinStoch.of (Fin 2)))
          (ε[FinStoch.of (Fin 2)] ≫ CDUCategory.uniform (FinStoch.of (Fin 2)))
          ((𝟙 (FinStoch.of (Fin 2)) ⊗ₘ ε[FinStoch.of (Fin 2)]) ≫
            (ρ_ (FinStoch.of (Fin 2))).hom ≫ naiveSmokingC)) := by
  intro heq
  have h01 := congrArg (fun f : 𝟙_ FinStoch ⟶ FinStoch.of (Fin 2) ⊗ FinStoch.of (Fin 2) ↦
    (f.toMat.val ((0 : Fin 2), (1 : Fin 2)) PUnit.unit : ℝ)) heq
  have hlhs :
      ((latentCutState (latentSmokingBN (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
        (FinStoch.of (Fin 2)) (CDUCategory.uniform (FinStoch.of (Fin 2))) latentSmokingBN1S
        ((ε[FinStoch.of (Fin 2)] ⊗ₘ 𝟙 (FinStoch.of (Fin 2))) ≫
          (λ_ (FinStoch.of (Fin 2))).hom ≫ latentSmokingBN1Q))).toMat.val
        ((0 : Fin 2), (1 : Fin 2)) PUnit.unit : ℝ) = 1 / 10 := by
    have hrep := congrArg (fun f : 𝟙_ FinStoch ⟶ FinStoch.of (Fin 2) ⊗ FinStoch.of (Fin 2) ↦
      (f.toMat.val ((0 : Fin 2), (1 : Fin 2)) PUnit.unit : ℝ))
      ((latentCutState_eq_replace (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
        (FinStoch.of (Fin 2)) (CDUCategory.uniform (FinStoch.of (Fin 2))) latentSmokingBN1S
        ((ε[FinStoch.of (Fin 2)] ⊗ₘ 𝟙 (FinStoch.of (Fin 2))) ≫
          (λ_ (FinStoch.of (Fin 2))).hom ≫ latentSmokingBN1Q)).trans
        (latentObsState_eq_diagram (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
          (FinStoch.of (Fin 2)) (CDUCategory.uniform (FinStoch.of (Fin 2)))
          (ε[FinStoch.of (Fin 2)] ≫ CDUCategory.uniform (FinStoch.of (Fin 2)))
          ((ε[FinStoch.of (Fin 2)] ⊗ₘ 𝟙 (FinStoch.of (Fin 2))) ≫
            (λ_ (FinStoch.of (Fin 2))).hom ≫ latentSmokingBN1Q)).symm)
    rw [hrep, latentObsState_bit_val]
    simp only [uniform_bit_val, counit_uniform_bit_val, discard_left_bit_comp, Fin.sum_univ_two]
    simp [latentSmokingBN1Q_val.2.2.1, latentSmokingBN1Q_val.2.2.2]
    norm_num
  have hrhs :
      ((latentCutState (latentSmokingBN (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
        (FinStoch.of (Fin 2)) (CDUCategory.uniform (FinStoch.of (Fin 2)))
        (ε[FinStoch.of (Fin 2)] ≫ CDUCategory.uniform (FinStoch.of (Fin 2)))
        ((𝟙 (FinStoch.of (Fin 2)) ⊗ₘ ε[FinStoch.of (Fin 2)]) ≫
          (ρ_ (FinStoch.of (Fin 2))).hom ≫ naiveSmokingC))).toMat.val
        ((0 : Fin 2), (1 : Fin 2)) PUnit.unit : ℝ) = 1 / 20 := by
    have hrep := congrArg (fun f : 𝟙_ FinStoch ⟶ FinStoch.of (Fin 2) ⊗ FinStoch.of (Fin 2) ↦
      (f.toMat.val ((0 : Fin 2), (1 : Fin 2)) PUnit.unit : ℝ))
      ((latentCutState_eq_replace (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
        (FinStoch.of (Fin 2)) (CDUCategory.uniform (FinStoch.of (Fin 2)))
        (ε[FinStoch.of (Fin 2)] ≫ CDUCategory.uniform (FinStoch.of (Fin 2)))
        ((𝟙 (FinStoch.of (Fin 2)) ⊗ₘ ε[FinStoch.of (Fin 2)]) ≫
          (ρ_ (FinStoch.of (Fin 2))).hom ≫ naiveSmokingC)).trans
        (latentObsState_eq_diagram (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
          (FinStoch.of (Fin 2)) (CDUCategory.uniform (FinStoch.of (Fin 2)))
          (ε[FinStoch.of (Fin 2)] ≫ CDUCategory.uniform (FinStoch.of (Fin 2)))
          ((𝟙 (FinStoch.of (Fin 2)) ⊗ₘ ε[FinStoch.of (Fin 2)]) ≫
            (ρ_ (FinStoch.of (Fin 2))).hom ≫ naiveSmokingC)).symm)
    rw [hrep, latentObsState_bit_val]
    simp only [uniform_bit_val, counit_uniform_bit_val, discard_right_bit_comp, Fin.sum_univ_two]
    simp [naiveSmokingC_val.2.2.1]
    norm_num
  rw [hlhs, hrhs] at h01
  norm_num at h01

/-- Non-identifiability of the interventional distribution under a latent common cause:
two full-support Bayesian networks on `latentSmokingDAG` have identical full-support `(S, C)`
observational distributions yet distinct post-cut interventional distributions. -/
theorem latentSmoking_nonidentifiable :
    ∃ (h₁ h₂ : 𝟙_ FinStoch ⟶ FinStoch.of (Fin 2))
      (s₁ s₂ : FinStoch.of (Fin 2) ⟶ FinStoch.of (Fin 2))
      (c₁ c₂ : FinStoch.of (Fin 2) ⊗ FinStoch.of (Fin 2) ⟶ FinStoch.of (Fin 2)),
      let bn₁ := latentSmokingBN (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
        (FinStoch.of (Fin 2)) h₁ s₁ c₁
      let bn₂ := latentSmokingBN (FinStoch.of (Fin 2)) (FinStoch.of (Fin 2))
        (FinStoch.of (Fin 2)) h₂ s₂ c₂
      (∀ v, FinStoch.FullSupport (bn₁.cpt v)) ∧
      (∀ v, FinStoch.FullSupport (bn₂.cpt v)) ∧
      FinStoch.FullSupport (latentObsState bn₁) ∧
      latentObsState bn₁ = latentObsState bn₂ ∧
      latentCutState bn₁ ≠ latentCutState bn₂ :=
  ⟨CDUCategory.uniform (FinStoch.of (Fin 2)), CDUCategory.uniform (FinStoch.of (Fin 2)),
    latentSmokingBN1S, ε[FinStoch.of (Fin 2)] ≫ CDUCategory.uniform (FinStoch.of (Fin 2)),
    (ε[FinStoch.of (Fin 2)] ⊗ₘ 𝟙 (FinStoch.of (Fin 2))) ≫
      (λ_ (FinStoch.of (Fin 2))).hom ≫ latentSmokingBN1Q,
    (𝟙 (FinStoch.of (Fin 2)) ⊗ₘ ε[FinStoch.of (Fin 2)]) ≫
      (ρ_ (FinStoch.of (Fin 2))).hom ≫ naiveSmokingC,
    fun v ↦ by cases v <;> [exact latentSmokingBN1_cpt_H;
      exact latentSmokingBN1_cpt_S; exact latentSmokingBN1_cpt_C],
    fun v ↦ by cases v <;> [exact latentSmokingBN1_cpt_H;
      exact latentSmokingBN2_cpt_S; exact latentSmokingBN2_cpt_C],
    latentObsState_bn₁_fullSupport_aux,
    latentObsState_bn₁_eq_bn₂_aux,
    latentCutState_bn₁_ne_bn₂_aux⟩

end LatentSmoking

end Papers.arxiv_1811_08338
