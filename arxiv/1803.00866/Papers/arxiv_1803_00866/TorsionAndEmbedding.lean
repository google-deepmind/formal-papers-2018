module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobing Sheng, "Quasi-isometric embeddings
   from the generalised Thompson's group $T_n$ to $T$", arXiv:1803.00866v1,
   https://arxiv.org/abs/1803.00866, DOI: https://doi.org/10.3836/tjm/1502179371. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_00866.Defs

import Mathlib.Tactic.FinCases

/-!
# Subdivisions, Torsion Elements, Presentations, and Embeddings for $F_n$ and $T_n$

Formalization of §2 and §3.1–§3.2 of Xiaobing Sheng, *Quasi-isometric embeddings from the
generalised Thompson's group $T_n$ to $T$* (`arXiv:1803.00866v1`), under standard Lean axioms:

1. **§2.1–2.2 Subdivisions and PL realizations**: `not_exists_isStrictLtDyadicSubdiv`,
   `isNAdicSubdiv_le_pow`, `treeEndpoints_isNAdicSubdiv`, `exists_tree_of_isNAdicSubdiv`,
   `fnGroupMulEquivThompsonFInterval`, `tnGroupMulEquivThompsonTCircle`, `c0_sq_eq_one`,
   `c0_circle_apply`, and `c1_cube_eq_one`.
2. **§2.3 Caret-replacement embedding of $F_n$ into $F_2$**: `psiStar_injective` and
   `lemma_2_1_fn_embed_f2` (Lemma 2.1).
3. **§3.1.1 Torsion elements in $T_n$**: `theorem_3_1_torsion_rep_t2` (Theorem 3.1),
   `prop_3_1_1_torsion_rep_tn` (Proposition 3.1.1), `fn_torsion_free`, and
   `prop_3_1_2_torsion_order_dvd` (Proposition 3.1.2).
4. **§3.1.2 Presentations and cyclic pumping**: `fn_inf_relator`, `f2_inf_relator`,
   `xGen_conj_pow`, `sigmaFn_generates`, `sigmaFnInf_generates`, `sigmaTn_generates`,
   `sigmaTnInf_generates`, `lemma_3_2_counterexample_zero`, `lemma_3_2_counterexample_order`,
   `lemma_3_2_pumping_left`, and `lemma_3_2_pumping_right` (Lemma 3.2).
5. **§3.2 Embeddings and non-embeddings between $T_n$ and $T_2$**: `phiStar_injective`,
   `theorem_3_3_tn_embed_t2` (Theorem 3.3), `theorem_3_4_no_embed_t2_tn`, and
   `theorem_3_4_no_embed_t_tn` (Theorem 3.4).
-/

public section

namespace Papers.arxiv_1803_00866

open MulOpposite (op unop)
open PaperLib (ArityTree)

/-! ### §2.1–2.2 Subdivisions, PL Realization, and Torsion Generators -/

section SubdivisionsAndPL

/-- The literal strict inequality `ℓ + 1 < 2 ^ k` admits no dyadic subdivision of `[0, 1]`. -/
theorem not_exists_isStrictLtDyadicSubdiv :
    ¬ ∃ (M : ℕ) (a : Fin (M + 1) → ℝ), IsStrictLtDyadicSubdiv M a := by
  rintro ⟨M, a, hstrict⟩
  rw [isStrictLtDyadicSubdiv_def] at hstrict
  rcases hstrict with ⟨hM, _, haM, _, hsub⟩
  let last : Fin M := ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
  obtain ⟨k, ℓ, hlt, _, ha_succ⟩ := hsub last
  have hlast_succ : last.succ = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by simp [last]; omega)
  rw [hlast_succ, haM] at ha_succ
  have hpow_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hdiv : ((ℓ + 1 : ℕ) : ℝ) = (2 : ℝ) ^ k :=
    (div_eq_one_iff_eq hpow_ne).mp ha_succ.symm
  have heq : ℓ + 1 = 2 ^ k := by exact_mod_cast hdiv
  omega

/-- Every subinterval in `IsNAdicSubdiv n M a` (`2 ≤ n`) satisfies `ℓ + 1 ≤ n ^ k`. -/
theorem isNAdicSubdiv_le_pow {n M : ℕ} (hn : 2 ≤ n) {a : Fin (M + 1) → ℝ}
    (ha : IsNAdicSubdiv n M a) (i : Fin M) :
    ∃ k ℓ : ℕ, ℓ + 1 ≤ n ^ k ∧
      a i.castSucc = (ℓ : ℝ) / (n : ℝ) ^ k ∧
      a i.succ = ((ℓ + 1 : ℕ) : ℝ) / (n : ℝ) ^ k := by
  change ThompsonGroupVn.IsNAdicSubdiv n M a at ha
  rw [ThompsonGroupVn.isNAdicSubdiv_def] at ha
  rcases ha with ⟨_, _, haM, hastrict, hadic⟩
  obtain ⟨k, ℓ, hlo, hhi⟩ := hadic i
  have hn0 : (0 : ℝ) < n := by positivity
  have hle1 : a i.succ ≤ 1 := by
    simpa [haM] using
      hastrict.monotone (show i.succ ≤ ⟨M, Nat.lt_succ_self M⟩ from i.succ.is_le)
  rw [hhi, div_le_one (pow_pos hn0 k)] at hle1
  exact ⟨k, ℓ, by exact_mod_cast hle1, hlo, hhi⟩

/-- Every subinterval in `IsDyadicSubdiv M a` satisfies `ℓ + 1 ≤ 2 ^ k`. -/
theorem isDyadicSubdiv_le_pow {M : ℕ} {a : Fin (M + 1) → ℝ} (ha : IsDyadicSubdiv M a)
    (i : Fin M) :
    ∃ k ℓ : ℕ, ℓ + 1 ≤ 2 ^ k ∧
      a i.castSucc = (ℓ : ℝ) / (2 : ℝ) ^ k ∧
      a i.succ = ((ℓ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k :=
  isNAdicSubdiv_le_pow (by decide) ha i

/-- Every $n$-ary tree `t : ArityTree (Fin n)` (`2 ≤ n`) determines an $n$-adic subdivision. -/
theorem treeEndpoints_isNAdicSubdiv {n : ℕ} (hn : 2 ≤ n) (t : ArityTree (Fin n)) :
    IsNAdicSubdiv n t.numLeaves (ThompsonGroupVn.treeEndpoints t) :=
  ThompsonGroupVn.isNAdicSubdiv_treeEndpoints hn t

/-- Every binary tree `t : ArityTree (Fin 2)` determines a dyadic subdivision. -/
theorem treeEndpoints_isDyadicSubdiv (t : ArityTree (Fin 2)) :
    IsDyadicSubdiv t.numLeaves (ThompsonGroupVn.treeEndpoints t) :=
  ThompsonGroupVn.isNAdicSubdiv_treeEndpoints (by decide) t

/-- Every $n$-adic subdivision of `[0, 1]` (`2 ≤ n`) arises from an $n$-ary tree. -/
theorem exists_tree_of_isNAdicSubdiv {n : ℕ} (hn : 2 ≤ n) {M : ℕ}
    {a : Fin (M + 1) → ℝ} (ha : IsNAdicSubdiv n M a) :
    ∃ (t : ArityTree (Fin n)) (hM : t.numLeaves = M),
      ∀ i : Fin (t.numLeaves + 1), ThompsonGroupVn.treeEndpoints t i = a ⟨i.1, by omega⟩ :=
  ThompsonGroupVn.exists_tree_of_isNAdicSubdiv hn ha

/-- The repaired dyadic subdivision predicate `IsDyadicSubdiv` is inhabited. -/
theorem exists_isDyadicSubdiv : ∃ (M : ℕ) (a : Fin (M + 1) → ℝ), IsDyadicSubdiv M a :=
  ⟨1, ThompsonGroupVn.treeEndpoints (.leaf : ArityTree (Fin 2)),
    treeEndpoints_isDyadicSubdiv .leaf⟩

private noncomputable def fnGroupToIntervalHom (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    FnGroup n →* ThompsonFInterval n hn where
  toFun ω :=
    ⟨ThompsonGroupVn.intervalHomeomorph hn ω.unop⁻¹,
      (ThompsonGroupVn.mem_thompsonFnIntervalSubgroup_iff hn _).mpr
        ((ThompsonGroupVn.mem_range_intervalHomeomorph_iff hn _).mp ⟨ω.unop⁻¹, rfl⟩)⟩
  map_one' := by ext t; simp
  map_mul' ω₁ ω₂ := by
    ext t
    simp only [Subgroup.coe_mul, Homeomorph.mul_apply, MulOpposite.unop_mul, mul_inv_rev, map_mul]

/-- Faithful group isomorphism identifying `FnGroup n` with `ThompsonFInterval n hn`. -/
noncomputable def fnGroupMulEquivThompsonFInterval (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    FnGroup n ≃* ThompsonFInterval n hn :=
  MulEquiv.ofBijective (fnGroupToIntervalHom n hn)
    ⟨fun ω₁ ω₂ h ↦ by
      apply MulOpposite.unop_injective
      apply inv_injective
      exact ThompsonGroupVn.intervalHomeomorph_injective hn (congrArg Subtype.val h),
     fun ⟨f, hf⟩ ↦ by
      obtain ⟨g, rfl⟩ := (ThompsonGroupVn.mem_range_intervalHomeomorph_iff hn f).mpr
        ((ThompsonGroupVn.mem_thompsonFnIntervalSubgroup_iff hn f).mp hf)
      exact ⟨op g⁻¹, by ext t; simp [fnGroupToIntervalHom]⟩⟩

@[simp] theorem coe_fnGroup_mulEquiv_thompsonFInterval (n : ℕ) (hn : 2 ≤ n) [NeZero n]
    (ω : FnGroup n) :
    ((fnGroupMulEquivThompsonFInterval n hn ω : ThompsonFInterval n hn) :
      unitInterval ≃ₜ unitInterval) =
      ThompsonGroupVn.intervalHomeomorph hn ω.unop⁻¹ := by
  simp [fnGroupMulEquivThompsonFInterval, fnGroupToIntervalHom]

theorem fnGroup_mulEquiv_thompsonFInterval_injective (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    Function.Injective (fnGroupMulEquivThompsonFInterval n hn) :=
  (fnGroupMulEquivThompsonFInterval n hn).injective
theorem fnGroup_mulEquiv_thompsonFInterval_surjective (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    Function.Surjective (fnGroupMulEquivThompsonFInterval n hn) :=
  (fnGroupMulEquivThompsonFInterval n hn).surjective

private noncomputable def tnGroupToCircleHom (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    TnGroup n →* ThompsonTCircle n hn where
  toFun ω :=
    ⟨ThompsonGroupVn.circleHomeomorph hn ω.unop⁻¹,
      (ThompsonGroupVn.mem_thompsonTnCircleSubgroup_iff hn _).mpr
        ((ThompsonGroupVn.mem_range_circleHomeomorph_iff hn _).mp ⟨ω.unop⁻¹, rfl⟩)⟩
  map_one' := by ext z; simp
  map_mul' ω₁ ω₂ := by
    ext z
    simp only [Subgroup.coe_mul, Homeomorph.mul_apply, MulOpposite.unop_mul, mul_inv_rev, map_mul]

/-- Faithful group isomorphism identifying `TnGroup n` with `ThompsonTCircle n hn`. -/
noncomputable def tnGroupMulEquivThompsonTCircle (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    TnGroup n ≃* ThompsonTCircle n hn :=
  MulEquiv.ofBijective (tnGroupToCircleHom n hn)
    ⟨fun ω₁ ω₂ h ↦ by
      apply MulOpposite.unop_injective
      apply inv_injective
      exact ThompsonGroupVn.circleHomeomorph_injective hn (congrArg Subtype.val h),
     fun ⟨f, hf⟩ ↦ by
      obtain ⟨g, rfl⟩ := (ThompsonGroupVn.mem_range_circleHomeomorph_iff hn f).mpr
        ((ThompsonGroupVn.mem_thompsonTnCircleSubgroup_iff hn f).mp hf)
      exact ⟨op g⁻¹, by ext z; simp [tnGroupToCircleHom]⟩⟩

@[simp] theorem coe_tnGroup_mulEquiv_thompsonTCircle (n : ℕ) (hn : 2 ≤ n) [NeZero n]
    (ω : TnGroup n) :
    ((tnGroupMulEquivThompsonTCircle n hn ω : ThompsonTCircle n hn) :
      UnitAddCircle ≃ₜ UnitAddCircle) =
      ThompsonGroupVn.circleHomeomorph hn ω.unop⁻¹ := by
  simp [tnGroupMulEquivThompsonTCircle, tnGroupToCircleHom]
theorem tnGroup_mulEquiv_thompsonTCircle_injective (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    Function.Injective (tnGroupMulEquivThompsonTCircle n hn) :=
  (tnGroupMulEquivThompsonTCircle n hn).injective
theorem tnGroup_mulEquiv_thompsonTCircle_surjective (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    Function.Surjective (tnGroupMulEquivThompsonTCircle n hn) :=
  (tnGroupMulEquivThompsonTCircle n hn).surjective

private lemma orderOf_op_eq {G : Type*} [Group G] (g : G) : orderOf (op g) = orderOf g :=
  Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one (by rw [← MulOpposite.op_pow, pow_orderOf_eq_one,
      MulOpposite.op_one]))
    (orderOf_dvd_of_pow_eq_one (MulOpposite.op_injective (by
      rw [MulOpposite.op_pow, pow_orderOf_eq_one, MulOpposite.op_one])))

/-- Exact order of `cGen n k ∈ TnGroup n`: `(k + 1) * (n - 1) + 1`. -/
theorem orderOf_cGen (n : ℕ) (hn : 2 ≤ n) [NeZero n] (k : ℕ) :
    orderOf (cGen n k) = (k + 1) * (n - 1) + 1 := by
  have : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  rw [cGen_def, orderOf_op_eq, ThompsonGroupVn.orderOf_cGen, Fintype.card_fin]

/-- The element `cGen 2 0` (displayed formula `C(t) = t ± 1/2`) has order `2`. -/
theorem orderOf_c0 : orderOf (cGen 2 0) = 2 := by rw [orderOf_cGen 2 (by decide) 0]

/-- Relation `cGen 2 0 ^ 2 = 1` for the displayed formula `C(t) = t ± 1/2`. -/
theorem c0_sq_eq_one : cGen 2 0 ^ 2 = 1 := by
  calc cGen 2 0 ^ 2 = cGen 2 0 ^ orderOf (cGen 2 0) := by rw [orderOf_c0]
    _ = 1 := pow_orderOf_eq_one _

private lemma minBranch_finTwo : ArityTree.minBranch (Fin 2) = 0 :=
  le_antisymm (ArityTree.minBranch_le (0 : Fin 2)) (Fin.zero_le _)

private lemma maxBranch_finTwo : ArityTree.maxBranch (Fin 2) = 1 :=
  le_antisymm (Fin.le_last _) (ArityTree.le_maxBranch 1)

private lemma allRightTree_finTwo_one_leafAddr_zero :
    (ArityTree.allRightTree (Fin 2) 1).leafAddr
      ⟨0, (ArityTree.allRightTree (Fin 2) 1).numLeaves_pos⟩ = [0] := by
  rw [ArityTree.allRightTree_succ, ArityTree.allRightTree_zero]
  have h := ArityTree.leafAddr_node_zero (ι := Fin 2)
    (fun a ↦ if a = ArityTree.maxBranch (Fin 2) then .leaf else .leaf)
  rw [minBranch_finTwo] at h
  have hite : (if (0 : Fin 2) = ArityTree.maxBranch (Fin 2) then
      (ArityTree.leaf : ArityTree (Fin 2)) else .leaf) = .leaf := by split_ifs <;> rfl
  rwa [hite, ArityTree.leafAddr_leaf] at h

private lemma allRightTree_finTwo_one_leafAddr_one :
    (ArityTree.allRightTree (Fin 2) 1).leafAddr
      ⟨1, by rw [ArityTree.numLeaves_allRightTree]; decide⟩ = [1] := by
  have hN : (ArityTree.allRightTree (Fin 2) 1).numLeaves = 2 := by
    rw [ArityTree.numLeaves_allRightTree]; decide
  have hcast :
      (⟨1, by rw [hN]; decide⟩ : Fin (ArityTree.allRightTree (Fin 2) 1).numLeaves) =
      ⟨(ArityTree.allRightTree (Fin 2) 1).numLeaves - 1,
        Nat.sub_lt (ArityTree.allRightTree (Fin 2) 1).numLeaves_pos Nat.one_pos⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hcast, ArityTree.leafAddr_allRightTree_last, maxBranch_finTwo, List.replicate_one]

/-- Action of `cGen 2 0` on `UnitAddCircle = ℝ / ℤ`: rotation by `1 / 2`, matching
`C(t) = t + 1 / 2` on `[0, 1 / 2]` and `C(t) = t - 1 / 2` on `[1 / 2, 1]`. -/
theorem c0_circle_apply (z : UnitAddCircle) :
    ((tnGroupMulEquivThompsonTCircle 2 (by decide) (cGen 2 0) :
      ThompsonTCircle 2 (by decide)) : UnitAddCircle → UnitAddCircle) z =
      z + ((1 / 2 : ℝ) : UnitAddCircle) := by
  obtain ⟨x, rfl⟩ := ThompsonGroupVn.surjective_cantorToCircle (n := 2) (by decide) z
  have hc0_inv : (cGen 2 0).unop⁻¹ = ThompsonGroupVn.cGen (Fin 2) 0 := by
    have hsq : cGen 2 0 * cGen 2 0 = 1 := by simpa [sq] using c0_sq_eq_one
    have hinv : (cGen 2 0)⁻¹ = cGen 2 0 := inv_eq_of_mul_eq_one_left hsq
    have hunop : (cGen 2 0).unop⁻¹ = (cGen 2 0)⁻¹.unop := rfl
    rw [hunop, hinv, cGen_def, MulOpposite.unop_op]
  rw [coe_tnGroup_mulEquiv_thompsonTCircle, hc0_inv,
    ThompsonGroupVn.circleHomeomorph_cantorToCircle, ThompsonGroupVn.coe_cGen]
  let T := ArityTree.allRightTree (Fin 2) 1
  let σ := (ThompsonGroupVn.cyclicPerm T.numLeaves_pos)⁻¹
  have hN : T.numLeaves = 2 := by rw [ArityTree.numLeaves_allRightTree]; decide
  have hx : x = PiNat.prependWord (T.leafAddr (T.leafIdx x)) (T.leafTail x) :=
    (ArityTree.prependWord_leafAddr_leafTail T x).symm
  conv_lhs => rw [hx]
  rw [ThompsonGroupVn.treePerm_smul_prependWord]
  conv_rhs => rw [hx]
  simp only [ThompsonGroupVn.cantorToCircle_apply]
  rw [ThompsonGroupVn.cantorToUnitReal_prependWord (by decide),
    ThompsonGroupVn.cantorToUnitReal_prependWord (by decide)]
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, T.leafIdx x = ⟨k.1, by rw [hN]; exact k.2⟩ :=
    ⟨Fin.cast hN (T.leafIdx x), Fin.ext rfl⟩
  rw [hk]
  fin_cases k
  · have hσ0 : σ ⟨0, T.numLeaves_pos⟩ = ⟨1, by rw [hN]; decide⟩ :=
      Fin.ext (by rw [ThompsonGroupVn.cyclicPerm_inv_apply]; simp [hN])
    rw [hσ0, allRightTree_finTwo_one_leafAddr_zero, allRightTree_finTwo_one_leafAddr_one]
    simp only [ThompsonGroupVn.adicLower_cons, ThompsonGroupVn.adicLower_nil, List.length_singleton]
    norm_num; rw [← AddCircle.coe_add]; congr 1; ring
  · have hσ1 : σ ⟨1, by rw [hN]; decide⟩ = ⟨0, T.numLeaves_pos⟩ :=
      Fin.ext (by rw [ThompsonGroupVn.cyclicPerm_inv_apply]; simp [hN])
    rw [hσ1, allRightTree_finTwo_one_leafAddr_zero, allRightTree_finTwo_one_leafAddr_one]
    simp only [ThompsonGroupVn.adicLower_cons, ThompsonGroupVn.adicLower_nil, List.length_singleton]
    norm_num
    let u : ℝ := 1 / 2 * ThompsonGroupVn.cantorToUnitReal 2 (T.leafTail x)
    calc (u : UnitAddCircle) = (u : UnitAddCircle) + ((1 : ℝ) : UnitAddCircle) := by
          rw [AddCircle.coe_period, add_zero]
      _ = ((u + 1 : ℝ) : UnitAddCircle) := (AddCircle.coe_add (1 : ℝ) u 1).symm
      _ = (((1 / 2 + u) + 1 / 2 : ℝ) : UnitAddCircle) := by congr 1; ring
      _ = ((1 / 2 + u : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) :=
          AddCircle.coe_add (1 : ℝ) (1 / 2 + u) (1 / 2)

/-- The element `cGen 2 1` (matching Figure 6 and relation `C^3 = 1`) has order `3`. -/
theorem orderOf_c1 : orderOf (cGen 2 1) = 3 := by rw [orderOf_cGen 2 (by decide) 1]
/-- Relation `cGen 2 1 ^ 3 = 1` matching Figure 6 and relation `(2)` of the paper. -/
theorem c1_cube_eq_one : cGen 2 1 ^ 3 = 1 := by
  calc cGen 2 1 ^ 3 = cGen 2 1 ^ orderOf (cGen 2 1) := by rw [orderOf_c1]
    _ = 1 := pow_orderOf_eq_one _
end SubdivisionsAndPL

/-! ### §2.3 Caret-Replacement Embedding of $F_n$ into $F_2$ (Lemma 2.1) -/

section FnEmbedding

/-- The caret-replacement homomorphism `psiStar n hn : FnGroup n →* FnGroup 2` is injective. -/
theorem psiStar_injective (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    Function.Injective (psiStar n hn) := by
  have : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  intro a b hab
  obtain ⟨a, rfl⟩ := MulOpposite.op_surjective a
  obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
  rw [psiStar_op, psiStar_op] at hab
  have hinj := ThompsonGroupVn.caretEmbed_thompsonFn_injective (allRightBinaryTree n)
    (numLeaves_allRightBinaryTree n (by omega))
  exact congrArg op (hinj (MulOpposite.op_injective hab))

/-- **Lemma 2.1** (`lemma1`, `paper00.tex:441-444`): For every `n ≥ 2`, `FnGroup n` embeds into
`FnGroup 2`. -/
theorem lemma_2_1_fn_embed_f2 (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    ∃ ψ : FnGroup n →* FnGroup 2, Function.Injective ψ :=
  ⟨psiStar n hn, psiStar_injective n hn⟩

end FnEmbedding

/-! ### §3.1.1 Torsion Elements in $T_n$ (Theorem 3.1, Propositions 3.1.1 and 3.1.2) -/

section TorsionElements

private lemma isOfFinOrder_op_iff {G : Type*} [Group G] (g : G) :
    IsOfFinOrder (op g) ↔ IsOfFinOrder g := by
  simp only [isOfFinOrder_iff_pow_eq_one, ← MulOpposite.op_pow, ← MulOpposite.op_one,
    MulOpposite.op_injective.eq_iff]

/-- **Proposition 3.1.1** (`prop311`, `paper00.tex:505-508`, iff): Characterization of torsion in
`TnGroup n`. -/
theorem prop_3_1_1_iff (n : ℕ) (hn : 2 ≤ n) [NeZero n] (f : TnGroup n) :
    IsOfFinOrder f ↔
      ∃ (T : ArityTree (Fin n)) (σ : Equiv.Perm (Fin T.numLeaves))
        (hσ : ThompsonGroupV.IsCyclicEquiv (σ : Fin T.numLeaves ≃ Fin T.numLeaves)),
        f = op ⟨ThompsonGroupVn.treePerm T σ,
          ThompsonGroupVn.mem_thompsonTn_iff.mpr
            ⟨T, T, σ, hσ, (ThompsonGroupVn.treePerm_def T σ).symm⟩⟩ := by
  have : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  obtain ⟨g, rfl⟩ := MulOpposite.op_surjective f
  rw [isOfFinOrder_op_iff]
  have hiff := ThompsonGroupVn.isOfFinOrder_iff_exists_sameTreePair_of_mem_thompsonTn g.2
  constructor
  · intro hg
    have hcoe : IsOfFinOrder (g : ThompsonGroupVn (Fin n)) :=
      (ThompsonGroupVn.thompsonTn (Fin n)).subtype.isOfFinOrder hg
    obtain ⟨T, σ, hσ, htree⟩ := hiff.mp hcoe
    exact ⟨T, σ, hσ, congrArg op (Subtype.ext htree.symm)⟩
  · rintro ⟨T, σ, hσ, hop⟩
    have hmem : IsOfFinOrder (ThompsonGroupVn.treePerm T σ) :=
      ThompsonGroupVn.isOfFinOrder_treePerm T σ
    have hg_eq : g = ⟨ThompsonGroupVn.treePerm T σ,
        ThompsonGroupVn.mem_thompsonTn_iff.mpr
          ⟨T, T, σ, hσ, (ThompsonGroupVn.treePerm_def T σ).symm⟩⟩ :=
      MulOpposite.op_injective hop
    rw [hg_eq, isOfFinOrder_iff_pow_eq_one]
    obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hmem
    exact ⟨m, hm, Subtype.ext (by simpa using hpow)⟩

/-- **Proposition 3.1.1** (`prop311`, `paper00.tex:505-508`): Same-tree torsion representation in
`TnGroup n`. -/
theorem prop_3_1_1_torsion_rep_tn (n : ℕ) (hn : 2 ≤ n) [NeZero n] (f : TnGroup n)
    (hf : IsOfFinOrder f) :
    ∃ (T : ArityTree (Fin n)) (σ : Equiv.Perm (Fin T.numLeaves))
      (hσ : ThompsonGroupV.IsCyclicEquiv (σ : Fin T.numLeaves ≃ Fin T.numLeaves)),
      f = op ⟨ThompsonGroupVn.treePerm T σ,
        ThompsonGroupVn.mem_thompsonTn_iff.mpr
          ⟨T, T, σ, hσ, (ThompsonGroupVn.treePerm_def T σ).symm⟩⟩ :=
  (prop_3_1_1_iff n hn f).mp hf

/-- **Theorem 3.1** (`thm2`, `paper00.tex:495-499`): Same-tree representation of torsion in
`TnGroup 2`. -/
theorem theorem_3_1_torsion_rep_t2 (f : TnGroup 2) (hf : IsOfFinOrder f) :
    ∃ (T : ArityTree (Fin 2)) (σ : Equiv.Perm (Fin T.numLeaves))
      (hσ : ThompsonGroupV.IsCyclicEquiv (σ : Fin T.numLeaves ≃ Fin T.numLeaves)),
      f = op ⟨ThompsonGroupVn.treePerm T σ,
        ThompsonGroupVn.treePerm_mem_thompsonTn_iff.mpr hσ⟩ :=
  prop_3_1_1_torsion_rep_tn 2 (by decide) f hf

/-- **Theorem 3.1** (`thm2`, `paper00.tex:495-499`, iff): Characterization of torsion in
`TnGroup 2`. -/
theorem theorem_3_1_iff (f : TnGroup 2) :
    IsOfFinOrder f ↔
      ∃ (T : ArityTree (Fin 2)) (σ : Equiv.Perm (Fin T.numLeaves))
        (hσ : ThompsonGroupV.IsCyclicEquiv (σ : Fin T.numLeaves ≃ Fin T.numLeaves)),
        f = op ⟨ThompsonGroupVn.treePerm T σ,
          ThompsonGroupVn.treePerm_mem_thompsonTn_iff.mpr hσ⟩ :=
  prop_3_1_1_iff 2 (by decide) f

/-- Torsion-freeness of `FnGroup n` (`n ≥ 2`). -/
theorem fn_torsion_free (n : ℕ) (hn : 2 ≤ n) [NeZero n] (f : FnGroup n)
    (hf : IsOfFinOrder f) : f = 1 := by
  have : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  obtain ⟨g, rfl⟩ := MulOpposite.op_surjective f
  have hg : IsOfFinOrder g := (isOfFinOrder_op_iff g).mp hf
  have hcoe : IsOfFinOrder (g : ThompsonGroupVn (Fin n)) :=
    (ThompsonGroupVn.thompsonFn (Fin n)).subtype.isOfFinOrder hg
  exact congrArg op (Subtype.ext
    (ThompsonGroupVn.eq_one_of_mem_thompsonFn_of_isOfFinOrder g.2 hcoe))

/-- **Proposition 3.1.2** (`prop312`, `paper00.tex:580-582`): The order of any torsion element
`f : TnGroup n` (`n ≥ 2`) divides `l * (n - 1) + 1` for some `l : ℕ`. -/
theorem prop_3_1_2_torsion_order_dvd (n : ℕ) (hn : 2 ≤ n) [NeZero n] (f : TnGroup n)
    (hf : IsOfFinOrder f) : ∃ l : ℕ, orderOf f ∣ l * (n - 1) + 1 := by
  have : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  obtain ⟨g, rfl⟩ := MulOpposite.op_surjective f
  have hg : IsOfFinOrder g := (isOfFinOrder_op_iff g).mp hf
  obtain ⟨l, hl⟩ := ThompsonGroupVn.orderOf_dvd_numInternal_mul_sub_add_one hg
  rw [Fintype.card_fin] at hl; rw [orderOf_op_eq]; exact ⟨l, hl⟩
end TorsionElements
/-! ### §3.1.2 Presentation Relations, Generating Sets, and Pumping Lemma (Lemma 3.2) -/
section PresentationsAndPumping

/-- Infinite presentation relator of `FnGroup n` (`n ≥ 2`): for `i < j`,
`(xGen n i)⁻¹ * xGen n j * xGen n i = xGen n (j + (n - 1))`. -/
theorem fn_inf_relator (n : ℕ) (hn : 2 ≤ n) [NeZero n] {i j : ℕ} (hij : i < j) :
    (xGen n i)⁻¹ * xGen n j * xGen n i = xGen n (j + (n - 1)) := by
  have : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  simp only [xGen_eq_op]
  rw [← MulOpposite.op_inv, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← mul_assoc,
    ThompsonGroupVn.xGen_conj (Fin n) hij, Fintype.card_fin]

/-- Infinite presentation relator of `FnGroup 2`: for `i < j`,
`(xGen 2 i)⁻¹ * xGen 2 j * xGen 2 i = xGen 2 (j + 1)`. -/
theorem f2_inf_relator {i j : ℕ} (hij : i < j) :
    (xGen 2 i)⁻¹ * xGen 2 j * xGen 2 i = xGen 2 (j + 1) :=
  fn_inf_relator 2 (by decide) hij

/-- Iterated conjugation by `xGen n 0` in `FnGroup n` (`n ≥ 2`, `1 ≤ δ`). -/
theorem xGen_conj_pow (n : ℕ) (hn : 2 ≤ n) [NeZero n] {δ : ℕ} (hδ : 1 ≤ δ) (γ : ℕ) :
    ((xGen n 0) ^ γ)⁻¹ * xGen n δ * (xGen n 0) ^ γ = xGen n (δ + γ * (n - 1)) := by
  have : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  simp only [xGen_eq_op]
  rw [← MulOpposite.op_pow, ← MulOpposite.op_inv, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
    ← mul_assoc, ThompsonGroupVn.xGen_pow_nat_conj (Fin n) hδ γ, Fintype.card_fin]

/-- Recursive generator relation `x_i = x_0⁻¹ * x_{i - (n - 1)} * x_0` for `n ≤ i`. -/
theorem xGen_rec_rel (n : ℕ) (hn : 2 ≤ n) [NeZero n] {i : ℕ} (hi : n ≤ i) :
    (xGen n 0)⁻¹ * xGen n (i - (n - 1)) * xGen n 0 = xGen n i := by
  have hlt : 0 < i - (n - 1) := by omega
  have heq : i - (n - 1) + (n - 1) = i := by omega
  rw [fn_inf_relator n hn hlt, heq]

private lemma op_mem_closure_preimage_unop {G : Type*} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) (g : G) :
    op g ∈ Subgroup.closure (unop ⁻¹' S) := by
  have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem y hy => exact Subgroup.subset_closure hy
  | one => exact (Subgroup.closure _).one_mem
  | mul y z _ _ hy hz =>
    rw [MulOpposite.op_mul]
    exact (Subgroup.closure _).mul_mem hz hy
  | inv y _ hy =>
    rw [MulOpposite.op_inv]
    exact (Subgroup.closure _).inv_mem hy

private lemma closure_preimage_unop_eq_top {G : Type*} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) : Subgroup.closure (unop ⁻¹' S) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨g, rfl⟩ := MulOpposite.op_surjective x
  exact op_mem_closure_preimage_unop hS g

/-- The finite set `sigmaFn n` generates `FnGroup n` (`n ≥ 2`). -/
theorem sigmaFn_generates (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    Subgroup.closure (sigmaFn n) = ⊤ := by
  have : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  rw [sigmaFn_eq_preimage]
  exact closure_preimage_unop_eq_top (ThompsonGroupVn.closure_finiteGenSetFn_eq_top (Fin n))

/-- The infinite set `sigmaFnInf n` generates `FnGroup n` (`n ≥ 2`). -/
theorem sigmaFnInf_generates (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    Subgroup.closure (sigmaFnInf n) = ⊤ := by
  have : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  rw [sigmaFnInf_eq_preimage]
  exact closure_preimage_unop_eq_top (ThompsonGroupVn.closure_infGenSetFn_eq_top (Fin n))

/-- The finite set `sigmaTn n` generates `TnGroup n` (`n ≥ 2`). -/
theorem sigmaTn_generates (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    Subgroup.closure (sigmaTn n) = ⊤ := by
  have : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  rw [sigmaTn_eq_preimage]
  exact closure_preimage_unop_eq_top (ThompsonGroupVn.closure_finiteGenSetTn_eq_top (Fin n))

/-- The infinite set `sigmaTnInf n` generates `TnGroup n` (`n ≥ 2`). -/
theorem sigmaTnInf_generates (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    Subgroup.closure (sigmaTnInf n) = ⊤ := by
  have : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  rw [sigmaTnInf_eq_preimage]
  exact closure_preimage_unop_eq_top (ThompsonGroupVn.closure_infGenSetTn_eq_top (Fin n))

/-- Exact order of `cGen n (k - 1)` for `1 ≤ k` and `n ≥ 2`: `k * (n - 1) + 1`. -/
theorem orderOf_cGen_pred {n k : ℕ} (hn : 2 ≤ n) [NeZero n] (hk : 1 ≤ k) :
    orderOf (cGen n (k - 1)) = k * (n - 1) + 1 := by
  rw [orderOf_cGen n hn (k - 1), Nat.sub_add_cancel hk]

/-- **Lemma 3.2 counterexample at `ℓ = 0`** (`n = 2`, `k = 1`, `ℓ = 0` in `paper00.tex:691`):
`cGen 2 1 ^ 0 ≠ cGen 2 0 ^ 0 * fnInclTn 2 (xGen 2 1)`. -/
theorem lemma_3_2_counterexample_zero :
    cGen 2 1 ^ 0 ≠ cGen 2 0 ^ 0 * fnInclTn 2 (xGen 2 1) := by
  have : Nontrivial (Fin 2) := nontrivial_fin_of_two_le (by decide)
  simp only [pow_zero, one_mul, xGen_eq_op, fnInclTn_op]
  intro h
  exact ThompsonGroupVn.xGen_ne_one (Fin 2) 1
    (Subgroup.inclusion_injective _ (MulOpposite.op_injective h.symm))

/-- General counterexample at `ℓ = 0` for all `2 ≤ n` and `k : ℕ`:
`cGen n k ^ 0 ≠ cGen n (k - 1) ^ 0 * fnInclTn n (xGen n (k * (n - 1) - 0))`. -/
theorem lemma_3_2_counterexample_zero_forall {n k : ℕ} (hn : 2 ≤ n) [NeZero n] :
    cGen n k ^ 0 ≠ cGen n (k - 1) ^ 0 * fnInclTn n (xGen n (k * (n - 1) - 0)) := by
  have : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  simp only [pow_zero, one_mul, xGen_eq_op, fnInclTn_op]
  intro h
  exact ThompsonGroupVn.xGen_ne_one (Fin n) (k * (n - 1) - 0)
    (Subgroup.inclusion_injective _ (MulOpposite.op_injective h.symm))

/-- **Lemma 3.2 order counterexample**: `orderOf (cGen 2 (2 - 1)) ≠ (2 - 1) * (2 - 1) + 1`. -/
theorem lemma_3_2_counterexample_order :
    orderOf (cGen 2 (2 - 1)) ≠ (2 - 1) * (2 - 1) + 1 := by
  rw [orderOf_cGen_pred (by decide) (by decide)]
  decide

/-- General order formula and refutation of `(k - 1) * (n - 1) + 1` for `cGen n (k - 1)`. -/
theorem lemma_3_2_counterexample_order_forall {n k : ℕ} (hn : 2 ≤ n) [NeZero n] (hk : 1 ≤ k) :
    orderOf (cGen n (k - 1)) = k * (n - 1) + 1 ∧
      orderOf (cGen n (k - 1)) ≠ (k - 1) * (n - 1) + 1 := by
  have hord := orderOf_cGen_pred hn hk
  refine ⟨hord, ?_⟩
  rw [hord]
  have hn1 : 1 ≤ n - 1 := by omega
  have hmul : (k - 1) * (n - 1) + 1 ≤ k * (n - 1) := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel, Nat.succ_mul]
    omega
  omega

/-- **Repaired Lemma 3.2** (`lm1`, `paper00.tex:687-694`, positive power pumping relation): for
`n ≥ 2`, `1 ≤ k`, and `0 < ℓ < k * (n - 1) + 1 = orderOf (cGen n (k - 1))`. -/
theorem lemma_3_2_pumping_left {n k ℓ : ℕ} (hn : 2 ≤ n) [NeZero n] (hk : 1 ≤ k)
    (hℓ0 : 0 < ℓ) (hℓ : ℓ < k * (n - 1) + 1) :
    cGen n k ^ ℓ = cGen n (k - 1) ^ ℓ * fnInclTn n (xGen n (k * (n - 1) - ℓ)) := by
  have : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  have hp := ThompsonGroupVn.xGen_mul_cGen_pow (Fin n) hk hℓ0 (by simpa using hℓ)
  rw [Fintype.card_fin] at hp
  simp only [cGen_def, xGen_eq_op, fnInclTn_op]
  rw [← MulOpposite.op_pow, ← MulOpposite.op_pow, ← MulOpposite.op_mul, hp]

/-- **Repaired Lemma 3.2** (`lm1`, `paper00.tex:687-694`, inverse power pumping relation): for
`n ≥ 2`, `1 ≤ k`, and `0 < ℓ < k * (n - 1) + 1 = orderOf (cGen n (k - 1))`. -/
theorem lemma_3_2_pumping_right {n k ℓ : ℕ} (hn : 2 ≤ n) [NeZero n] (hk : 1 ≤ k)
    (hℓ0 : 0 < ℓ) (hℓ : ℓ < k * (n - 1) + 1) :
    (cGen n k)⁻¹ ^ ℓ =
      (fnInclTn n (xGen n (k * (n - 1) - ℓ)))⁻¹ * (cGen n (k - 1))⁻¹ ^ ℓ := by
  have : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  have hp := ThompsonGroupVn.cGen_pow_inv_eq (Fin n) hk hℓ0 (by simpa using hℓ)
  rw [Fintype.card_fin] at hp
  simp only [cGen_def, xGen_eq_op, fnInclTn_op]
  rw [← MulOpposite.op_inv, ← MulOpposite.op_inv, ← MulOpposite.op_inv,
    ← MulOpposite.op_pow, ← MulOpposite.op_pow, ← MulOpposite.op_mul,
    inv_pow, inv_pow, hp]

end PresentationsAndPumping

/-! ### §3.2 Embeddings and Non-Embeddings Between $T_n$ and $T_2$ (Theorems 3.3 and 3.4) -/

section TnEmbeddings

/-- The caret-replacement homomorphism `phiStar n hn : TnGroup n →* TnGroup 2` is injective. -/
theorem phiStar_injective (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    Function.Injective (phiStar n hn) := by
  have : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  intro a b hab
  obtain ⟨a, rfl⟩ := MulOpposite.op_surjective a
  obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
  rw [phiStar_op, phiStar_op] at hab
  have hinj := ThompsonGroupVn.caretEmbed_thompsonTn_injective (allRightBinaryTree n)
    (numLeaves_allRightBinaryTree n (by omega))
  exact congrArg op (hinj (MulOpposite.op_injective hab))

/-- **Theorem 3.3** (`thm3.7`, `paper00.tex:723-725`): For every `n ≥ 2`, `TnGroup n` embeds into
`TnGroup 2`. -/
theorem theorem_3_3_tn_embed_t2 (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    ∃ φ : TnGroup n →* TnGroup 2, Function.Injective φ :=
  ⟨phiStar n hn, phiStar_injective n hn⟩

/-- **Theorem 3.4** (`thm1`, `paper00.tex:762-765`): For `n ≥ 3`, `TnGroup 2` does not embed into
`TnGroup n`. -/
theorem theorem_3_4_no_embed_t2_tn (n : ℕ) (hn : 3 ≤ n) [NeZero n] :
    ¬ ∃ φ : TnGroup 2 →* TnGroup n, Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  let g : TnGroup 2 := cGen 2 (n - 3)
  have hg_ord : orderOf g = n - 1 := by
    dsimp [g]
    rw [orderOf_cGen 2 (by decide) (n - 3)]
    omega
  have hg_fin : IsOfFinOrder g :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n - 1, by omega, by rw [← hg_ord, pow_orderOf_eq_one]⟩
  obtain ⟨l, hl⟩ := prop_3_1_2_torsion_order_dvd n (by omega) (φ g) (φ.isOfFinOrder hg_fin)
  rw [orderOf_injective φ hφ g, hg_ord] at hl
  have hdvd1 : n - 1 ∣ 1 := (Nat.dvd_add_right (dvd_mul_left (n - 1) l)).mp hl
  have heq1 : n - 1 = 1 := Nat.eq_one_of_dvd_one hdvd1
  omega

/-- **Theorem 3.4** (`thm1`, `paper00.tex:762-765`, `ThompsonGroupV.thompsonT` form): For `n ≥ 3`,
there is no injective group homomorphism `(ThompsonGroupV.thompsonT)ᵐᵒᵖ →* TnGroup n`. -/
theorem theorem_3_4_no_embed_t_tn (n : ℕ) (hn : 3 ≤ n) [NeZero n] :
    ¬ ∃ φ : (ThompsonGroupV.thompsonT)ᵐᵒᵖ →* TnGroup n, Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  exact theorem_3_4_no_embed_t2_tn n hn
    ⟨φ.comp mulEquivThompsonT.toMonoidHom, hφ.comp mulEquivThompsonT.injective⟩

end TnEmbeddings

end Papers.arxiv_1803_00866
