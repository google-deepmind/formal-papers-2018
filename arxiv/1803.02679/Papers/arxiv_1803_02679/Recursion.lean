module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuanzhong Li, Zhisheng Liu, Bao Shou,
   "Inner Product in Highest-Weight Representation", arXiv:1803.02679 (v2, 2024-07-09),
   https://arxiv.org/abs/1803.02679. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1803_02679.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Weight-Diagram Recursion and Executable Inner-Product Algorithm

This module formalizes the recursive raising closure of weight-diagram path states and the
executable recursive Shapovalov inner-product algorithm of Section 3.2 in Chuanzhong Li, Zhisheng
Liu, and Bao Shou, *Inner Product in Highest-Weight Representation* (`arXiv:1803.02679v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1803_02679.lie_e_pathState_mem_span_weightPaths` and
  `Papers.arxiv_1803_02679.raiseWord_pathState_mem_span_weightPaths`: closure of the span of
  valid weight-diagram path states under raising operators `b.e i` and arbitrary raising words.
* `Papers.arxiv_1803_02679.algWeight`, `Papers.arxiv_1803_02679.algRaise`,
  `Papers.arxiv_1803_02679.algInner`: computable recursive algorithm evaluating shifted Cartan
  eigenvalues, single-step raising expansions, and Shapovalov path inner products purely from the
  Cartan matrix `A` and Dynkin labels `lam`.
* `Papers.arxiv_1803_02679.algRaiseComb`, `Papers.arxiv_1803_02679.algRaiseWordComb`,
  `Papers.arxiv_1803_02679.algInnerFast`: path-coalescing executable variant merging duplicate
  paths and dropping zero coefficients at each level.
* `Papers.arxiv_1803_02679.algRaise_sound`, `Papers.arxiv_1803_02679.algInner_sound`,
  `Papers.arxiv_1803_02679.algInnerFast_sound`,
  `Papers.arxiv_1803_02679.pathInner_cons_blockWord`,
  `Papers.arxiv_1803_02679.pathInner_cons_blockWord_cutoff`: exact soundness of the executable
  algorithm against `pathInner` and its segmented block-level recursion.

## Source correspondence

* Section 3.2, Theorem 4 (`L447--543`, Fig. 2): `lie_e_pathState_mem_genWeightSpace`,
  `lie_e_pathState_mem_span_weightPaths`, `raiseWord_pathState_mem_span_weightPaths`.
* Section 3.2, Algorithm 1 (`L550--556`): `algWeight`, `algRaise`, `algInner`, `algRaiseComb`,
  `algRaiseWordComb`, `algInnerFast`, `algRaise_sound`, `algInner_sound`, `algInnerFast_sound`,
  `pathInner_cons_blockWord`, `pathInner_cons_blockWord_cutoff`, `algInner_cons_blockWord`.
-/

public section

open LieAlgebra LieModule Module TauCeti

namespace Papers.arxiv_1803_02679

universe u v w

/-! ### 1. Raising closure of weight-diagram path states -/

section RaisingClosure

variable {ι : Type w} [Fintype ι]
  {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- Raising a path state by `b.e i` lands in the generalized weight space of
`pathWeight b lam p + b.baseSupp i`. -/
theorem lie_e_pathState_mem_genWeightSpace (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (p : List ι) (i : ι) :
    ⁅b.e i, pathState b lam p⁆ ∈
      genWeightSpace (irreducibleQuotient b.base lam)
        ((pathWeight b lam p + b.baseSupp i : Dual K H) : H → K) :=
  weightSpace_le_genWeightSpace _ _ <|
    (mem_weightSpace _ _).mpr fun x ↦ by
      simpa [LieSubalgebra.coe_bracket_of_module] using
        lie_cartan_e_of_weight b (lie_cartan_pathState b lam p) i x

/-- If a path state has nonzero Shapovalov self-pairing, its weight space is nontrivial. -/
theorem genWeightSpace_ne_bot_of_pathInner_ne_zero (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    {p : List ι} (hne : pathInner b lam p p ≠ 0) :
    genWeightSpace (irreducibleQuotient b.base lam)
      ((pathWeight b lam p : Dual K H) : H → K) ≠ ⊥ := by
  intro hbot
  have hmem := pathState_mem_genWeightSpace b lam p
  rw [hbot] at hmem
  exact hne (pathInner_eq_zero_of_pathState_eq_zero_left b lam hmem p)

/-- The action of any simple raising operator `b.e i` reduces a state corresponding to a valid
path `p` in the weight diagram of `L(lam)` to a `K`-linear combination of states corresponding to
valid weight-diagram paths `q` of length `p.length - 1` and weight
`pathWeight b lam p + b.baseSupp i`. -/
theorem lie_e_pathState_mem_span_weightPaths (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (p : List ι) (i : ι) (hp : IsWeightPath b lam p) :
    ⁅b.e i, pathState b lam p⁆ ∈
      Submodule.span K { v : irreducibleQuotient b.base lam |
        ∃ q : List ι, q.length + 1 = p.length ∧
          IsWeightPath b lam q ∧
          pathWeight b lam q = pathWeight b lam p + b.baseSupp i ∧
          v = pathState b lam q } := by
  induction p with
  | nil =>
    rw [pathState_nil, lie_e_hwVec]
    exact Submodule.zero_mem _
  | cons j p' ih =>
    let S : Submodule K (irreducibleQuotient b.base lam) :=
      Submodule.span K { v | ∃ q : List ι, q.length + 1 = (j :: p').length ∧
        IsWeightPath b lam q ∧
        pathWeight b lam q = pathWeight b lam (j :: p') + b.baseSupp i ∧
        v = pathState b lam q }
    change ⁅b.e i, pathState b lam (j :: p')⁆ ∈ S
    by_cases hbot :
        genWeightSpace (irreducibleQuotient b.base lam)
          ((pathWeight b lam (j :: p') + b.baseSupp i : Dual K H) : H → K) = ⊥
    · have hzero : ⁅b.e i, pathState b lam (j :: p')⁆ = 0 := by
        have hmem := lie_e_pathState_mem_genWeightSpace b lam (j :: p') i
        rw [hbot] at hmem
        exact hmem
      rw [hzero]
      exact S.zero_mem
    · have hp' : IsWeightPath b lam p' := ((isWeightPath_cons_iff b lam j p').mp hp).2
      have hih := ih hp'
      have hf_mem : ∀ w ∈ Submodule.span K { v : irreducibleQuotient b.base lam |
            ∃ r : List ι, r.length + 1 = p'.length ∧
              IsWeightPath b lam r ∧
              pathWeight b lam r = pathWeight b lam p' + b.baseSupp i ∧
              v = pathState b lam r },
          ⁅b.f j, w⁆ ∈ S := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨r, hlen, hpath, hwt, rfl⟩ := hv
          have hwt_jr : pathWeight b lam (j :: r) =
              pathWeight b lam (j :: p') + b.baseSupp i := by
            rw [pathWeight_cons, pathWeight_cons, hwt]
            abel
          have hpath_jr : IsWeightPath b lam (j :: r) := by
            rw [isWeightPath_cons_iff]
            refine ⟨?_, hpath⟩
            rw [hwt_jr]
            exact hbot
          exact Submodule.subset_span
            ⟨j :: r, by simp [hlen], hpath_jr, hwt_jr, (pathState_cons b lam j r).symm⟩
        | zero => simp
        | add u v _ _ hu hv =>
          rw [lie_add]
          exact S.add_mem hu hv
        | smul c u _ hu =>
          rw [lie_smul]
          exact S.smul_mem c hu
      have hterm2 : ⁅b.f j, ⁅b.e i, pathState b lam p'⁆⁆ ∈ S := hf_mem _ hih
      by_cases hij : i = j
      · subst hij
        rw [pathState_cons, lie_e_f_eq_lie_h_add]
        refine S.add_mem ?_ hterm2
        have hh : ⁅b.h i, pathState b lam p'⁆ =
            pathWeight b lam p' (b.h' i) • pathState b lam p' :=
          lie_cartan_pathState b lam p' (b.h' i)
        rw [hh]
        refine S.smul_mem _ (Submodule.subset_span ⟨p', rfl, hp', ?_, rfl⟩)
        rw [pathWeight_cons]
        abel
      · rw [pathState_cons, lie_e_f_comm_of_ne b hij]
        exact hterm2

/-- Applying an arbitrary raising word `r` to a valid weight-diagram path state `pathState b lam p`
lands in the span of valid weight-diagram path states of length `p.length - r.length` and weight
`pathWeight b lam p + ∑_{i ∈ r} α_i`. -/
theorem raiseWord_pathState_mem_span_weightPaths (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (r p : List ι) (hp : IsWeightPath b lam p) :
    raiseWord b r (pathState b lam p) ∈
      Submodule.span K { v : irreducibleQuotient b.base lam |
        ∃ q : List ι, q.length + r.length = p.length ∧
          IsWeightPath b lam q ∧
          pathWeight b lam q = pathWeight b lam p + (r.map b.baseSupp).sum ∧
          v = pathState b lam q } := by
  induction r with
  | nil =>
    rw [raiseWord_nil]
    exact Submodule.subset_span ⟨p, by simp, hp, by simp, rfl⟩
  | cons i rs ih =>
    rw [raiseWord_cons]
    refine Submodule.span_induction (p := fun w _ ↦ ⁅b.e i, w⁆ ∈ Submodule.span K
      { v : irreducibleQuotient b.base lam |
        ∃ q : List ι, q.length + (i :: rs).length = p.length ∧
          IsWeightPath b lam q ∧
          pathWeight b lam q = pathWeight b lam p + ((i :: rs).map b.baseSupp).sum ∧
          v = pathState b lam q }) ?_ ?_ ?_ ?_ ih
    · rintro _ ⟨q', hlen, hpath, hwt, rfl⟩
      refine Submodule.span_mono ?_ (lie_e_pathState_mem_span_weightPaths b lam q' i hpath)
      rintro _ ⟨q, hlen', hpath', hwt', rfl⟩
      refine ⟨q, by simp only [List.length_cons]; omega, hpath', ?_, rfl⟩
      rw [hwt', hwt, List.map_cons, List.sum_cons]
      abel
    · rw [lie_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [lie_add]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu; rw [lie_smul]; exact Submodule.smul_mem _ c hu

end RaisingClosure

/-! ### 2. Executable recursive algorithm -/

section Algorithm

variable {ι : Type w} {K : Type u} [Ring K]

/-- Computable shifted Cartan eigenvalue `(Λ - ∑_{j ∈ p} α_j)(h_i)` evaluated directly from the
Cartan matrix `A` and Dynkin labels `lam : ι → K`. -/
@[expose] def algWeight (A : Matrix ι ι ℤ) (lam : ι → K) (p : List ι) (i : ι) : K :=
  lam i - (p.map fun j ↦ (A j i : K)).sum

@[simp] theorem algWeight_nil (A : Matrix ι ι ℤ) (lam : ι → K) (i : ι) :
    algWeight A lam [] i = lam i := by
  simp [algWeight]

@[simp] theorem algWeight_cons (A : Matrix ι ι ℤ) (lam : ι → K) (j : ι) (js : List ι) (i : ι) :
    algWeight A lam (j :: js) i = algWeight A lam js i - (A j i : K) := by
  simp only [algWeight, List.map_cons, List.sum_cons, sub_add_eq_sub_sub, sub_right_comm]

/-- Computable single-step raising recursion returning a formal `K`-linear combination of lowering
paths `(c, r)` representing `E_a^+ |v_q⟩ = ∑ (c, r), c • |v_r⟩`. -/
@[expose] def algRaise [DecidableEq ι] (A : Matrix ι ι ℤ) (lam : ι → K) (a : ι) :
    List ι → List (K × List ι)
  | [] => []
  | j :: js =>
      (if a = j then [(algWeight A lam js a, js)] else []) ++
      (algRaise A lam a js).map fun (c, r) ↦ (c, j :: r)

@[simp] theorem algRaise_nil [DecidableEq ι] (A : Matrix ι ι ℤ) (lam : ι → K) (a : ι) :
    algRaise A lam a [] = [] := by
  simp [algRaise]

@[simp] theorem algRaise_cons [DecidableEq ι] (A : Matrix ι ι ℤ) (lam : ι → K) (a j : ι)
    (js : List ι) :
    algRaise A lam a (j :: js) =
      (if a = j then [(algWeight A lam js a, js)] else []) ++
      (algRaise A lam a js).map fun (c, r) ↦ (c, j :: r) := by
  simp [algRaise]

/-- Computable recursive Shapovalov inner product evaluating `⟨v_p | v_q⟩` from the Cartan matrix
`A` and Dynkin labels `lam` by peeling raising operators off `p` and applying `algRaise` to `q`. -/
@[expose] def algInner [DecidableEq ι] (A : Matrix ι ι ℤ) (lam : ι → K) :
    List ι → List ι → K
  | [], [] => 1
  | [], _ :: _ => 0
  | i :: ps, q =>
      ((algRaise A lam i q).map fun (c, r) ↦ c * algInner A lam ps r).sum

@[simp] theorem algInner_nil_nil [DecidableEq ι] (A : Matrix ι ι ℤ) (lam : ι → K) :
    algInner A lam [] [] = 1 := by
  simp [algInner]

@[simp] theorem algInner_nil_cons [DecidableEq ι] (A : Matrix ι ι ℤ) (lam : ι → K)
    (j : ι) (js : List ι) :
    algInner A lam [] (j :: js) = 0 := by
  simp [algInner]

@[simp] theorem algInner_cons [DecidableEq ι] (A : Matrix ι ι ℤ) (lam : ι → K)
    (i : ι) (ps q : List ι) :
    algInner A lam (i :: ps) q =
      ((algRaise A lam i q).map fun (c, r) ↦ c * algInner A lam ps r).sum := by
  simp [algInner]

/-- Insert `(c, r)` into a formal `K`-linear combination of paths, merging duplicate paths and
dropping terms whose combined coefficient is `0`. -/
@[expose] def insertTerm [DecidableEq ι] [DecidableEq K] (c : K) (r : List ι) :
    List (K × List ι) → List (K × List ι)
  | [] => if c = 0 then [] else [(c, r)]
  | (c', r') :: rest =>
      if r = r' then
        let c'' := c + c'
        if c'' = 0 then rest else (c'', r') :: rest
      else (c', r') :: insertTerm c r rest

/-- Apply `algRaise A lam a` to a formal linear combination of paths, coalescing identical paths
and pruning zero coefficients. -/
@[expose] def algRaiseComb [DecidableEq ι] [DecidableEq K] (A : Matrix ι ι ℤ) (lam : ι → K)
    (a : ι) (terms : List (K × List ι)) : List (K × List ι) :=
  terms.foldr (fun (c, q) acc ↦
    (algRaise A lam a q).foldr (fun (c', r) acc' ↦
      insertTerm (c * c') r acc') acc) []

/-- Iterate `algRaiseComb` along a list of raising operators `p`. -/
@[expose] def algRaiseWordComb [DecidableEq ι] [DecidableEq K] (A : Matrix ι ι ℤ) (lam : ι → K) :
    List ι → List (K × List ι) → List (K × List ι)
  | [], terms => terms
  | i :: ps, terms => algRaiseWordComb A lam ps (algRaiseComb A lam i terms)

/-- Coalescing computable Shapovalov inner product: algebraically identical to `algInner`,
merging duplicate paths and dropping zero terms at every level for fast evaluation on longer
paths. -/
@[expose] def algInnerFast [DecidableEq ι] [DecidableEq K] (A : Matrix ι ι ℤ) (lam : ι → K)
    (p q : List ι) : K :=
  ((algRaiseWordComb A lam p [(1, q)]).map fun (c, r) ↦ if r = [] then c else 0).sum

end Algorithm

section AlgorithmSoundness

variable {ι : Type w} [Fintype ι]
  {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] in
/-- `algWeight` agrees with `pathWeight` evaluated on the Cartan generator `b.h' i`. -/
theorem algWeight_eq_pathWeight (b : LieAlgebra.Basis ι H) (lam : Dual K H) (p : List ι)
    (i : ι) :
    algWeight b.A (fun k ↦ lam (b.h' k)) p i = pathWeight b lam p (b.h' i) := by
  rw [algWeight, pathWeight_apply_h']

private lemma lie_f_list_sum (b : LieAlgebra.Basis ι H) (lam : Dual K H) (j : ι)
    (ts : List (K × List ι)) :
    ⁅b.f j, (ts.map fun (c, r) ↦ c • pathState b lam r).sum⁆ =
      (ts.map fun (c, r) ↦ c • pathState b lam (j :: r)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rcases t with ⟨c, r⟩
    simp only [List.map_cons, List.sum_cons, lie_add, lie_smul, ih, pathState_cons]

/-- The formal linear combination produced by `algRaise` evaluates in `L(lam)` to
`⁅b.e a, pathState b lam q⁆`. -/
theorem algRaise_sound [DecidableEq ι] (b : LieAlgebra.Basis ι H) (lam : Dual K H) (a : ι)
    (q : List ι) :
    ⁅b.e a, pathState b lam q⁆ =
      ((algRaise b.A (fun k ↦ lam (b.h' k)) a q).map fun (c, r) ↦ c • pathState b lam r).sum := by
  induction q with
  | nil => simp
  | cons j js ih =>
    simp only [algRaise_cons, List.map_append, List.sum_append, List.map_map]
    have hmap :
        ((algRaise b.A (fun k ↦ lam (b.h' k)) a js).map
          ((fun (x : K × List ι) ↦ x.1 • pathState b lam x.2) ∘
            fun (x : K × List ι) ↦ (x.1, j :: x.2))).sum =
        ⁅b.f j, ⁅b.e a, pathState b lam js⁆⁆ := by
      rw [ih, lie_f_list_sum]
      rfl
    rw [hmap]
    by_cases haj : a = j
    · subst haj
      simp only [↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        algWeight_eq_pathWeight, pathState_cons, lie_e_f_eq_lie_h_add]
      exact congrArg (· + _) (lie_cartan_pathState b lam js (b.h' a))
    · simp only [haj, ↓reduceIte, List.map_nil, List.sum_nil, zero_add, pathState_cons,
        lie_e_f_comm_of_ne b haj]

private lemma shapovalov_list_sum_right (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (p : List ι) (ts : List (K × List ι)) :
    LieAlgebra.Basis.irreducibleShapovalovForm b lam (pathState b lam p)
        (ts.map fun (c, r) ↦ c • pathState b lam r).sum =
      (ts.map fun (c, r) ↦ c * pathInner b lam p r).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rcases t with ⟨c, r⟩
    simp only [List.map_cons, List.sum_cons, map_add, map_smul, smul_eq_mul, ih, ← pathInner_def]

/-- The computable recursive algorithm `algInner` computes the exact Shapovalov inner product
`pathInner b lam p q` on `L(lam)`. -/
theorem algInner_sound [DecidableEq ι] (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (p q : List ι) :
    pathInner b lam p q = algInner b.A (fun k ↦ lam (b.h' k)) p q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp
    | cons j js =>
      rw [algInner_nil_cons]
      exact pathInner_eq_zero_of_length_ne b lam (by simp)
  | cons i ps ih =>
    rw [pathInner_cons_left, algRaise_sound, shapovalov_list_sum_right, algInner_cons]
    congr 1
    refine List.map_congr_left fun t _ ↦ ?_
    rcases t with ⟨c, r⟩
    dsimp only
    rw [ih r]

/-- Peeling a single raising operator `b.e i` off `i :: ps` against `blockWord i blocks tail`
expands `pathInner` into the segmented sum over `blocks`. -/
theorem pathInner_cons_blockWord (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (i : ι) (ps : List ι) (blocks : List (List ι × ℕ)) (hblocks : ∀ blk ∈ blocks, i ∉ blk.1)
    (tail : List ι) (htail : i ∉ tail) :
    pathInner b lam (i :: ps) (blockWord i blocks tail) =
      ∑ k : Fin blocks.length,
        let n_k := blocks[k.1].2
        let tail_k := blockWord i (blocks.drop (k.1 + 1)) tail
        let lam_k := pathWeight b lam tail_k (b.h' i)
        ((n_k : K) * (lam_k - ((n_k : K) - 1))) *
          pathInner b lam ps (blockWord i (decBlock blocks k.1) tail) := by
  rw [pathInner_cons_left, pathState_def b lam (blockWord i blocks tail),
    lie_e_blockWord b (lie_cartan_hwVec b lam) (lie_e_hwVec b lam i) blocks hblocks tail htail,
    map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← pathState_def, ← pathInner_def]

/-- Truncated segmented recursion for `pathInner` when `b.e i` annihilates the suffix state
`pathState b lam (blockWord i suffixBlocks tail)`. -/
theorem pathInner_cons_blockWord_cutoff (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (i : ι) (ps : List ι) (prefixBlocks suffixBlocks : List (List ι × ℕ))
    (hpref : ∀ blk ∈ prefixBlocks, i ∉ blk.1) (tail : List ι)
    (hcut : ⁅b.e i, pathState b lam (blockWord i suffixBlocks tail)⁆ = 0) :
    pathInner b lam (i :: ps) (blockWord i (prefixBlocks ++ suffixBlocks) tail) =
      ∑ k : Fin prefixBlocks.length,
        let n_k := prefixBlocks[k.1].2
        let tail_k := blockWord i (prefixBlocks.drop (k.1 + 1) ++ suffixBlocks) tail
        let lam_k := pathWeight b lam tail_k (b.h' i)
        ((n_k : K) * (lam_k - ((n_k : K) - 1))) *
          pathInner b lam ps (blockWord i (decBlock prefixBlocks k.1 ++ suffixBlocks) tail) := by
  rw [pathState_def] at hcut
  rw [pathInner_cons_left, pathState_def b lam (blockWord i (prefixBlocks ++ suffixBlocks) tail),
    lie_e_blockWord_cutoff b (lie_cartan_hwVec b lam) i prefixBlocks suffixBlocks hpref tail hcut,
    map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← pathState_def, ← pathInner_def]

omit [Fintype ι] in
/-- Executable segmented recursion identity for `algInner`. -/
theorem algInner_cons_blockWord [Finite ι] [DecidableEq ι] (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) (i : ι) (ps : List ι) (blocks : List (List ι × ℕ))
    (hblocks : ∀ blk ∈ blocks, i ∉ blk.1) (tail : List ι) (htail : i ∉ tail) :
    algInner b.A (fun a ↦ lam (b.h' a)) (i :: ps) (blockWord i blocks tail) =
      ∑ k : Fin blocks.length,
        let n_k := blocks[k.1].2
        let tail_k := blockWord i (blocks.drop (k.1 + 1)) tail
        let lam_k := algWeight b.A (fun a ↦ lam (b.h' a)) tail_k i
        ((n_k : K) * (lam_k - ((n_k : K) - 1))) *
          algInner b.A (fun a ↦ lam (b.h' a)) ps (blockWord i (decBlock blocks k.1) tail) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← algInner_sound, pathInner_cons_blockWord b lam i ps blocks hblocks tail htail]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [algWeight_eq_pathWeight, ← algInner_sound]

omit [H.IsCartanSubalgebra] in
private noncomputable def evalPathComb (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (terms : List (K × List ι)) : irreducibleQuotient b.base lam :=
  (terms.map fun (c, r) ↦ c • pathState b lam r).sum

omit [H.IsCartanSubalgebra] in
private lemma evalPathComb_insertTerm [DecidableEq ι] [DecidableEq K] (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) (c : K) (r : List ι) (terms : List (K × List ι)) :
    evalPathComb b lam (insertTerm c r terms) =
      c • pathState b lam r + evalPathComb b lam terms := by
  induction terms with
  | nil =>
    unfold insertTerm evalPathComb
    split_ifs with hc
    · simp [hc]
    · simp
  | cons t rest ih =>
    rcases t with ⟨c', r'⟩
    unfold insertTerm
    by_cases hrr' : r = r'
    · subst hrr'
      simp only [↓reduceIte]
      split_ifs with hsum
      · simp only [evalPathComb, List.map_cons, List.sum_cons, ← add_assoc, ← add_smul, hsum,
          zero_smul, zero_add]
      · simp only [evalPathComb, List.map_cons, List.sum_cons, ← add_assoc, ← add_smul]
    · simp only [hrr', ↓reduceIte, evalPathComb, List.map_cons, List.sum_cons]
      have ih' : (List.map (fun x ↦ x.1 • pathState b lam x.2) (insertTerm c r rest)).sum =
          c • pathState b lam r +
            (List.map (fun x ↦ x.1 • pathState b lam x.2) rest).sum := ih
      rw [ih', add_left_comm]

omit [H.IsCartanSubalgebra] in
private lemma evalPathComb_foldr_insertTerm [DecidableEq ι] [DecidableEq K]
    (b : LieAlgebra.Basis ι H) (lam : Dual K H) (c : K) (rs acc : List (K × List ι)) :
    evalPathComb b lam
        (rs.foldr (fun (c', r) acc' ↦ insertTerm (c * c') r acc') acc) =
      c • evalPathComb b lam rs + evalPathComb b lam acc := by
  induction rs with
  | nil => simp [evalPathComb]
  | cons t rs ih =>
    rcases t with ⟨c', r⟩
    rw [List.foldr_cons, evalPathComb_insertTerm, ih]
    simp only [evalPathComb, List.map_cons, List.sum_cons, smul_add, mul_smul, add_assoc]

private lemma evalPathComb_algRaiseComb [DecidableEq ι] [DecidableEq K] (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) (a : ι) (terms : List (K × List ι)) :
    evalPathComb b lam (algRaiseComb b.A (fun k ↦ lam (b.h' k)) a terms) =
      ⁅b.e a, evalPathComb b lam terms⁆ := by
  induction terms with
  | nil => simp [algRaiseComb, evalPathComb]
  | cons t rest ih =>
    rcases t with ⟨c, q⟩
    change evalPathComb b lam
        ((algRaise b.A (fun k ↦ lam (b.h' k)) a q).foldr
          (fun (c', r) acc' ↦ insertTerm (c * c') r acc')
          (algRaiseComb b.A (fun k ↦ lam (b.h' k)) a rest)) =
      ⁅b.e a, evalPathComb b lam ((c, q) :: rest)⁆
    rw [evalPathComb_foldr_insertTerm, ih]
    have hq : evalPathComb b lam (algRaise b.A (fun k ↦ lam (b.h' k)) a q) =
        ⁅b.e a, pathState b lam q⁆ := (algRaise_sound b lam a q).symm
    rw [hq]
    simp only [evalPathComb, List.map_cons, List.sum_cons, lie_add, lie_smul]

private lemma evalPathComb_algRaiseWordComb [DecidableEq ι] [DecidableEq K]
    (b : LieAlgebra.Basis ι H) (lam : Dual K H) (p : List ι) (terms : List (K × List ι)) :
    evalPathComb b lam (algRaiseWordComb b.A (fun k ↦ lam (b.h' k)) p terms) =
      raiseWord b p.reverse (evalPathComb b lam terms) := by
  induction p generalizing terms with
  | nil => simp [algRaiseWordComb]
  | cons i ps ih =>
    rw [algRaiseWordComb, ih, evalPathComb_algRaiseComb, List.reverse_cons, raiseWord_append,
      raiseWord_cons, raiseWord_nil]

/-- The path-coalescing executable algorithm `algInnerFast` computes the exact Shapovalov inner
product `pathInner b lam p q`. -/
theorem algInnerFast_sound [DecidableEq ι] [DecidableEq K] (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) (p q : List ι) :
    pathInner b lam p q = algInnerFast b.A (fun k ↦ lam (b.h' k)) p q := by
  rw [pathInner_eq_raiseWord_reverse]
  have hstart : pathState b lam q = evalPathComb b lam [(1, q)] := by
    simp [evalPathComb]
  rw [hstart, ← evalPathComb_algRaiseWordComb, ← pathState_nil, evalPathComb,
    shapovalov_list_sum_right, algInnerFast]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  rcases t with ⟨c, r⟩
  cases r with
  | nil => simp
  | cons j js =>
    have h0 : pathInner b lam [] (j :: js) = 0 :=
      pathInner_eq_zero_of_length_ne b lam (by simp)
    simp [h0]

omit [Fintype ι] in
/-- `algInnerFast` agrees with `algInner` on every Chevalley--Serre basis Cartan matrix and
weight. -/
theorem algInnerFast_eq_algInner [Finite ι] [DecidableEq ι] [DecidableEq K]
    (b : LieAlgebra.Basis ι H) (lam : Dual K H) (p q : List ι) :
    algInnerFast b.A (fun k ↦ lam (b.h' k)) p q = algInner b.A (fun k ↦ lam (b.h' k)) p q := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← algInnerFast_sound b lam p q, algInner_sound b lam p q]

end AlgorithmSoundness

end Papers.arxiv_1803_02679
