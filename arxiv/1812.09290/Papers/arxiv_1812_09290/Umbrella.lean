module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Harry Buhrman, Debbie Leung,
   Teresa Piovesan, Florian Speelman, "Round elimination in exact communication complexity",
   arXiv:1812.09290, https://arxiv.org/abs/1812.09290, DOI:
   https://doi.org/10.4230/LIPIcs.TQC.2015.206. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_09290.BinaryEntropyBounds
public import Papers.arxiv_1812_09290.CoverFreeListLower
public import Papers.arxiv_1812_09290.Defs
public import Papers.arxiv_1812_09290.KrawtchoukAndEntropy
public import Papers.arxiv_1812_09290.ListProblemClassical
public import Papers.arxiv_1812_09290.ListProblemNonSignaling
public import Papers.arxiv_1812_09290.ListProblemQuantum
public import Papers.arxiv_1812_09290.LovaszTheta
public import Papers.arxiv_1812_09290.OrthogonalRankGK
public import Papers.arxiv_1812_09290.OrthogonalRankHardness
public import Papers.arxiv_1812_09290.PromiseEquality
public import Papers.arxiv_1812_09290.PromiseEqualityGroverCore
public import Papers.arxiv_1812_09290.QuantumDefs
public import Papers.arxiv_1812_09290.QuantumOneRound
public import Papers.arxiv_1812_09290.QuantumProtocols

/-!
# Round Elimination in Exact Communication Complexity (`arXiv:1812.09290`)

Root module re-exporting the complete Lean 4 formalization of Jop Briët, Harry Buhrman,
Debbie Leung, Teresa Piovesan, and Florian Speelman, *Round elimination in exact communication
complexity* (`arXiv:1812.09290`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, `native_decide`, or
custom/megatheorem axioms.

## Main results

* `Papers.arxiv_1812_09290.theorem_promise_general` (`thm:promise-general`): exponential
  separation between one-round (`≥ c n`) and two-round (`≤ C log₂ n`) exact quantum communication
  complexity for Hamming-distance promise equality problems.
* `Papers.arxiv_1812_09290.theorem_list_general` (`thm:list-general`): exponential separation
  between one-round and two-round/four-round exact classical communication complexity for the
  `k`-subset list problem.
* `Papers.arxiv_1812_09290.oneRoundQuantumCC_promiseEq` (`thm:1roundquantum`) &
  `Papers.arxiv_1812_09290.oneRoundQuantumCC_list` (`lem:list-1-quantum`): exact one-round
  quantum communication complexity equals `⌈log₂ ξ(G)⌉`.
* `Papers.arxiv_1812_09290.orthogonalRankLe_npHard` (`thm:orthrank`): NP-hardness of deciding
  `ξ(G) ≤ k` for every `k ≥ 3`.
* `Papers.arxiv_1812_09290.kremer_theorem` (`thm:kremer`) &
  `Papers.arxiv_1812_09290.quantumCC_list_lower_bound` (`lem:lb-quantum`): Yao–Kremer
  decomposition, Kremer's theorem, and multi-round interactive Holevo lower bound for LIST.
* `Papers.arxiv_1812_09290.rRoundQuantumCC_hammingDistGraph_lt_quarter`
  (`thm:exact-grover-general`) &
  `Papers.arxiv_1812_09290.oneRoundQuantumCC_hammingDistGraph_near_half`:
  distributed exact Grover protocols across all distance regimes.
* `Papers.arxiv_1812_09290.exists_twoRound_quantum_kListFamily` (`thm:simple2rnd`),
  `Papers.arxiv_1812_09290.exists_entangled_twoRound_kListFamily` (`lem:entang`), and
  `Papers.arxiv_1812_09290.oneRoundNSCC_list`: two-round quantum, entanglement-assisted, and
  one-round non-signaling list protocols.
* `Papers.arxiv_1812_09290.orthogonalRank_gkGraph_linear_lower` (`prop:lowxi`),
  `Papers.arxiv_1812_09290.orthogonalRank_gkGraph_le` (`prop:uppxi`), and
  `Papers.arxiv_1812_09290.schrijverTheta_compl_gkGraph_le` (`prop:thetaG_{k}`): bounds on the
  orthogonal rank and Schrijver theta number of the `K`-list graph `G_K`.
-/

public section

namespace Papers.arxiv_1812_09290

/-! ### Non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-degenerate witness that the hypotheses of `lovaszTheta_compl_of_vertex_edge_transitive`
are jointly satisfied by the 16-vertex, 6-regular Hamming-distance graph `H(4, 2)`. -/
theorem nonvacuity_hammingDistGraph_transitive :
    IsVertexTransitive (hammingDistGraph 4 2) ∧
    IsEdgeTransitive (hammingDistGraph 4 2) ∧
    ∃ u v : Fin 4 → Bool, (hammingDistGraph 4 2).Adj u v := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    let f : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
      { toFun := fun x i ↦ xor (x i) (xor (u i) (v i))
        invFun := fun x i ↦ xor (x i) (xor (u i) (v i))
        left_inv := fun x ↦ funext fun i ↦ by
          dsimp only; cases x i <;> cases u i <;> cases v i <;> rfl
        right_inv := fun x ↦ funext fun i ↦ by
          dsimp only; cases x i <;> cases u i <;> cases v i <;> rfl }
    have hiso : ∀ a b, hammingDist (f a) (f b) = hammingDist a b := fun a b ↦ by
      unfold hammingDist
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Equiv.coe_fn_mk]
      cases a i <;> cases b i <;> cases u i <;> cases v i <;> simp
    refine ⟨RelIso.mk f (by intro a b; simp [hammingDistGraph_adj, hiso, f.injective.ne_iff]),
      funext fun i ↦ by
        simp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk, f]
        cases u i <;> cases v i <;> rfl⟩
  · intro u₁ v₁ u₂ v₂ h₁ h₂
    let A := Finset.univ.filter fun i : Fin 4 ↦ u₁ i ≠ v₁ i
    let B := Finset.univ.filter fun i : Fin 4 ↦ u₂ i ≠ v₂ i
    have hcardAB : A.card = B.card := h₁.2.trans h₂.2.symm
    obtain ⟨e₁⟩ := Fintype.truncEquivOfCardEq (by simpa [Fintype.card_coe] using hcardAB :
      Fintype.card {i : Fin 4 // i ∈ A} = Fintype.card {i : Fin 4 // i ∈ B})
    obtain ⟨e₂⟩ := Fintype.truncEquivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
      simp only [Fintype.card_coe, hcardAB] :
      Fintype.card {i : Fin 4 // i ∉ A} = Fintype.card {i : Fin 4 // i ∉ B})
    let π : Fin 4 ≃ Fin 4 :=
      (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ B)))
    have hπ_mem : ∀ i : Fin 4, π i ∈ B ↔ i ∈ A := fun i ↦ by
      by_cases hi : i ∈ A
      · have : π i = (e₁ ⟨i, hi⟩).1 := by simp [π, Equiv.sumCompl_symm_apply_of_pos hi]
        rw [this]; simp [hi, (e₁ ⟨i, hi⟩).2]
      · have : π i = (e₂ ⟨i, hi⟩).1 := by simp [π, Equiv.sumCompl_symm_apply_of_neg hi]
        rw [this]; simp [hi, (e₂ ⟨i, hi⟩).2]
    let f : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
      { toFun := fun w j ↦ xor (xor (w (π.symm j)) (u₁ (π.symm j))) (u₂ j)
        invFun := fun z i ↦ xor (xor (z (π i)) (u₂ (π i))) (u₁ i)
        left_inv := fun w ↦ funext fun i ↦ by
          dsimp only; simp only [Equiv.symm_apply_apply]
          cases w i <;> cases u₁ i <;> cases u₂ (π i) <;> rfl
        right_inv := fun z ↦ funext fun j ↦ by
          dsimp only; simp only [Equiv.apply_symm_apply]
          cases z j <;> cases u₁ (π.symm j) <;> cases u₂ j <;> rfl }
    have hiso : ∀ a b, hammingDist (f a) (f b) = hammingDist a b := fun a b ↦ by
      unfold hammingDist
      refine Finset.card_bij (fun j _ ↦ π.symm j) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ π.symm.injective h) (fun i hi ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Equiv.coe_fn_mk] at hj ⊢
        intro h; apply hj; rw [h]
      · refine ⟨π i, ?_, π.symm_apply_apply i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Equiv.coe_fn_mk,
          Equiv.symm_apply_apply] at hi ⊢
        intro heq; apply hi
        cases ha : a i <;> cases hb : b i <;> cases hu : u₁ i <;> cases hu' : u₂ (π i) <;>
          simp [ha, hb, hu, hu'] at heq ⊢
    refine ⟨RelIso.mk f (by intro a b; simp [hammingDistGraph_adj, hiso, f.injective.ne_iff]),
      funext fun j ↦ by
        simp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk, f]
        cases u₁ (π.symm j) <;> cases u₂ j <;> rfl,
      funext fun j ↦ by
        simp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk, f]
        have hiff : j ∈ B ↔ π.symm j ∈ A := by
          have := hπ_mem (π.symm j); rwa [Equiv.apply_symm_apply] at this
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
        cases hv : v₁ (π.symm j) <;> cases hu : u₁ (π.symm j) <;>
          cases hu' : u₂ j <;> cases hv' : v₂ j <;> simp [hv, hu, hu', hv'] at hiff ⊢⟩
  · refine ⟨fun _ ↦ false, fun i ↦ decide (i.val < 2), ?_⟩
    rw [hammingDistGraph_adj]
    refine ⟨fun h ↦ by have := congrFun h 0; simp at this, ?_⟩
    decide

/-- Non-degenerate witness of an `r`-cover-free family with `r ≥ 2` and `F.card ≥ 3`. -/
theorem nonvacuity_coverFree_family :
    ∃ (r N : ℕ) (F : Finset (Finset (Fin N))),
      2 ≤ r ∧ 3 ≤ N ∧ F.card = N ∧ IsRCoverFree r F := by
  obtain ⟨r, N, F, hr, hN, hcard, hcf, _⟩ := coverFree_boundary_counterexample 1 one_pos
  exact ⟨r, N, F, hr, by omega, hcard, hcf⟩

/-- Non-degenerate witness of a valid exact two-round entanglement-assisted protocol on `n = 4`. -/
theorem nonvacuity_entangled_twoRound_kListFamily :
    ∃ P : EntangledTwoRoundProtocol (Fin 4 → Bool) (Finset (Fin 4 → Bool)) (Fin 4 → Bool),
      P.bobBits = 1 ∧ P.aliceBits = 4 ∧ P.SolvesExact (listDomain (kListFamily 4)) listFun := by
  have hclog : Nat.clog 2 4 = 2 := by decide
  simpa [hclog] using exists_entangled_twoRound_kListFamily (n := 4) (by norm_num) ⟨2, rfl⟩

/-- Non-degenerate witness of an exact one-round non-signaling protocol on `kSubsetListFamily 4 2`.
-/
theorem nonvacuity_oneRoundNSProtocol_list :
    ∃ P : OneRoundNSProtocol (Fin 4) (Finset (Fin 4)) (Fin 4),
      P.bits = 1 ∧ P.SolvesExact (listDomain (kSubsetListFamily 4 2)) listFun := by
  have hω : maxListCard (kSubsetListFamily 4 2) = 2 :=
    maxListCard_kSubsetListFamily (by norm_num : 2 ≤ 4)
  have hclog : Nat.clog 2 2 = 1 := by decide
  simpa [hω, hclog] using exists_oneRoundNSProtocol_list (kSubsetListFamily 4 2) (by omega)

/-- Non-degenerate witness of an `8`-dimensional complex orthonormal representation of `G_K` at
`n = 4`. -/
theorem nonvacuity_gkGraph_orthogonalRep :
    HasOrthogonalRep (gkGraph 4) 8 :=
  (hasOrthogonalRep_orthogonalRank (gkGraph 4)).mono
    (by simpa using orthogonalRank_gkGraph_le_two_pow_half (n := 4) ⟨2, rfl⟩ (by norm_num))

end Papers.arxiv_1812_09290
