module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu-Li Zhao, Rong-Xia Hao, "The $g$-good
   neighbour diagnosability of hierarchical cubic networks", arXiv:1812.00004 (v1),
   https://arxiv.org/abs/1812.00004v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import Papers.arxiv_1812_00004.DiagnosisModels
public import Papers.arxiv_1812_00004.HCNGraph

/-!
# Subcube Rigidity, Cluster Subcube Neighborhoods, and Indistinguishable Fault Witnesses

This module formalizes subcube rigidity in binary hypercubes $Q_n$, canonical $g$-dimensional
coordinate subcubes in hierarchical cubic networks $\mathrm{HCN}_n$, exact neighborhood sizes and
good-neighbor fault properties of cluster $g$-subcubes, the indistinguishable $g$-good-neighbor
faulty pair $(N_{\mathrm{HCN}_n}(X), N_{\mathrm{HCN}_n}[X])$, and the cardinality bound ensuring
nonemptiness of the fault-free complement $(F_1 \cup F_2)^c$ for Shu-Li Zhao and Rong-Xia Hao,
*"The $g$-good neighbour diagnosability of hierarchical cubic networks"* (`arXiv:1812.00004v1`), in
standard Lean axioms:

1. **Subcube rigidity in $Q_n$**: every induced subgraph of `SimpleGraph.hypercubeGraph n`
   isomorphic to `SimpleGraph.hypercubeGraph g` is a $g$-dimensional coordinate subcube fixing all
   coordinates outside a cardinality-$g$ index set (`exists_freeFinset_of_iso_hypercubeGraph`).
2. **Canonical $g$-subcubes in $\mathrm{HCN}_n$**: `hcnCanonicalSubcubeFinset`, cluster inclusion
   `hcnCanonicalSubcubeFinset_subset_cluster`, cardinality `card_hcnCanonicalSubcubeFinset`, and
   induced-subgraph isomorphism `hcnCanonicalSubcubeIso` onto $Q_g$ for $g \le n$.
3. **Neighborhood cardinalities, good-neighbor fault sets, and indistinguishable witness pairs**:
   exact external and closed neighborhood counts `card_externalNeighborFinset_of_iso_hypercubeGraph`
   and `ncard_externalNeighborSet_of_iso_hypercubeGraph` ($2^g(n + 1 - g)$), $g$-good-neighbor
   fault-set properties for $N_{\mathrm{HCN}_n}[X]$ and $N_{\mathrm{HCN}_n}(X)$, the complement
   minimum-degree bound `minDegree_compl_finsetClosedNeighborFinset_of_iso_hypercubeGraph`, and the
   indistinguishable witness pair `exists_indistinguishable_goodNeighborFaultSets_hcnGraph`.
4. **Cardinality monotonicity and nonempty fault-free complement**: the upper bound
   $2^g(n + 2 - g) \le 3 \cdot 2^{n - 1}$ (`two_pow_mul_add_two_sub_le`) and nonemptiness of
   $(F_1 \cup F_2)^c$ (`compl_union_nonempty_of_ncard_le_hcnGraph`).

## Main declarations

* `Papers.arxiv_1812_00004.exists_freeFinset_of_iso_hypercubeGraph`.
* `Papers.arxiv_1812_00004.hcnCanonicalSubcubeFinset`,
  `Papers.arxiv_1812_00004.hcnCanonicalSubcubeFinset_subset_cluster`,
  `Papers.arxiv_1812_00004.hcnCanonicalSubcubeIso`,
  `Papers.arxiv_1812_00004.card_hcnCanonicalSubcubeFinset`.
* `Papers.arxiv_1812_00004.card_externalNeighborFinset_of_iso_hypercubeGraph`,
  `Papers.arxiv_1812_00004.ncard_externalNeighborSet_of_iso_hypercubeGraph`,
  `Papers.arxiv_1812_00004.card_finsetClosedNeighborFinset_of_iso_hypercubeGraph`,
  `Papers.arxiv_1812_00004.ncard_setClosedNeighborSet_of_iso_hypercubeGraph`,
  `Papers.arxiv_1812_00004.isGoodNeighborFaultSet_setClosedNeighborSet_of_iso_hypercubeGraph`,
  `Papers.arxiv_1812_00004.minDegree_compl_finsetClosedNeighborFinset_of_iso_hypercubeGraph`,
  `Papers.arxiv_1812_00004.isGoodNeighborFaultSet_externalNeighborSet_of_iso_hypercubeGraph`,
  `Papers.arxiv_1812_00004.exists_indistinguishable_goodNeighborFaultSets_hcnGraph`.
* `Papers.arxiv_1812_00004.two_pow_mul_add_two_sub_le`,
  `Papers.arxiv_1812_00004.compl_union_nonempty_of_ncard_le_hcnGraph`,
  `Papers.arxiv_1812_00004.hcnSubcubeNeighborhood_three_two_witness`.

## Source correspondence

* Section 3, Lemma 6 (, `diagnosability.tex`, lines 185–187):
  `card_externalNeighborFinset_of_iso_hypercubeGraph`,
  `ncard_externalNeighborSet_of_iso_hypercubeGraph`,
  `isGoodNeighborFaultSet_setClosedNeighborSet_of_iso_hypercubeGraph`,
  `minDegree_compl_finsetClosedNeighborFinset_of_iso_hypercubeGraph`,
  `isGoodNeighborFaultSet_externalNeighborSet_of_iso_hypercubeGraph`.
* Section 3, Theorem 1 (, lines 219–236) & Section 4, Theorem 4 (,
  lines 315–332) shared upper-bound construction:
  `hcnCanonicalSubcubeFinset`, `hcnCanonicalSubcubeIso`,
  `exists_indistinguishable_goodNeighborFaultSets_hcnGraph`.
* Section 3, Theorem 2 (, lines 246–276) & Section 4, Fact 1 (`diagnosability.tex`,
  line 342): `two_pow_mul_add_two_sub_le`, `compl_union_nonempty_of_ncard_le_hcnGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1812_00004

/-! ### 1. Subcube rigidity in $Q_n$ -/

/-- Standard weight-`1` basis bitstring in `Fin g → Bool` with `true` only at coordinate `r`. -/
private def basisBitVec (g : ℕ) (r : Fin g) : Fin g → Bool :=
  Function.update (fun _ ↦ false) r true

private lemma basisBitVec_injective (g : ℕ) : Function.Injective (basisBitVec g) := by
  intro r₁ r₂ h
  by_contra hne
  have hval := congrFun h r₁
  simp [basisBitVec, Function.update_of_ne hne] at hval

private lemma adj_zero_basisBitVec (g : ℕ) (r : Fin g) :
    (SimpleGraph.hypercubeGraph g).Adj (fun _ ↦ false) (basisBitVec g r) :=
  SimpleGraph.adj_hypercubeGraph_update (fun _ ↦ false) r (by decide)

/-- Coordinate embedding `(Fin g → Bool) → (Fin n → Bool)` anchored at `y₀` along an injective
coordinate map `π : Fin g → Fin n`. -/
private def subcubeEmbed {n g : ℕ} (y₀ : Fin n → Bool) (π : Fin g → Fin n)
    (a : Fin g → Bool) : Fin n → Bool :=
  fun j ↦ if ∃ r : Fin g, π r = j ∧ a r = true then !y₀ j else y₀ j

private lemma subcubeEmbed_apply_pi {n g : ℕ} (y₀ : Fin n → Bool) {π : Fin g → Fin n}
    (hπ : Function.Injective π) (a : Fin g → Bool) (r : Fin g) :
    subcubeEmbed y₀ π a (π r) = if a r = true then !y₀ (π r) else y₀ (π r) := by
  have hex : (∃ s : Fin g, π s = π r ∧ a s = true) ↔ a r = true :=
    ⟨fun ⟨s, hs, ha⟩ ↦ hπ hs ▸ ha, fun ha ↦ ⟨r, rfl, ha⟩⟩
  simp [subcubeEmbed, hex]

private lemma subcubeEmbed_apply_of_forall_ne {n g : ℕ} (y₀ : Fin n → Bool) (π : Fin g → Fin n)
    (a : Fin g → Bool) {j : Fin n} (hj : ∀ r : Fin g, π r ≠ j) :
    subcubeEmbed y₀ π a j = y₀ j := by
  have hex : ¬ ∃ r : Fin g, π r = j ∧ a r = true := fun ⟨r, hr, _⟩ ↦ hj r hr
  simp [subcubeEmbed, hex]

private lemma subcubeEmbed_zero {n g : ℕ} (y₀ : Fin n → Bool) (π : Fin g → Fin n) :
    subcubeEmbed y₀ π (fun _ ↦ false) = y₀ := by
  ext j
  simp [subcubeEmbed]

private lemma subcubeEmbed_update_not {n g : ℕ} (y₀ : Fin n → Bool) {π : Fin g → Fin n}
    (hπ : Function.Injective π) (a : Fin g → Bool) (r : Fin g) :
    subcubeEmbed y₀ π (Function.update a r (!a r)) =
      Function.update (subcubeEmbed y₀ π a) (π r) (!(subcubeEmbed y₀ π a (π r))) := by
  ext j
  by_cases hj : j = π r
  · subst hj
    rw [subcubeEmbed_apply_pi y₀ hπ, Function.update_self, subcubeEmbed_apply_pi y₀ hπ,
      Function.update_self]
    cases a r <;> cases y₀ (π r) <;> rfl
  · rw [Function.update_of_ne hj]
    have hex : (∃ s : Fin g, π s = j ∧ Function.update a r (!a r) s = true) ↔
        (∃ s : Fin g, π s = j ∧ a s = true) := by
      refine exists_congr fun s ↦ and_congr_right fun hs ↦ ?_
      have hsr : s ≠ r := fun h ↦ hj (hs.symm.trans (congrArg π h))
      rw [Function.update_of_ne hsr]
    simp [subcubeEmbed, hex]

private lemma subcubeEmbed_basisBitVec {n g : ℕ} (y₀ : Fin n → Bool) {π : Fin g → Fin n}
    (hπ : Function.Injective π) (r : Fin g) :
    subcubeEmbed y₀ π (basisBitVec g r) = Function.update y₀ (π r) (!y₀ (π r)) := by
  have hbasis : basisBitVec g r = Function.update (fun _ ↦ false) r (!(false : Bool)) := rfl
  rw [hbasis, subcubeEmbed_update_not y₀ hπ (fun _ ↦ false) r, subcubeEmbed_zero]

private lemma subcubeEmbed_injective {n g : ℕ} (y₀ : Fin n → Bool) {π : Fin g → Fin n}
    (hπ : Function.Injective π) : Function.Injective (subcubeEmbed y₀ π) := by
  intro a₁ a₂ h
  ext r
  have hr := congrFun h (π r)
  rw [subcubeEmbed_apply_pi y₀ hπ, subcubeEmbed_apply_pi y₀ hπ] at hr
  cases h₁ : a₁ r <;> cases h₂ : a₂ r <;> cases hy : y₀ (π r) <;> simp_all

private lemma subcubeEmbed_adj {n g : ℕ} (y₀ : Fin n → Bool) {π : Fin g → Fin n}
    (hπ : Function.Injective π) {a b : Fin g → Bool}
    (hadj : (SimpleGraph.hypercubeGraph g).Adj a b) :
    (SimpleGraph.hypercubeGraph n).Adj (subcubeEmbed y₀ π a) (subcubeEmbed y₀ π b) := by
  obtain ⟨r, rfl⟩ := SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hadj
  rw [subcubeEmbed_update_not y₀ hπ a r]
  exact SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨π r, rfl⟩

/-- Hamming weight of a Boolean bitstring `a : Fin g → Bool`. -/
private def bitWeight {g : ℕ} (a : Fin g → Bool) : ℕ :=
  (Finset.univ.filter fun r ↦ a r = true).card

private lemma bitWeight_update_false_lt {g : ℕ} {a : Fin g → Bool} {r : Fin g}
    (hr : a r = true) :
    bitWeight (Function.update a r false) < bitWeight a := by
  have herase : (Finset.univ.filter fun s ↦ Function.update a r false s = true) =
      (Finset.univ.filter fun s ↦ a s = true).erase r := by
    ext s
    by_cases hsr : s = r <;> simp_all
  have hmem : r ∈ Finset.univ.filter fun s ↦ a s = true := by simp [hr]
  rw [bitWeight, bitWeight, herase]
  exact Finset.card_erase_lt_of_mem hmem

/-- **Subcube rigidity in $Q_n$.** Every induced subgraph of `SimpleGraph.hypercubeGraph n`
isomorphic to `SimpleGraph.hypercubeGraph g` is a `g`-dimensional coordinate subcube fixing all
coordinates outside a finset `S : Finset (Fin n)` of cardinality `g`. -/
theorem exists_freeFinset_of_iso_hypercubeGraph {n g : ℕ} {Y : Set (Fin n → Bool)}
    (e : (SimpleGraph.hypercubeGraph n).induce Y ≃g SimpleGraph.hypercubeGraph g) :
    ∃ (y₀ : Fin n → Bool) (S : Finset (Fin n)),
      y₀ ∈ Y ∧ S.card = g ∧ Y = {y : Fin n → Bool | ∀ j ∉ S, y j = y₀ j} := by
  let f : SimpleGraph.hypercubeGraph g ≃g (SimpleGraph.hypercubeGraph n).induce Y := e.symm
  let z₀ : Fin g → Bool := fun _ ↦ false
  let y₀ : Fin n → Bool := (f z₀).1
  have hy₀ : y₀ ∈ Y := (f z₀).2
  have hex_pi : ∀ r : Fin g,
      ∃ j : Fin n, (f (basisBitVec g r)).1 = Function.update y₀ j (!y₀ j) := by
    intro r
    have hadj_g : (SimpleGraph.hypercubeGraph g).Adj z₀ (basisBitVec g r) :=
      adj_zero_basisBitVec g r
    have hadj_n : (SimpleGraph.hypercubeGraph n).Adj y₀ (f (basisBitVec g r)).1 :=
      f.map_adj_iff.mpr hadj_g
    exact SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hadj_n
  choose π hπ using hex_pi
  have hπ_inj : Function.Injective π := by
    intro r₁ r₂ hEq
    have hval : (f (basisBitVec g r₁)).1 = (f (basisBitVec g r₂)).1 := by
      rw [hπ r₁, hπ r₂, hEq]
    exact basisBitVec_injective g (f.injective (Subtype.ext hval))
  have hf_eq : ∀ (w : ℕ) (a : Fin g → Bool),
      bitWeight a = w → (f a).1 = subcubeEmbed y₀ π a := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro a hw
      rcases w with _ | _ | k
      · have ha : a = z₀ := by
          ext r
          have hemp : (Finset.univ.filter fun s ↦ a s = true) = ∅ :=
            Finset.card_eq_zero.mp hw
          have hnot : r ∉ Finset.univ.filter fun s ↦ a s = true := by simp [hemp]
          cases hr : a r <;> simp_all [z₀]
        rw [ha, subcubeEmbed_zero]
      · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hw
        have ha : a = basisBitVec g r := by
          ext s
          have hmem : s ∈ Finset.univ.filter (fun t ↦ a t = true) ↔ s = r := by
            rw [hr, Finset.mem_singleton]
          by_cases hsr : s = r
          · subst hsr
            have htrue : a s = true := (Finset.mem_filter.mp (hmem.mpr rfl)).2
            simp [basisBitVec, htrue]
          · have hfalse : a s ≠ true := fun ht ↦ hsr (hmem.mp (by simp [ht]))
            cases ht : a s <;> simp_all [basisBitVec]
        rw [ha, hπ r, subcubeEmbed_basisBitVec y₀ hπ_inj r]
      · have hcard : 1 < (Finset.univ.filter fun r ↦ a r = true).card := by
          change 1 < bitWeight a
          omega
        obtain ⟨r₁, r₂, hr₁_mem, hr₂_mem, hr₁₂⟩ := Finset.one_lt_card_iff.mp hcard
        have hr₁ : a r₁ = true := (Finset.mem_filter.mp hr₁_mem).2
        have hr₂ : a r₂ = true := (Finset.mem_filter.mp hr₂_mem).2
        let b₁ : Fin g → Bool := Function.update a r₁ false
        let b₂ : Fin g → Bool := Function.update a r₂ false
        let c : Fin g → Bool := Function.update b₁ r₂ false
        have hb₁_wt : bitWeight b₁ < k + 2 := hw ▸ bitWeight_update_false_lt hr₁
        have hb₂_wt : bitWeight b₂ < k + 2 := hw ▸ bitWeight_update_false_lt hr₂
        have hb₁_r₂ : b₁ r₂ = true := by simp [b₁, Function.update_of_ne hr₁₂.symm, hr₂]
        have hc_wt : bitWeight c < k + 2 := (bitWeight_update_false_lt hb₁_r₂).trans hb₁_wt
        have hfb₁ : (f b₁).1 = subcubeEmbed y₀ π b₁ := ih (bitWeight b₁) hb₁_wt b₁ rfl
        have hfb₂ : (f b₂).1 = subcubeEmbed y₀ π b₂ := ih (bitWeight b₂) hb₂_wt b₂ rfl
        have hfc : (f c).1 = subcubeEmbed y₀ π c := ih (bitWeight c) hc_wt c rfl
        have hadj_b₁a : (SimpleGraph.hypercubeGraph g).Adj b₁ a := by
          refine SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨r₁, ?_⟩
          ext s
          by_cases hs : s = r₁ <;> simp_all [b₁]
        have hadj_b₂a : (SimpleGraph.hypercubeGraph g).Adj b₂ a := by
          refine SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨r₂, ?_⟩
          ext s
          by_cases hs : s = r₂ <;> simp_all [b₂]
        have hadj_b₁c : (SimpleGraph.hypercubeGraph g).Adj b₁ c := by
          refine SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨r₂, ?_⟩
          simp [c, hb₁_r₂]
        have hadj_b₂c : (SimpleGraph.hypercubeGraph g).Adj b₂ c := by
          refine SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨r₁, ?_⟩
          ext s
          by_cases hs₁ : s = r₁
          · subst hs₁
            simp [c, b₁, b₂, Function.update_of_ne hr₁₂, hr₁]
          · by_cases hs₂ : s = r₂
            · subst hs₂
              simp [c, b₂, Function.update_of_ne hs₁]
            · simp [c, b₁, b₂, Function.update_of_ne hs₁, Function.update_of_ne hs₂]
        have hb₁₂_ne : b₁ ≠ b₂ := by
          intro hEq
          have hval := congrFun hEq r₁
          simp [b₁, b₂, Function.update_of_ne hr₁₂, hr₁] at hval
        have hac_ne : a ≠ c := by
          intro hEq
          have hval := congrFun hEq r₁
          simp [c, b₁, Function.update_of_ne hr₁₂, hr₁] at hval
        let φb₁ := subcubeEmbed y₀ π b₁
        let φb₂ := subcubeEmbed y₀ π b₂
        let φa := subcubeEmbed y₀ π a
        let φc := subcubeEmbed y₀ π c
        have hφb₁₂_ne : φb₁ ≠ φb₂ :=
          fun hEq ↦ hb₁₂_ne (subcubeEmbed_injective y₀ hπ_inj hEq)
        have hφca_ne : φc ≠ φa :=
          fun hEq ↦ hac_ne (subcubeEmbed_injective y₀ hπ_inj hEq.symm)
        have hfa_mem : (f a).1 ∈ (SimpleGraph.hypercubeGraph n).commonNeighbors φb₁ φb₂ := by
          rw [SimpleGraph.mem_commonNeighbors]
          dsimp only [φb₁, φb₂]
          rw [← hfb₁, ← hfb₂]
          exact ⟨f.map_adj_iff.mpr hadj_b₁a, f.map_adj_iff.mpr hadj_b₂a⟩
        have hφc_mem : φc ∈ (SimpleGraph.hypercubeGraph n).commonNeighbors φb₁ φb₂ :=
          ⟨subcubeEmbed_adj y₀ hπ_inj hadj_b₁c, subcubeEmbed_adj y₀ hπ_inj hadj_b₂c⟩
        have hφa_mem : φa ∈ (SimpleGraph.hypercubeGraph n).commonNeighbors φb₁ φb₂ :=
          ⟨subcubeEmbed_adj y₀ hπ_inj hadj_b₁a, subcubeEmbed_adj y₀ hπ_inj hadj_b₂a⟩
        have hncard_cn :
            ((SimpleGraph.hypercubeGraph n).commonNeighbors φb₁ φb₂).ncard = 2 :=
          ncard_commonNeighbors_hypercubeGraph_eq_two hφb₁₂_ne ⟨φc, hφc_mem⟩
        have hpair_sub :
            ({φc, φa} : Set (Fin n → Bool)) ⊆
              (SimpleGraph.hypercubeGraph n).commonNeighbors φb₁ φb₂ := by
          rintro z (rfl | rfl)
          · exact hφc_mem
          · exact hφa_mem
        have hpair_eq :
            ({φc, φa} : Set (Fin n → Bool)) =
              (SimpleGraph.hypercubeGraph n).commonNeighbors φb₁ φb₂ :=
          Set.eq_of_subset_of_ncard_le hpair_sub
            (by rw [hncard_cn, Set.ncard_pair hφca_ne]) (Set.toFinite _)
        have hfa_pair : (f a).1 = φc ∨ (f a).1 = φa := by
          simpa [← hpair_eq] using hfa_mem
        have hfa_ne_φc : (f a).1 ≠ φc := by
          dsimp only [φc]
          rw [← hfc]
          exact fun hEq ↦ hac_ne (f.injective (Subtype.ext hEq))
        exact hfa_pair.resolve_left hfa_ne_φc
  let S : Finset (Fin n) := Finset.univ.image π
  have hScard : S.card = g := by
    rw [Finset.card_image_of_injective _ hπ_inj, Finset.card_univ, Fintype.card_fin]
  refine ⟨y₀, S, hy₀, hScard, ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hy j hjS
    let a : Fin g → Bool := f.symm ⟨y, hy⟩
    have hya : y = subcubeEmbed y₀ π a := by
      have hfa : (f a).1 = y := congrArg Subtype.val (f.apply_symm_apply ⟨y, hy⟩)
      exact hfa.symm.trans (hf_eq (bitWeight a) a rfl)
    rw [hya]
    exact subcubeEmbed_apply_of_forall_ne y₀ π a fun r hr ↦
      hjS (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
  · intro hy
    have hbool : ∀ b₁ b₂ : Bool, (if bne b₁ b₂ = true then !b₂ else b₂) = b₁ := by
      intro b₁ b₂
      cases b₁ <;> cases b₂ <;> rfl
    let a : Fin g → Bool := fun r ↦ bne (y (π r)) (y₀ (π r))
    have hya : subcubeEmbed y₀ π a = y := by
      ext j
      by_cases hjS : j ∈ S
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hjS
        rw [subcubeEmbed_apply_pi y₀ hπ_inj a r]
        exact hbool (y (π r)) (y₀ (π r))
      · rw [subcubeEmbed_apply_of_forall_ne y₀ π a
          (fun r hr ↦ hjS (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩))]
        exact (hy j hjS).symm
    rw [← hya, ← hf_eq (bitWeight a) a rfl]
    exact (f a).2

/-! ### 2. Canonical $g$-subcubes in $\mathrm{HCN}_n$ -/

private lemma card_finset_eq_card_coe_set {α : Type*} (s : Finset α) :
    s.card = Fintype.card (s : Set α) := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe.symm)

/-- The canonical `g`-dimensional subcube finset inside cluster `x` of `hcnGraph n`, consisting of
all vertices `(x, y)` whose second coordinate vanishes at every index `j` with `g ≤ j.val`. -/
def hcnCanonicalSubcubeFinset (n g : ℕ) (x : Fin n → Bool) :
    Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  Finset.univ.filter fun u ↦ u.1 = x ∧ ∀ j : Fin n, g ≤ j.val → u.2 j = false

/-- Definitional unfolding of `hcnCanonicalSubcubeFinset`. -/
theorem hcnCanonicalSubcubeFinset_def (n g : ℕ) (x : Fin n → Bool) :
    hcnCanonicalSubcubeFinset n g x =
      Finset.univ.filter fun u ↦ u.1 = x ∧ ∀ j : Fin n, g ≤ j.val → u.2 j = false := by
  rfl

/-- Membership characterization for `hcnCanonicalSubcubeFinset`. -/
@[simp, grind =]
theorem mem_hcnCanonicalSubcubeFinset {n g : ℕ} {x : Fin n → Bool}
    {u : (Fin n → Bool) × (Fin n → Bool)} :
    u ∈ hcnCanonicalSubcubeFinset n g x ↔
      u.1 = x ∧ ∀ j : Fin n, g ≤ j.val → u.2 j = false := by
  simp [hcnCanonicalSubcubeFinset_def]

/-- Every canonical subcube finset `hcnCanonicalSubcubeFinset n g x` is contained in its ambient
cluster finset `hcnClusterFinset n x`. -/
theorem hcnCanonicalSubcubeFinset_subset_cluster {n g : ℕ} {x : Fin n → Bool} :
    hcnCanonicalSubcubeFinset n g x ⊆ hcnClusterFinset n x := by
  intro u hu
  exact mem_hcnClusterFinset.mpr (mem_hcnCanonicalSubcubeFinset.mp hu).1

/-- For `g ≤ n`, the subgraph of `hcnGraph n` induced by `hcnCanonicalSubcubeFinset n g x` is
canonically isomorphic to `SimpleGraph.hypercubeGraph g` via restriction to the first `g`
coordinates of the second component. -/
def hcnCanonicalSubcubeIso {n g : ℕ} (hg : g ≤ n) (x : Fin n → Bool) :
    (hcnGraph n).induce (hcnCanonicalSubcubeFinset n g x : Set _) ≃g
      SimpleGraph.hypercubeGraph g where
  toFun u i := u.1.2 (Fin.castLE hg i)
  invFun a :=
    ⟨(x, fun j ↦ if hj : j.val < g then a ⟨j.val, hj⟩ else false), by
      refine Finset.mem_coe.mpr (mem_hcnCanonicalSubcubeFinset.mpr ⟨rfl, fun j hj ↦ ?_⟩)
      exact dite_eq_right_iff.mpr fun hlt ↦ (Nat.not_lt.mpr hj hlt).elim⟩
  left_inv := by
    rintro ⟨⟨x', y⟩, hu⟩
    obtain ⟨hx', hy⟩ := mem_hcnCanonicalSubcubeFinset.mp (Finset.mem_coe.mp hu)
    dsimp only at hx' hy
    refine Subtype.ext (Prod.ext hx'.symm ?_)
    ext j
    by_cases hj : j.val < g
    · simp [hj]
    · simp only [hj, ↓reduceDIte]
      exact (hy j (Nat.le_of_not_lt hj)).symm
  right_inv a := by
    ext i
    simp [i.isLt]
  map_rel_iff' := by
    intro u v
    obtain ⟨hu₁, hu₂⟩ := mem_hcnCanonicalSubcubeFinset.mp (Finset.mem_coe.mp u.2)
    obtain ⟨hv₁, hv₂⟩ := mem_hcnCanonicalSubcubeFinset.mp (Finset.mem_coe.mp v.2)
    change (SimpleGraph.hypercubeGraph g).Adj
        (fun i ↦ u.1.2 (Fin.castLE hg i)) (fun i ↦ v.1.2 (Fin.castLE hg i)) ↔
      (hcnGraph n).Adj u.1 v.1
    rw [hcnGraph_adj_iff_of_fst_eq (hu₁.trans hv₁.symm), SimpleGraph.hypercubeGraph_adj,
      SimpleGraph.hypercubeGraph_adj]
    constructor
    · rintro ⟨i, hne, heq⟩
      refine ⟨Fin.castLE hg i, hne, fun j hj ↦ ?_⟩
      by_cases hjg : j.val < g
      · have hij : (⟨j.val, hjg⟩ : Fin g) ≠ i := by
          intro h
          have hval : j.val = i.val := congrArg Fin.val h
          exact hj (Fin.ext hval)
        exact heq ⟨j.val, hjg⟩ hij
      · have hle : g ≤ j.val := Nat.le_of_not_lt hjg
        rw [hu₂ j hle, hv₂ j hle]
    · rintro ⟨j₀, hne, heq⟩
      have hj₀ : j₀.val < g := by
        by_contra hnot
        have hle : g ≤ j₀.val := Nat.le_of_not_lt hnot
        exact hne ((hu₂ j₀ hle).trans (hv₂ j₀ hle).symm)
      refine ⟨⟨j₀.val, hj₀⟩, hne, fun i hi ↦ ?_⟩
      refine heq (Fin.castLE hg i) fun hEq ↦ hi ?_
      have hval : i.val = j₀.val := congrArg Fin.val hEq
      exact Fin.ext hval

/-- Evaluation of `hcnCanonicalSubcubeIso` on a canonical subcube vertex. -/
@[grind =]
theorem hcnCanonicalSubcubeIso_apply {n g : ℕ} (hg : g ≤ n) (x : Fin n → Bool)
    (u : (hcnCanonicalSubcubeFinset n g x : Set ((Fin n → Bool) × (Fin n → Bool)))) (i : Fin g) :
    hcnCanonicalSubcubeIso hg x u i = u.1.2 (Fin.castLE hg i) := by
  rfl

/-- Evaluation of `(hcnCanonicalSubcubeIso hg x).symm` on `a : Fin g → Bool`. -/
@[grind =]
theorem hcnCanonicalSubcubeIso_symm_apply {n g : ℕ} (hg : g ≤ n) (x : Fin n → Bool)
    (a : Fin g → Bool) :
    ((hcnCanonicalSubcubeIso hg x).symm a).1 =
      (x, fun j : Fin n ↦ if hj : j.val < g then a ⟨j.val, hj⟩ else false) := by
  rfl

/-- For `g ≤ n`, the canonical subcube finset `hcnCanonicalSubcubeFinset n g x` has cardinality
`2 ^ g`. -/
@[simp]
theorem card_hcnCanonicalSubcubeFinset {n g : ℕ} (hg : g ≤ n) (x : Fin n → Bool) :
    (hcnCanonicalSubcubeFinset n g x).card = 2 ^ g := by
  rw [card_finset_eq_card_coe_set, Fintype.card_congr (hcnCanonicalSubcubeIso hg x).toEquiv]
  simp

/-! ### 3. Cardinality inequality $2^g(n + 2 - g) \le 3 \cdot 2^{n - 1}$ and complement helper -/

/-- Monotonicity bound `2 ^ g * (n + 2 - g) ≤ 3 * 2 ^ (n - 1)` for `1 ≤ g` and `g ≤ n - 1`. -/
theorem two_pow_mul_add_two_sub_le {n g : ℕ} (hg₁ : 1 ≤ g) (hg₂ : g ≤ n - 1) :
    2 ^ g * (n + 2 - g) ≤ 3 * 2 ^ (n - 1) := by
  have hn : 2 ≤ n := by omega
  suffices ∀ k g, 1 ≤ g → g + k = n - 1 → 2 ^ g * (n + 2 - g) ≤ 3 * 2 ^ (n - 1) from
    this (n - 1 - g) g hg₁ (by omega)
  intro k
  induction k with
  | zero =>
    intro g _ hgk
    have hg_eq : g = n - 1 := by omega
    have hsub : n + 2 - g = 3 := by omega
    rw [hsub, hg_eq, Nat.mul_comm]
  | succ m ih =>
    intro g hg_pos hgk
    have hstep_le : n + 2 - g ≤ 2 * (n + 2 - (g + 1)) := by omega
    calc
      2 ^ g * (n + 2 - g)
        ≤ 2 ^ g * (2 * (n + 2 - (g + 1))) := Nat.mul_le_mul_left (2 ^ g) hstep_le
      _ = 2 ^ (g + 1) * (n + 2 - (g + 1)) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ 3 * 2 ^ (n - 1) := ih (g + 1) (by omega) (by omega)

private lemma three_mul_two_pow_lt_two_pow_two_mul {n : ℕ} (hn : 2 ≤ n) :
    3 * 2 ^ n < 2 ^ (2 * n) := by
  have h4 : 4 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  calc
    3 * 2 ^ n < 4 * 2 ^ n := by omega
    _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) h4
    _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]

/-- If `F₁` and `F₂` are vertex subsets of `hcnGraph n` (`1 ≤ g`, `g ≤ n - 1`) each of cardinality
at most `2 ^ g * (n + 2 - g) - 1`, then the fault-free complement `(F₁ ∪ F₂)ᶜ` is nonempty. -/
theorem compl_union_nonempty_of_ncard_le_hcnGraph {n g : ℕ} (hg₁ : 1 ≤ g) (hg₂ : g ≤ n - 1)
    {F₁ F₂ : Set ((Fin n → Bool) × (Fin n → Bool))}
    (h₁ : F₁.ncard ≤ 2 ^ g * (n + 2 - g) - 1)
    (h₂ : F₂.ncard ≤ 2 ^ g * (n + 2 - g) - 1) :
    (F₁ ∪ F₂)ᶜ.Nonempty := by
  have hn : 2 ≤ n := by omega
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
  have huniv_ncard :
      (Set.univ : Set ((Fin n → Bool) × (Fin n → Bool))).ncard = 2 ^ (2 * n) := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    simp [Fintype.card_prod, two_mul, pow_add]
  have hunion_le : (F₁ ∪ F₂).ncard ≤ F₁.ncard + F₂.ncard := Set.ncard_union_le F₁ F₂
  have hbound := two_pow_mul_add_two_sub_le hg₁ hg₂
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    rcases n with _ | m
    · omega
    · simp [pow_succ, Nat.mul_comm]
  have hlt : 3 * 2 ^ n < 2 ^ (2 * n) := three_mul_two_pow_lt_two_pow_two_mul hn
  rw [hemp, huniv_ncard] at hunion_le
  omega

/-! ### 4. Neighborhoods of cluster $g$-subcubes and indistinguishable fault pairs -/

private lemma iso_degree_eq {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (v : V) [Fintype (G.neighborSet v)]
    [Fintype (H.neighborSet (e v))] :
    G.degree v = H.degree (e v) := by
  rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet]
  have himg : e '' G.neighborSet v = H.neighborSet (e v) := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    exact ⟨fun ⟨u, hu, hEq⟩ ↦ hEq ▸ e.map_adj_iff.mpr hu,
      fun hw ↦ ⟨e.symm w, e.map_adj_iff.mp (by simpa using hw), e.apply_symm_apply w⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

private lemma setClosedNeighborSet_eq_union_externalNeighborSet {V : Type*} (G : SimpleGraph V)
    (S : Set V) :
    G.setClosedNeighborSet S = S ∪ G.externalNeighborSet S := by
  ext v
  simp only [SimpleGraph.mem_setClosedNeighborSet, Set.mem_union,
    SimpleGraph.mem_externalNeighborSet_iff]
  by_cases hv : v ∈ S <;> simp [hv]

private lemma finsetClosedNeighborFinset_eq_union_externalNeighborFinset {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    G.finsetClosedNeighborFinset S = S ∪ G.externalNeighborFinset S := by
  rw [← Finset.coe_inj, SimpleGraph.coe_finsetClosedNeighborFinset, Finset.coe_union,
    SimpleGraph.coe_externalNeighborFinset]
  exact setClosedNeighborSet_eq_union_externalNeighborSet G (S : Set V)

/-- Coordinate characterization of any finset `X` inside cluster `x Q_n` whose induced subgraph in
`hcnGraph n` is isomorphic to `SimpleGraph.hypercubeGraph g`. -/
private lemma exists_subcube_coords_of_cluster_iso {n g : ℕ} {x : Fin n → Bool}
    {X : Finset ((Fin n → Bool) × (Fin n → Bool))} (hX : X ⊆ hcnClusterFinset n x)
    (hiso : Nonempty ((hcnGraph n).induce (X : Set _) ≃g SimpleGraph.hypercubeGraph g)) :
    ∃ (y₀ : Fin n → Bool) (S : Finset (Fin n)),
      S.card = g ∧ g ≤ n ∧ X.card = 2 ^ g ∧
      ∀ u : (Fin n → Bool) × (Fin n → Bool),
        u ∈ X ↔ u.1 = x ∧ ∀ j ∉ S, u.2 j = y₀ j := by
  obtain ⟨e⟩ := hiso
  let Y : Set (Fin n → Bool) := {y | (x, y) ∈ X}
  let eCluster : (SimpleGraph.hypercubeGraph n).induce Y ≃g (hcnGraph n).induce (X : Set _) :=
    { toFun := fun y ↦ ⟨(x, y.1), Finset.mem_coe.mpr y.2⟩
      invFun := fun u ↦ ⟨u.1.2, by
        have huX : u.1 ∈ X := Finset.mem_coe.mp u.2
        have hfst : u.1.1 = x := mem_hcnClusterFinset.mp (hX huX)
        have heta : (x, u.1.2) = u.1 := Prod.ext hfst.symm rfl
        change (x, u.1.2) ∈ X
        rwa [heta]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ by
        have hfst : u.1.1 = x := mem_hcnClusterFinset.mp (hX (Finset.mem_coe.mp u.2))
        exact Subtype.ext (Prod.ext hfst.symm rfl)
      map_rel_iff' := fun {y₁ y₂} ↦ by
        change (hcnGraph n).Adj (x, y₁.1) (x, y₂.1) ↔ (SimpleGraph.hypercubeGraph n).Adj y₁.1 y₂.1
        exact hcnGraph_adj_iff_of_fst_eq rfl }
  obtain ⟨y₀, S, _, hScard, hY⟩ := exists_freeFinset_of_iso_hypercubeGraph (eCluster.trans e)
  have hg_le_n : g ≤ n := by
    calc
      g = S.card := hScard.symm
      _ ≤ Fintype.card (Fin n) := S.card_le_univ
      _ = n := Fintype.card_fin n
  have hXcard : X.card = 2 ^ g := by
    rw [card_finset_eq_card_coe_set, Fintype.card_congr e.toEquiv]
    simp
  refine ⟨y₀, S, hScard, hg_le_n, hXcard, fun u ↦ ?_⟩
  constructor
  · intro hu
    have hfst : u.1 = x := mem_hcnClusterFinset.mp (hX hu)
    have heta : (x, u.2) = u := Prod.ext hfst.symm rfl
    have hy : u.2 ∈ Y := by
      change (x, u.2) ∈ X
      rwa [heta]
    rw [hY] at hy
    exact ⟨hfst, hy⟩
  · rintro ⟨hfst, huS⟩
    have hy : u.2 ∈ Y := by
      rw [hY]
      exact huS
    have heta : (x, u.2) = u := Prod.ext hfst.symm rfl
    exact heta ▸ hy

/-- For `1 ≤ n` and any vertex finset `X` inside a single cluster `x Q_n` whose induced subgraph
is isomorphic to `Q_g`, the external neighborhood of `X` in `hcnGraph n` has cardinality
`2 ^ g * (n + 1 - g)`. -/
theorem card_externalNeighborFinset_of_iso_hypercubeGraph {n g : ℕ} (hn : 1 ≤ n)
    {x : Fin n → Bool} {X : Finset ((Fin n → Bool) × (Fin n → Bool))}
    (hX : X ⊆ hcnClusterFinset n x)
    (hiso : Nonempty ((hcnGraph n).induce (X : Set _) ≃g SimpleGraph.hypercubeGraph g)) :
    ((hcnGraph n).externalNeighborFinset X).card = 2 ^ g * (n + 1 - g) := by
  obtain ⟨y₀, S, hScard, hg_le_n, hXcard, hmem_X⟩ :=
    exists_subcube_coords_of_cluster_iso hX hiso
  let Next := (hcnGraph n).externalNeighborFinset X
  let Nin := Next.filter fun v ↦ v.1 = x
  let Nout := Next.filter fun v ↦ ¬ v.1 = x
  have hsplit : Next.card = Nin.card + Nout.card := by
    have hunion : Next = Nin ∪ Nout := by
      ext v
      simp only [Nin, Nout, Finset.mem_union, Finset.mem_filter]
      by_cases hv : v.1 = x <;> simp [hv]
    have hdisj : Disjoint Nin Nout :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  let ψ : ((Fin n → Bool) × (Fin n → Bool)) × Fin n → (Fin n → Bool) × (Fin n → Bool) :=
    fun p ↦ (x, Function.update p.1.2 p.2 (!p.1.2 p.2))
  have hNin_eq : Nin = (X ×ˢ Sᶜ).image ψ := by
    ext v
    simp only [Nin, Next, Finset.mem_filter, SimpleGraph.mem_externalNeighborFinset_iff,
      Finset.mem_image, Finset.mem_product, Finset.mem_compl]
    constructor
    · rintro ⟨⟨hvX, u, huX, hadj⟩, hv1⟩
      obtain ⟨hu1, huS⟩ := (hmem_X u).mp huX
      have hcube : (SimpleGraph.hypercubeGraph n).Adj u.2 v.2 :=
        (hcnGraph_adj_iff_of_fst_eq (hu1.trans hv1.symm)).mp hadj
      obtain ⟨j, hj_upd⟩ := SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hcube
      have hjS : j ∉ S := by
        intro hj_in
        refine hvX ((hmem_X v).mpr ⟨hv1, fun k hk ↦ ?_⟩)
        have hkj : k ≠ j := fun hEq ↦ hk (hEq ▸ hj_in)
        rw [hj_upd, Function.update_of_ne hkj]
        exact huS k hk
      refine ⟨(u, j), ⟨huX, hjS⟩, ?_⟩
      exact Prod.ext hv1.symm hj_upd.symm
    · rintro ⟨⟨u, j⟩, ⟨huX, hjS⟩, rfl⟩
      obtain ⟨hu1, huS⟩ := (hmem_X u).mp huX
      refine ⟨⟨?_, u, huX, ?_⟩, rfl⟩
      · intro hv_in
        have hval := ((hmem_X _).mp hv_in).2 j hjS
        dsimp only [ψ] at hval
        rw [Function.update_self, huS j hjS] at hval
        exact Bool.not_ne_self (y₀ j) hval
      · refine (hcnGraph_adj_iff_of_fst_eq hu1).mpr ?_
        exact SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨j, rfl⟩
  have hψ_inj : Set.InjOn ψ ↑(X ×ˢ Sᶜ) := by
    rintro ⟨u₁, j₁⟩ h₁ ⟨u₂, j₂⟩ h₂ hEq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_compl] at h₁ h₂
    rcases h₁ with ⟨hu₁, hj₁⟩
    rcases h₂ with ⟨hu₂, hj₂⟩
    obtain ⟨hu₁_fst, hu₁_S⟩ := (hmem_X u₁).mp hu₁
    obtain ⟨hu₂_fst, hu₂_S⟩ := (hmem_X u₂).mp hu₂
    have hupd : Function.update u₁.2 j₁ (!u₁.2 j₁) = Function.update u₂.2 j₂ (!u₂.2 j₂) :=
      (Prod.mk.inj hEq).2
    have hj_eq : j₁ = j₂ := by
      by_contra hj_ne
      have hval := congrFun hupd j₁
      simp only [Function.update_self, Function.update_of_ne hj_ne] at hval
      rw [hu₁_S j₁ hj₁, hu₂_S j₁ hj₁] at hval
      exact Bool.not_ne_self (y₀ j₁) hval
    subst hj_eq
    have hu_snd : u₁.2 = u₂.2 := by
      ext k
      by_cases hk : k = j₁
      · subst hk
        have hval := congrFun hupd k
        simpa using hval
      · have hval := congrFun hupd k
        simpa [Function.update_of_ne hk] using hval
    exact Prod.ext (Prod.ext (hu₁_fst.trans hu₂_fst.symm) hu_snd) rfl
  have hNin_card : Nin.card = 2 ^ g * (n - g) := by
    rw [hNin_eq, Finset.card_image_of_injOn hψ_inj, Finset.card_product, hXcard,
      Finset.card_compl, Fintype.card_fin, hScard]
  have hNout_eq : Nout = X.image hcnOutsideNeighbor := by
    ext v
    simp only [Nout, Next, Finset.mem_filter, SimpleGraph.mem_externalNeighborFinset_iff,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨_, u, huX, hadj⟩, hv1⟩
      have hu1 : u.1 = x := ((hmem_X u).mp huX).1
      have hne_fst : u.1 ≠ v.1 := fun hEq ↦ hv1 (hEq.symm.trans hu1)
      exact ⟨u, huX, (eq_hcnOutsideNeighbor_of_adj_of_fst_ne hadj hne_fst).symm⟩
    · rintro ⟨u, huX, rfl⟩
      have hu1 : u.1 = x := ((hmem_X u).mp huX).1
      have hfst_ne : (hcnOutsideNeighbor u).1 ≠ x := by
        rw [← hu1]
        exact hcnOutsideNeighbor_fst_ne hn u
      refine ⟨⟨fun hv_in ↦ hfst_ne ((hmem_X _).mp hv_in).1, u, huX, adj_hcnOutsideNeighbor hn u⟩,
        hfst_ne⟩
  have hNout_card : Nout.card = 2 ^ g := by
    rw [hNout_eq, Finset.card_image_of_injective _ (hcnOutsideNeighbor_involutive n).injective,
      hXcard]
  have hsub_add : (n - g) + 1 = n + 1 - g := by omega
  calc
    Next.card = 2 ^ g * (n - g) + 2 ^ g := by rw [hsplit, hNin_card, hNout_card]
    _ = 2 ^ g * ((n - g) + 1) := by ring
    _ = 2 ^ g * (n + 1 - g) := by rw [hsub_add]

/-- Set-cardinality form of `card_externalNeighborFinset_of_iso_hypercubeGraph`: the external
neighborhood `(hcnGraph n).externalNeighborSet (X : Set _)` of any cluster `g`-subcube `X` has
`ncard` equal to `2 ^ g * (n + 1 - g)` for `1 ≤ n`. -/
theorem ncard_externalNeighborSet_of_iso_hypercubeGraph {n g : ℕ} (hn : 1 ≤ n)
    {x : Fin n → Bool} {X : Finset ((Fin n → Bool) × (Fin n → Bool))}
    (hX : X ⊆ hcnClusterFinset n x)
    (hiso : Nonempty ((hcnGraph n).induce (X : Set _) ≃g SimpleGraph.hypercubeGraph g)) :
    ((hcnGraph n).externalNeighborSet (X : Set _)).ncard = 2 ^ g * (n + 1 - g) := by
  rw [← SimpleGraph.coe_externalNeighborFinset, Set.ncard_coe_finset]
  exact card_externalNeighborFinset_of_iso_hypercubeGraph hn hX hiso

/-- For `1 ≤ n`, the closed neighborhood finset `(hcnGraph n).finsetClosedNeighborFinset X` of any
cluster `g`-subcube `X` has cardinality `2 ^ g * (n + 2 - g)`. -/
theorem card_finsetClosedNeighborFinset_of_iso_hypercubeGraph {n g : ℕ} (hn : 1 ≤ n)
    {x : Fin n → Bool} {X : Finset ((Fin n → Bool) × (Fin n → Bool))}
    (hX : X ⊆ hcnClusterFinset n x)
    (hiso : Nonempty ((hcnGraph n).induce (X : Set _) ≃g SimpleGraph.hypercubeGraph g)) :
    ((hcnGraph n).finsetClosedNeighborFinset X).card = 2 ^ g * (n + 2 - g) := by
  obtain ⟨_, _, _, hg_le_n, hXcard, _⟩ := exists_subcube_coords_of_cluster_iso hX hiso
  rw [finsetClosedNeighborFinset_eq_union_externalNeighborFinset,
    SimpleGraph.card_union_externalNeighborFinset, hXcard,
    card_externalNeighborFinset_of_iso_hypercubeGraph hn hX hiso]
  have hsub_add : 1 + (n + 1 - g) = n + 2 - g := by omega
  calc
    2 ^ g + 2 ^ g * (n + 1 - g) = 2 ^ g * (1 + (n + 1 - g)) := by ring
    _ = 2 ^ g * (n + 2 - g) := by rw [hsub_add]

/-- Set-cardinality form of `card_finsetClosedNeighborFinset_of_iso_hypercubeGraph`: the closed
neighborhood `(hcnGraph n).setClosedNeighborSet (X : Set _)` of any cluster `g`-subcube `X` has
`ncard` equal to `2 ^ g * (n + 2 - g)` for `1 ≤ n`. -/
theorem ncard_setClosedNeighborSet_of_iso_hypercubeGraph {n g : ℕ} (hn : 1 ≤ n)
    {x : Fin n → Bool} {X : Finset ((Fin n → Bool) × (Fin n → Bool))}
    (hX : X ⊆ hcnClusterFinset n x)
    (hiso : Nonempty ((hcnGraph n).induce (X : Set _) ≃g SimpleGraph.hypercubeGraph g)) :
    ((hcnGraph n).setClosedNeighborSet (X : Set _)).ncard = 2 ^ g * (n + 2 - g) := by
  rw [← SimpleGraph.coe_finsetClosedNeighborFinset, Set.ncard_coe_finset]
  exact card_finsetClosedNeighborFinset_of_iso_hypercubeGraph hn hX hiso

/-- For `1 ≤ n` and `g ≤ n - 1`, the closed neighborhood
`(hcnGraph n).setClosedNeighborSet (X : Set _)` of any `g`-subcube `X` inside a single cluster
`x Q_n` is a `g`-good-neighbor faulty set in `hcnGraph n`. -/
theorem isGoodNeighborFaultSet_setClosedNeighborSet_of_iso_hypercubeGraph {n g : ℕ} (hn : 1 ≤ n)
    (hg : g ≤ n - 1) {x : Fin n → Bool} {X : Finset ((Fin n → Bool) × (Fin n → Bool))}
    (hX : X ⊆ hcnClusterFinset n x)
    (hiso : Nonempty ((hcnGraph n).induce (X : Set _) ≃g SimpleGraph.hypercubeGraph g)) :
    IsGoodNeighborFaultSet (hcnGraph n) g ((hcnGraph n).setClosedNeighborSet (X : Set _)) := by
  obtain ⟨y₀, S, hScard, _, _, hmem_X⟩ := exists_subcube_coords_of_cluster_iso hX hiso
  let F₂ := (hcnGraph n).setClosedNeighborSet (X : Set _)
  rw [isGoodNeighborFaultSet_iff]
  rintro ⟨a, b⟩ hw
  by_cases hax : a = x
  · subst a
    let D : (Fin n → Bool) → Finset (Fin n) := fun z ↦ Sᶜ.filter fun j ↦ z j ≠ y₀ j
    have hD_le_one_of_mem_F₂ : ∀ z : Fin n → Bool, (x, z) ∈ F₂ → (D z).card ≤ 1 := by
      intro z hz
      rw [SimpleGraph.mem_setClosedNeighborSet] at hz
      rcases hz with hzX | ⟨u, huX, hadj⟩
      · have hzS := ((hmem_X (x, z)).mp (Finset.mem_coe.mp hzX)).2
        have hemp : D z = ∅ := by
          ext j
          simp only [D, Finset.mem_filter, Finset.mem_compl, Finset.notMem_empty, iff_false,
            not_and, Decidable.not_not]
          exact hzS j
        simp [hemp]
      · obtain ⟨hu1, huS⟩ := (hmem_X u).mp (Finset.mem_coe.mp huX)
        have hcube : (SimpleGraph.hypercubeGraph n).Adj u.2 z :=
          (hcnGraph_adj_iff_of_fst_eq hu1).mp hadj
        obtain ⟨k, rfl⟩ := SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hcube
        have hsub : D (Function.update u.2 k (!u.2 k)) ⊆ {k} := by
          intro j hj
          simp only [D, Finset.mem_filter, Finset.mem_compl] at hj
          by_contra hjk
          rw [Finset.mem_singleton] at hjk
          rw [Function.update_of_ne hjk] at hj
          exact hj.2 (huS j hj.1)
        exact (Finset.card_le_card hsub).trans (by simp)
    have hD_two_le : 2 ≤ (D b).card := by
      by_contra hlt
      have h01 : (D b).card = 0 ∨ (D b).card = 1 := by omega
      rcases h01 with h0 | h1
      · have hbX : (x, b) ∈ X := by
          refine (hmem_X (x, b)).mpr ⟨rfl, fun j hjS ↦ ?_⟩
          have hemp : D b = ∅ := Finset.card_eq_zero.mp h0
          by_contra hne
          have hmem : j ∈ D b := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hjS, hne⟩
          simp [hemp] at hmem
        exact hw (SimpleGraph.mem_setClosedNeighborSet _ _ _ |>.mpr (Or.inl hbX))
      · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
        have hj₀_mem : j₀ ∈ D b := by
          rw [hj₀]
          exact Finset.mem_singleton_self j₀
        obtain ⟨_, hbj₀⟩ := Finset.mem_filter.mp hj₀_mem
        let z : Fin n → Bool := Function.update b j₀ (!b j₀)
        have hzX : (x, z) ∈ X := by
          refine (hmem_X (x, z)).mpr ⟨rfl, fun j hjS ↦ ?_⟩
          by_cases hjj₀ : j = j₀
          · subst j
            simp only [z, Function.update_self]
            cases hb_val : b j₀ <;> cases hy_val : y₀ j₀ <;> simp_all
          · simp only [z, Function.update_of_ne hjj₀]
            by_contra hne
            have hmem : j ∈ D b := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hjS, hne⟩
            rw [hj₀, Finset.mem_singleton] at hmem
            exact hjj₀ hmem
        have hadj : (hcnGraph n).Adj (x, z) (x, b) :=
          hcnGraph_adj.mpr (Or.inl ⟨rfl,
            (SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨j₀, rfl⟩).symm⟩)
        exact hw (SimpleGraph.mem_setClosedNeighborSet _ _ _ |>.mpr (Or.inr ⟨(x, z), hzX, hadj⟩))
    let imgS : Set ((Fin n → Bool) × (Fin n → Bool)) :=
      (fun i : Fin n ↦ (x, Function.update b i (!b i))) '' (S : Set (Fin n))
    have himg_sub : imgS ⊆ (hcnGraph n).neighborSet (x, b) \ F₂ := by
      rintro _ ⟨i, hiS, rfl⟩
      refine ⟨?_, fun hmem ↦ ?_⟩
      · exact hcnGraph_adj.mpr
          (Or.inl ⟨rfl, SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩⟩)
      · have hD_eq : D (Function.update b i (!b i)) = D b := by
          ext j
          simp only [D, Finset.mem_filter, Finset.mem_compl]
          refine and_congr_right fun hjS ↦ ?_
          have hji : j ≠ i := fun hEq ↦ hjS (hEq ▸ Finset.mem_coe.mp hiS)
          rw [Function.update_of_ne hji]
        have hle := hD_le_one_of_mem_F₂ (Function.update b i (!b i)) hmem
        rw [hD_eq] at hle
        omega
    have hinj : Function.Injective (fun i : Fin n ↦ (x, Function.update b i (!b i))) := by
      intro i₁ i₂ hEq
      by_contra hne
      have hval := congrFun (Prod.mk.inj hEq).2 i₁
      simp only [Function.update_self, Function.update_of_ne hne] at hval
      exact Bool.not_ne_self (b i₁) hval
    calc
      g = S.card := hScard.symm
      _ = (S : Set (Fin n)).ncard := (Set.ncard_coe_finset S).symm
      _ = imgS.ncard := (Set.ncard_image_of_injective _ hinj).symm
      _ ≤ ((hcnGraph n).neighborSet (x, b) \ F₂).ncard := Set.ncard_le_ncard himg_sub
  · have hsub_cluster : (F₂ ∩ hcnClusterSet n a).Subsingleton := by
      have hnot_both : ¬ ((x, x) ∈ X ∧ (x, bitCompl x) ∈ X) := by
        rintro ⟨hxx, hxbar⟩
        have hcompl_pos : 0 < (Sᶜ).card := by
          rw [Finset.card_compl, Fintype.card_fin, hScard]
          omega
        obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hcompl_pos
        have hj₀S : j₀ ∉ S := Finset.mem_compl.mp hj₀
        have h1 := ((hmem_X (x, x)).mp hxx).2 j₀ hj₀S
        have h2 := ((hmem_X (x, bitCompl x)).mp hxbar).2 j₀ hj₀S
        simp only [bitCompl_apply] at h2
        rw [← h1] at h2
        exact Bool.not_ne_self (x j₀) h2
      have hform : ∀ v ∈ F₂ ∩ hcnClusterSet n a,
          (v = (a, a) ∧ a = bitCompl x ∧ (x, x) ∈ X) ∨ (v = (a, x) ∧ (x, a) ∈ X) := by
        rintro v ⟨hvF₂, hva⟩
        rw [mem_hcnClusterSet] at hva
        rw [SimpleGraph.mem_setClosedNeighborSet] at hvF₂
        rcases hvF₂ with hvX | ⟨u, huX, hadj⟩
        · have hvx : v.1 = x := ((hmem_X v).mp (Finset.mem_coe.mp hvX)).1
          exact (hax (hva.symm.trans hvx)).elim
        · have huX' : u ∈ X := Finset.mem_coe.mp huX
          have hux : u.1 = x := ((hmem_X u).mp huX').1
          have hu_eta : (x, u.2) = u := Prod.ext hux.symm rfl
          have hxv : x ≠ v.1 := fun hEq ↦ hax (hva.symm.trans hEq.symm)
          have hv_out : v = hcnOutsideNeighbor (x, u.2) := by
            rw [hu_eta]
            exact eq_hcnOutsideNeighbor_of_adj_of_fst_ne hadj (hux.trans_ne hxv)
          by_cases hxu2 : x = u.2
          · left
            have hu_xx : (x, x) ∈ X := by
              convert huX' using 1
              exact Prod.ext hux.symm hxu2
            have hout : hcnOutsideNeighbor (x, u.2) = (bitCompl x, bitCompl x) := by
              rw [← hxu2]
              exact hcnOutsideNeighbor_of_eq rfl
            have ha_bar : a = bitCompl x := by
              rw [← hva, hv_out, hout]
            refine ⟨?_, ha_bar, hu_xx⟩
            rw [hv_out, hout, ← ha_bar]
          · right
            have hout : hcnOutsideNeighbor (x, u.2) = (u.2, x) :=
              hcnOutsideNeighbor_of_ne hxu2
            have hu2_a : u.2 = a := by
              have hfst : (hcnOutsideNeighbor (x, u.2)).1 = a := hv_out ▸ hva
              rwa [hout] at hfst
            have hu_xa : (x, a) ∈ X := by rwa [← hu2_a, hu_eta]
            refine ⟨?_, hu_xa⟩
            rw [hv_out, hout, hu2_a]
      intro v₁ hv₁ v₂ hv₂
      rcases hform v₁ hv₁ with ⟨rfl, rfl, hxx⟩ | ⟨rfl, hxa⟩ <;>
        rcases hform v₂ hv₂ with ⟨rfl, ha_eq, hxx'⟩ | ⟨rfl, hxa'⟩
      · rfl
      · exact (hnot_both ⟨hxx, hxa'⟩).elim
      · rw [ha_eq] at hxa
        exact (hnot_both ⟨hxx', hxa⟩).elim
      · rfl
    let I_in : Set ((Fin n → Bool) × (Fin n → Bool)) :=
      (fun z : Fin n → Bool ↦ (a, z)) '' (SimpleGraph.hypercubeGraph n).neighborSet b
    have hinj : Function.Injective (fun z : Fin n → Bool ↦ (a, z)) :=
      fun _ _ hEq ↦ (Prod.mk.inj hEq).2
    have hI_card : I_in.ncard = n := by
      rw [Set.ncard_image_of_injective _ hinj, SimpleGraph.ncard_neighborSet,
        SimpleGraph.degree_hypercubeGraph]
    have hI_split : I_in = (I_in \ F₂) ∪ (I_in ∩ (F₂ ∩ hcnClusterSet n a)) := by
      ext v
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
      constructor
      · intro hv
        by_cases hvF : v ∈ F₂
        · rcases hv with ⟨z, hz, rfl⟩
          exact Or.inr ⟨⟨z, hz, rfl⟩, hvF, rfl⟩
        · exact Or.inl ⟨hv, hvF⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hI_le_sum :
        I_in.ncard ≤ (I_in \ F₂).ncard + (I_in ∩ (F₂ ∩ hcnClusterSet n a)).ncard := by
      conv_lhs => rw [hI_split]
      exact Set.ncard_union_le _ _
    have hcap_le_one : (I_in ∩ (F₂ ∩ hcnClusterSet n a)).ncard ≤ 1 :=
      Set.ncard_le_one_iff_subsingleton.mpr (hsub_cluster.anti Set.inter_subset_right)
    have hdiff_sub : I_in \ F₂ ⊆ (hcnGraph n).neighborSet (a, b) \ F₂ := by
      rintro _ ⟨⟨z, hz, rfl⟩, hvF⟩
      exact ⟨Or.inl ⟨rfl, hz⟩, hvF⟩
    have hdiff_le : (I_in \ F₂).ncard ≤ ((hcnGraph n).neighborSet (a, b) \ F₂).ncard :=
      Set.ncard_le_ncard hdiff_sub
    change g ≤ ((hcnGraph n).neighborSet (a, b) \ F₂).ncard
    omega

private lemma le_minDegree_induce_sdiff_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {g : ℕ} (Ncl : Finset V)
    (hcard : Ncl.card < Fintype.card V)
    (hgood : IsGoodNeighborFaultSet G g (Ncl : Set V)) :
    g ≤ (G.induce ((Finset.univ \ Ncl : Finset V) : Set V)).minDegree := by
  have hne : (Finset.univ \ Ncl).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hle : (Finset.univ : Finset V).card ≤ Ncl.card := Finset.card_le_card hemp
    rw [Finset.card_univ] at hle
    omega
  let _ : Nonempty ((Finset.univ \ Ncl : Finset V) : Set V) :=
    (Finset.univ \ Ncl).nonempty_coe_sort.mpr hne
  refine (G.induce ((Finset.univ \ Ncl : Finset V) : Set V)).le_minDegree_of_forall_le_degree g
    fun ⟨v, hv⟩ ↦ ?_
  have hdeg : (G.induce ((Finset.univ \ Ncl : Finset V) : Set V)).degree ⟨v, hv⟩ =
      (G.neighborSet v ∩ ((Finset.univ \ Ncl : Finset V) : Set V)).ncard := by
    rw [← SimpleGraph.ncard_neighborSet]
    have himg :
        Subtype.val ''
          ((G.induce ((Finset.univ \ Ncl : Finset V) : Set V)).neighborSet ⟨v, hv⟩) =
          G.neighborSet v ∩ ((Finset.univ \ Ncl : Finset V) : Set V) := by
      ext w
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj,
        Subtype.exists, exists_and_right, exists_eq_right, Set.mem_inter_iff]
      exact ⟨fun ⟨hw, hadj⟩ ↦ ⟨hadj, hw⟩, fun ⟨hadj, hw⟩ ↦ ⟨hw, hadj⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  rw [hdeg]
  have hcoe : ((Finset.univ \ Ncl : Finset V) : Set V) = (Ncl : Set V)ᶜ := by
    ext w
    simp
  have hv_not : v ∉ (Ncl : Set V) := by
    rw [hcoe] at hv
    exact hv
  rw [hcoe]
  exact isGoodNeighborFaultSet_iff.mp hgood v hv_not

/-- For `1 ≤ g` and `g ≤ n - 1`, removing the closed neighborhood
`(hcnGraph n).finsetClosedNeighborFinset X` of any `g`-subcube `X` inside a single cluster `x Q_n`
leaves an induced subgraph of `hcnGraph n` with minimum degree at least `g`. -/
theorem minDegree_compl_finsetClosedNeighborFinset_of_iso_hypercubeGraph {n g : ℕ} (hg₁ : 1 ≤ g)
    (hg₂ : g ≤ n - 1) {x : Fin n → Bool} {X : Finset ((Fin n → Bool) × (Fin n → Bool))}
    (hX : X ⊆ hcnClusterFinset n x)
    (hiso : Nonempty ((hcnGraph n).induce (X : Set _) ≃g SimpleGraph.hypercubeGraph g)) :
    g ≤ ((hcnGraph n).induce
      ((Finset.univ \ (hcnGraph n).finsetClosedNeighborFinset X : Finset _) : Set _)).minDegree :=
  by
  have hn : 2 ≤ n := by omega
  have hn₁ : 1 ≤ n := by omega
  have hcard :
      ((hcnGraph n).finsetClosedNeighborFinset X).card <
        Fintype.card ((Fin n → Bool) × (Fin n → Bool)) := by
    have huniv : Fintype.card ((Fin n → Bool) × (Fin n → Bool)) = 2 ^ (2 * n) := by
      simp [Fintype.card_prod, two_mul, pow_add]
    have hNcl := card_finsetClosedNeighborFinset_of_iso_hypercubeGraph hn₁ hX hiso
    have hbound := two_pow_mul_add_two_sub_le hg₁ hg₂
    have hpow_le : 2 ^ (n - 1) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    have h3le : 3 * 2 ^ (n - 1) ≤ 3 * 2 ^ n := Nat.mul_le_mul_left 3 hpow_le
    have hlt := three_mul_two_pow_lt_two_pow_two_mul hn
    omega
  have hgood : IsGoodNeighborFaultSet (hcnGraph n) g
      (((hcnGraph n).finsetClosedNeighborFinset X : Finset _) : Set _) := by
    rw [SimpleGraph.coe_finsetClosedNeighborFinset]
    exact isGoodNeighborFaultSet_setClosedNeighborSet_of_iso_hypercubeGraph hn₁ hg₂ hX hiso
  exact le_minDegree_induce_sdiff_univ (hcnGraph n)
    ((hcnGraph n).finsetClosedNeighborFinset X) hcard hgood

/-- For `1 ≤ n` and `g ≤ n - 1`, the external neighborhood
`(hcnGraph n).externalNeighborSet (X : Set _)` of any `g`-subcube `X` inside a single cluster
`x Q_n` is also a `g`-good-neighbor faulty set in `hcnGraph n`. -/
theorem isGoodNeighborFaultSet_externalNeighborSet_of_iso_hypercubeGraph {n g : ℕ} (hn : 1 ≤ n)
    (hg : g ≤ n - 1) {x : Fin n → Bool} {X : Finset ((Fin n → Bool) × (Fin n → Bool))}
    (hX : X ⊆ hcnClusterFinset n x)
    (hiso : Nonempty ((hcnGraph n).induce (X : Set _) ≃g SimpleGraph.hypercubeGraph g)) :
    IsGoodNeighborFaultSet (hcnGraph n) g ((hcnGraph n).externalNeighborSet (X : Set _)) := by
  let F₁ := (hcnGraph n).externalNeighborSet (X : Set _)
  let F₂ := (hcnGraph n).setClosedNeighborSet (X : Set _)
  have hgood₂ :=
    isGoodNeighborFaultSet_iff.mp
      (isGoodNeighborFaultSet_setClosedNeighborSet_of_iso_hypercubeGraph hn hg hX hiso)
  obtain ⟨e⟩ := hiso
  rw [isGoodNeighborFaultSet_iff]
  intro v hv₁
  by_cases hvX : v ∈ (X : Set _)
  · have hsub : (hcnGraph n).neighborSet v ∩ (X : Set _) ⊆ (hcnGraph n).neighborSet v \ F₁ := by
      rintro w ⟨hadj, hwX⟩
      exact ⟨hadj, fun hwF₁ ↦ hwF₁.1 hwX⟩
    have hdegX : ((hcnGraph n).neighborSet v ∩ (X : Set _)).ncard = g := by
      rw [ncard_neighborSet_inter_eq_degree_induce (hcnGraph n) (X : Set _) v hvX,
        iso_degree_eq e ⟨v, hvX⟩, SimpleGraph.degree_hypercubeGraph]
    rw [← hdegX]
    exact Set.ncard_le_ncard hsub
  · have hv₂ : v ∉ F₂ := by
      change v ∉ (hcnGraph n).setClosedNeighborSet (X : Set _)
      rw [setClosedNeighborSet_eq_union_externalNeighborSet]
      exact fun h ↦ h.elim hvX hv₁
    have hF₁_sub_F₂ : F₁ ⊆ F₂ := by
      change F₁ ⊆ (hcnGraph n).setClosedNeighborSet (X : Set _)
      rw [setClosedNeighborSet_eq_union_externalNeighborSet]
      exact Set.subset_union_right
    exact (hgood₂ v hv₂).trans
      (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right hF₁_sub_F₂))

/-- For `1 ≤ g` and `g ≤ n - 1`, there exist two distinct `g`-good-neighbor faulty subsets `F₁`
and `F₂` of `hcnGraph n` of cardinality at most `2 ^ g * (n + 2 - g)` that are indistinguishable
under the `PMC` diagnosis model (and hence also under the `MM*` diagnosis model via
`IsIndistinguishablePMC.isIndistinguishableMM`). -/
theorem exists_indistinguishable_goodNeighborFaultSets_hcnGraph {n g : ℕ} (hg₁ : 1 ≤ g)
    (hg₂ : g ≤ n - 1) :
    ∃ F₁ F₂ : Set ((Fin n → Bool) × (Fin n → Bool)),
      F₁ ≠ F₂ ∧
      IsGoodNeighborFaultSet (hcnGraph n) g F₁ ∧
      IsGoodNeighborFaultSet (hcnGraph n) g F₂ ∧
      F₁.ncard ≤ 2 ^ g * (n + 2 - g) ∧
      F₂.ncard ≤ 2 ^ g * (n + 2 - g) ∧
      IsIndistinguishablePMC (hcnGraph n) F₁ F₂ := by
  have hn : 1 ≤ n := by omega
  have hg_le_n : g ≤ n := by omega
  let x₀ : Fin n → Bool := fun _ ↦ false
  let X := hcnCanonicalSubcubeFinset n g x₀
  have hX : X ⊆ hcnClusterFinset n x₀ := hcnCanonicalSubcubeFinset_subset_cluster
  have hiso : Nonempty ((hcnGraph n).induce (X : Set _) ≃g SimpleGraph.hypercubeGraph g) :=
    ⟨hcnCanonicalSubcubeIso hg_le_n x₀⟩
  let F₁ : Set ((Fin n → Bool) × (Fin n → Bool)) := (hcnGraph n).externalNeighborSet (X : Set _)
  let F₂ : Set ((Fin n → Bool) × (Fin n → Bool)) := (hcnGraph n).setClosedNeighborSet (X : Set _)
  have hF₂_eq : F₂ = (X : Set _) ∪ F₁ :=
    setClosedNeighborSet_eq_union_externalNeighborSet (hcnGraph n) (X : Set _)
  have hne : F₁ ≠ F₂ := by
    intro hEq
    let u₀ : (Fin n → Bool) × (Fin n → Bool) := (x₀, fun _ ↦ false)
    have hu₀X : u₀ ∈ (X : Set _) := by simp [X, u₀]
    have hu₀F₂ : u₀ ∈ F₂ := by
      rw [hF₂_eq]
      exact Or.inl hu₀X
    have hu₀_not_F₁ : u₀ ∉ F₁ := fun hmem ↦ hmem.1 hu₀X
    exact hu₀_not_F₁ (hEq ▸ hu₀F₂)
  have hgood₁ : IsGoodNeighborFaultSet (hcnGraph n) g F₁ :=
    isGoodNeighborFaultSet_externalNeighborSet_of_iso_hypercubeGraph hn hg₂ hX hiso
  have hgood₂ : IsGoodNeighborFaultSet (hcnGraph n) g F₂ :=
    isGoodNeighborFaultSet_setClosedNeighborSet_of_iso_hypercubeGraph hn hg₂ hX hiso
  have hcard₁ : F₁.ncard ≤ 2 ^ g * (n + 2 - g) := by
    rw [ncard_externalNeighborSet_of_iso_hypercubeGraph hn hX hiso]
    exact Nat.mul_le_mul_left (2 ^ g) (by omega)
  have hcard₂ : F₂.ncard ≤ 2 ^ g * (n + 2 - g) :=
    (ncard_setClosedNeighborSet_of_iso_hypercubeGraph hn hX hiso).le
  have hind : IsIndistinguishablePMC (hcnGraph n) F₁ F₂ := by
    rw [isIndistinguishablePMC_iff]
    intro u hu v hv hadj
    have hu_not_F₂ : u ∉ F₂ := fun hmem ↦ hu (Set.mem_union_right F₁ hmem)
    have hvX : v ∈ (X : Set _) := by
      rcases Set.mem_symmDiff.mp hv with ⟨hv₁, hv₂⟩ | ⟨hv₂, hv₁⟩
      · exact (hv₂ (hF₂_eq ▸ Or.inr hv₁)).elim
      · rw [hF₂_eq] at hv₂
        exact hv₂.resolve_right hv₁
    exact hu_not_F₂ (SimpleGraph.mem_setClosedNeighborSet _ _ _ |>.mpr
      (Or.inr ⟨v, hvX, hadj.symm⟩))
  exact ⟨F₁, F₂, hne, hgood₁, hgood₂, hcard₁, hcard₂, hind⟩

/-! ### 5. Non-degenerate witness on $\mathrm{HCN}_3$ ($g = 2$) -/

/-- Concrete witness on `hcnGraph 3` with `g = 2` (`1 ≤ 2 ≤ 3 - 1`): the canonical `2`-subcube has
`4` vertices, external neighborhood of size `8`, closed neighborhood of size `12`, complement
minimum degree at least `2`, and yields an indistinguishable pair of `2`-good-neighbor faulty sets
of size at most `12`. -/
theorem hcnSubcubeNeighborhood_three_two_witness :
    let x₀ : Fin 3 → Bool := fun _ ↦ false
    let X := hcnCanonicalSubcubeFinset 3 2 x₀
    X.card = 4 ∧
      ((hcnGraph 3).externalNeighborFinset X).card = 8 ∧
      ((hcnGraph 3).finsetClosedNeighborFinset X).card = 12 ∧
      2 ≤ ((hcnGraph 3).induce
        ((Finset.univ \ (hcnGraph 3).finsetClosedNeighborFinset X : Finset _) : Set _)).minDegree ∧
      ∃ F₁ F₂ : Set ((Fin 3 → Bool) × (Fin 3 → Bool)),
        F₁ ≠ F₂ ∧ IsGoodNeighborFaultSet (hcnGraph 3) 2 F₁ ∧
          IsGoodNeighborFaultSet (hcnGraph 3) 2 F₂ ∧
          F₁.ncard ≤ 12 ∧ F₂.ncard ≤ 12 ∧ IsIndistinguishablePMC (hcnGraph 3) F₁ F₂ := by
  dsimp only
  have hg : (2 : ℕ) ≤ 3 := by decide
  have hiso : Nonempty ((hcnGraph 3).induce
      (hcnCanonicalSubcubeFinset 3 2 (fun _ ↦ false) : Set _) ≃g SimpleGraph.hypercubeGraph 2) :=
    ⟨hcnCanonicalSubcubeIso hg (fun _ ↦ false)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hg]
  · simpa using card_externalNeighborFinset_of_iso_hypercubeGraph (by decide)
      hcnCanonicalSubcubeFinset_subset_cluster hiso
  · simpa using card_finsetClosedNeighborFinset_of_iso_hypercubeGraph (by decide)
      hcnCanonicalSubcubeFinset_subset_cluster hiso
  · exact minDegree_compl_finsetClosedNeighborFinset_of_iso_hypercubeGraph (by decide) (by decide)
      hcnCanonicalSubcubeFinset_subset_cluster hiso
  · exact exists_indistinguishable_goodNeighborFaultSets_hcnGraph (n := 3) (g := 2)
      (by decide) (by decide)

end Papers.arxiv_1812_00004

end
