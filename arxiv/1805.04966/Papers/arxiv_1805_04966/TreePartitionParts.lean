module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Estrada-Moreno, "On the
   $k$-partition dimension of graphs", arXiv:1805.04966, https://arxiv.org/abs/1805.04966.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1805_04966.TreeImprovedExcess

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Terminal-Branch Partition Pieces and $k = 1$ Tree Upper Bound

This module develops the terminal-branch partition pieces `partPiece` and distance separation
lemmas together with the $k = 1$ case of the improved upper bound on $\mathrm{pd}_k(T)$ from
Section 4.1 of `arXiv:1805.04966v1`.

## Main declarations

* `Papers.arxiv_1805_04966.nat_dist_lt_add`, `notMem_treeBranch_of_isMajorVertex`,
  `exists_other_exteriorMajor_of_ter_eq_two`
* `Papers.arxiv_1805_04966.kPartitionDim_tree_one_le_improved`
* `Papers.arxiv_1805_04966.partPiece`, `partPiece_subset`, `getVert_mem_partPiece`,
  `partPiece_nonempty`, `exists_mem_partPiece_of_mem_treeBranch`,
  `dist_ge_add_one_of_mem_partPiece`, `partPiece_disjoint_of_ne`,
  `setDist_partPiece_le`, `setDist_partPiece_of_notMem`,
  `setDist_partPiece_ne_of_lt_notMem`, `setDist_partPiece_lt_add_of_mem`,
  `setDist_partPiece_of_mem`, `partPiece_inj_eq_setDist_of_lt`

## Source correspondence

Supports `main.tex` (`arXiv:1805.04966v1`, Section 4.1,
Theorem 26 at `main.tex:554-617`).
-/

@[expose] public section

namespace Papers.arxiv_1805_04966

open SimpleGraph

section TreePartitionParts

variable {V : Type*}

/-- For positive naturals `1 ≤ a` and `1 ≤ b`, `Nat.dist a b < a + b`. -/
theorem nat_dist_lt_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.dist a b < a + b := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]; omega

/-- A major vertex `m` cannot lie on any terminal branch `treeBranch hT w u`. -/
theorem notMem_treeBranch_of_isMajorVertex {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {w m u : V} (hu : u ∈ terminalVertices T w) (hm : IsMajorVertex T m) :
    m ∉ treeBranch hT w u := by
  intro hmem
  rw [mem_treeBranch_iff] at hmem
  obtain ⟨_, _, hnoint⟩ := (isTerminalOf_iff_no_internal_major_of_isTree hT).mp hu
  have hsupp : m ∈ (hT.uniquePath u w).support := by
    rw [← hT.uniquePath_reverse w u, Walk.support_reverse, List.mem_reverse]
    exact hmem.1
  exact hnoint m hsupp hmem.2 hm

/-- Any exterior major vertex `w` with fewer than `3` terminal vertices admits another exterior
major vertex `w' ≠ w`. -/
theorem exists_other_exteriorMajor_of_ter_eq_two [Finite V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {w : V} (hw : w ∈ exteriorMajorSet T)
    (hter : terminalDegree T w < 3) : ∃ w' ∈ exteriorMajorSet T, w' ≠ w := by
  have hmaj : IsMajorVertex T w := hw.1
  classical
  have := Fintype.ofFinite V
  let U : Finset V := (Set.toFinite (terminalVertices T w)).toFinset
  have hU_card : U.card < 3 := by
    have hcoe : (U : Set V) = terminalVertices T w := Set.Finite.coe_toFinset _
    rwa [terminalDegree_def, ← hcoe, Set.ncard_coe_finset] at hter
  have hnb_card : 3 ≤ (T.neighborFinset w).card := by
    rw [card_neighborFinset_eq_degree]; exact hmaj
  let f : V → V := fun u ↦ (hT.uniquePath w u).snd
  have hf_lt : (U.image f).card < (T.neighborFinset w).card :=
    Finset.card_image_le.trans_lt (by omega)
  obtain ⟨c, hc_nb, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hf_lt
  have hc_child : hT.IsChild w w c :=
    ⟨(T.mem_neighborFinset w c).mp hc_nb, hT.isAncestor_root w c⟩
  have hmaj_c : ∃ m ∈ hT.sector w c, IsMajorVertex T m := by
    by_contra hno
    push Not at hno
    obtain ⟨u, hu_term, hu_sec, _⟩ := exists_terminal_in_child_sector hT hmaj hc_child hno
    have hu_U : u ∈ U := (Set.Finite.mem_toFinset _).mpr hu_term
    have hc_snd := (treeBranch_eq_sector_snd hT hu_term).1
    have h1 := (hT.mem_sector_ne_iff_existsUnique_child (o := w) (u := w) (v := u)).mp
      ⟨by simp, ne_of_mem_terminalVertices hu_term⟩
    have hce := ExistsUnique.unique h1 ⟨hc_snd, (hT.uniquePath w u).getVert_mem_support 1⟩
      ⟨hc_child, hu_sec⟩
    exact hc_not (Finset.mem_image.mpr ⟨u, hu_U, hce⟩)
  obtain ⟨w', hw'_ext, hw'_sec⟩ := exists_exteriorMajor_in_sector hT hmaj_c
  exact ⟨w', hw'_ext, fun h ↦ hT.notMem_sector_of_isChild hc_child (h ▸ hw'_sec)⟩

/-- Improved tree upper bound for `k = 1`:
`kPartitionDim T 1 ≤ (exteriorMajorSet T).ncard + treeImprovedExcess T 1 + 1`. -/
theorem kPartitionDim_tree_one_le_improved [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hnp : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    kPartitionDim T 1 ≤ (exteriorMajorSet T).ncard + treeImprovedExcess T 1 + 1 := by
  classical
  have hM := nonempty_exteriorMajorSet_of_isTree hT hnp
  rw [treeImprovedExcess_one hM]
  let Mfin : Finset V := (Set.toFinite (exteriorMajorSet T)).toFinset
  have hM_coe : (Mfin : Set V) = exteriorMajorSet T := Set.Finite.coe_toFinset _
  have hM_ncard : (exteriorMajorSet T).ncard = Mfin.card := by
    rw [← hM_coe, Set.ncard_coe_finset]
  let tau := maxTerminalDegree T
  have htau2 : 2 ≤ tau := two_le_maxTerminalDegree hM
  let U : V → Finset V := fun w ↦ (Set.toFinite (terminalVertices T w)).toFinset
  have hU_card : ∀ w : Mfin, (U w.1).card = terminalDegree T w.1 := fun w ↦ by
    have hcoe : (U w.1 : Set V) = terminalVertices T w.1 := Set.Finite.coe_toFinset _
    rw [terminalDegree_def, ← hcoe, Set.ncard_coe_finset]
  let u : (w : Mfin) → Fin (terminalDegree T w.1) → V := fun w j ↦
    ((U w.1).equivFin.symm (j.cast (hU_card w).symm)).1
  have hu_mem : ∀ (w : Mfin) (j : Fin (terminalDegree T w.1)),
      u w j ∈ terminalVertices T w.1 := fun w j ↦
    (Set.Finite.mem_toFinset _).mp ((U w.1).equivFin.symm (j.cast (hU_card w).symm)).2
  have hu_inj : ∀ (w : Mfin), Function.Injective (u w) := fun w j₁ j₂ heq ↦ by
    have h1 := (U w.1).equivFin.symm.injective (Subtype.ext heq)
    exact Fin.cast_injective _ h1
  have hu_surj : ∀ (w : Mfin) {v : V}, v ∈ terminalVertices T w.1 →
      ∃ j : Fin (terminalDegree T w.1), u w j = v := fun w {v} hv ↦ by
    let k := (U w.1).equivFin ⟨v, (Set.Finite.mem_toFinset _).mpr hv⟩
    refine ⟨k.cast (hU_card w), ?_⟩
    simp [u, k]
  let S : (w : Mfin) → Fin (terminalDegree T w.1) → Set V :=
    fun w j ↦ treeBranch hT w.1 (u w j)
  have hS_ne : ∀ (w : Mfin) (j : Fin (terminalDegree T w.1)), (S w j).Nonempty := fun w j ↦
    ⟨u w j, (hT.uniquePath w.1 (u w j)).end_mem_support,
      ne_of_mem_terminalVertices (hu_mem w j)⟩
  have hS_disj : ∀ {w₁ w₂ : Mfin} {j₁ : Fin (terminalDegree T w₁.1)}
      {j₂ : Fin (terminalDegree T w₂.1)}, (w₁ ≠ w₂ ∨ j₁.val ≠ j₂.val) →
      Disjoint (S w₁ j₁) (S w₂ j₂) := by
    intro w₁ w₂ j₁ j₂ hne
    apply disjoint_treeBranch hT (hu_mem w₁ j₁) (hu_mem w₂ j₂)
    rcases hne with hw | hj
    · exact Or.inl (fun h ↦ hw (Subtype.ext h))
    · by_cases hw : w₁ = w₂
      · subst hw; exact Or.inr fun h ↦ hj (congrArg Fin.val (hu_inj w₁ h))
      · exact Or.inl fun h ↦ hw (Subtype.ext h)
  let corePart : Mfin ⊕ Fin (tau - 2) → Set V
    | .inl w => S w ⟨0, by have := ((Set.Finite.mem_toFinset _).mp w.2).2; omega⟩
    | .inr j => ⋃ (w : Mfin) (hw : j.val + 2 < terminalDegree T w.1), S w ⟨j.val + 2, hw⟩
  let C : Set V := {x : V | ∀ a, x ∉ corePart a}
  let part : Mfin ⊕ Fin (tau - 2) ⊕ Unit → Set V
    | .inl w => corePart (.inl w)
    | .inr (.inl j) => corePart (.inr j)
    | .inr (.inr ()) => C
  have hcore_disj : ∀ {a₁ a₂ : Mfin ⊕ Fin (tau - 2)}, a₁ ≠ a₂ →
      Disjoint (corePart a₁) (corePart a₂) := by
    intro a₁ a₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases a₁ with w₁ | j₁ <;> rcases a₂ with w₂ | j₂
    · have hw : w₁ ≠ w₂ := fun h ↦ hne (congrArg Sum.inl h)
      exact Set.disjoint_left.mp (hS_disj (Or.inl hw)) hx₁ hx₂
    · simp only [corePart, Set.mem_iUnion] at hx₂
      obtain ⟨w₂, hw₂, hx₂⟩ := hx₂
      exact Set.disjoint_left.mp (hS_disj (Or.inr (by simp))) hx₁ hx₂
    · simp only [corePart, Set.mem_iUnion] at hx₁
      obtain ⟨w₁, hw₁, hx₁⟩ := hx₁
      exact Set.disjoint_left.mp (hS_disj (Or.inr (by simp))) hx₁ hx₂
    · have hj : j₁.val ≠ j₂.val := fun h ↦ hne (congrArg Sum.inr (Fin.ext h))
      simp only [corePart, Set.mem_iUnion] at hx₁ hx₂
      obtain ⟨w₁, hw₁, hx₁⟩ := hx₁
      obtain ⟨w₂, hw₂, hx₂⟩ := hx₂
      exact Set.disjoint_left.mp (hS_disj (Or.inr (by simp; omega))) hx₁ hx₂
  have hpart_disj : ∀ {i₁ i₂}, i₁ ≠ i₂ → Disjoint (part i₁) (part i₂) := by
    intro i₁ i₂ hne
    rcases i₁ with w₁ | (j₁ | ⟨⟩) <;> rcases i₂ with w₂ | (j₂ | ⟨⟩)
    · exact hcore_disj (a₁ := .inl w₁) (a₂ := .inl w₂) fun h ↦ hne (by cases h; rfl)
    · exact hcore_disj (a₁ := .inl w₁) (a₂ := .inr j₂) fun h ↦ by cases h
    · exact Set.disjoint_right.mpr fun x hxC hx1 ↦ hxC (.inl w₁) hx1
    · exact hcore_disj (a₁ := .inr j₁) (a₂ := .inl w₂) fun h ↦ by cases h
    · exact hcore_disj (a₁ := .inr j₁) (a₂ := .inr j₂) fun h ↦ hne (by cases h; rfl)
    · exact Set.disjoint_right.mpr fun x hxC hx1 ↦ hxC (.inr j₁) hx1
    · exact Set.disjoint_left.mpr fun x hxC hx2 ↦ hxC (.inl w₂) hx2
    · exact Set.disjoint_left.mpr fun x hxC hx2 ↦ hxC (.inr j₂) hx2
    · exact absurd rfl hne
  have hM_sub_C : ∀ w ∈ exteriorMajorSet T, w ∈ C := fun w hw a ha ↦ by
    rcases a with w' | j
    · exact notMem_treeBranch_of_isMajorVertex hT (hu_mem w' _) hw.1 ha
    · simp only [corePart, Set.mem_iUnion] at ha
      obtain ⟨w', _, ha'⟩ := ha
      exact notMem_treeBranch_of_isMajorVertex hT (hu_mem w' _) hw.1 ha'
  have hpart_ne : ∀ i, (part i).Nonempty := by
    rintro (w | j | ⟨⟩)
    · exact hS_ne w _
    · obtain ⟨w₀, hw₀, hmax⟩ := exists_mem_exteriorMajorSet_maxTerminalDegree hM
      let w₀M : Mfin := ⟨w₀, (Set.Finite.mem_toFinset _).mpr hw₀⟩
      have hj_lt : j.val + 2 < terminalDegree T w₀M.1 := by
        change j.val + 2 < terminalDegree T w₀
        rw [hmax]; omega
      obtain ⟨v, hv⟩ := hS_ne w₀M ⟨j.val + 2, hj_lt⟩
      exact ⟨v, Set.mem_iUnion.mpr ⟨w₀M, Set.mem_iUnion.mpr ⟨hj_lt, hv⟩⟩⟩
    · obtain ⟨w₀, hw₀⟩ := hM
      exact ⟨w₀, hM_sub_C w₀ hw₀⟩
  let P : Finset (Set V) := Finset.univ.image part
  have hP_part : Setoid.IsPartition (P : Set (Set V)) := by
    refine ⟨?_, fun x ↦ ?_⟩
    · simp only [P, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      rintro ⟨i, hi⟩
      obtain ⟨x, hx⟩ := hpart_ne i
      rw [hi] at hx; exact hx
    · have hex : ∃ i, x ∈ part i := by
        by_cases hcov : ∃ a, x ∈ corePart a
        · rcases hcov with ⟨w | j, hx⟩
          · exact ⟨.inl w, hx⟩
          · exact ⟨.inr (.inl j), hx⟩
        · push Not at hcov
          exact ⟨.inr (.inr ()), hcov⟩
      obtain ⟨i, hi⟩ := hex
      refine ⟨part i, ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩,
        fun Q ⟨hQP, hxQ⟩ ↦ ?_⟩
      simp only [P, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hQP
      obtain ⟨j, rfl⟩ := hQP
      by_cases hij : j = i
      · subst hij; rfl
      · exact False.elim (Set.disjoint_left.mp (hpart_disj hij) hxQ hi)
  have hP_card : P.card ≤ Mfin.card + (tau - 2) + 1 := by
    calc P.card ≤ (Finset.univ : Finset (Mfin ⊕ Fin (tau - 2) ⊕ Unit)).card :=
          Finset.card_image_le
      _ = Mfin.card + (tau - 2) + 1 := by simp [add_assoc]
  have hsetDist_S0_of_notMem : ∀ (w : Mfin) {z : V}, z ∉ corePart (.inl w) →
      setDist T z (corePart (.inl w)) = T.dist w.1 z + 1 := fun w {z} hz ↦ by
    let j0 : Fin (terminalDegree T w.1) :=
      ⟨0, by have := ((Set.Finite.mem_toFinset _).mp w.2).2; omega⟩
    let s1 := (hT.uniquePath w.1 (u w j0)).getVert 1
    have hdu : 1 ≤ T.dist w.1 (u w j0) :=
      hT.connected.pos_dist_of_ne (ne_of_mem_terminalVertices (hu_mem w j0)).symm
    have hs1_br : s1 ∈ corePart (.inl w) := by
      refine ⟨(hT.uniquePath w.1 (u w j0)).getVert_mem_support 1, fun heq ↦ ?_⟩
      have h0 : (hT.uniquePath w.1 (u w j0)).getVert 1 =
          (hT.uniquePath w.1 (u w j0)).getVert 0 := by simpa using heq
      have hlen : 1 ≤ (hT.uniquePath w.1 (u w j0)).length :=
        hdu.trans_eq (hT.uniquePath_length_eq_dist _ _).symm
      have := (hT.uniquePath_isPath w.1 (u w j0)).getVert_injOn hlen (Nat.zero_le _) h0
      omega
    have hs1_d : T.dist w.1 s1 = 1 := dist_uniquePath_getVert hT w.1 (u w j0) hdu
    have hle : setDist T z (corePart (.inl w)) ≤ T.dist w.1 z + 1 := by
      calc setDist T z (corePart (.inl w))
          ≤ T.dist z s1 := setDist_le_dist_of_connected hT.connected hs1_br
        _ = T.dist w.1 z + 1 := by
            rw [SimpleGraph.dist_comm (G := T) (u := z) (v := s1),
              dist_of_mem_treeBranch_of_notMem hT (hu_mem w j0) hs1_br hz,
              SimpleGraph.dist_comm (G := T) (u := s1) (v := w.1), hs1_d, add_comm]
    refine le_antisymm hle ((le_setDist_iff_of_connected hT.connected (hS_ne w j0)).mpr
      fun s hs ↦ ?_)
    have hpos : 1 ≤ T.dist s w.1 := hT.connected.pos_dist_of_ne hs.2
    rw [SimpleGraph.dist_comm (G := T) (u := z) (v := s),
      dist_of_mem_treeBranch_of_notMem hT (hu_mem w j0) hs hz,
      SimpleGraph.dist_comm (G := T) (u := w.1) (v := z)]
    omega
  have hsetDist_C : ∀ {w : Mfin} {j : Fin (terminalDegree T w.1)} {x : V},
      j.val ≠ 1 → x ∈ S w j → setDist T x C = T.dist w.1 x := fun {w j x} hj1 hx ↦ by
    have hwC : w.1 ∈ C := hM_sub_C w.1 ((Set.Finite.mem_toFinset _).mp w.2)
    have hle : setDist T x C ≤ T.dist w.1 x := by
      rw [SimpleGraph.dist_comm (G := T) (u := w.1) (v := x)]
      exact setDist_le_dist_of_connected hT.connected hwC
    have hdisj_SC : Disjoint (S w j) C := by
      rcases eq_or_ne j.val 0 with hj0 | hj0
      · have hj' : j = ⟨0, by have := ((Set.Finite.mem_toFinset _).mp w.2).2; omega⟩ :=
          Fin.ext hj0
        rw [hj']
        exact hpart_disj
          (by simp : (Sum.inl w : Mfin ⊕ Fin (tau - 2) ⊕ Unit) ≠ .inr (.inr ()))
      · have hw_tau : terminalDegree T w.1 ≤ tau :=
          terminalDegree_le_maxTerminalDegree ((Set.Finite.mem_toFinset _).mp w.2)
        have hj2 : j.val - 2 < tau - 2 := by omega
        let j' : Fin (tau - 2) := ⟨j.val - 2, hj2⟩
        have hj_eq : j = ⟨j'.val + 2, by dsimp [j']; omega⟩ := Fin.ext (by simp [j']; omega)
        rw [Set.disjoint_left]
        intro z hzS hzC
        apply hzC (.inr j')
        refine Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨by dsimp [j']; omega, ?_⟩⟩
        rwa [← hj_eq]
    have hC_ne : C.Nonempty := ⟨w.1, hwC⟩
    refine le_antisymm hle ((le_setDist_iff_of_connected hT.connected hC_ne).mpr fun c hc ↦ ?_)
    have hc_not : c ∉ S w j := Set.disjoint_right.mp hdisj_SC hc
    rw [dist_of_mem_treeBranch_of_notMem hT (hu_mem w j) hx hc_not,
      SimpleGraph.dist_comm (G := T) (u := x) (v := w.1)]
    omega
  have hP_gen : IsKPartitionGenerator T 1 (P : Set (Set V)) := by
    rw [isKPartitionGenerator_iff_same_part_of_le_two _ (by decide)]
    refine ⟨hP_part, fun Q hQP x y hxQ hyQ hxy ↦ ?_⟩
    have mkDist : ∀ i, setDist T x (part i) ≠ setDist T y (part i) →
        ∃ F : Finset (Set V), (F : Set (Set V)) ⊆ P ∧ F.card = 1 ∧
          ∀ R ∈ F, setEDist T x R ≠ setEDist T y R := fun i hne ↦ by
      refine ⟨{part i}, by simp [P], Finset.card_singleton _, fun R hR ↦ ?_⟩
      rw [Finset.mem_singleton.mp hR,
        ← coe_setDist_eq_setEDist_of_connected hT.connected x (hpart_ne i),
        ← coe_setDist_eq_setEDist_of_connected hT.connected y (hpart_ne i)]
      exact_mod_cast hne
    simp only [P, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hQP
    obtain ⟨i, rfl⟩ := hQP
    rcases i with w | j | ⟨⟩
    · let j0 : Fin (terminalDegree T w.1) :=
        ⟨0, by have := ((Set.Finite.mem_toFinset _).mp w.2).2; omega⟩
      have hxS : x ∈ S w j0 := hxQ
      have hyS : y ∈ S w j0 := hyQ
      have hdw : T.dist w.1 x ≠ T.dist w.1 y := fun h ↦ by
        have h1pos : 1 ≤ T.dist w.1 x := hT.connected.pos_dist_of_ne hxS.2.symm
        have h1le : T.dist w.1 x ≤ T.dist w.1 (u w j0) := by
          have := hT.dist_add_dist_eq_of_mem_uniquePath_support hxS.1
          omega
        exact hxy ((exists_unique_mem_treeBranch_dist_eq hT h1pos h1le).unique
          ⟨hxS, rfl⟩ ⟨hyS, h.symm⟩)
      exact mkDist (.inr (.inr ())) (by
        rw [hsetDist_C (by simp [j0]) hxS, hsetDist_C (by simp [j0]) hyS]; exact hdw)
    · simp only [part, corePart, Set.mem_iUnion] at hxQ hyQ
      obtain ⟨w₁, hw₁, hxS⟩ := hxQ
      obtain ⟨w₂, hw₂, hyS⟩ := hyQ
      by_cases hw : w₁ = w₂
      · subst hw
        have hdw : T.dist w₁.1 x ≠ T.dist w₁.1 y := fun h ↦ by
          have h1pos : 1 ≤ T.dist w₁.1 x := hT.connected.pos_dist_of_ne hxS.2.symm
          have h1le : T.dist w₁.1 x ≤ T.dist w₁.1 (u w₁ ⟨j.val + 2, hw₁⟩) := by
            have := hT.dist_add_dist_eq_of_mem_uniquePath_support hxS.1
            omega
          exact hxy ((exists_unique_mem_treeBranch_dist_eq hT h1pos h1le).unique
            ⟨hxS, rfl⟩ ⟨hyS, h.symm⟩)
        exact mkDist (.inr (.inr ())) (by
          rw [hsetDist_C (by simp) hxS, hsetDist_C (by simp) hyS]; exact hdw)
      · have hwne : w₁.1 ≠ w₂.1 := fun h ↦ hw (Subtype.ext h)
        have h1w₂ : w₂.1 ∉ S w₁ ⟨j.val + 2, hw₁⟩ :=
          notMem_treeBranch_of_isMajorVertex hT (hu_mem w₁ _)
            ((Set.Finite.mem_toFinset _).mp w₂.2).1
        have h2w₁ : w₁.1 ∉ S w₂ ⟨j.val + 2, hw₂⟩ :=
          notMem_treeBranch_of_isMajorVertex hT (hu_mem w₂ _)
            ((Set.Finite.mem_toFinset _).mp w₁.2).1
        have hd2x := dist_of_mem_treeBranch_of_notMem hT (hu_mem w₁ _) hxS h1w₂
        have hd1y := dist_of_mem_treeBranch_of_notMem hT (hu_mem w₂ _) hyS h2w₁
        have hpos : 1 ≤ T.dist w₁.1 w₂.1 := hT.connected.pos_dist_of_ne hwne
        rw [SimpleGraph.dist_comm (G := T) (u := x) (v := w₂.1),
          SimpleGraph.dist_comm (G := T) (u := x) (v := w₁.1)] at hd2x
        rw [SimpleGraph.dist_comm (G := T) (u := y) (v := w₁.1),
          SimpleGraph.dist_comm (G := T) (u := y) (v := w₂.1),
          SimpleGraph.dist_comm (G := T) (u := w₂.1) (v := w₁.1)] at hd1y
        have hx_not1 : x ∉ corePart (.inl w₁) := Set.disjoint_left.mp
          (hS_disj (Or.inr (by simp : (j.val + 2 : ℕ) ≠ 0))) hxS
        have hy_not1 : y ∉ corePart (.inl w₁) := Set.disjoint_left.mp
          (hS_disj (Or.inl (Ne.symm hw))) hyS
        have hx_not2 : x ∉ corePart (.inl w₂) := Set.disjoint_left.mp
          (hS_disj (Or.inl hw)) hxS
        have hy_not2 : y ∉ corePart (.inl w₂) := Set.disjoint_left.mp
          (hS_disj (Or.inr (by simp : (j.val + 2 : ℕ) ≠ 0))) hyS
        by_cases hlt1 : T.dist w₁.1 x < T.dist w₁.1 y
        · exact mkDist (.inl w₁) (by
            rw [hsetDist_S0_of_notMem w₁ hx_not1, hsetDist_S0_of_notMem w₁ hy_not1]; omega)
        · exact mkDist (.inl w₂) (by
            rw [hsetDist_S0_of_notMem w₂ hx_not2, hsetDist_S0_of_notMem w₂ hy_not2]; omega)
    · have hxC : x ∈ C := hxQ
      have hyC : y ∈ C := hyQ
      by_cases hex : ∃ w ∈ exteriorMajorSet T, T.dist w x ≠ T.dist w y
      · obtain ⟨w, hw, hdw⟩ := hex
        let wM : Mfin := ⟨w, (Set.Finite.mem_toFinset _).mpr hw⟩
        exact mkDist (.inl wM) (by
          rw [hsetDist_S0_of_notMem wM (hxC (.inl wM)),
            hsetDist_S0_of_notMem wM (hyC (.inl wM))]
          change T.dist w x + 1 ≠ T.dist w y + 1
          omega)
      · push Not at hex
        obtain ⟨w, hw, u₁, hu₁, u₂, hu₂, hu₁₂, hx_br, hy_br, _⟩ :=
          exists_branch_pair_of_forall_dist_eq hT hnp hxy hex
        let wM : Mfin := ⟨w, (Set.Finite.mem_toFinset _).mpr hw⟩
        obtain ⟨j₁, rfl⟩ := hu_surj wM hu₁
        obtain ⟨j₂, rfl⟩ := hu_surj wM hu₂
        have hj12 : j₁ ≠ j₂ := fun h ↦ hu₁₂ (congrArg (u wM) h)
        have hnot1 : ∀ {z : V} {j : Fin (terminalDegree T wM.1)},
            z ∈ C → z ∈ S wM j → j.val ≠ 1 → False := fun {z j} hzC hzS hj1 ↦ by
          rcases eq_or_ne j.val 0 with hj0 | hj0
          · have hj' : j = ⟨0, by have := hw.2; omega⟩ := Fin.ext hj0
            rw [hj'] at hzS
            exact hzC (.inl wM) hzS
          · have hw_tau : terminalDegree T wM.1 ≤ tau :=
              terminalDegree_le_maxTerminalDegree hw
            have hj2 : j.val - 2 < tau - 2 := by omega
            let j' : Fin (tau - 2) := ⟨j.val - 2, hj2⟩
            have hj_eq : j = ⟨j'.val + 2, by dsimp [j']; omega⟩ := Fin.ext (by simp [j']; omega)
            apply hzC (.inr j')
            refine Set.mem_iUnion.mpr ⟨wM, Set.mem_iUnion.mpr ⟨by dsimp [j']; omega, ?_⟩⟩
            rwa [← hj_eq]
        exfalso
        by_cases hj1 : j₁.val = 1
        · exact hnot1 hyC hy_br (fun h ↦ hj12 (Fin.ext (hj1.trans h.symm)))
        · exact hnot1 hxC hx_br hj1
  calc kPartitionDim T 1 ≤ P.card := kPartitionDim_le_of_isKPartitionGenerator hP_gen
    _ ≤ Mfin.card + (tau - 2) + 1 := hP_card
    _ = (exteriorMajorSet T).ncard + (maxTerminalDegree T - 2) + 1 := by rw [hM_ncard]

/-- Partition piece `partPiece hT w u cap l` along the terminal branch from `w` to `u`:
the singleton `{getVert (l + 1)}` for `l + 1 < cap`, or the remaining tail vertices at distance
`≥ cap` from `w` when `l + 1 = cap`. -/
noncomputable def partPiece {T : SimpleGraph V} (hT : T.IsTree) (w u : V) (cap l : ℕ) : Set V :=
  if l + 1 < cap then {(hT.uniquePath w u).getVert (l + 1)}
  else {z : V | z ∈ treeBranch hT w u ∧ cap ≤ T.dist w z}

/-- Definitional equation for `partPiece`. -/
theorem partPiece_def {T : SimpleGraph V} (hT : T.IsTree) (w u : V) (cap l : ℕ) :
    partPiece hT w u cap l =
      if l + 1 < cap then {(hT.uniquePath w u).getVert (l + 1)}
      else {z : V | z ∈ treeBranch hT w u ∧ cap ≤ T.dist w z} := rfl

/-- When `l + 1 < cap`, `partPiece hT w u cap l` is the singleton
`{(hT.uniquePath w u).getVert (l + 1)}`. -/
theorem partPiece_of_lt {T : SimpleGraph V} (hT : T.IsTree) (w u : V) {cap l : ℕ}
    (hl : l + 1 < cap) :
    partPiece hT w u cap l = {(hT.uniquePath w u).getVert (l + 1)} := by
  simp [partPiece, hl]

/-- Every piece `partPiece hT w u cap l` (`cap ≤ T.dist w u`) is contained in
`treeBranch hT w u`. -/
theorem partPiece_subset {T : SimpleGraph V} (hT : T.IsTree)
    {w u : V} {cap l : ℕ} (hcap : cap ≤ T.dist w u) :
    partPiece hT w u cap l ⊆ treeBranch hT w u := by
  intro z hz
  dsimp only [partPiece] at hz
  split_ifs at hz with h
  · rw [Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨(hT.uniquePath w u).getVert_mem_support (l + 1), fun heq ↦ ?_⟩
    have h0 : (hT.uniquePath w u).getVert (l + 1) = (hT.uniquePath w u).getVert 0 := by
      simpa using heq
    have hlen : l + 1 ≤ (hT.uniquePath w u).length :=
      (by omega : l + 1 ≤ T.dist w u).trans_eq (hT.uniquePath_length_eq_dist _ _).symm
    have := (hT.uniquePath_isPath w u).getVert_injOn hlen (Nat.zero_le _) h0
    omega
  · exact hz.1

/-- The vertex `(hT.uniquePath w u).getVert (l + 1)` belongs to `partPiece hT w u cap l`. -/
theorem getVert_mem_partPiece {T : SimpleGraph V} (hT : T.IsTree)
    {w u : V} {cap l : ℕ} (hl : l < cap) (hcap : cap ≤ T.dist w u) :
    (hT.uniquePath w u).getVert (l + 1) ∈ partPiece hT w u cap l := by
  dsimp only [partPiece]
  split_ifs with h
  · exact Set.mem_singleton _
  · have heq : l + 1 = cap := by omega
    refine ⟨⟨(hT.uniquePath w u).getVert_mem_support (l + 1), fun h0eq ↦ ?_⟩, ?_⟩
    · have h0 : (hT.uniquePath w u).getVert (l + 1) = (hT.uniquePath w u).getVert 0 := by
        simpa using h0eq
      have hlen : l + 1 ≤ (hT.uniquePath w u).length :=
        (by omega : l + 1 ≤ T.dist w u).trans_eq (hT.uniquePath_length_eq_dist _ _).symm
      have := (hT.uniquePath_isPath w u).getVert_injOn hlen (Nat.zero_le _) h0
      omega
    · rw [dist_uniquePath_getVert hT w u (by omega)]; exact heq.ge

/-- Every piece `partPiece hT w u cap l` (`l < cap ≤ T.dist w u`) is nonempty. -/
theorem partPiece_nonempty {T : SimpleGraph V} (hT : T.IsTree)
    {w u : V} {cap l : ℕ} (hl : l < cap) (hcap : cap ≤ T.dist w u) :
    (partPiece hT w u cap l).Nonempty :=
  ⟨_, getVert_mem_partPiece hT hl hcap⟩

/-- Every vertex in `treeBranch hT w u` belongs to `partPiece hT w u cap l` for some `l < cap`. -/
theorem exists_mem_partPiece_of_mem_treeBranch {T : SimpleGraph V}
    (hT : T.IsTree) {w u z : V} {cap : ℕ} (hcap1 : 1 ≤ cap) (hcap : cap ≤ T.dist w u)
    (hz : z ∈ treeBranch hT w u) : ∃ l < cap, z ∈ partPiece hT w u cap l := by
  have hz_pos : 1 ≤ T.dist w z := hT.connected.pos_dist_of_ne hz.2.symm
  have hz_le : T.dist w z ≤ T.dist w u := by
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support hz.1
    omega
  by_cases hlt : T.dist w z < cap
  · refine ⟨T.dist w z - 1, by omega, ?_⟩
    dsimp only [partPiece]
    simp only [show T.dist w z - 1 + 1 < cap by omega, ↓reduceIte]
    have huniq := (exists_unique_mem_treeBranch_dist_eq hT hz_pos hz_le).unique
      ⟨hz, rfl⟩ ⟨partPiece_subset hT hcap
        (getVert_mem_partPiece hT (by omega : T.dist w z - 1 < cap) hcap),
        by rw [dist_uniquePath_getVert hT w u (by omega)]; omega⟩
    rw [Set.mem_singleton_iff]
    simpa [show T.dist w z - 1 + 1 = T.dist w z by omega] using huniq
  · refine ⟨cap - 1, by omega, ?_⟩
    dsimp only [partPiece]
    simp only [show ¬ (cap - 1 + 1 < cap) by omega, ↓reduceIte]
    exact ⟨hz, by omega⟩

/-- Every vertex in `partPiece hT w u cap l` has distance at least `l + 1` from `w`. -/
theorem dist_ge_add_one_of_mem_partPiece {T : SimpleGraph V} (hT : T.IsTree)
    {w u z : V} {cap l : ℕ} (hl : l < cap) (hcap : cap ≤ T.dist w u)
    (hz : z ∈ partPiece hT w u cap l) : l + 1 ≤ T.dist w z := by
  dsimp only [partPiece] at hz
  split_ifs at hz with h
  · rw [Set.mem_singleton_iff] at hz
    rw [hz, dist_uniquePath_getVert hT w u (by omega)]
  · have := hz.2; omega

/-- Distinct pieces `partPiece hT w u cap l₁` and `partPiece hT w u cap l₂` (`l₁ ≠ l₂`) on the
same branch are disjoint. -/
theorem partPiece_disjoint_of_ne {T : SimpleGraph V} (hT : T.IsTree)
    {w u : V} {cap l₁ l₂ : ℕ} (hl₁ : l₁ < cap) (hl₂ : l₂ < cap) (hcap : cap ≤ T.dist w u)
    (hne : l₁ ≠ l₂) : Disjoint (partPiece hT w u cap l₁) (partPiece hT w u cap l₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  dsimp only [partPiece] at hz₁ hz₂
  split_ifs at hz₁ hz₂ with h1 h2 h2
  · rw [Set.mem_singleton_iff] at hz₁ hz₂
    have hd1 : T.dist w z = l₁ + 1 := by
      rw [hz₁, dist_uniquePath_getVert hT w u (by omega)]
    have hd2 : T.dist w z = l₂ + 1 := by
      rw [hz₂, dist_uniquePath_getVert hT w u (by omega)]
    omega
  · rw [Set.mem_singleton_iff] at hz₁
    have hd1 : T.dist w z = l₁ + 1 := by
      rw [hz₁, dist_uniquePath_getVert hT w u (by omega)]
    have := hz₂.2
    omega
  · rw [Set.mem_singleton_iff] at hz₂
    have hd2 : T.dist w z = l₂ + 1 := by
      rw [hz₂, dist_uniquePath_getVert hT w u (by omega)]
    have := hz₁.2
    omega
  · omega

/-- Upper bound `setDist T x (partPiece hT w u cap l) ≤ T.dist w x + (l + 1)` valid for every
vertex `x`. -/
theorem setDist_partPiece_le {T : SimpleGraph V} (hT : T.IsTree)
    {w u x : V} {cap l : ℕ} (hl : l < cap) (hcap : cap ≤ T.dist w u) :
    setDist T x (partPiece hT w u cap l) ≤ T.dist w x + (l + 1) := by
  let z₀ := (hT.uniquePath w u).getVert (l + 1)
  have hz₀ : z₀ ∈ partPiece hT w u cap l := getVert_mem_partPiece hT hl hcap
  have htri : T.dist x z₀ ≤ T.dist x w + T.dist w z₀ := hT.connected.dist_triangle
  have hdz₀ : T.dist w z₀ = l + 1 := dist_uniquePath_getVert hT w u (by omega)
  rw [SimpleGraph.dist_comm (G := T) (u := x) (v := w), hdz₀] at htri
  exact (setDist_le_dist_of_connected hT.connected hz₀).trans htri

/-- Exact formula `setDist T y (partPiece hT w u cap l) = T.dist w y + (l + 1)` for every vertex
`y ∉ treeBranch hT w u`. -/
theorem setDist_partPiece_of_notMem {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {w u y : V} (hu : u ∈ terminalVertices T w) {cap l : ℕ}
    (hl : l < cap) (hcap : cap ≤ T.dist w u) (hy : y ∉ treeBranch hT w u) :
    setDist T y (partPiece hT w u cap l) = T.dist w y + (l + 1) := by
  refine le_antisymm (setDist_partPiece_le hT hl hcap) ?_
  refine (le_setDist_iff_of_connected hT.connected (partPiece_nonempty hT hl hcap)).mpr
    fun z hz ↦ ?_
  have hz_br := partPiece_subset hT hcap hz
  have hzd := dist_ge_add_one_of_mem_partPiece hT hl hcap hz
  rw [SimpleGraph.dist_comm (G := T) (u := y) (v := z),
    dist_of_mem_treeBranch_of_notMem hT hu hz_br hy,
    SimpleGraph.dist_comm (G := T) (u := z) (v := w)]
  omega

/-- Half-space separation on a branch piece: if `T.dist w x < T.dist w y` and
`y ∉ treeBranch hT w u`, then `partPiece hT w u cap l` distinguishes `x` and `y`. -/
theorem setDist_partPiece_ne_of_lt_notMem {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {w u x y : V} (hu : u ∈ terminalVertices T w) {cap l : ℕ}
    (hl : l < cap) (hcap : cap ≤ T.dist w u) (hlt : T.dist w x < T.dist w y)
    (hy : y ∉ treeBranch hT w u) :
    setDist T x (partPiece hT w u cap l) ≠ setDist T y (partPiece hT w u cap l) := by
  have hx := setDist_partPiece_le hT hl hcap (x := x)
  have hy_eq := setDist_partPiece_of_notMem hT hu hl hcap hy
  omega

/-- Strict inequality `setDist T x (partPiece hT w u cap l) < T.dist w x + (l + 1)` when
`x ∈ treeBranch hT w u`. -/
theorem setDist_partPiece_lt_add_of_mem {T : SimpleGraph V} (hT : T.IsTree)
    {w u x : V} {cap l : ℕ} (hl : l < cap) (hcap : cap ≤ T.dist w u)
    (hx : x ∈ treeBranch hT w u) :
    setDist T x (partPiece hT w u cap l) < T.dist w x + (l + 1) := by
  let z₀ := (hT.uniquePath w u).getVert (l + 1)
  have hz₀_mem := getVert_mem_partPiece hT hl hcap
  have hz₀_br := partPiece_subset hT hcap hz₀_mem
  have hdz₀ : T.dist w z₀ = l + 1 := dist_uniquePath_getVert hT w u (by omega)
  have hdxz : T.dist x z₀ = Nat.dist (T.dist w x) (l + 1) := by
    rw [dist_of_mem_treeBranch_both hT hx hz₀_br, hdz₀]
  have hx_pos : 1 ≤ T.dist w x := hT.connected.pos_dist_of_ne hx.2.symm
  exact (setDist_le_dist_of_connected hT.connected hz₀_mem).trans_lt
    (hdxz.symm ▸ nat_dist_lt_add hx_pos (by omega))

/-- Exact value of `setDist T y (partPiece hT w u cap l)` when `y ∈ treeBranch hT w u`. -/
theorem setDist_partPiece_of_mem {T : SimpleGraph V} (hT : T.IsTree)
    {w u y : V} {cap l : ℕ} (hl : l < cap) (hcap : cap ≤ T.dist w u)
    (hy : y ∈ treeBranch hT w u) :
    setDist T y (partPiece hT w u cap l) =
      if l + 1 < cap then Nat.dist (T.dist w y) (l + 1)
      else if cap ≤ T.dist w y then 0 else cap - T.dist w y := by
  split_ifs with h1 h2
  · dsimp only [partPiece]
    simp only [h1, ↓reduceIte, setDist_singleton]
    have hz₀_br := partPiece_subset hT hcap (getVert_mem_partPiece hT hl hcap)
    have hdz₀ : T.dist w ((hT.uniquePath w u).getVert (l + 1)) = l + 1 :=
      dist_uniquePath_getVert hT w u (by omega)
    rw [dist_of_mem_treeBranch_both hT hy hz₀_br, hdz₀]
  · have hy_mem : y ∈ partPiece hT w u cap l := by
      dsimp only [partPiece]
      simp only [h1, ↓reduceIte]
      exact ⟨hy, h2⟩
    exact (setDist_eq_zero_iff_of_connected hT.connected (partPiece_nonempty hT hl hcap)).mpr hy_mem
  · have hle_cap : T.dist w y < cap := lt_of_not_ge h2
    have hcap_eq : l + 1 = cap := by omega
    let z₀ := (hT.uniquePath w u).getVert (l + 1)
    have hz₀_mem := getVert_mem_partPiece hT hl hcap
    have hz₀_br := partPiece_subset hT hcap hz₀_mem
    have hdz₀ : T.dist w z₀ = cap := by
      rw [dist_uniquePath_getVert hT w u (by omega), hcap_eq]
    have hup : setDist T y (partPiece hT w u cap l) ≤ cap - T.dist w y := by
      calc setDist T y (partPiece hT w u cap l)
          ≤ T.dist y z₀ := setDist_le_dist_of_connected hT.connected hz₀_mem
        _ = Nat.dist (T.dist w y) cap := by rw [dist_of_mem_treeBranch_both hT hy hz₀_br, hdz₀]
        _ = cap - T.dist w y := Nat.dist_eq_sub_of_le hle_cap.le
    refine le_antisymm hup ((le_setDist_iff_of_connected hT.connected
      (partPiece_nonempty hT hl hcap)).mpr fun z hz ↦ ?_)
    have hz_br := partPiece_subset hT hcap hz
    have hzd := dist_ge_add_one_of_mem_partPiece hT hl hcap hz
    rw [dist_of_mem_treeBranch_both hT hy hz_br,
      Nat.dist_eq_sub_of_le (by omega : T.dist w y ≤ T.dist w z)]
    omega

/-- When `1 ≤ T.dist w x < T.dist w y` and `y ∈ treeBranch hT w u`, at most one piece
`partPiece hT w u cap l` (`l < cap`) can give equal `setDist` to `x` and `y`. -/
theorem partPiece_inj_eq_setDist_of_lt {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {w u x y : V} (hu : u ∈ terminalVertices T w) (hx_pos : 1 ≤ T.dist w x)
    (hxy : T.dist w x < T.dist w y) (hy : y ∈ treeBranch hT w u)
    {cap l₁ l₂ : ℕ} (hcap : cap ≤ T.dist w u) (hl₁ : l₁ < cap) (hl₂ : l₂ < cap)
    (heq₁ : setDist T x (partPiece hT w u cap l₁) = setDist T y (partPiece hT w u cap l₁))
    (heq₂ : setDist T x (partPiece hT w u cap l₂) = setDist T y (partPiece hT w u cap l₂)) :
    l₁ = l₂ := by
  by_cases hx : x ∈ treeBranch hT w u
  · have H : ∀ {l : ℕ}, l < cap →
        setDist T x (partPiece hT w u cap l) = setDist T y (partPiece hT w u cap l) →
        (l + 1 < cap ∧ T.dist w x < l + 1 ∧ 2 * (l + 1) = T.dist w x + T.dist w y) ∨
          (l + 1 = cap ∧ cap ≤ T.dist w x) := by
      intro l hl heq
      rw [setDist_partPiece_of_mem hT hl hcap hx, setDist_partPiece_of_mem hT hl hcap hy] at heq
      by_cases hlt : l + 1 < cap
      · simp only [hlt, ↓reduceIte] at heq
        rcases le_total (T.dist w x) (l + 1) with hxl | hxl <;>
          rcases le_total (T.dist w y) (l + 1) with hyl | hyl
        · have := Nat.dist_eq_sub_of_le hxl; have := Nat.dist_eq_sub_of_le hyl; omega
        · have h1 := Nat.dist_eq_sub_of_le hxl
          have h2 : Nat.dist (T.dist w y) (l + 1) = T.dist w y - (l + 1) := by
            rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hyl]
          omega
        · have h1 : Nat.dist (T.dist w x) (l + 1) = T.dist w x - (l + 1) := by
            rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hxl]
          have := Nat.dist_eq_sub_of_le hyl; omega
        · have h1 : Nat.dist (T.dist w x) (l + 1) = T.dist w x - (l + 1) := by
            rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hxl]
          have h2 : Nat.dist (T.dist w y) (l + 1) = T.dist w y - (l + 1) := by
            rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hyl]
          omega
      · simp only [hlt, ↓reduceIte] at heq
        refine Or.inr ⟨by omega, ?_⟩
        split_ifs at heq with hxc hyc hyc <;> omega
    rcases H hl₁ heq₁ with ⟨_, _, h2₁⟩ | ⟨hcap₁, hxc₁⟩ <;>
      rcases H hl₂ heq₂ with ⟨_, _, h2₂⟩ | ⟨hcap₂, hxc₂⟩ <;> omega
  · have H : ∀ {l : ℕ}, l < cap →
        setDist T x (partPiece hT w u cap l) = setDist T y (partPiece hT w u cap l) →
        2 * (l + 1) + T.dist w x = T.dist w y := by
      intro l hl heq
      rw [setDist_partPiece_of_notMem hT hu hl hcap hx,
        setDist_partPiece_of_mem hT hl hcap hy] at heq
      by_cases hlt : l + 1 < cap
      · simp only [hlt, ↓reduceIte] at heq
        rcases le_total (T.dist w y) (l + 1) with hyl | hyl
        · rw [Nat.dist_eq_sub_of_le hyl] at heq; omega
        · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hyl] at heq; omega
      · simp only [hlt, ↓reduceIte] at heq
        by_cases hcy : cap ≤ T.dist w y
        · simp only [hcy, ↓reduceIte] at heq; omega
        · simp only [hcy, ↓reduceIte] at heq; omega
    have h1 := H hl₁ heq₁
    have h2 := H hl₂ heq₂
    omega

end TreePartitionParts

end Papers.arxiv_1805_04966
