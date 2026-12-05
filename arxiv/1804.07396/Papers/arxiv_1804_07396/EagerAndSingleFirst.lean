module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Making Change in 2048",
   arXiv:1804.07396, https://arxiv.org/abs/1804.07396. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_07396.PlayOps

/-!
# Eager Sequences and the Single-Tile-First Strategy

This module formalizes the first two core structural results of Section 3 of David Eppstein,
*"Making Change in 2048"* (`arXiv:1804.07396`):

* Observation `obs:eager` (`main.tex:155-158`): every reachable position of `AGG(n, A)` can be
  reached by an eager sequence of steps (`exists_eager_play_of_play`,
  `all_sequences_can_be_made_eager`).
* Lemma `lem:stf` (`main.tex:160-167`): every nonempty reachable position `P` in `AGG(n + 1, A)`
  can be reached by first reaching a single-tile position with value `v` in some occupied cell `c`
  of `P`, and then reaching the remaining `n`-cell position `P.removeCell c` in `AGG(n, A)`
  (`single_tile_first_strategy`, `single_tile_first_play`).
-/

public section

namespace Papers.arxiv_1804_07396

/-! ### Observation (`obs:eager`): All sequences can be made eager -/

private theorem merge_fixed_of_ne_target_of_eager {n : ℕ} {A : Set ℕ} {a : ℕ}
    {P Q : Position n A} (s : Step n A a P Q) (hs : s.IsEager)
    {j : Fin n} (hjd : s.merge.target j ≠ s.merge.target s.place) :
    Q.cells j = P.cells j := by
  set P₁ := P.placeTile s.place a s.ha
  set d := s.merge.target s.place
  have hs' := (Step.isEager_iff s).mp hs
  have hjne : j ≠ s.place := by
    rintro rfl
    exact hjd rfl
  have hP1j : P₁.cells j = P.cells j := Position.placeTile_cells_ne P hjne a s.ha
  rw [s.merge.result_eq j]
  by_cases hj : P₁.cells j = none
  · have hnot : ¬(P₁.cells j ≠ none ∧ s.merge.target j = j) := fun h ↦ h.1 hj
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), ← hP1j, hj]
  · have hfix : s.merge.target j = j := by
      by_contra hne
      exact hjd (hs' j hj hne)
    have hcond : P₁.cells j ≠ none ∧ s.merge.target j = j := ⟨hj, hfix⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    have hfilt : Finset.univ.filter (fun i ↦ P₁.cells i ≠ none ∧ s.merge.target i = j) = {j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hmi⟩
        by_contra hij
        have hne : s.merge.target i ≠ i := by rw [hmi]; exact Ne.symm hij
        have := hs' i hi hne
        exact hjd (hfix.trans (hmi.symm.trans this))
      · rintro rfl
        exact ⟨hj, hfix⟩
    rw [hfilt, Finset.sum_singleton, ← hP1j]
    exact (P₁.cells_eq_some_tileVal hj).symm

/-- Pulling all merges disjoint from the newly placed tile `s.place` out of step `s` into a
pre-merge `m_other` on `P`, leaving an eager step `s_eager` from the intermediate position `R`
to `Q`. -/
private theorem step_split_eager {n : ℕ} {A : Set ℕ} {a : ℕ} {P Q : Position n A}
    (s : Step n A a P Q) :
    ∃ (R : Position n A) (_ : MergeOp n A P R) (s' : Step n A a R Q), s'.IsEager := by
  set P₁ := P.placeTile s.place a s.ha
  set d := s.merge.target s.place
  let tgtOther : Fin n → Fin n := fun i ↦
    if P.cells i ≠ none ∧ s.merge.target i ≠ d then s.merge.target i else i
  have htgt_ne_place : ∀ i, P.cells i ≠ none → s.merge.target i ≠ d →
      s.merge.target i ≠ s.place := by
    intro i hi hne heq
    have hi1 : P₁.cells i ≠ none := by
      have hip : i ≠ s.place := by rintro rfl; exact hi s.place_empty
      rwa [Position.placeTile_cells_ne P hip a s.ha]
    have hidem := s.merge.target_idem i hi1
    rw [heq] at hidem
    exact hne (heq.trans hidem.symm)
  have hP1_of_P : ∀ i, P.cells i ≠ none → P₁.cells i = P.cells i := by
    intro i hi
    have hip : i ≠ s.place := by rintro rfl; exact hi s.place_empty
    exact Position.placeTile_cells_ne P hip a s.ha
  have htgt_occ : ∀ i, P.cells i ≠ none → P.cells (tgtOther i) ≠ none := by
    intro i hi
    by_cases hne : s.merge.target i ≠ d
    · have hcond : P.cells i ≠ none ∧ s.merge.target i ≠ d := ⟨hi, hne⟩
      change P.cells (if P.cells i ≠ none ∧ s.merge.target i ≠ d then s.merge.target i else i) ≠
        none
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      have hi1 : P₁.cells i ≠ none := by rwa [hP1_of_P i hi]
      have hocc1 := s.merge.target_occupied i hi1
      have hnep := htgt_ne_place i hi hne
      rwa [Position.placeTile_cells_ne P hnep a s.ha] at hocc1
    · have hnot : ¬(P.cells i ≠ none ∧ s.merge.target i ≠ d) := fun h ↦ hne h.2
      change P.cells (if P.cells i ≠ none ∧ s.merge.target i ≠ d then s.merge.target i else i) ≠
        none
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      exact hi
  have htgt_idem : ∀ i, P.cells i ≠ none → tgtOther (tgtOther i) = tgtOther i := by
    intro i hi
    by_cases hne : s.merge.target i ≠ d
    · have hcond : P.cells i ≠ none ∧ s.merge.target i ≠ d := ⟨hi, hne⟩
      have hi1 : P₁.cells i ≠ none := by rwa [hP1_of_P i hi]
      have hti : tgtOther i = s.merge.target i := by
        simp only [tgtOther]
        exact ite_eq_left_of_eq_true _ _ (eq_true hcond)
      have hocc : P.cells (s.merge.target i) ≠ none := by rw [← hti]; exact htgt_occ i hi
      have hidem : s.merge.target (s.merge.target i) = s.merge.target i := s.merge.target_idem i hi1
      rw [hti]
      simp only [tgtOther]
      have hcond2 : P.cells (s.merge.target i) ≠ none ∧ s.merge.target (s.merge.target i) ≠ d :=
        ⟨hocc, by rwa [hidem]⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond2), hidem]
    · have hnot : ¬(P.cells i ≠ none ∧ s.merge.target i ≠ d) := fun h ↦ hne h.2
      have hti : tgtOther i = i := by
        simp only [tgtOther]
        exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
      rw [hti, hti]
  have hfilt_ne_d : ∀ j, P.cells j ≠ none → s.merge.target j ≠ d → s.merge.target j = j →
      Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ tgtOther i = j) =
      Finset.univ.filter (fun i ↦ P₁.cells i ≠ none ∧ s.merge.target i = j) := by
    intro j hj hjd hjj
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, hti⟩
      have hi1 : P₁.cells i ≠ none := by rwa [hP1_of_P i hi]
      by_cases hid : s.merge.target i ≠ d
      · have hcond : P.cells i ≠ none ∧ s.merge.target i ≠ d := ⟨hi, hid⟩
        have : tgtOther i = s.merge.target i := by
          simp only [tgtOther]; exact ite_eq_left_of_eq_true _ _ (eq_true hcond)
        rw [this] at hti
        exact ⟨hi1, hti⟩
      · have hnot : ¬(P.cells i ≠ none ∧ s.merge.target i ≠ d) := fun h ↦ hid h.2
        have : tgtOther i = i := by
          simp only [tgtOther]; exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
        rw [this] at hti
        subst hti
        exact absurd (not_not.mp hid) hjd
    · rintro ⟨hi1, hmi⟩
      have hip : i ≠ s.place := by
        rintro rfl
        exact hjd (hjj.trans hmi.symm)
      have hi : P.cells i ≠ none := by rwa [Position.placeTile_cells_ne P hip a s.ha] at hi1
      have hid : s.merge.target i ≠ d := by rw [hmi]; exact hjj ▸ hjd
      have hcond : P.cells i ≠ none ∧ s.merge.target i ≠ d := ⟨hi, hid⟩
      refine ⟨hi, ?_⟩
      simp only [tgtOther]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hmi]
  have hfilt_eq_d : ∀ j, P.cells j ≠ none → s.merge.target j = d →
      Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ tgtOther i = j) = {j} := by
    intro j hj hjd
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hti⟩
      by_cases hid : s.merge.target i ≠ d
      · have hcond : P.cells i ≠ none ∧ s.merge.target i ≠ d := ⟨hi, hid⟩
        have : tgtOther i = s.merge.target i := by
          simp only [tgtOther]; exact ite_eq_left_of_eq_true _ _ (eq_true hcond)
        rw [this] at hti
        have hi1 : P₁.cells i ≠ none := by rwa [hP1_of_P i hi]
        have hidem := s.merge.target_idem i hi1
        rw [hti, hjd] at hidem
        exact absurd (hti.trans hidem.symm) hid
      · have hnot : ¬(P.cells i ≠ none ∧ s.merge.target i ≠ d) := fun h ↦ hid h.2
        have : tgtOther i = i := by
          simp only [tgtOther]; exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
        rwa [this] at hti
    · rintro rfl
      have hnot : ¬(P.cells i ≠ none ∧ s.merge.target i ≠ d) := fun h ↦ h.2 hjd
      refine ⟨hj, ?_⟩
      simp only [tgtOther]
      exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
  have hsum_mem_other : ∀ j, P.cells j ≠ none → tgtOther j = j →
      (∑ i ∈ Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ tgtOther i = j), P.tileVal i) ∈ A := by
    intro j hj htj
    by_cases hjd : s.merge.target j = d
    · rw [hfilt_eq_d j hj hjd, Finset.sum_singleton]
      exact P.tileVal_mem_of_ne_none hj
    · have hcond : P.cells j ≠ none ∧ s.merge.target j ≠ d := ⟨hj, hjd⟩
      have hjj : s.merge.target j = j := by
        simp only [tgtOther] at htj
        rwa [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at htj
      rw [hfilt_ne_d j hj hjd hjj]
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i ↦ P₁.cells i ≠ none ∧ s.merge.target i = j),
          P.tileVal i =
        ∑ i ∈ Finset.univ.filter (fun i ↦ P₁.cells i ≠ none ∧ s.merge.target i = j),
          P₁.tileVal i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hip : i ≠ s.place := by rintro rfl; exact hjd (hjj.trans hi.2.symm)
        exact (Position.placeTile_tileVal_ne P hip a s.ha).symm
      rw [hcongr]
      have hj1 : P₁.cells j ≠ none := by rwa [hP1_of_P j hj]
      exact s.merge.sum_mem j hj1 hjj
  let R : Position n A :=
    { cells := fun j ↦
        if P.cells j ≠ none ∧ tgtOther j = j then
          some (∑ i ∈ Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ tgtOther i = j), P.tileVal i)
        else none
      valid := by
        intro j v hv
        split_ifs at hv with hc
        · cases hv
          exact hsum_mem_other j hc.1 hc.2 }
  let mOther : MergeOp n A P R :=
    { target := tgtOther
      target_occupied := htgt_occ
      target_idem := htgt_idem
      target_of_none := fun i hi ↦ by
        have hnot : ¬(P.cells i ≠ none ∧ s.merge.target i ≠ d) := fun h ↦ h.1 hi
        simp only [tgtOther]
        exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
      sum_mem := hsum_mem_other
      result_eq := fun _ ↦ rfl }
  have hR_place : R.cells s.place = none := by
    have hnot : ¬(P.cells s.place ≠ none ∧ tgtOther s.place = s.place) := fun h ↦ h.1 s.place_empty
    change (if P.cells s.place ≠ none ∧ tgtOther s.place = s.place then _ else none) = none
    exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
  set R₁ := R.placeTile s.place a s.ha
  have hR1_of_eq_d : ∀ i, s.merge.target i = d → R₁.cells i = P₁.cells i := by
    intro i hid
    by_cases hip : i = s.place
    · subst hip; simp [R₁, P₁]
    · rw [Position.placeTile_cells_ne R hip a s.ha, Position.placeTile_cells_ne P hip a s.ha]
      by_cases hi : P.cells i = none
      · have hnot : ¬(P.cells i ≠ none ∧ tgtOther i = i) := fun h ↦ h.1 hi
        change (if P.cells i ≠ none ∧ tgtOther i = i then _ else none) = P.cells i
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), hi]
      · have hnot : ¬(P.cells i ≠ none ∧ s.merge.target i ≠ d) := fun h ↦ h.2 hid
        have hti : tgtOther i = i := by
          simp only [tgtOther]; exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
        have hcond : P.cells i ≠ none ∧ tgtOther i = i := ⟨hi, hti⟩
        change (if P.cells i ≠ none ∧ tgtOther i = i then _ else none) = P.cells i
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hfilt_eq_d i hi hid, Finset.sum_singleton]
        exact (P.cells_eq_some_tileVal hi).symm
  have hR1_of_ne_d : ∀ i, s.merge.target i ≠ d → R₁.cells i = Q.cells i := by
    intro i hid
    have hip : i ≠ s.place := by rintro rfl; exact hid rfl
    rw [Position.placeTile_cells_ne R hip a s.ha, s.merge.result_eq i]
    have hiff : (P.cells i ≠ none ∧ tgtOther i = i) ↔
        (P₁.cells i ≠ none ∧ s.merge.target i = i) := by
      rw [Position.placeTile_cells_ne P hip a s.ha]
      constructor
      · rintro ⟨hi, hti⟩
        have hcond : P.cells i ≠ none ∧ s.merge.target i ≠ d := ⟨hi, hid⟩
        simp only [tgtOther] at hti
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hti
        exact ⟨hi, hti⟩
      · rintro ⟨hi, hmi⟩
        have hcond : P.cells i ≠ none ∧ s.merge.target i ≠ d := ⟨hi, hid⟩
        refine ⟨hi, ?_⟩
        simp only [tgtOther]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hmi]
    by_cases hcond : P₁.cells i ≠ none ∧ s.merge.target i = i
    · have hcond' := hiff.mpr hcond
      change (if P.cells i ≠ none ∧ tgtOther i = i then _ else none) = _
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
          ite_eq_left_of_eq_true _ _ (eq_true hcond')]
      congr 1
      have hi : P.cells i ≠ none := hcond'.1
      rw [hfilt_ne_d i hi hid hcond.2]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hkp : k ≠ s.place := by rintro rfl; exact hid (hcond.2.trans hk.2.symm)
      exact (Position.placeTile_tileVal_ne P hkp a s.ha).symm
    · have hcond' := mt hiff.mp hcond
      change (if P.cells i ≠ none ∧ tgtOther i = i then _ else none) = _
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
          ite_eq_right_of_eq_false _ _ (eq_false hcond')]
  have hd_idem : s.merge.target d = d := s.merge.target_idem s.place (by simp)
  have hd_occ1 : P₁.cells d ≠ none := s.merge.target_occupied s.place (by simp)
  have hd_occR1 : R₁.cells d ≠ none := by rwa [hR1_of_eq_d d hd_idem]
  let tgtEager : Fin n → Fin n := fun i ↦
    if R₁.cells i ≠ none ∧ s.merge.target i = d then d else i
  have hfilt_eager_d : Finset.univ.filter (fun i ↦ R₁.cells i ≠ none ∧ tgtEager i = d) =
      Finset.univ.filter (fun i ↦ P₁.cells i ≠ none ∧ s.merge.target i = d) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, hti⟩
      by_cases hid : s.merge.target i = d
      · rw [hR1_of_eq_d i hid] at hi
        exact ⟨hi, hid⟩
      · have hnot : ¬(R₁.cells i ≠ none ∧ s.merge.target i = d) := fun h ↦ hid h.2
        simp only [tgtEager] at hti
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hti
        subst hti
        exact absurd hd_idem hid
    · rintro ⟨hi1, hid⟩
      have hiR : R₁.cells i ≠ none := by rwa [hR1_of_eq_d i hid]
      have hcond : R₁.cells i ≠ none ∧ s.merge.target i = d := ⟨hiR, hid⟩
      refine ⟨hiR, ?_⟩
      simp only [tgtEager]
      exact ite_eq_left_of_eq_true _ _ (eq_true hcond)
  have hfilt_eager_ne : ∀ j, R₁.cells j ≠ none → j ≠ d → s.merge.target j ≠ d →
      Finset.univ.filter (fun i ↦ R₁.cells i ≠ none ∧ tgtEager i = j) = {j} := by
    intro j hj hjd hmj
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hti⟩
      by_cases hid : s.merge.target i = d
      · have hcond : R₁.cells i ≠ none ∧ s.merge.target i = d := ⟨hi, hid⟩
        simp only [tgtEager] at hti
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hti
        exact absurd hti.symm hjd
      · have hnot : ¬(R₁.cells i ≠ none ∧ s.merge.target i = d) := fun h ↦ hid h.2
        simp only [tgtEager] at hti
        rwa [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hti
    · rintro rfl
      have hnot : ¬(R₁.cells i ≠ none ∧ s.merge.target i = d) := fun h ↦ hmj h.2
      refine ⟨hj, ?_⟩
      simp only [tgtEager]
      exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
  have hsum_d :
      (∑ i ∈ Finset.univ.filter (fun i ↦ R₁.cells i ≠ none ∧ tgtEager i = d), R₁.tileVal i) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ P₁.cells i ≠ none ∧ s.merge.target i = d),
        P₁.tileVal i := by
    rw [hfilt_eager_d]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Position.tileVal_eq_getD, Position.tileVal_eq_getD, hR1_of_eq_d i hi.2]
  let mEager : MergeOp n A R₁ Q :=
    { target := tgtEager
      target_occupied := by
        intro i hi
        by_cases hid : s.merge.target i = d
        · have hcond : R₁.cells i ≠ none ∧ s.merge.target i = d := ⟨hi, hid⟩
          simp only [tgtEager]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          exact hd_occR1
        · have hnot : ¬(R₁.cells i ≠ none ∧ s.merge.target i = d) := fun h ↦ hid h.2
          simp only [tgtEager]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
          exact hi
      target_idem := by
        intro i hi
        by_cases hid : s.merge.target i = d
        · have hcond : R₁.cells i ≠ none ∧ s.merge.target i = d := ⟨hi, hid⟩
          have hcond_d : R₁.cells d ≠ none ∧ s.merge.target d = d := ⟨hd_occR1, hd_idem⟩
          simp only [tgtEager]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
              ite_eq_left_of_eq_true _ _ (eq_true hcond_d)]
        · have hnot : ¬(R₁.cells i ≠ none ∧ s.merge.target i = d) := fun h ↦ hid h.2
          simp only [tgtEager]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot),
              ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      target_of_none := fun i hi ↦ by
        have hnot : ¬(R₁.cells i ≠ none ∧ s.merge.target i = d) := fun h ↦ h.1 hi
        simp only [tgtEager]
        exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
      sum_mem := by
        intro j hj htj
        by_cases hjd : j = d
        · subst hjd
          rw [hsum_d]
          exact s.merge.sum_mem d hd_occ1 hd_idem
        · have hmj : s.merge.target j ≠ d := by
            intro hEq
            have hcond : R₁.cells j ≠ none ∧ s.merge.target j = d := ⟨hj, hEq⟩
            simp only [tgtEager] at htj
            rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at htj
            exact hjd htj.symm
          rw [hfilt_eager_ne j hj hjd hmj, Finset.sum_singleton]
          exact R₁.tileVal_mem_of_ne_none hj
      result_eq := by
        intro j
        by_cases hjd : j = d
        · subst hjd
          rw [s.merge.result_eq d]
          have hcondL : P₁.cells d ≠ none ∧ s.merge.target d = d := ⟨hd_occ1, hd_idem⟩
          have hcondR : R₁.cells d ≠ none ∧ tgtEager d = d := by
            refine ⟨hd_occR1, ?_⟩
            have hcond : R₁.cells d ≠ none ∧ s.merge.target d = d := ⟨hd_occR1, hd_idem⟩
            simp only [tgtEager]
            exact ite_eq_left_of_eq_true _ _ (eq_true hcond)
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcondL),
              ite_eq_left_of_eq_true _ _ (eq_true hcondR), hsum_d]
        · by_cases hmj : s.merge.target j = d
          · rw [s.merge.result_eq j]
            have hnotL : ¬(P₁.cells j ≠ none ∧ s.merge.target j = j) :=
              fun h ↦ hjd (h.2.symm.trans hmj)
            have hnotR : ¬(R₁.cells j ≠ none ∧ tgtEager j = j) := by
              rintro ⟨hj, htj⟩
              have hcond : R₁.cells j ≠ none ∧ s.merge.target j = d := ⟨hj, hmj⟩
              simp only [tgtEager] at htj
              rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at htj
              exact hjd htj.symm
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnotL),
                ite_eq_right_of_eq_false _ _ (eq_false hnotR)]
          · rw [← hR1_of_ne_d j hmj]
            by_cases hj : R₁.cells j = none
            · have hnot : ¬(R₁.cells j ≠ none ∧ tgtEager j = j) := fun h ↦ h.1 hj
              rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), hj]
            · have hnot : ¬(R₁.cells j ≠ none ∧ s.merge.target j = d) := fun h ↦ hmj h.2
              have htj : tgtEager j = j := by
                simp only [tgtEager]; exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
              have hcond : R₁.cells j ≠ none ∧ tgtEager j = j := ⟨hj, htj⟩
              rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hfilt_eager_ne j hj hjd hmj,
                Finset.sum_singleton]
              exact R₁.cells_eq_some_tileVal hj }
  let s' : Step n A a R Q :=
    { place := s.place
      place_empty := hR_place
      ha := s.ha
      merge := mEager }
  refine ⟨R, mOther, s', ?_⟩
  rw [Step.isEager_iff]
  intro i hi hne
  have hcond_place : R₁.cells s.place ≠ none ∧ s.merge.target s.place = d := ⟨by simp [R₁], rfl⟩
  have hsp : tgtEager s.place = d := by
    simp only [tgtEager]
    exact ite_eq_left_of_eq_true _ _ (eq_true hcond_place)
  change tgtEager i = tgtEager s.place
  rw [hsp]
  by_cases hid : s.merge.target i = d
  · have hcond : R₁.cells i ≠ none ∧ s.merge.target i = d := ⟨hi, hid⟩
    simp only [tgtEager]
    exact ite_eq_left_of_eq_true _ _ (eq_true hcond)
  · have hnot : ¬(R₁.cells i ≠ none ∧ s.merge.target i = d) := fun h ↦ hid h.2
    have hti : tgtEager i = i := by
      simp only [tgtEager]
      exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
    exact absurd hti hne

/-- Any step starting from the all-empty initial position is automatically eager (there is only
one occupied cell after placement, so no nontrivial merge can occur). -/
private theorem step_isEager_of_empty {n : ℕ} {A : Set ℕ} {a : ℕ} {Q : Position n A}
    (s : Step n A a (Position.empty n A) Q) : s.IsEager := by
  rw [Step.isEager_iff]
  intro i hi hne
  have hip : i = s.place := by
    by_contra h
    rw [Position.placeTile_cells_ne (Position.empty n A) h a s.ha, Position.empty_cells] at hi
    exact hi rfl
  subst hip
  rfl

/-- Observation `obs:eager` (`main.tex:155-158`), length-preserving form: every play in
`AGG(n, A, a)` from the initial position can be replaced by an eager play of the same length
reaching the same position. -/
theorem exists_eager_play_of_play {n : ℕ} {A : Set ℕ} {a : ℕ} {P : Position n A}
    (p : Play n A a (Position.empty n A) P) :
    ∃ q : Play n A a (Position.empty n A) P, q.IsEager ∧ q.length = p.length := by
  suffices h : ∀ (k : ℕ) {P : Position n A} (p : Play n A a (Position.empty n A) P),
      p.length = k → ∃ q : Play n A a (Position.empty n A) P, q.IsEager ∧ q.length = k from
    h p.length p rfl
  intro k
  induction k with
  | zero =>
    intro P p hlen
    cases p with
    | nil _ => exact ⟨Play.nil _, Play.isEager_nil _, Play.length_nil _⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro P p hlen
    cases k with
    | zero =>
      cases p with
      | nil _ => simp at hlen
      | cons s rest =>
        cases rest with
        | nil _ =>
          refine ⟨.cons s (.nil _), ?_, by simp⟩
          rw [Play.isEager_cons]
          exact ⟨step_isEager_of_empty s, Play.isEager_nil _⟩
        | cons _ _ => simp at hlen
    | succ k' =>
      rcases p.split_last (by omega) with ⟨R, p', s, hplen, _⟩
      have hp'len : p'.length = k' + 1 := by omega
      rcases step_split_eager s with ⟨Rmid, mOther, sEager, hsEager⟩
      let pMid := p'.compLastMerge (by omega) mOther
      have hpMid_len : pMid.length = k' + 1 := by
        simpa [pMid] using hp'len
      rcases ih pMid hpMid_len with ⟨qMid, hqMid_eager, hqMid_len⟩
      refine ⟨qMid.snoc sEager, Play.isEager_snoc hqMid_eager hsEager, ?_⟩
      simp [hqMid_len]

/-- Observation `obs:eager` (`main.tex:155-158`): if a position in `AGG(n, A)` is reachable, it is
reachable by an eager sequence of steps. -/
theorem all_sequences_can_be_made_eager {n : ℕ} {A : Set ℕ} {P : Position n A}
    (h : Reachable n A 1 P) :
    ∃ q : Play n A 1 (Position.empty n A) P, q.IsEager := by
  rw [reachable_iff] at h
  rcases h with ⟨p⟩
  rcases exists_eager_play_of_play p with ⟨q, hq, _⟩
  exact ⟨q, hq⟩

/-! ### Lemma `lem:stf`: Single-tile-first strategy -/

/-- A play keeps cell `c` fixed if at every step `c` is not the placement cell and maps to
itself under `merge.target`. -/
private def Play.FixesCell {m : ℕ} {A : Set ℕ} {a : ℕ} (c : Fin m) :
    {R P : Position m A} → Play m A a R P → Prop
  | _, _, .nil _ => True
  | _, _, .cons s rest => s.place ≠ c ∧ s.merge.target c = c ∧ Play.FixesCell c rest

/-- The ultimate destination cell in the final position `P` to which each cell of `R`
contributes along a play `q : Play m A a R P`. -/
private def Play.dest {m : ℕ} {A : Set ℕ} {a : ℕ} :
    {R P : Position m A} → Play m A a R P → Fin m → Fin m
  | _, _, .nil _, i => i
  | _, _, .cons s rest, i => Play.dest rest (s.merge.target i)

private theorem Play.dest_of_fixesCell {m : ℕ} {A : Set ℕ} {a : ℕ} {c : Fin m}
    {R P : Position m A} {q : Play m A a R P} (h : Play.FixesCell c q) :
    Play.dest q c = c := by
  induction q with
  | nil _ => rfl
  | cons s rest ih =>
    simp only [Play.dest, h.2.1]
    exact ih h.2.2

private def Step.castRight {m : ℕ} {A : Set ℕ} {a : ℕ} {P Q₁ Q₂ : Position m A}
    (h : Q₁ = Q₂) (s : Step m A a P Q₁) : Step m A a P Q₂ :=
  h ▸ s

private theorem Step.castRight_place {m : ℕ} {A : Set ℕ} {a : ℕ} {P Q₁ Q₂ : Position m A}
    (h : Q₁ = Q₂) (s : Step m A a P Q₁) : (s.castRight h).place = s.place := by
  cases h; rfl

private theorem Step.castRight_merge_target {m : ℕ} {A : Set ℕ} {a : ℕ} {P Q₁ Q₂ : Position m A}
    (h : Q₁ = Q₂) (s : Step m A a P Q₁) (i : Fin m) :
    (s.castRight h).merge.target i = s.merge.target i := by
  cases h; rfl

private theorem Step.castRight_isEager {m : ℕ} {A : Set ℕ} {a : ℕ} {P Q₁ Q₂ : Position m A}
    (h : Q₁ = Q₂) (s : Step m A a P Q₁) (hs : s.IsEager) : (s.castRight h).IsEager := by
  cases h; exact hs

private def Play.castLeft {m : ℕ} {A : Set ℕ} {a : ℕ} {R₁ R₂ P : Position m A}
    (h : R₁ = R₂) (p : Play m A a R₁ P) : Play m A a R₂ P :=
  h ▸ p

private theorem Play.castLeft_isEager {m : ℕ} {A : Set ℕ} {a : ℕ} {R₁ R₂ P : Position m A}
    (h : R₁ = R₂) (p : Play m A a R₁ P) (hp : p.IsEager) : (p.castLeft h).IsEager := by
  cases h; exact hp

private theorem Play.castLeft_fixesCell {m : ℕ} {A : Set ℕ} {a : ℕ} {c : Fin m}
    {R₁ R₂ P : Position m A} (h : R₁ = R₂) (p : Play m A a R₁ P) (hp : Play.FixesCell c p) :
    Play.FixesCell c (p.castLeft h) := by
  cases h; exact hp

/-- Rearranging cells along an eager play so that a tracked occupied cell `r₀` always stays at
its ultimate destination cell `c` in `P`. -/
private theorem fix_tracked_cell {m : ℕ} {A : Set ℕ} {a : ℕ} {R P : Position m A}
    (q : Play m A a R P) (hq : q.IsEager) (r₀ : Fin m) (hr₀ : R.cells r₀ ≠ none) :
    ∃ (c : Fin m) (π : Equiv.Perm (Fin m)) (q' : Play m A a (R.perm π) P),
      P.cells c ≠ none ∧ π r₀ = c ∧ q'.IsEager ∧ Play.FixesCell c q' := by
  induction q generalizing r₀ with
  | nil R =>
    exact ⟨r₀, 1, (Play.nil R).castLeft (Position.perm_one R).symm, hr₀, rfl,
      Play.castLeft_isEager _ _ (Play.isEager_nil R),
      Play.castLeft_fixesCell _ _ trivial⟩
  | @cons R Q P s rest ih =>
    rw [Play.isEager_cons] at hq
    have hrne : r₀ ≠ s.place := by rintro rfl; exact hr₀ s.place_empty
    have hr1 : (R.placeTile s.place a s.ha).cells r₀ ≠ none := by
      rwa [Position.placeTile_cells_ne R hrne a s.ha]
    set j₀ := s.merge.target r₀
    have hj₀ : Q.cells j₀ ≠ none :=
      (s.merge.cells_ne_none_iff j₀).mpr
        ⟨s.merge.target_occupied r₀ hr1, s.merge.target_idem r₀ hr1⟩
    rcases ih hq.2 j₀ hj₀ with ⟨c, π₁, rest', hcP, hπ₁j₀, hrest'_eager, hrest'_fix⟩
    let σ := Equiv.swap r₀ j₀
    let π := π₁ * σ
    have hπr₀ : π r₀ = c := by
      simp [π, σ, hπ₁j₀]
    let sRed := s.redirect r₀ hr1
    let sPerm := sRed.perm π
    have hQeq : (Q.perm σ).perm π = Q.perm π₁ := by
      rw [Position.perm_mul]
      have hmul : π * σ = π₁ := by
        ext x
        simp [π, σ]
      rw [hmul]
    let s' : Step m A a (R.perm π) (Q.perm π₁) := sPerm.castRight hQeq
    have hs'_eager : s'.IsEager :=
      Step.castRight_isEager hQeq sPerm (sRed.isEager_perm π (s.isEager_redirect r₀ hr1 hq.1))
    have hs'_place : s'.place ≠ c := by
      rw [Step.castRight_place, Step.perm_place, Step.redirect_place, ← hπr₀]
      exact fun heq ↦ hrne (π.injective heq).symm
    have hs'_fix : s'.merge.target c = c := by
      rw [Step.castRight_merge_target, Step.perm_merge_target, ← hπr₀, Equiv.symm_apply_apply,
        Step.redirect_merge_target_self s r₀ hr1]
    refine ⟨c, π, Play.cons s' rest', hcP, hπr₀, ?_, ⟨hs'_place, hs'_fix, hrest'_fix⟩⟩
    rw [Play.isEager_cons]
    exact ⟨hs'_eager, hrest'_eager⟩

/-- Filtering a position to keep only cells satisfying a Boolean predicate `B`. -/
private def Position.filterCells {m : ℕ} {A : Set ℕ} (R : Position m A) (B : Fin m → Bool) :
    Position m A where
  cells := fun i ↦ if B i then R.cells i else none
  valid := fun i v h ↦ by
    by_cases hb : B i = true
    · simp only [hb, ↓reduceIte] at h; exact R.valid i v h
    · simp [hb] at h

@[simp]
private theorem Position.filterCells_cells {m : ℕ} {A : Set ℕ} (R : Position m A)
    (B : Fin m → Bool) (i : Fin m) :
    (R.filterCells B).cells i = if B i then R.cells i else none := by rfl

/-- Splitting an eager play keeping cell `c` fixed into two independent plays: one on all cells
contributing to `c` (reaching the single tile `P.tileVal c` at `c`), and one on the remaining
`n` cells (`Fin n` via `c.succAbove`, reaching `P.removeCell c`). -/
private theorem split_eager_play {n : ℕ} {A : Set ℕ} {a : ℕ} {c : Fin (n + 1)}
    {R P : Position (n + 1) A} (q : Play (n + 1) A a R P) (hq : q.IsEager)
    (hfix : Play.FixesCell c q) (hcP : P.cells c ≠ none) :
    Nonempty (Play (n + 1) A a
      (R.filterCells (fun i ↦ decide (Play.dest q i = c)))
      (Position.singleTile c (P.tileVal c) (P.tileVal_mem_of_ne_none hcP))) ∧
    Nonempty (Play n A a
      ((R.filterCells (fun i ↦ decide (Play.dest q i ≠ c))).removeCell c)
      (P.removeCell c)) := by
  induction q with
  | nil P =>
    constructor
    · have h1 : P.filterCells (fun i ↦ decide (Play.dest (Play.nil (a := a) P) i = c)) =
          Position.singleTile c (P.tileVal c) (P.tileVal_mem_of_ne_none hcP) := by
        ext i : 2
        by_cases hic : i = c
        · subst hic
          simp only [Position.filterCells_cells, Play.dest, decide_true, ↓reduceIte,
            Position.singleTile_cells_self]
          exact P.cells_eq_some_tileVal hcP
        · simp [Play.dest, hic]
      exact ⟨h1 ▸ Play.nil _⟩
    · have h2 :
          (P.filterCells (fun i ↦ decide (Play.dest (Play.nil (a := a) P) i ≠ c))).removeCell c =
          P.removeCell c := by
        ext j : 2
        simp [Play.dest, Fin.succAbove_ne c j]
      exact ⟨h2 ▸ Play.nil _⟩
  | @cons R Q P s rest ih =>
    rw [Play.isEager_cons] at hq
    rcases ih hq.2 hfix.2.2 hcP with ⟨⟨p₁⟩, ⟨p₂⟩⟩
    set R₁_full := R.placeTile s.place a s.ha
    set d := s.merge.target s.place
    have hs_eager := (Step.isEager_iff s).mp hq.1
    set Rf1 := R.filterCells (fun i ↦ decide (Play.dest (Play.cons s rest) i = c))
    set Rf2 := R.filterCells (fun i ↦ decide (Play.dest (Play.cons s rest) i ≠ c))
    set Qf1 := Q.filterCells (fun i ↦ decide (Play.dest rest i = c))
    set Qf2 := Q.filterCells (fun i ↦ decide (Play.dest rest i ≠ c))
    have huntouched : ∀ i, s.merge.target i ≠ d →
        Q.cells i = R.cells i ∧ Play.dest (Play.cons s rest) i = Play.dest rest i := by
      intro i hid
      have hQ : Q.cells i = R.cells i := merge_fixed_of_ne_target_of_eager s hq.1 hid
      have hdest : Play.dest (Play.cons s rest) i = Play.dest rest i := by
        change Play.dest rest (s.merge.target i) = Play.dest rest i
        by_cases hi1 : R₁_full.cells i = none
        · rw [s.merge.target_of_none i hi1]
        · have hfix_i : s.merge.target i = i := by
            by_contra hne
            exact hid (hs_eager i hi1 hne)
          rw [hfix_i]
      exact ⟨hQ, hdest⟩
    have hdest_in_d : ∀ i, s.merge.target i = d →
        Play.dest (Play.cons s rest) i = Play.dest rest d := by
      intro i hid
      change Play.dest rest (s.merge.target i) = Play.dest rest d
      rw [hid]
    have hd_idem : s.merge.target d = d := s.merge.target_idem s.place (by simp)
    have hd_occ1 : R₁_full.cells d ≠ none := s.merge.target_occupied s.place (by simp)
    by_cases hdc : Play.dest rest d = c
    · -- Case 1: this step contributes to `c` (belongs to `p₁`, leaves `p₂` unchanged).
      have hRf2_eq_Qf2 : Rf2 = Qf2 := by
        ext i : 2
        by_cases hid : s.merge.target i = d
        · have hL : Play.dest (Play.cons s rest) i = c := (hdest_in_d i hid).trans hdc
          have hL_cells : Rf2.cells i = none := by simp [Rf2, hL]
          rw [hL_cells]
          by_cases hi_d : i = d
          · subst hi_d; simp [Qf2, hdc]
          · have hQi : Q.cells i = none := by
              rw [s.merge.result_eq i]
              have hnot : ¬(R₁_full.cells i ≠ none ∧ s.merge.target i = i) :=
                fun h ↦ hi_d (h.2.symm.trans hid)
              exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
            simp [Qf2, hQi]
        · rcases huntouched i hid with ⟨hQ, hdest⟩
          simp [Rf2, Qf2, hQ, hdest]
      refine ⟨?_, ⟨hRf2_eq_Qf2 ▸ p₂⟩⟩
      -- Construct the step on `Rf1 → Qf1`.
      have hplace_empty : Rf1.cells s.place = none := by simp [Rf1, s.place_empty]
      set Rf1' := Rf1.placeTile s.place a s.ha
      have hRf1'_of_d : ∀ i, s.merge.target i = d → Rf1'.cells i = R₁_full.cells i := by
        intro i hid
        by_cases hip : i = s.place
        · subst hip; simp [Rf1', R₁_full]
        · rw [Position.placeTile_cells_ne Rf1 hip a s.ha,
              Position.placeTile_cells_ne R hip a s.ha]
          have hdi : Play.dest (Play.cons s rest) i = c := (hdest_in_d i hid).trans hdc
          simp [Rf1, hdi]
      have hd_occ_Rf1' : Rf1'.cells d ≠ none := by rwa [hRf1'_of_d d hd_idem]
      let tgt1 : Fin (n + 1) → Fin (n + 1) := fun i ↦
        if Rf1'.cells i ≠ none ∧ s.merge.target i = d then d else i
      have hfilt_d : Finset.univ.filter (fun i ↦ Rf1'.cells i ≠ none ∧ tgt1 i = d) =
          Finset.univ.filter (fun i ↦ R₁_full.cells i ≠ none ∧ s.merge.target i = d) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hi, hti⟩
          by_cases hid : s.merge.target i = d
          · rw [hRf1'_of_d i hid] at hi; exact ⟨hi, hid⟩
          · have hnot : ¬(Rf1'.cells i ≠ none ∧ s.merge.target i = d) := fun h ↦ hid h.2
            simp only [tgt1] at hti
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hti
            subst hti; exact absurd hd_idem hid
        · rintro ⟨hi1, hid⟩
          have hiR : Rf1'.cells i ≠ none := by rwa [hRf1'_of_d i hid]
          have hcond : Rf1'.cells i ≠ none ∧ s.merge.target i = d := ⟨hiR, hid⟩
          refine ⟨hiR, ?_⟩
          simp only [tgt1]; exact ite_eq_left_of_eq_true _ _ (eq_true hcond)
      have hsum_d :
          (∑ i ∈ Finset.univ.filter (fun i ↦ Rf1'.cells i ≠ none ∧ tgt1 i = d), Rf1'.tileVal i) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ R₁_full.cells i ≠ none ∧ s.merge.target i = d),
            R₁_full.tileVal i := by
        rw [hfilt_d]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Position.tileVal_eq_getD, Position.tileVal_eq_getD, hRf1'_of_d i hi.2]
      have hfilt_ne : ∀ j, Rf1'.cells j ≠ none → j ≠ d → s.merge.target j ≠ d →
          Finset.univ.filter (fun i ↦ Rf1'.cells i ≠ none ∧ tgt1 i = j) = {j} := by
        intro j hj hjd hmj
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, hti⟩
          by_cases hid : s.merge.target i = d
          · have hcond : Rf1'.cells i ≠ none ∧ s.merge.target i = d := ⟨hi, hid⟩
            simp only [tgt1] at hti
            rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hti
            exact absurd hti.symm hjd
          · have hnot : ¬(Rf1'.cells i ≠ none ∧ s.merge.target i = d) := fun h ↦ hid h.2
            simp only [tgt1] at hti
            rwa [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hti
        · rintro rfl
          have hnot : ¬(Rf1'.cells i ≠ none ∧ s.merge.target i = d) := fun h ↦ hmj h.2
          refine ⟨hj, ?_⟩
          simp only [tgt1]; exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
      let m1 : MergeOp (n + 1) A Rf1' Qf1 :=
        { target := tgt1
          target_occupied := by
            intro i hi
            by_cases hid : s.merge.target i = d
            · have hcond : Rf1'.cells i ≠ none ∧ s.merge.target i = d := ⟨hi, hid⟩
              simp only [tgt1]; rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]; exact hd_occ_Rf1'
            · have hnot : ¬(Rf1'.cells i ≠ none ∧ s.merge.target i = d) := fun h ↦ hid h.2
              simp only [tgt1]; rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]; exact hi
          target_idem := by
            intro i hi
            by_cases hid : s.merge.target i = d
            · have hcond : Rf1'.cells i ≠ none ∧ s.merge.target i = d := ⟨hi, hid⟩
              have hcond_d : Rf1'.cells d ≠ none ∧ s.merge.target d = d := ⟨hd_occ_Rf1', hd_idem⟩
              simp only [tgt1]
              rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
                  ite_eq_left_of_eq_true _ _ (eq_true hcond_d)]
            · have hnot : ¬(Rf1'.cells i ≠ none ∧ s.merge.target i = d) := fun h ↦ hid h.2
              simp only [tgt1]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hnot),
                  ite_eq_right_of_eq_false _ _ (eq_false hnot)]
          target_of_none := fun i hi ↦ by
            have hnot : ¬(Rf1'.cells i ≠ none ∧ s.merge.target i = d) := fun h ↦ h.1 hi
            simp only [tgt1]; exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
          sum_mem := by
            intro j hj htj
            by_cases hjd : j = d
            · subst hjd; rw [hsum_d]; exact s.merge.sum_mem d hd_occ1 hd_idem
            · have hmj : s.merge.target j ≠ d := by
                intro hEq
                have hcond : Rf1'.cells j ≠ none ∧ s.merge.target j = d := ⟨hj, hEq⟩
                simp only [tgt1] at htj
                rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at htj
                exact hjd htj.symm
              rw [hfilt_ne j hj hjd hmj, Finset.sum_singleton]
              exact Rf1'.tileVal_mem_of_ne_none hj
          result_eq := by
            intro j
            by_cases hjd : j = d
            · subst hjd
              simp only [Qf1, Position.filterCells_cells, hdc, decide_true, ↓reduceIte]
              rw [s.merge.result_eq d]
              have hcondL : R₁_full.cells d ≠ none ∧ s.merge.target d = d := ⟨hd_occ1, hd_idem⟩
              have hcondR : Rf1'.cells d ≠ none ∧ tgt1 d = d := by
                refine ⟨hd_occ_Rf1', ?_⟩
                have hcond : Rf1'.cells d ≠ none ∧ s.merge.target d = d := ⟨hd_occ_Rf1', hd_idem⟩
                simp only [tgt1]; exact ite_eq_left_of_eq_true _ _ (eq_true hcond)
              rw [ite_eq_left_of_eq_true _ _ (eq_true hcondL),
                  ite_eq_left_of_eq_true _ _ (eq_true hcondR), hsum_d]
            · by_cases hmj : s.merge.target j = d
              · have hQj : Q.cells j = none := by
                  rw [s.merge.result_eq j]
                  have hnot : ¬(R₁_full.cells j ≠ none ∧ s.merge.target j = j) :=
                    fun h ↦ hjd (h.2.symm.trans hmj)
                  exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
                have hnotR : ¬(Rf1'.cells j ≠ none ∧ tgt1 j = j) := by
                  rintro ⟨hj, htj⟩
                  have hcond : Rf1'.cells j ≠ none ∧ s.merge.target j = d := ⟨hj, hmj⟩
                  simp only [tgt1] at htj
                  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at htj
                  exact hjd htj.symm
                rw [ite_eq_right_of_eq_false _ _ (eq_false hnotR)]
                simp [Qf1, hQj]
              · rcases huntouched j hmj with ⟨hQ, hdest⟩
                have hjp : j ≠ s.place := by rintro rfl; exact hmj rfl
                have hRf1'j : Rf1'.cells j = Qf1.cells j := by
                  rw [Position.placeTile_cells_ne Rf1 hjp a s.ha]
                  simp [Rf1, Qf1, hQ, hdest]
                rw [← hRf1'j]
                by_cases hj : Rf1'.cells j = none
                · have hnot : ¬(Rf1'.cells j ≠ none ∧ tgt1 j = j) := fun h ↦ h.1 hj
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), hj]
                · have hnot : ¬(Rf1'.cells j ≠ none ∧ s.merge.target j = d) := fun h ↦ hmj h.2
                  have htj : tgt1 j = j := by
                    simp only [tgt1]; exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
                  have hcond : Rf1'.cells j ≠ none ∧ tgt1 j = j := ⟨hj, htj⟩
                  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hfilt_ne j hj hjd hmj,
                    Finset.sum_singleton]
                  exact Rf1'.cells_eq_some_tileVal hj }
      exact ⟨Play.cons ⟨s.place, hplace_empty, s.ha, m1⟩ p₁⟩
    · -- Case 2: this step does not contribute to `c` (leaves `p₁` unchanged, belongs to `p₂`).
      have hRf1_eq_Qf1 : Rf1 = Qf1 := by
        ext i : 2
        by_cases hid : s.merge.target i = d
        · have hL : Play.dest (Play.cons s rest) i ≠ c := by rw [hdest_in_d i hid]; exact hdc
          have hL_cells : Rf1.cells i = none := by simp [Rf1, hL]
          rw [hL_cells]
          by_cases hi_d : i = d
          · subst hi_d; simp [Qf1, hdc]
          · have hQi : Q.cells i = none := by
              rw [s.merge.result_eq i]
              have hnot : ¬(R₁_full.cells i ≠ none ∧ s.merge.target i = i) :=
                fun h ↦ hi_d (h.2.symm.trans hid)
              exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
            simp [Qf1, hQi]
        · rcases huntouched i hid with ⟨hQ, hdest⟩
          simp [Rf1, Qf1, hQ, hdest]
      refine ⟨⟨hRf1_eq_Qf1 ▸ p₁⟩, ?_⟩
      -- Since `FixesCell c (cons s rest)`, `dest rest c = c ≠ dest rest d`, so `d ≠ c`.
      have hdest_c : Play.dest rest c = c := Play.dest_of_fixesCell hfix.2.2
      have hd_ne_c : d ≠ c := by
        rintro rfl
        exact hdc hdest_c
      have hplace_ne_c : s.place ≠ c := hfix.1
      let p2Place : Fin n := finRemove hplace_ne_c
      let d2 : Fin n := finRemove hd_ne_c
      have hp2_sa : c.succAbove p2Place = s.place := succAbove_finRemove hplace_ne_c
      have hd2_sa : c.succAbove d2 = d := succAbove_finRemove hd_ne_c
      set R2 := Rf2.removeCell c
      set Q2 := Qf2.removeCell c
      have hplace2_empty : R2.cells p2Place = none := by
        rw [Position.removeCell_cells, hp2_sa]
        simp [Rf2, s.place_empty]
      set R2' := R2.placeTile p2Place a s.ha
      have hR2'_of_d : ∀ j : Fin n, s.merge.target (c.succAbove j) = d →
          R2'.cells j = R₁_full.cells (c.succAbove j) := by
        intro j hjd
        by_cases hjp : j = p2Place
        · subst hjp; rw [hp2_sa]; simp [R2', R₁_full]
        · have hne : c.succAbove j ≠ s.place := by
            rw [← hp2_sa]; exact fun h ↦ hjp (Fin.succAbove_right_injective h)
          rw [Position.placeTile_cells_ne R2 hjp a s.ha, Position.removeCell_cells,
              Position.placeTile_cells_ne R hne a s.ha]
          have hdj : Play.dest (Play.cons s rest) (c.succAbove j) ≠ c := by
            rw [hdest_in_d _ hjd]; exact hdc
          simp [Rf2, hdj]
      have hd2_occ : R2'.cells d2 ≠ none := by
        rw [hR2'_of_d d2 (by rw [hd2_sa]; exact hd_idem), hd2_sa]
        exact hd_occ1
      let tgt2 : Fin n → Fin n := fun j ↦
        if R2'.cells j ≠ none ∧ s.merge.target (c.succAbove j) = d then d2 else j
      have hsum_d2 :
          (∑ j ∈ Finset.univ.filter (fun j ↦ R2'.cells j ≠ none ∧ tgt2 j = d2), R2'.tileVal j) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ R₁_full.cells i ≠ none ∧ s.merge.target i = d),
            R₁_full.tileVal i := by
        refine Finset.sum_bij (fun j _ ↦ c.succAbove j) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_cases hjd : s.merge.target (c.succAbove j) = d
          · rw [hR2'_of_d j hjd] at hj; exact ⟨hj.1, hjd⟩
          · have hnot : ¬(R2'.cells j ≠ none ∧ s.merge.target (c.succAbove j) = d) :=
              fun h ↦ hjd h.2
            have htj := hj.2
            simp only [tgt2] at htj
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at htj
            subst htj
            exact absurd (hd2_sa ▸ hd_idem) hjd
        · intro j₁ _ j₂ _ heq; exact Fin.succAbove_right_injective heq
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hic : i ≠ c := by
            rintro rfl
            exact hd_ne_c (hi.2.symm.trans hfix.2.1)
          refine ⟨finRemove hic, ?_, succAbove_finRemove hic⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hid' : s.merge.target (c.succAbove (finRemove hic)) = d := by
            rw [succAbove_finRemove hic]; exact hi.2
          have hjR : R2'.cells (finRemove hic) ≠ none := by
            rw [hR2'_of_d _ hid', succAbove_finRemove hic]; exact hi.1
          have hcond : R2'.cells (finRemove hic) ≠ none ∧
              s.merge.target (c.succAbove (finRemove hic)) = d := ⟨hjR, hid'⟩
          refine ⟨hjR, ?_⟩
          simp only [tgt2]; exact ite_eq_left_of_eq_true _ _ (eq_true hcond)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hjd : s.merge.target (c.succAbove j) = d := by
            by_contra hne
            have hnot : ¬(R2'.cells j ≠ none ∧ s.merge.target (c.succAbove j) = d) :=
              fun h ↦ hne h.2
            have htj := hj.2
            simp only [tgt2] at htj
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at htj
            subst htj
            exact hne (hd2_sa ▸ hd_idem)
          rw [Position.tileVal_eq_getD, Position.tileVal_eq_getD, hR2'_of_d j hjd]
      have hfilt2_ne : ∀ k : Fin n, R2'.cells k ≠ none → k ≠ d2 →
          s.merge.target (c.succAbove k) ≠ d →
          Finset.univ.filter (fun j ↦ R2'.cells j ≠ none ∧ tgt2 j = k) = {k} := by
        intro k hk hkd hmk
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hj, htj⟩
          by_cases hjd : s.merge.target (c.succAbove j) = d
          · have hcond : R2'.cells j ≠ none ∧ s.merge.target (c.succAbove j) = d := ⟨hj, hjd⟩
            simp only [tgt2] at htj
            rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at htj
            exact absurd htj.symm hkd
          · have hnot : ¬(R2'.cells j ≠ none ∧ s.merge.target (c.succAbove j) = d) :=
              fun h ↦ hjd h.2
            simp only [tgt2] at htj
            rwa [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at htj
        · rintro rfl
          have hnot : ¬(R2'.cells j ≠ none ∧ s.merge.target (c.succAbove j) = d) :=
            fun h ↦ hmk h.2
          refine ⟨hk, ?_⟩
          simp only [tgt2]; exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
      let m2 : MergeOp n A R2' Q2 :=
        { target := tgt2
          target_occupied := by
            intro j hj
            by_cases hjd : s.merge.target (c.succAbove j) = d
            · have hcond : R2'.cells j ≠ none ∧ s.merge.target (c.succAbove j) = d := ⟨hj, hjd⟩
              simp only [tgt2]; rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]; exact hd2_occ
            · have hnot : ¬(R2'.cells j ≠ none ∧ s.merge.target (c.succAbove j) = d) :=
                fun h ↦ hjd h.2
              simp only [tgt2]; rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]; exact hj
          target_idem := by
            intro j hj
            by_cases hjd : s.merge.target (c.succAbove j) = d
            · have hcond : R2'.cells j ≠ none ∧ s.merge.target (c.succAbove j) = d := ⟨hj, hjd⟩
              have hcond_d : R2'.cells d2 ≠ none ∧ s.merge.target (c.succAbove d2) = d :=
                ⟨hd2_occ, by rw [hd2_sa]; exact hd_idem⟩
              simp only [tgt2]
              rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
                  ite_eq_left_of_eq_true _ _ (eq_true hcond_d)]
            · have hnot : ¬(R2'.cells j ≠ none ∧ s.merge.target (c.succAbove j) = d) :=
                fun h ↦ hjd h.2
              simp only [tgt2]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hnot),
                  ite_eq_right_of_eq_false _ _ (eq_false hnot)]
          target_of_none := fun j hj ↦ by
            have hnot : ¬(R2'.cells j ≠ none ∧ s.merge.target (c.succAbove j) = d) :=
              fun h ↦ h.1 hj
            simp only [tgt2]; exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
          sum_mem := by
            intro k hk htk
            by_cases hkd : k = d2
            · subst hkd; rw [hsum_d2]; exact s.merge.sum_mem d hd_occ1 hd_idem
            · have hmk : s.merge.target (c.succAbove k) ≠ d := by
                intro hEq
                have hcond : R2'.cells k ≠ none ∧ s.merge.target (c.succAbove k) = d := ⟨hk, hEq⟩
                simp only [tgt2] at htk
                rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at htk
                exact hkd htk.symm
              rw [hfilt2_ne k hk hkd hmk, Finset.sum_singleton]
              exact R2'.tileVal_mem_of_ne_none hk
          result_eq := by
            intro k
            by_cases hkd : k = d2
            · subst hkd
              rw [Position.removeCell_cells, hd2_sa]
              have hdec : decide (Play.dest rest d ≠ c) = true := decide_eq_true hdc
              simp only [Qf2, Position.filterCells_cells, hdec, ↓reduceIte]
              rw [s.merge.result_eq d]
              have hcondL : R₁_full.cells d ≠ none ∧ s.merge.target d = d := ⟨hd_occ1, hd_idem⟩
              have hcondR : R2'.cells d2 ≠ none ∧ tgt2 d2 = d2 := by
                refine ⟨hd2_occ, ?_⟩
                have hcond : R2'.cells d2 ≠ none ∧ s.merge.target (c.succAbove d2) = d :=
                  ⟨hd2_occ, by rw [hd2_sa]; exact hd_idem⟩
                simp only [tgt2]; exact ite_eq_left_of_eq_true _ _ (eq_true hcond)
              rw [ite_eq_left_of_eq_true _ _ (eq_true hcondL),
                  ite_eq_left_of_eq_true _ _ (eq_true hcondR), hsum_d2]
            · by_cases hmk : s.merge.target (c.succAbove k) = d
              · have hne_d : c.succAbove k ≠ d := by
                  rw [← hd2_sa]; exact fun h ↦ hkd (Fin.succAbove_right_injective h)
                have hQk : Q.cells (c.succAbove k) = none := by
                  rw [s.merge.result_eq (c.succAbove k)]
                  have hnot : ¬(R₁_full.cells (c.succAbove k) ≠ none ∧
                      s.merge.target (c.succAbove k) = c.succAbove k) :=
                    fun h ↦ hne_d (hmk.symm.trans h.2).symm
                  exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
                have hnotR : ¬(R2'.cells k ≠ none ∧ tgt2 k = k) := by
                  rintro ⟨hk, htk⟩
                  have hcond : R2'.cells k ≠ none ∧ s.merge.target (c.succAbove k) = d := ⟨hk, hmk⟩
                  simp only [tgt2] at htk
                  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at htk
                  exact hkd htk.symm
                rw [ite_eq_right_of_eq_false _ _ (eq_false hnotR)]
                simp [Q2, Qf2, hQk]
              · rcases huntouched (c.succAbove k) hmk with ⟨hQ, hdest⟩
                have hkp : k ≠ p2Place := by
                  rintro rfl; rw [hp2_sa] at hmk; exact hmk rfl
                have hR2'k : R2'.cells k = Q2.cells k := by
                  rw [Position.placeTile_cells_ne R2 hkp a s.ha]
                  simp [R2, Q2, Rf2, Qf2, hQ, hdest]
                rw [← hR2'k]
                by_cases hk : R2'.cells k = none
                · have hnot : ¬(R2'.cells k ≠ none ∧ tgt2 k = k) := fun h ↦ h.1 hk
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), hk]
                · have hnot : ¬(R2'.cells k ≠ none ∧ s.merge.target (c.succAbove k) = d) :=
                    fun h ↦ hmk h.2
                  have htk : tgt2 k = k := by
                    simp only [tgt2]; exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
                  have hcond : R2'.cells k ≠ none ∧ tgt2 k = k := ⟨hk, htk⟩
                  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hfilt2_ne k hk hkd hmk,
                    Finset.sum_singleton]
                  exact R2'.cells_eq_some_tileVal hk }
      exact ⟨Play.cons ⟨p2Place, hplace2_empty, s.ha, m2⟩ p₂⟩

/-- Concatenating a play reaching the single-tile position `(c, v)` in `AGG(n + 1, A, a)` with
an `AGG(n, A, a)` play reaching `P.removeCell c` yields a play reaching `P`. -/
def playConcatSingleThenRest {n : ℕ} {A : Set ℕ} {a : ℕ} {P : Position (n + 1) A}
    {c : Fin (n + 1)} {v : ℕ} (hv : v ∈ A) (hPc : P.cells c = some v)
    (p₁ : Play (n + 1) A a (Position.empty (n + 1) A) (Position.singleTile c v hv))
    (p₂ : Play n A a (Position.empty n A) (P.removeCell c)) :
    Play (n + 1) A a (Position.empty (n + 1) A) P := by
  have h1 : (Position.empty n A).insertCell c (some v) (fun _ h ↦ Option.some.inj h ▸ hv) =
      Position.singleTile c v hv := Position.insertCell_empty_some c v hv
  have h2 : (P.removeCell c).insertCell c (some v) (fun _ h ↦ Option.some.inj h ▸ hv) = P := by
    have := Position.insertCell_removeCell P c
    simpa [hPc] using this
  let p₂' : Play (n + 1) A a (Position.singleTile c v hv) P :=
    h1 ▸ h2 ▸ p₂.embed c (some v) (fun _ h ↦ Option.some.inj h ▸ hv)
  exact p₁.append p₂'

/-- Lemma `lem:stf` (`main.tex:160-167`, single-tile-first strategy): for any nonempty reachable
position `P` in `AGG(n + 1, A, a)`, there exists a nonempty cell `c` of value `v` in `P` such
that (1) the single-tile position with `v` in cell `c` is reachable in `AGG(n + 1, A, a)`, and
(2) the remaining `n`-cell position `P.removeCell c` is reachable in `AGG(n, A, a)`. -/
theorem single_tile_first_strategy {n : ℕ} {A : Set ℕ} {a : ℕ} {P : Position (n + 1) A}
    (hP : Reachable (n + 1) A a P) (hne : P ≠ Position.empty (n + 1) A) :
    ∃ (c : Fin (n + 1)) (v : ℕ) (hv : v ∈ A),
      P.cells c = some v ∧
      Reachable (n + 1) A a (Position.singleTile c v hv) ∧
      Reachable n A a (P.removeCell c) := by
  rw [reachable_iff] at hP
  rcases hP with ⟨p₀⟩
  rcases exists_eager_play_of_play p₀ with ⟨p, hp_eager, _⟩
  cases p with
  | nil _ => exact absurd rfl hne
  | @cons _ R _ s₀ rest =>
    rw [Play.isEager_cons] at hp_eager
    set r0 : Fin (n + 1) := s₀.place
    have ha0 : a ∈ A := s₀.ha
    -- After the first step `s₀` from `empty`, only `r0` is occupied (with value `a`).
    have hR_eq : R = Position.singleTile r0 a ha0 := by
      ext i : 2
      rw [s₀.merge.result_eq i]
      have htgt_self : s₀.merge.target r0 = r0 := by
        have hocc := s₀.merge.target_occupied r0 (by simp [r0])
        by_contra hne'
        rw [Position.placeTile_cells_ne (Position.empty (n + 1) A) hne' a ha0,
            Position.empty_cells] at hocc
        exact hocc rfl
      by_cases hip : i = r0
      · subst hip
        rw [Position.singleTile_cells_self]
        have hcond : ((Position.empty (n + 1) A).placeTile r0 a ha0).cells r0 ≠ none ∧
            s₀.merge.target r0 = r0 := ⟨by simp, htgt_self⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        have hfilt : Finset.univ.filter (fun k ↦
            ((Position.empty (n + 1) A).placeTile r0 a ha0).cells k ≠ none ∧
            s₀.merge.target k = r0) = {r0} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hk, _⟩
            by_contra hki
            rw [Position.placeTile_cells_ne (Position.empty (n + 1) A) hki a ha0,
                Position.empty_cells] at hk
            exact hk rfl
          · rintro rfl; exact hcond
        rw [hfilt, Finset.sum_singleton, Position.placeTile_tileVal_self]
      · rw [Position.singleTile_cells_ne hip]
        have hnot : ¬(((Position.empty (n + 1) A).placeTile r0 a ha0).cells i ≠ none ∧
            s₀.merge.target i = i) := by
          rintro ⟨hi, _⟩
          rw [Position.placeTile_cells_ne (Position.empty (n + 1) A) hip a ha0,
              Position.empty_cells] at hi
          exact hi rfl
        exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
    have hr₀ : R.cells r0 ≠ none := by
      have hc := congrArg (fun X : Position (n + 1) A ↦ X.cells r0) hR_eq
      rw [hc, Position.singleTile_cells_self]
      simp
    rcases fix_tracked_cell rest hp_eager.2 r0 hr₀ with
      ⟨c, π, rest', hcP, hπ, hrest'_eager, hrest'_fix⟩
    have hRperm : R.perm π = Position.singleTile c a ha0 := by
      have h1 : R.perm π = (Position.singleTile r0 a ha0).perm π :=
        congrArg (fun X : Position (n + 1) A ↦ X.perm π) hR_eq
      rw [h1, Position.perm_singleTile, hπ]
    rcases split_eager_play rest' hrest'_eager hrest'_fix hcP with ⟨⟨p₁⟩, ⟨p₂⟩⟩
    have hdest_c : Play.dest rest' c = c := Play.dest_of_fixesCell hrest'_fix
    have hRf1 : (R.perm π).filterCells (fun i ↦ decide (Play.dest rest' i = c)) =
        Position.singleTile c a ha0 := by
      ext i : 2
      have hcell := congrArg (fun X : Position (n + 1) A ↦ X.cells i) hRperm
      rw [Position.filterCells_cells, hcell]
      by_cases hic : i = c
      · subst hic; simp [hdest_c]
      · simp [hic]
    have hRf2 : ((R.perm π).filterCells (fun i ↦ decide (Play.dest rest' i ≠ c))).removeCell c =
        Position.empty n A := by
      ext j : 2
      have hcell := congrArg (fun X : Position (n + 1) A ↦ X.cells (c.succAbove j)) hRperm
      rw [Position.removeCell_cells, Position.filterCells_cells, hcell,
          Position.singleTile_cells_ne (Fin.succAbove_ne c j)]
      simp
    have hempty_perm : (Position.empty (n + 1) A).perm π = Position.empty (n + 1) A :=
      Position.perm_empty π
    let s₀' : Step (n + 1) A a (Position.empty (n + 1) A) (Position.singleTile c a ha0) :=
      by rw [← hempty_perm, ← hRperm]; exact s₀.perm π
    have hv : P.tileVal c ∈ A := P.tileVal_mem_of_ne_none hcP
    refine ⟨c, P.tileVal c, hv, P.cells_eq_some_tileVal hcP, ?_, ?_⟩
    · rw [reachable_iff]
      exact ⟨Play.cons s₀' (hRf1 ▸ p₁)⟩
    · rw [reachable_iff]
      exact ⟨hRf2 ▸ p₂⟩

end Papers.arxiv_1804_07396
