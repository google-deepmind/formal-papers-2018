module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Bojańczyk, Bartek Klin, "A
   non-regular language of infinite trees that is recognizable by a sort-wise finite algebra",
   arXiv:1804.06667, https://arxiv.org/abs/1804.06667, DOI:
   https://doi.org/10.23638/LMCS-15(4:11)2019. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_06667.DenselyAntiregular

/-!
# Flattening Subtree, Port, and Dense-Antiregularity Lemmas (Lemmas 3–6)

Formalizes Lemmas 3–6 of Bojańczyk and Klin (`arXiv:1804.06667`, Section 4):

* **Lemma 3** (`lem:flattening-subtree`): a Case-1 counterexample to the literal port-leaf case
  (`flattening_subtree_port_leaf_counterexample`), the sharp repaired theorem
  (`flattening_subtree`), and the complete three-way trichotomy (`flattening_subtree_trichotomy`).
* **Lemma 4** (`lem:has-a-leaf`): `every_subtree_hasPort_flatten_iff`.
* **Lemma 5** (`lem:port-twice`): `port_occurs_twice_flatten_iff`.
* **Lemma 6** (`lem:antiregular`): `ConditionII`, `isDenselyAntiregular_flatten_iff`, and
  `isDenselyAntiregular_mu_zero_iff`.

## Main definitions

* `ConditionII` : condition (ii) of Lemma `lem:antiregular`.

## Main results

* `flattening_subtree_port_leaf_counterexample`, `flattening_subtree`,
  `flattening_subtree_trichotomy` : Lemma 3 (`lem:flattening-subtree`).
* `every_subtree_hasPort_flatten_iff` : Lemma 4 (`lem:has-a-leaf`).
* `port_occurs_twice_flatten_iff` : Lemma 5 (`lem:port-twice`).
* `isDenselyAntiregular_flatten_iff`, `isDenselyAntiregular_mu_zero_iff` : Lemma 6
  (`lem:antiregular`).
-/

public section

namespace Papers.arxiv_1804_06667

/-- The rank-3 term `a(port 2, a(port 0, port 1))` lifted as a composite term in
`Clone (Clone BinSym) 3`, used to refute the literal port-leaf case of Lemma 3
(`lem:flattening-subtree`, `main.tex:348-354`). -/
private def counterexampleCompTerm : Clone (Clone BinSym) 3 where
  tree :=
    { label := fun u ↦
        match u with
        | [] => some ⟨2, .sym (Clone.eta 2 BinSym.a)⟩
        | [0] => some ⟨0, .port ⟨2, by omega⟩⟩
        | [1] => some ⟨2, .sym (Clone.eta 2 BinSym.a)⟩
        | [1, 0] => some ⟨0, .port ⟨0, by omega⟩⟩
        | [1, 1] => some ⟨0, .port ⟨1, by omega⟩⟩
        | _ => none
      root_isSome := rfl
      children_iff := fun u i ↦ by
        match u with
        | [] =>
          simp only [List.nil_append]
          constructor
          · intro h
            match i with
            | 0 => exact ⟨2, .sym (Clone.eta 2 BinSym.a), rfl, by omega⟩
            | 1 => exact ⟨2, .sym (Clone.eta 2 BinSym.a), rfl, by omega⟩
            | n + 2 => simp at h
          · rintro ⟨k, sym, heq, hlt⟩
            injection heq with hp
            cases hp
            match i with
            | 0 => rfl
            | 1 => rfl
            | n + 2 => omega
        | [0] =>
          simp only [List.cons_append, List.nil_append]
          constructor
          · intro h; simp at h
          · rintro ⟨k, sym, heq, hlt⟩
            injection heq with hp
            cases hp
            omega
        | [1] =>
          simp only [List.cons_append, List.nil_append]
          constructor
          · intro h
            match i with
            | 0 => exact ⟨2, .sym (Clone.eta 2 BinSym.a), rfl, by omega⟩
            | 1 => exact ⟨2, .sym (Clone.eta 2 BinSym.a), rfl, by omega⟩
            | n + 2 => simp at h
          · rintro ⟨k, sym, heq, hlt⟩
            injection heq with hp
            cases hp
            match i with
            | 0 => rfl
            | 1 => rfl
            | n + 2 => omega
        | [1, 0] =>
          simp only [List.cons_append, List.nil_append]
          constructor
          · intro h; simp at h
          · rintro ⟨k, sym, heq, hlt⟩
            injection heq with hp
            cases hp
            omega
        | [1, 1] =>
          simp only [List.cons_append, List.nil_append]
          constructor
          · intro h; simp at h
          · rintro ⟨k, sym, heq, hlt⟩
            injection heq with hp
            cases hp
            omega
        | a :: b :: c :: rest =>
          simp only [List.cons_append]
          constructor
          · intro h; simp at h
          · rintro ⟨_, _, heq, _⟩; simp at heq
        | [a + 2] =>
          simp only [List.cons_append, List.nil_append]
          constructor
          · intro h; simp at h
          · rintro ⟨_, _, heq, _⟩; simp at heq
        | [0, b] =>
          simp only [List.cons_append, List.nil_append]
          constructor
          · intro h; simp at h
          · rintro ⟨_, _, heq, _⟩; simp at heq
        | [1, b + 2] =>
          simp only [List.cons_append, List.nil_append]
          constructor
          · intro h; simp at h
          · rintro ⟨_, _, heq, _⟩; simp at heq
        | [a + 2, b] =>
          simp only [List.cons_append, List.nil_append]
          constructor
          · intro h; simp at h
          · rintro ⟨_, _, heq, _⟩; simp at heq }
  allPortsUsed := (PreTerm.allPortsUsed_iff _).mpr fun i ↦ by
    match i with
    | ⟨0, _⟩ => exact ⟨[1, 0], rfl⟩
    | ⟨1, _⟩ => exact ⟨[1, 1], rfl⟩
    | ⟨2, _⟩ => exact ⟨[0], rfl⟩
  root_not_port := (PreTerm.rootNotPort_iff _).mpr fun i hi ↦ by
    cases hi

/-- **Case-1 counterexample to the literal statement of Lemma 3** (`lem:flattening-subtree`,
`main.tex:348-354`): for the rank-3 composite term `t = a(port 2, a(port 0, port 1))` in
`Clone (Clone BinSym) 3` and the single-port subtree `s = (Clone.mu 3 t).tree.subtree [0]`
(`PreTerm.singlePort 2`), NEITHER (A) does any node label of `t` contain a subtree whose root
matches port `2` (every label of `t` has rank `2`, so its ports are only `0` and `1`), NOR (B)
does `s` contain ANY proper subtree at all. -/
theorem flattening_subtree_port_leaf_counterexample :
    ∃ (n : ℕ) (t : Clone (Clone BinSym) n) (u : List ℕ) (hu : (Clone.mu n t).tree.IsNode u),
      let s := (Clone.mu n t).tree.subtree u hu
      (∃ i : Fin n, s = PreTerm.singlePort i) ∧
      (∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k) (w : List ℕ),
        t.tree.label v = some ⟨k, .sym r⟩ →
        ∀ j : Fin k, r.tree.label w = some ⟨0, .port j⟩ → j.1 ≠ 2) ∧
      (∀ (w : List ℕ), w ≠ [] → ¬ s.IsNode w) := by
  let t := counterexampleCompTerm
  have h0 : t.tree.label [] = some ⟨2, .sym (Clone.eta 2 BinSym.a)⟩ := rfl
  have hport0 : (Clone.eta 2 BinSym.a).tree.label ([] ++ [0]) = some ⟨0, .port ⟨0, by omega⟩⟩ := by
    simp
  have hchild0 : t.tree.label ([] ++ [0]) = some ⟨0, .port ⟨2, by omega⟩⟩ := rfl
  have hpos0 : PreTerm.flatPos t.tree [0] = some (.portLeaf [0] ⟨2, by omega⟩) := by
    rw [show ([0] : List ℕ) = [] ++ [0] by rfl, PreTerm.flatPos_append_singleton,
      PreTerm.flatPos_nil, PreTerm.flatInit_of_sym h0, Option.bind_some,
      PreTerm.flatStep_inside_port_port h0 hport0 hchild0]
  have hu : (Clone.mu 3 t).tree.IsNode [0] := by
    rw [Clone.mu_tree, PreTerm.flatten_isNode_iff, hpos0]
    rfl
  refine ⟨3, t, [0], hu, ?_, ?_, ?_⟩
  · refine ⟨⟨2, by omega⟩, ?_⟩
    have hroot : ((Clone.mu 3 t).tree.subtree [0] hu).label [] =
        some ⟨0, .port ⟨2, by omega⟩⟩ := by
      rw [RankedTree.subtree_label, List.append_nil, Clone.mu_tree, PreTerm.flatten_label,
        hpos0, Option.bind_some, PreTerm.flatRead_portLeaf]
    exact PreTerm.eq_singlePort_of_root_port hroot
  · intro v k r w hv j hw
    have hk2 : k = 2 := by
      match v with
      | [] => injection hv with hp; exact (Sigma.mk.inj hp).1.symm
      | [0] =>
        injection hv with hp
        rcases Sigma.mk.inj_iff.mp hp with ⟨rfl, h⟩
        cases h
      | [1] => injection hv with hp; exact (Sigma.mk.inj hp).1.symm
      | [1, 0] =>
        injection hv with hp
        rcases Sigma.mk.inj_iff.mp hp with ⟨rfl, h⟩
        cases h
      | [1, 1] =>
        injection hv with hp
        rcases Sigma.mk.inj_iff.mp hp with ⟨rfl, h⟩
        cases h
      | a :: b :: c :: rest => simp [t, counterexampleCompTerm] at hv
      | [a + 2] => simp [t, counterexampleCompTerm] at hv
      | [0, b] => simp [t, counterexampleCompTerm] at hv
      | [1, b + 2] => simp [t, counterexampleCompTerm] at hv
      | [a + 2, b] => simp [t, counterexampleCompTerm] at hv
    have := j.2
    omega
  · intro w hne hwnode
    have hroot : ((Clone.mu 3 t).tree.subtree [0] hu).label [] =
        some ⟨0, .port ⟨2, by omega⟩⟩ := by
      rw [RankedTree.subtree_label, List.append_nil, Clone.mu_tree, PreTerm.flatten_label,
        hpos0, Option.bind_some, PreTerm.flatRead_portLeaf]
    cases w with
    | nil => exact hne rfl
    | cons d rest =>
      have hnone := RankedTree.label_append_cons_of_rank_zero hroot d rest
      exact absurd hwnode (RankedTree.not_isNode_of_label_eq_none (by simpa using hnone))

/-- Full three-way trichotomy for **Lemma 3** (`lem:flattening-subtree`, `main.tex:348-354`),
valid over any ranked alphabet `S`: every subtree `s` of `PreTerm.flatten t` satisfies one of:
* `(A)` `s` has no ports and equals a port-free subtree of some node label of `t`;
* `(B)` for some node `v` of `t`, `PreTerm.flatten (t.subtree v hv)` is a proper subtree of `s`; or
* `(C)` `s` is a single port leaf `PreTerm.singlePort i` arising from a port leaf of `t`. -/
theorem flattening_subtree_trichotomy {S : ℕ → Type*} {n : ℕ} (t : PreTerm (Clone S) n)
    {u : List ℕ} (hu : (PreTerm.flatten t).IsNode u) :
    (∃ (v : List ℕ) (k : ℕ) (r : Clone S k) (w : List ℕ) (hw : r.tree.IsNode w)
        (hno_r : ¬ PreTerm.HasPort (r.tree.subtree w hw))
        (hno_s : ¬ PreTerm.HasPort ((PreTerm.flatten t).subtree u hu)),
      t.label v = some ⟨k, .sym r⟩ ∧
      PreTerm.toRankedTree ((PreTerm.flatten t).subtree u hu) hno_s =
        PreTerm.toRankedTree (r.tree.subtree w hw) hno_r) ∨
    (∃ (w' : List ℕ) (_ : w' ≠ []) (hw' : ((PreTerm.flatten t).subtree u hu).IsNode w')
        (v : List ℕ) (hv : t.IsNode v),
      ((PreTerm.flatten t).subtree u hu).subtree w' hw' = PreTerm.flatten (t.subtree v hv)) ∨
    (∃ (v : List ℕ) (i : Fin n),
      t.label v = some ⟨0, .port i⟩ ∧
      (PreTerm.flatten t).subtree u hu = PreTerm.singlePort i) := by
  have hsome := (PreTerm.flatten_isNode_iff t u).mp hu
  rcases Option.isSome_iff_exists.mp hsome with ⟨p, hpos⟩
  cases p with
  | portLeaf v i =>
    right; right
    have htv : t.label v = some ⟨0, .port i⟩ :=
      (PreTerm.flatPosValid_portLeaf_iff t v i).mp (PreTerm.flatPos_valid hpos)
    have hroot : ((PreTerm.flatten t).subtree u hu).label [] = some ⟨0, .port i⟩ := by
      rw [RankedTree.subtree_label, List.append_nil, PreTerm.flatten_label, hpos,
        Option.bind_some, PreTerm.flatRead_portLeaf]
    exact ⟨v, i, htv, PreTerm.eq_singlePort_of_root_port hroot⟩
  | inside v w =>
    rcases (PreTerm.flatPosValid_inside_iff t v w).mp (PreTerm.flatPos_valid hpos) with
      ⟨k, r, d, σ, hv, hw_lab⟩
    have hw : r.tree.IsNode w := RankedTree.isNode_of_label_eq_some hw_lab
    by_cases hport : PreTerm.HasPort (r.tree.subtree w hw)
    · right; left
      rcases (PreTerm.hasPort_iff _).mp hport with ⟨w', j, hj⟩
      rw [RankedTree.subtree_label] at hj
      rcases PreTerm.flatten_subtree_of_hasPort_in_label hpos hu hv hj with
        ⟨hw'_ne, hw'_node, hvj, hsub⟩
      exact ⟨w', hw'_ne, hw'_node, v ++ [j.1], hvj, hsub⟩
    · left
      rcases PreTerm.flatten_subtree_of_portFree_in_label hpos hu hv hw hport with ⟨hno_s, heq⟩
      exact ⟨v, k, r, w, hw, hport, hno_s, hv, heq⟩

/-- **Sharp repaired Lemma 3** (`lem:flattening-subtree`, `main.tex:348-354`): for every subtree
`s` of `PreTerm.flatten t` whose root is not a port leaf (in particular, every port-free subtree),
either `(A)` `s` is a port-free subtree of some node label of `t`, or `(B)` for some node `v` of
`t`, `PreTerm.flatten (t.subtree v hv)` is a proper subtree of `s`. -/
theorem flattening_subtree {S : ℕ → Type*} {n : ℕ} (t : PreTerm (Clone S) n)
    {u : List ℕ} (hu : (PreTerm.flatten t).IsNode u)
    (hroot : PreTerm.RootNotPort ((PreTerm.flatten t).subtree u hu)) :
    (∃ (v : List ℕ) (k : ℕ) (r : Clone S k) (w : List ℕ) (hw : r.tree.IsNode w)
        (hno_r : ¬ PreTerm.HasPort (r.tree.subtree w hw))
        (hno_s : ¬ PreTerm.HasPort ((PreTerm.flatten t).subtree u hu)),
      t.label v = some ⟨k, .sym r⟩ ∧
      PreTerm.toRankedTree ((PreTerm.flatten t).subtree u hu) hno_s =
        PreTerm.toRankedTree (r.tree.subtree w hw) hno_r) ∨
    (∃ (w' : List ℕ) (_ : w' ≠ []) (hw' : ((PreTerm.flatten t).subtree u hu).IsNode w')
        (v : List ℕ) (hv : t.IsNode v),
      ((PreTerm.flatten t).subtree u hu).subtree w' hw' = PreTerm.flatten (t.subtree v hv)) := by
  rcases flattening_subtree_trichotomy t hu with hA | hB | ⟨v, i, _, hsp⟩
  · exact Or.inl hA
  · exact Or.inr hB
  · exfalso
    have hlab : ((PreTerm.flatten t).subtree u hu).label [] = some ⟨0, .port i⟩ := by
      rw [hsp]
      exact PreTerm.singlePort_label_nil i
    exact (PreTerm.rootNotPort_iff _).mp hroot i hlab

/-! ### Helper: Flattening Preserves Port-Existence -/

/-- `PreTerm.flatten t` has a port iff `t` has a port. -/
theorem hasPort_flatten_iff {S : ℕ → Type*} {n : ℕ} (t : PreTerm (Clone S) n) :
    PreTerm.HasPort (PreTerm.flatten t) ↔ PreTerm.HasPort t := by
  rw [PreTerm.hasPort_iff, PreTerm.hasPort_iff]
  constructor
  · rintro ⟨u, i, hu⟩
    rcases (PreTerm.flatten_label_port_iff t u i).mp hu with ⟨v, hpos⟩
    exact ⟨v, i, (PreTerm.flatPosValid_portLeaf_iff t v i).mp (PreTerm.flatPos_valid hpos)⟩
  · rintro ⟨v, i, hv⟩
    have hv_node : t.IsNode v := RankedTree.isNode_of_label_eq_some hv
    rcases PreTerm.flatPos_reach_node t v hv_node with ⟨u, hu⟩
    rw [hv] at hu
    exact ⟨u, i, (PreTerm.flatten_label_port_iff t u i).mpr ⟨v, hu⟩⟩

/-! ### Lemma 4 (`lem:has-a-leaf`, `main.tex:365-371`) -/

/-- **Lemma 4** (`lem:has-a-leaf`, `main.tex:365-371`): every subtree of `Clone.mu n t` has a port
if and only if every subtree of `t` has a port and every non-port node of `t` has label of kind 3
or 4. -/
theorem every_subtree_hasPort_flatten_iff {n : ℕ} (t : Clone (Clone BinSym) n) :
    (∀ (u : List ℕ) (hu : (Clone.mu n t).tree.IsNode u),
        PreTerm.HasPort ((Clone.mu n t).tree.subtree u hu)) ↔
      (∀ (v : List ℕ) (hv : t.tree.IsNode v), PreTerm.HasPort (t.tree.subtree v hv)) ∧
      (∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
        t.tree.label v = some ⟨k, .sym r⟩ → termKind r = .kind3 ∨ termKind r = .kind4) := by
  constructor
  · intro hall
    constructor
    · intro v hv
      rcases PreTerm.flatPos_reach_node t.tree v hv with ⟨u, hu⟩
      rcases (t.tree.isNode_iff_exists v).mp hv with ⟨k, sym, htv⟩
      rw [htv] at hu
      cases sym with
      | port i =>
        exact (PreTerm.hasPort_iff _).mpr ⟨[], i, by rw [RankedTree.subtree_label]; simpa using htv⟩
      | sym r =>
        have hu_fl : (PreTerm.flatten t.tree).IsNode u := by
          rw [PreTerm.flatten_isNode_iff, hu]; rfl
        have hu_node : (Clone.mu n t).tree.IsNode u := by
          rw [Clone.mu_tree]; exact hu_fl
        have hp := hall u hu_node
        have hsub_eq : (Clone.mu n t).tree.subtree u hu_node =
            (PreTerm.flatten t.tree).subtree u hu_fl := by
          apply RankedTree.ext; funext z
          rw [RankedTree.subtree_label, RankedTree.subtree_label, Clone.mu_tree]
        rw [hsub_eq, PreTerm.flatten_subtree_of_inside_nil hu hu_fl hv] at hp
        exact (hasPort_flatten_iff _).mp hp
    · intro v k r htv
      by_contra hnot
      have h12 : termKind r = .kind1 ∨ termKind r = .kind2 := by
        cases hr : termKind r <;> simp_all
      have hex_np : ∃ (w : List ℕ) (hw : r.tree.IsNode w),
        ¬ PreTerm.HasPort (r.tree.subtree w hw) := by
        rcases h12 with h1 | h2
        · rcases (isKind1_iff r).mp ((termKind_eq_kind1_iff r).mp h1) with ⟨w, hw, hnp, _⟩
          exact ⟨w, hw, hnp⟩
        · exact ((isKind2_iff r).mp ((termKind_eq_kind2_iff r).mp h2)).1
      rcases hex_np with ⟨w, hw, hnp⟩
      have hv_node : t.tree.IsNode v := RankedTree.isNode_of_label_eq_some htv
      rcases PreTerm.flatPos_reach_node t.tree v hv_node with ⟨u₀, hu₀⟩
      rw [htv] at hu₀
      rcases (r.tree.isNode_iff_exists w).mp hw with ⟨d, sym, hwl⟩
      cases sym with
      | port j =>
        exact hnp ((PreTerm.hasPort_iff _).mpr ⟨[], j,
          by rw [RankedTree.subtree_label]; simpa using hwl⟩)
      | sym σ =>
        have hpos_uw : PreTerm.flatPos t.tree (u₀ ++ w) = some (.inside v w) := by
          rw [PreTerm.flatPos_append, hu₀, Option.bind_some]
          simpa using PreTerm.foldlM_flatStep_inside (w := []) htv (by simpa using hwl)
        have huw_fl : (PreTerm.flatten t.tree).IsNode (u₀ ++ w) := by
          rw [PreTerm.flatten_isNode_iff, hpos_uw]; rfl
        have huw_node : (Clone.mu n t).tree.IsNode (u₀ ++ w) := by
          rw [Clone.mu_tree]; exact huw_fl
        rcases PreTerm.flatten_subtree_of_portFree_in_label hpos_uw huw_fl htv hw hnp with ⟨hno', _⟩
        have hsub_eq : (Clone.mu n t).tree.subtree (u₀ ++ w) huw_node =
            (PreTerm.flatten t.tree).subtree (u₀ ++ w) huw_fl := by
          apply RankedTree.ext; funext z
          rw [RankedTree.subtree_label, RankedTree.subtree_label, Clone.mu_tree]
        have hp := hall (u₀ ++ w) huw_node
        rw [hsub_eq] at hp
        exact hno' hp
  · rintro ⟨hall_t, h34⟩ u hu
    have hu_fl : (PreTerm.flatten t.tree).IsNode u := by rwa [← Clone.mu_tree]
    have hsub_eq : (Clone.mu n t).tree.subtree u hu = (PreTerm.flatten t.tree).subtree u hu_fl := by
      apply RankedTree.ext; funext z
      rw [RankedTree.subtree_label, RankedTree.subtree_label, Clone.mu_tree]
    rw [hsub_eq]
    by_contra hno
    have hroot : PreTerm.RootNotPort ((PreTerm.flatten t.tree).subtree u hu_fl) :=
      (PreTerm.rootNotPort_iff _).mpr fun i hi ↦
        hno ((PreTerm.hasPort_iff _).mpr ⟨[], i, hi⟩)
    rcases flattening_subtree t.tree hu_fl hroot with
      ⟨v, k, r, w, hw, hno_r, _, htv, _⟩ | ⟨w', _, hw', v, hv, hsub⟩
    · rcases h34 v k r htv with h3 | h4
      · exact hno_r (((isKind3_iff r).mp ((termKind_eq_kind3_iff r).mp h3)).1 w hw)
      · exact hno_r (((isKind4_iff r).mp ((termKind_eq_kind4_iff r).mp h4)).1 w hw)
    · have hflat_hp : PreTerm.HasPort (PreTerm.flatten (t.tree.subtree v hv)) :=
        (hasPort_flatten_iff _).mpr (hall_t v hv)
      rw [← hsub] at hflat_hp
      rcases (PreTerm.hasPort_iff _).mp hflat_hp with ⟨z, i, hz⟩
      rw [RankedTree.subtree_label] at hz
      exact hno ((PreTerm.hasPort_iff _).mpr ⟨w' ++ z, i, by simpa [RankedTree.subtree_label,
        List.append_assoc] using hz⟩)

/-! ### Lemma 5 (`lem:port-twice`, `main.tex:378-384`) -/

/-- Helper: if no port occurs twice in `t` and every non-port label of `t` is of Kind 4, then
`PreTerm.flatPos t.tree` is injective on `FlatPos.inside v []` and `FlatPos.portLeaf v i`
(indeed, every path `u` reaching a macro-node `v` is uniquely determined by `v`!). -/
private theorem flatPos_portLeaf_unique_of_kind4 {n : ℕ} {t : Clone (Clone BinSym) n}
    (hnot_t : ¬ PreTerm.PortOccursTwice t.tree)
    (h4 : ∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
      t.tree.label v = some ⟨k, .sym r⟩ → termKind r = .kind4) :
    ¬ PreTerm.PortOccursTwice (Clone.mu n t).tree := by
  -- Prove by induction on `v` that `flatPos t.tree u = some (.inside v [])` or `.portLeaf v i`
  -- uniquely determines `u`!
  have hunique_macro : ∀ (v : List ℕ) (u₁ u₂ : List ℕ),
      (PreTerm.flatPos t.tree u₁ = some (.inside v []) ∧
        PreTerm.flatPos t.tree u₂ = some (.inside v [])) ∨
      (∃ i : Fin n, PreTerm.flatPos t.tree u₁ = some (.portLeaf v i) ∧
        PreTerm.flatPos t.tree u₂ = some (.portLeaf v i)) →
      u₁ = u₂ := by
    -- Stronger general lemma: for any `u`, if `flatPos t.tree u = some p`, the sequence of macro
    -- steps is uniquely recoverable from the target `v`! Prove by induction on `v`!
    intro v
    induction v using List.reverseRecOn with
    | nil =>
      intro u₁ u₂ h
      -- Show `u` reaching `(.inside [] [])` or `(.portLeaf [] i)` MUST be `[]`!
      have hnil : ∀ u, (PreTerm.flatPos t.tree u = some (.inside [] []) ∨
          ∃ i, PreTerm.flatPos t.tree u = some (.portLeaf [] i)) → u = [] := by
        intro u hu
        -- Notice `flatPos` never decreases the length of the `v`-component; and if `u ≠ []`,
        -- either `w ≠ []` (stays at `v = []` with `w ≠ []`) or `v` becomes nonempty!
        have hmon : ∀ z (p : FlatPos n), PreTerm.flatPos t.tree z = some p →
            match p with
            | .inside v' w' => (z = [] ∧ v' = [] ∧ w' = []) ∨ v' ≠ [] ∨ w' ≠ []
            | .portLeaf v' _ => v' ≠ [] := by
          intro z
          induction z using List.reverseRecOn with
          | nil =>
            intro p hp
            rw [PreTerm.flatPos_nil] at hp
            rcases t.root_label_exists_sym with ⟨k₀, s₀, hs₀⟩
            rw [PreTerm.flatInit_of_sym hs₀] at hp
            injection hp with heq
            subst heq
            exact Or.inl ⟨rfl, rfl, rfl⟩
          | append_singleton zs d ih =>
            intro p hp
            rw [PreTerm.flatPos_append_singleton] at hp
            cases hzs : PreTerm.flatPos t.tree zs with
            | none => simp [hzs] at hp
            | some q =>
              simp only [hzs, Option.bind_some] at hp
              cases q with
              | portLeaf v' i => rw [PreTerm.flatStep_portLeaf] at hp; cases hp
              | inside v' w' =>
                rcases (PreTerm.flatPosValid_inside_iff _ _ _).mp (PreTerm.flatPos_valid hzs) with
                  ⟨k, s, _, _, hv', _⟩
                cases hwd : s.tree.label (w' ++ [d]) with
                | none =>
                  have hsome : (PreTerm.flatStep t.tree (.inside v' w') d).isSome = true := by
                    rw [hp]; rfl
                  rcases (PreTerm.flatStep_isSome_iff (PreTerm.flatPos_valid hzs) d).mp hsome with
                    ⟨r'', _, hread, hdlt⟩
                  rcases (PreTerm.flatPosValid_inside_iff _ _ _).mp (PreTerm.flatPos_valid hzs) with
                    ⟨k₂, s₂, r₂, σ₂, hv₂, hw₂⟩
                  rw [hv'] at hv₂; injection hv₂ with hps; cases hps
                  rw [PreTerm.flatRead_inside_sym hv' hw₂] at hread
                  injection hread with hpr; cases hpr
                  exact absurd ((s.tree.isNode_append_singleton_iff w' d).mpr ⟨r'', .sym σ₂, hw₂,
                    hdlt⟩)
                    (RankedTree.not_isNode_of_label_eq_none hwd)
                | some symd =>
                  rcases symd with ⟨r, sym⟩
                  cases sym with
                  | sym σ =>
                    rw [PreTerm.flatStep_inside_sym hv' hwd] at hp
                    injection hp with heq; subst heq
                    exact Or.inr (Or.inr (by simp))
                  | port j =>
                    have hvj : t.tree.IsNode (v' ++ [j.1]) :=
                      (t.tree.isNode_append_singleton_iff v' j.1).mpr ⟨k, .sym s, hv', j.2⟩
                    rcases (t.tree.isNode_iff_exists (v' ++ [j.1])).mp hvj with ⟨k', s', hs'⟩
                    cases s' with
                    | sym s' =>
                      rw [PreTerm.flatStep_inside_port_sym hv' hwd hs'] at hp
                      injection hp with heq; subst heq
                      exact Or.inr (Or.inl (by simp))
                    | port i =>
                      rw [PreTerm.flatStep_inside_port_port hv' hwd hs'] at hp
                      injection hp with heq; subst heq
                      simp
        rcases hu with h1 | ⟨i, h1⟩
        · rcases hmon u (.inside [] []) h1 with ⟨rfl, _, _⟩ | hne | hne
          · rfl
          · exact absurd rfl hne
          · exact absurd rfl hne
        · exact absurd rfl (hmon u (.portLeaf [] i) h1)
      rcases h with ⟨h1, h2⟩ | ⟨i, h1, h2⟩
      · rw [hnil u₁ (Or.inl h1), hnil u₂ (Or.inl h2)]
      · rw [hnil u₁ (Or.inr ⟨i, h1⟩), hnil u₂ (Or.inr ⟨i, h2⟩)]
    | append_singleton vs j ih =>
      intro u₁ u₂ h
      -- Any `u` reaching macro-node `vs ++ [j]` (with `w = []` or `.portLeaf`) must split as
      -- `u = u_pre ++ w_port` where `flatPos t.tree u_pre = some (.inside vs [])` and
      -- `s.tree.label w_port = some ⟨0, .port ⟨j, _⟩⟩`!
      have hdecomp : ∀ u, (PreTerm.flatPos t.tree u = some (.inside (vs ++ [j]) []) ∨
          ∃ i, PreTerm.flatPos t.tree u = some (.portLeaf (vs ++ [j]) i)) →
          ∃ (u_pre w_port : List ℕ) (k : ℕ) (s : Clone BinSym k) (hj : j < k),
            u = u_pre ++ w_port ∧
            t.tree.label vs = some ⟨k, .sym s⟩ ∧
            PreTerm.flatPos t.tree u_pre = some (.inside vs []) ∧
            s.tree.label w_port = some ⟨0, .port ⟨j, hj⟩⟩ := by
        intro u hu
        -- Walk backward from `u` while `w` is inside `s`: at the last step `u = xs ++ [d]`,
        -- `flatPos t.tree xs = some (.inside vs w')` with `s.tree.label (w' ++ [d]) = port j`,
        -- and inductively `xs = u_pre ++ w'` with `flatPos t.tree u_pre = some (.inside vs [])`!
        have hback : ∀ (z : List ℕ) (v' w' : List ℕ),
            PreTerm.flatPos t.tree z = some (.inside v' w') →
            ∃ z₀ : List ℕ, z = z₀ ++ w' ∧ PreTerm.flatPos t.tree z₀ = some (.inside v' []) := by
          intro z
          induction z using List.reverseRecOn with
          | nil =>
            intro v' w' hz
            rw [PreTerm.flatPos_nil] at hz
            rcases t.root_label_exists_sym with ⟨k₀, s₀, hs₀⟩
            rw [PreTerm.flatInit_of_sym hs₀] at hz
            injection hz with heq
            cases heq
            exact ⟨[], rfl, by rw [PreTerm.flatPos_nil, PreTerm.flatInit_of_sym hs₀]⟩
          | append_singleton zs d ihz =>
            intro v' w' hz
            rw [PreTerm.flatPos_append_singleton] at hz
            cases hzs : PreTerm.flatPos t.tree zs with
            | none => simp [hzs] at hz
            | some q =>
              simp only [hzs, Option.bind_some] at hz
              cases q with
              | portLeaf _ _ => rw [PreTerm.flatStep_portLeaf] at hz; cases hz
              | inside v₀ w₀ =>
                rcases (PreTerm.flatPosValid_inside_iff _ _ _).mp (PreTerm.flatPos_valid hzs) with
                  ⟨k, s, r₀, σ₀, hv₀, hw₀⟩
                cases hwd : s.tree.label (w₀ ++ [d]) with
                | none =>
                  have hsome : (PreTerm.flatStep t.tree (.inside v₀ w₀) d).isSome = true := by
                    rw [hz]; rfl
                  rcases (PreTerm.flatStep_isSome_iff (PreTerm.flatPos_valid hzs) d).mp hsome with
                    ⟨r'', _, hread, hdlt⟩
                  rw [PreTerm.flatRead_inside_sym hv₀ hw₀] at hread
                  injection hread with hpr; cases hpr
                  exact absurd ((s.tree.isNode_append_singleton_iff w₀ d).mpr
                    ⟨r₀, .sym σ₀, hw₀, hdlt⟩) (RankedTree.not_isNode_of_label_eq_none hwd)
                | some symd =>
                  rcases symd with ⟨r, sym⟩
                  cases sym with
                  | sym σ =>
                    rw [PreTerm.flatStep_inside_sym hv₀ hwd] at hz
                    injection hz with heq
                    rcases FlatPos.inside.inj heq with ⟨rfl, rfl⟩
                    rcases ihz v₀ w₀ hzs with ⟨z₀, rfl, hz₀⟩
                    exact ⟨z₀, by simp [List.append_assoc], hz₀⟩
                  | port p =>
                    have hvj : t.tree.IsNode (v₀ ++ [p.1]) :=
                      (t.tree.isNode_append_singleton_iff v₀ p.1).mpr ⟨k, .sym s, hv₀, p.2⟩
                    rcases (t.tree.isNode_iff_exists (v₀ ++ [p.1])).mp hvj with ⟨k', s', hs'⟩
                    cases s' with
                    | port i =>
                      rw [PreTerm.flatStep_inside_port_port hv₀ hwd hs'] at hz
                      cases hz
                    | sym s' =>
                      rw [PreTerm.flatStep_inside_port_sym hv₀ hwd hs'] at hz
                      injection hz with heq
                      rcases FlatPos.inside.inj heq with ⟨rfl, rfl⟩
                      exact ⟨zs ++ [d], by simp, by
                        rw [PreTerm.flatPos_append_singleton, hzs, Option.bind_some,
                          PreTerm.flatStep_inside_port_sym hv₀ hwd hs']⟩
        -- Now decompose the last step of `u` (note `u ≠ []` since `vs ++ [j] ≠ []`).
        cases u using List.reverseRecOn with
        | nil =>
          rcases t.root_label_exists_sym with ⟨k₀, s₀, hs₀⟩
          rcases hu with h1 | ⟨i, h1⟩
          · rw [PreTerm.flatPos_nil, PreTerm.flatInit_of_sym hs₀] at h1
            injection h1 with heq
            have hne := (FlatPos.inside.inj heq).1
            simp at hne
          · rw [PreTerm.flatPos_nil, PreTerm.flatInit_of_sym hs₀] at h1
            cases h1
        | append_singleton xs d =>
          have hfp_step : PreTerm.flatPos t.tree (xs ++ [d]) =
              (PreTerm.flatPos t.tree xs).bind (fun p ↦ PreTerm.flatStep t.tree p d) :=
            PreTerm.flatPos_append_singleton t.tree xs d
          cases hxs : PreTerm.flatPos t.tree xs with
          | none =>
            rw [hxs] at hfp_step
            rcases hu with h1 | ⟨i, h1⟩ <;> simp [hfp_step] at h1
          | some q =>
            rw [hxs, Option.bind_some] at hfp_step
            cases q with
            | portLeaf _ _ =>
              rw [PreTerm.flatStep_portLeaf] at hfp_step
              rcases hu with h1 | ⟨i, h1⟩ <;> simp [hfp_step] at h1
            | inside v₀ w₀ =>
              rcases (PreTerm.flatPosValid_inside_iff _ _ _).mp (PreTerm.flatPos_valid hxs) with
                ⟨k, s, r₀, σ₀, hv₀, hw₀⟩
              cases hwd : s.tree.label (w₀ ++ [d]) with
              | none =>
                have hsome : (PreTerm.flatStep t.tree (.inside v₀ w₀) d).isSome = true := by
                  rcases hu with h1 | ⟨i, h1⟩ <;> rw [← hfp_step, h1] <;> rfl
                rcases (PreTerm.flatStep_isSome_iff (PreTerm.flatPos_valid hxs) d).mp hsome with
                  ⟨r'', _, hread, hdlt⟩
                rw [PreTerm.flatRead_inside_sym hv₀ hw₀] at hread
                injection hread with hpr; cases hpr
                exact absurd ((s.tree.isNode_append_singleton_iff w₀ d).mpr
                  ⟨r₀, .sym σ₀, hw₀, hdlt⟩) (RankedTree.not_isNode_of_label_eq_none hwd)
              | some symd =>
                rcases symd with ⟨r, sym⟩
                cases sym with
                | sym σ =>
                  rw [PreTerm.flatStep_inside_sym hv₀ hwd] at hfp_step
                  rcases hu with h1 | ⟨i, h1⟩
                  · rw [hfp_step] at h1
                    injection h1 with heq
                    have hne := (FlatPos.inside.inj heq).2
                    simp at hne
                  · rw [hfp_step] at h1
                    cases h1
                | port p =>
                  have hvj : t.tree.IsNode (v₀ ++ [p.1]) :=
                    (t.tree.isNode_append_singleton_iff v₀ p.1).mpr ⟨k, .sym s, hv₀, p.2⟩
                  rcases (t.tree.isNode_iff_exists (v₀ ++ [p.1])).mp hvj with ⟨k', s', hs'⟩
                  have hv_eq : v₀ ++ [p.1] = vs ++ [j] := by
                    cases s' with
                    | sym s' =>
                      rw [PreTerm.flatStep_inside_port_sym hv₀ hwd hs'] at hfp_step
                      rcases hu with h1 | ⟨i, h1⟩
                      · rw [hfp_step] at h1
                        injection h1 with heq
                        exact (FlatPos.inside.inj heq).1
                      · rw [hfp_step] at h1; cases h1
                    | port i =>
                      rw [PreTerm.flatStep_inside_port_port hv₀ hwd hs'] at hfp_step
                      rcases hu with h1 | ⟨i', h1⟩
                      · rw [hfp_step] at h1; cases h1
                      · rw [hfp_step] at h1
                        injection h1 with heq
                        exact (FlatPos.portLeaf.inj heq).1
                  have hpair := List.append_inj_left' hv_eq rfl
                  have hpj : p.1 = j := by
                    have := List.append_inj_right' hv_eq rfl
                    injection this
                  subst hpair
                  have hj_lt : j < k := hpj ▸ p.2
                  rcases hback xs v₀ w₀ hxs with ⟨u_pre, rfl, hu_pre⟩
                  have hp_eq : p = ⟨j, hj_lt⟩ := Fin.ext hpj
                  rw [hp_eq] at hwd
                  exact ⟨u_pre, w₀ ++ [d], k, s, hj_lt, by simp [List.append_assoc], hv₀, hu_pre,
                    hwd⟩
      have hu₁ : PreTerm.flatPos t.tree u₁ = some (.inside (vs ++ [j]) []) ∨
          ∃ i, PreTerm.flatPos t.tree u₁ = some (.portLeaf (vs ++ [j]) i) := by
        rcases h with ⟨h1, _⟩ | ⟨i, h1, _⟩
        · exact Or.inl h1
        · exact Or.inr ⟨i, h1⟩
      have hu₂ : PreTerm.flatPos t.tree u₂ = some (.inside (vs ++ [j]) []) ∨
          ∃ i, PreTerm.flatPos t.tree u₂ = some (.portLeaf (vs ++ [j]) i) := by
        rcases h with ⟨_, h2⟩ | ⟨i, _, h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨i, h2⟩
      rcases hdecomp u₁ hu₁ with ⟨u₁', w₁, k₁, s₁, hj₁, rfl, hvs₁, hu₁', hw₁⟩
      rcases hdecomp u₂ hu₂ with ⟨u₂', w₂, k₂, s₂, hj₂, rfl, hvs₂, hu₂', hw₂⟩
      rw [hvs₁] at hvs₂
      injection hvs₂ with hp
      cases hp
      have hu_eq : u₁' = u₂' := ih u₁' u₂' (Or.inl ⟨hu₁', hu₂'⟩)
      have hw_eq : w₁ = w₂ := by
        have hnot_s := ((isKind4_iff s₁).mp ((termKind_eq_kind4_iff s₁).mp (h4 vs k₁ s₁ hvs₁))).2
        by_contra hne
        exact hnot_s ((PreTerm.portOccursTwice_iff _).mpr ⟨⟨j, hj₁⟩, w₁, w₂, hne, hw₁, hw₂⟩)
      rw [hu_eq, hw_eq]
  -- Now prove `¬ PortOccursTwice (Clone.mu n t).tree`!
  rw [PreTerm.portOccursTwice_iff]
  rintro ⟨i, u₁, u₂, hne, hu₁, hu₂⟩
  rw [Clone.mu_tree, PreTerm.flatten_label_port_iff] at hu₁ hu₂
  rcases hu₁ with ⟨v₁, hp₁⟩
  rcases hu₂ with ⟨v₂, hp₂⟩
  have hv₁ : t.tree.label v₁ = some ⟨0, .port i⟩ :=
    (PreTerm.flatPosValid_portLeaf_iff _ _ _).mp (PreTerm.flatPos_valid hp₁)
  have hv₂ : t.tree.label v₂ = some ⟨0, .port i⟩ :=
    (PreTerm.flatPosValid_portLeaf_iff _ _ _).mp (PreTerm.flatPos_valid hp₂)
  have hv_eq : v₁ = v₂ := by
    by_contra hvne
    exact hnot_t ((PreTerm.portOccursTwice_iff _).mpr ⟨i, v₁, v₂, hvne, hv₁, hv₂⟩)
  subst hv_eq
  exact hne (hunique_macro v₁ u₁ u₂ (Or.inr ⟨i, hp₁, hp₂⟩))

/-- **Lemma 5** (`lem:port-twice`, `main.tex:378-384`): assuming every subtree of `Clone.mu n t`
has a port, some port occurs at least twice in `Clone.mu n t` iff either some port occurs at least
twice in `t`, or some node of `t` has label of kind 3. -/
theorem port_occurs_twice_flatten_iff {n : ℕ} (t : Clone (Clone BinSym) n)
    (hall : ∀ (u : List ℕ) (hu : (Clone.mu n t).tree.IsNode u),
      PreTerm.HasPort ((Clone.mu n t).tree.subtree u hu)) :
    PreTerm.PortOccursTwice (Clone.mu n t).tree ↔
      PreTerm.PortOccursTwice t.tree ∨
      ∃ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
        t.tree.label v = some ⟨k, .sym r⟩ ∧ termKind r = .kind3 := by
  have ⟨hall_t, h34⟩ := (every_subtree_hasPort_flatten_iff t).mp hall
  constructor
  · intro htw
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hnot_t, hnot3⟩
    have h4 : ∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
        t.tree.label v = some ⟨k, .sym r⟩ → termKind r = .kind4 := fun v k r hv ↦
      (h34 v k r hv).resolve_left (hnot3 v k r hv)
    exact flatPos_portLeaf_unique_of_kind4 hnot_t h4 htw
  · rintro (htw_t | ⟨v, k, r, htv, hr3⟩)
    · rcases (PreTerm.portOccursTwice_iff _).mp htw_t with ⟨i, v₁, v₂, hvne, hv₁, hv₂⟩
      rcases PreTerm.flatPos_reach_node t.tree v₁ (RankedTree.isNode_of_label_eq_some hv₁) with
        ⟨u₁, hu₁⟩
      rcases PreTerm.flatPos_reach_node t.tree v₂ (RankedTree.isNode_of_label_eq_some hv₂) with
        ⟨u₂, hu₂⟩
      rw [hv₁] at hu₁
      rw [hv₂] at hu₂
      have hune : u₁ ≠ u₂ := by
        intro heq
        subst heq
        rw [hu₁] at hu₂
        injection hu₂ with hp
        cases hp
        exact hvne rfl
      refine (PreTerm.portOccursTwice_iff _).mpr ⟨i, u₁, u₂, hune, ?_, ?_⟩
      · rw [Clone.mu_tree, PreTerm.flatten_label_port_iff]; exact ⟨v₁, hu₁⟩
      · rw [Clone.mu_tree, PreTerm.flatten_label_port_iff]; exact ⟨v₂, hu₂⟩
    · rcases (PreTerm.portOccursTwice_iff _).mp
        ((isKind3_iff r).mp ((termKind_eq_kind3_iff r).mp hr3)).2 with
        ⟨j, w₁, w₂, hwne, hw₁, hw₂⟩
      have hv_node : t.tree.IsNode v := RankedTree.isNode_of_label_eq_some htv
      rcases PreTerm.flatPos_reach_node t.tree v hv_node with ⟨u₀, hu₀⟩
      rw [htv] at hu₀
      have hw₁_ne : w₁ ≠ [] := fun hnil ↦
        (PreTerm.rootNotPort_iff r.tree).mp r.root_not_port j (hnil ▸ hw₁)
      have hw₂_ne : w₂ ≠ [] := fun hnil ↦
        (PreTerm.rootNotPort_iff r.tree).mp r.root_not_port j (hnil ▸ hw₂)
      have hvj : t.tree.IsNode (v ++ [j.1]) :=
        (t.tree.isNode_append_singleton_iff v j.1).mpr ⟨k, .sym r, htv, j.2⟩
      have hsub_hp := (hasPort_flatten_iff _).mpr (hall_t (v ++ [j.1]) hvj)
      rcases (PreTerm.hasPort_iff _).mp hsub_hp with ⟨z, i, hz⟩
      have hj1 := PreTerm.foldlM_flatStep_to_port (w := []) htv (by simpa using hw₁) hw₁_ne
      have hj2 := PreTerm.foldlM_flatStep_to_port (w := []) htv (by simpa using hw₂) hw₂_ne
      rcases (t.tree.isNode_iff_exists (v ++ [j.1])).mp hvj with ⟨k', s', hs'⟩
      rw [hs'] at hj1 hj2
      have hsub12 : ∃ (huw1 : (PreTerm.flatten t.tree).IsNode (u₀ ++ w₁))
          (huw2 : (PreTerm.flatten t.tree).IsNode (u₀ ++ w₂)),
          (PreTerm.flatten t.tree).subtree (u₀ ++ w₁) huw1 =
            PreTerm.flatten (t.tree.subtree (v ++ [j.1]) hvj) ∧
          (PreTerm.flatten t.tree).subtree (u₀ ++ w₂) huw2 =
            PreTerm.flatten (t.tree.subtree (v ++ [j.1]) hvj) := by
        cases s' with
        | sym s' =>
          have hpos1 : PreTerm.flatPos t.tree (u₀ ++ w₁) = some (.inside (v ++ [j.1]) []) := by
            rw [PreTerm.flatPos_append, hu₀, Option.bind_some, hj1]
          have hpos2 : PreTerm.flatPos t.tree (u₀ ++ w₂) = some (.inside (v ++ [j.1]) []) := by
            rw [PreTerm.flatPos_append, hu₀, Option.bind_some, hj2]
          have huw1 : (PreTerm.flatten t.tree).IsNode (u₀ ++ w₁) := by
            rw [PreTerm.flatten_isNode_iff, hpos1]; rfl
          have huw2 : (PreTerm.flatten t.tree).IsNode (u₀ ++ w₂) := by
            rw [PreTerm.flatten_isNode_iff, hpos2]; rfl
          exact ⟨huw1, huw2,
            PreTerm.flatten_subtree_of_inside_nil hpos1 huw1 hvj,
            PreTerm.flatten_subtree_of_inside_nil hpos2 huw2 hvj⟩
        | port a =>
          have hpos1 : PreTerm.flatPos t.tree (u₀ ++ w₁) = some (.portLeaf (v ++ [j.1]) a) := by
            rw [PreTerm.flatPos_append, hu₀, Option.bind_some, hj1]
          have hpos2 : PreTerm.flatPos t.tree (u₀ ++ w₂) = some (.portLeaf (v ++ [j.1]) a) := by
            rw [PreTerm.flatPos_append, hu₀, Option.bind_some, hj2]
          have huw1 : (PreTerm.flatten t.tree).IsNode (u₀ ++ w₁) := by
            rw [PreTerm.flatten_isNode_iff, hpos1]; rfl
          have huw2 : (PreTerm.flatten t.tree).IsNode (u₀ ++ w₂) := by
            rw [PreTerm.flatten_isNode_iff, hpos2]; rfl
          exact ⟨huw1, huw2,
            PreTerm.flatten_subtree_of_portLeaf hpos1 huw1 hvj,
            PreTerm.flatten_subtree_of_portLeaf hpos2 huw2 hvj⟩
      rcases hsub12 with ⟨huw1_node, huw2_node, hsub1, hsub2⟩
      have hlab1 : (Clone.mu n t).tree.label ((u₀ ++ w₁) ++ z) = some ⟨0, .port i⟩ := by
        rw [Clone.mu_tree, ← RankedTree.subtree_label (hu := huw1_node), hsub1]
        exact hz
      have hlab2 : (Clone.mu n t).tree.label ((u₀ ++ w₂) ++ z) = some ⟨0, .port i⟩ := by
        rw [Clone.mu_tree, ← RankedTree.subtree_label (hu := huw2_node), hsub2]
        exact hz
      have hne_path : (u₀ ++ w₁) ++ z ≠ (u₀ ++ w₂) ++ z := by
        intro heq
        exact hwne (List.append_cancel_left (List.append_cancel_right heq))
      exact (PreTerm.portOccursTwice_iff _).mpr ⟨i, _, _, hne_path, hlab1, hlab2⟩

/-! ### Lemma 6 (`lem:antiregular`, `main.tex:395-405`) -/

/-- Condition `(ii)` of **Lemma 6** (`lem:antiregular`, `main.tex:399-403`) for a port-free
pre-term `t : PreTerm (Clone BinSym) n`: every node `u` of `t` has a descendant `v` such that
either `(a)` the label of `v` is of Kind 2, or `(b)` all nodes in `t|_v` are of Kind 4 and the
flattening of `t|_v` is densely antiregular. -/
def ConditionII {n : ℕ} (t : PreTerm (Clone BinSym) n) (hnp : ¬ PreTerm.HasPort t) : Prop :=
  ∀ (u : List ℕ), t.IsNode u →
    ∃ (w : List ℕ) (hv : t.IsNode (u ++ w)),
      (∃ (k : ℕ) (r : Clone BinSym k), t.label (u ++ w) = some ⟨k, .sym r⟩ ∧ termKind r = .kind2) ∨
      ((∀ (z : List ℕ) (k : ℕ) (r : Clone BinSym k),
          (t.subtree (u ++ w) hv).label z = some ⟨k, .sym r⟩ → termKind r = .kind4) ∧
        IsDenselyAntiregular (PreTerm.toRankedTree (PreTerm.flatten (t.subtree (u ++ w) hv))
          (by
            rw [hasPort_flatten_iff]
            intro hp
            rcases (PreTerm.hasPort_iff _).mp hp with ⟨z, i, hz⟩
            rw [RankedTree.subtree_label] at hz
            exact hnp ((PreTerm.hasPort_iff _).mpr ⟨(u ++ w) ++ z, i, hz⟩))))

/-- Characterization of `ConditionII`. -/
theorem conditionII_iff {n : ℕ} (t : PreTerm (Clone BinSym) n) (hnp : ¬ PreTerm.HasPort t) :
    ConditionII t hnp ↔
      ∀ (u : List ℕ), t.IsNode u →
        ∃ (w : List ℕ) (hv : t.IsNode (u ++ w)),
          (∃ (k : ℕ) (r : Clone BinSym k),
              t.label (u ++ w) = some ⟨k, .sym r⟩ ∧ termKind r = .kind2) ∨
          ((∀ (z : List ℕ) (k : ℕ) (r : Clone BinSym k),
              (t.subtree (u ++ w) hv).label z = some ⟨k, .sym r⟩ → termKind r = .kind4) ∧
            IsDenselyAntiregular (PreTerm.toRankedTree (PreTerm.flatten (t.subtree (u ++ w) hv))
              (by
                rw [hasPort_flatten_iff]
                intro hp
                rcases (PreTerm.hasPort_iff _).mp hp with ⟨z, i, hz⟩
                rw [RankedTree.subtree_label] at hz
                exact hnp ((PreTerm.hasPort_iff _).mpr ⟨(u ++ w) ++ z, i, hz⟩)))) :=
  Iff.rfl

/-- Helper: `toRankedTree` commutes with taking subtrees. -/
theorem toRankedTree_subtree {S : ℕ → Type*} {n : ℕ} (t : PreTerm S n) (hnp : ¬ PreTerm.HasPort t)
    {u : List ℕ} (hu : t.IsNode u) :
    ∃ (hu' : (PreTerm.toRankedTree t hnp).IsNode u) (hnp' : ¬ PreTerm.HasPort (t.subtree u hu)),
      (PreTerm.toRankedTree t hnp).subtree u hu' = PreTerm.toRankedTree (t.subtree u hu) hnp' := by
  have hu' : (PreTerm.toRankedTree t hnp).IsNode u := by
    rcases (t.isNode_iff_exists u).mp hu with ⟨k, sym, hlab⟩
    cases sym with
    | port i => exact absurd ((PreTerm.hasPort_iff _).mpr ⟨u, i, hlab⟩) hnp
    | sym σ =>
      exact RankedTree.isNode_of_label_eq_some ((PreTerm.toRankedTree_label_eq hnp u).mpr hlab)
  have hnp' : ¬ PreTerm.HasPort (t.subtree u hu) := by
    intro hp
    rcases (PreTerm.hasPort_iff _).mp hp with ⟨z, i, hz⟩
    rw [RankedTree.subtree_label] at hz
    exact hnp ((PreTerm.hasPort_iff _).mpr ⟨u ++ z, i, hz⟩)
  refine ⟨hu', hnp', ?_⟩
  apply RankedTree.ext
  funext z
  cases hl : (t.subtree u hu).label z with
  | none =>
    rw [RankedTree.subtree_label] at hl
    have hL : ((PreTerm.toRankedTree t hnp).subtree u hu').label z = none := by
      rw [RankedTree.subtree_label]
      cases h1 : (PreTerm.toRankedTree t hnp).label (u ++ z) with
      | none => rfl
      | some x =>
        rcases x with ⟨k, σ⟩
        have := (PreTerm.toRankedTree_label_eq hnp (u ++ z)).mp h1
        rw [hl] at this; cases this
    have hR : (PreTerm.toRankedTree (t.subtree u hu) hnp').label z = none := by
      cases h1 : (PreTerm.toRankedTree (t.subtree u hu) hnp').label z with
      | none => rfl
      | some x =>
        rcases x with ⟨k, σ⟩
        have := (PreTerm.toRankedTree_label_eq hnp' z).mp h1
        rw [RankedTree.subtree_label, hl] at this; cases this
    rw [hL, hR]
  | some x =>
    rcases x with ⟨k, sym⟩
    cases sym with
    | port i =>
      rw [RankedTree.subtree_label] at hl
      exact absurd ((PreTerm.hasPort_iff _).mpr ⟨u ++ z, i, hl⟩) hnp
    | sym σ =>
      rw [RankedTree.subtree_label] at hl
      rw [RankedTree.subtree_label, (PreTerm.toRankedTree_label_eq hnp (u ++ z)).mpr hl,
        (PreTerm.toRankedTree_label_eq hnp' z).mpr (by rw [RankedTree.subtree_label]; exact hl)]

/-- **Lemma 6** (`lem:antiregular`, `main.tex:395-405`): for any port-free pre-term
`t : PreTerm (Clone BinSym) n`, `PreTerm.flatten t` is densely antiregular iff (i) no node of `t`
is of Kind 1, and (ii) `ConditionII t hnp` holds. -/
theorem isDenselyAntiregular_flatten_iff {n : ℕ} (t : PreTerm (Clone BinSym) n)
    (hnp : ¬ PreTerm.HasPort t) :
    IsDenselyAntiregular (PreTerm.toRankedTree (PreTerm.flatten t)
      (by rwa [hasPort_flatten_iff])) ↔
      (∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
        t.label v = some ⟨k, .sym r⟩ → termKind r ≠ .kind1) ∧
      ConditionII t hnp := by
  have hnp_flat : ¬ PreTerm.HasPort (PreTerm.flatten t) := by rwa [hasPort_flatten_iff]
  constructor
  · intro hda
    constructor
    · -- Condition (i): no node of `t` is of Kind 1.
      intro v k r htv hr1
      rcases (isKind1_iff r).mp ((termKind_eq_kind1_iff r).mp hr1) with ⟨w, hw, hnp_w, hnda_w⟩
      rcases PreTerm.flatPos_reach_node t v (RankedTree.isNode_of_label_eq_some htv) with ⟨u₀, hu₀⟩
      rw [htv] at hu₀
      rcases (r.tree.isNode_iff_exists w).mp hw with ⟨d, sym, hwl⟩
      cases sym with
      | port j =>
        exact hnp_w ((PreTerm.hasPort_iff _).mpr ⟨[], j,
          by rw [RankedTree.subtree_label]; simpa using hwl⟩)
      | sym σ =>
        have hpos_uw : PreTerm.flatPos t (u₀ ++ w) = some (.inside v w) := by
          rw [PreTerm.flatPos_append, hu₀, Option.bind_some]
          simpa using PreTerm.foldlM_flatStep_inside (w := []) htv (by simpa using hwl)
        have huw_node : (PreTerm.flatten t).IsNode (u₀ ++ w) := by
          rw [PreTerm.flatten_isNode_iff, hpos_uw]; rfl
        rcases PreTerm.flatten_subtree_of_portFree_in_label hpos_uw huw_node htv hw hnp_w with
          ⟨hno', heq⟩
        rcases toRankedTree_subtree (PreTerm.flatten t) hnp_flat huw_node with ⟨huw', hno'', hsub⟩
        have hda_sub := isDenselyAntiregular_subtree hda huw'
        rw [hsub] at hda_sub
        have heq2 : PreTerm.toRankedTree ((PreTerm.flatten t).subtree (u₀ ++ w) huw_node) hno'' =
            PreTerm.toRankedTree ((PreTerm.flatten t).subtree (u₀ ++ w) huw_node) hno' := rfl
        rw [heq2, heq] at hda_sub
        exact hnda_w hda_sub
    · -- Condition (ii).
      rw [conditionII_iff]
      intro u hu
      by_cases hex2 : ∃ (w : List ℕ) (k : ℕ) (r : Clone BinSym k),
          t.label (u ++ w) = some ⟨k, .sym r⟩ ∧ termKind r = .kind2
      · rcases hex2 with ⟨w, k, r, hlab, hr2⟩
        exact ⟨w, RankedTree.isNode_of_label_eq_some hlab, Or.inl ⟨k, r, hlab, hr2⟩⟩
      · by_cases hex4 : ∃ (w : List ℕ) (hv : t.IsNode (u ++ w)),
            ∀ (z : List ℕ) (k : ℕ) (r : Clone BinSym k),
              (t.subtree (u ++ w) hv).label z = some ⟨k, .sym r⟩ → termKind r = .kind4
        · rcases hex4 with ⟨w, hv, hall4⟩
          refine ⟨w, hv, Or.inr ⟨hall4, ?_⟩⟩
          rcases PreTerm.flatPos_reach_node t (u ++ w) hv with ⟨x, hx⟩
          rcases (t.isNode_iff_exists (u ++ w)).mp hv with ⟨k, sym, hlab⟩
          cases sym with
          | port i => exact absurd ((PreTerm.hasPort_iff _).mpr ⟨u ++ w, i, hlab⟩) hnp
          | sym r =>
            rw [hlab] at hx
            have hx_node : (PreTerm.flatten t).IsNode x := by
              rw [PreTerm.flatten_isNode_iff, hx]; rfl
            rcases toRankedTree_subtree (PreTerm.flatten t) hnp_flat hx_node with
              ⟨hx', hnp_x, hsub_x⟩
            have hda_x := isDenselyAntiregular_subtree hda hx'
            rw [hsub_x] at hda_x
            have hfl := PreTerm.flatten_subtree_of_inside_nil hx hx_node hv
            have hnp_uw : ¬ PreTerm.HasPort (PreTerm.flatten (t.subtree (u ++ w) hv)) := by
              rw [hasPort_flatten_iff]
              intro hp
              rcases (PreTerm.hasPort_iff _).mp hp with ⟨z, i, hz⟩
              rw [RankedTree.subtree_label] at hz
              exact hnp ((PreTerm.hasPort_iff _).mpr ⟨(u ++ w) ++ z, i, hz⟩)
            have heq_rt : PreTerm.toRankedTree ((PreTerm.flatten t).subtree x hx_node) hnp_x =
                PreTerm.toRankedTree (PreTerm.flatten (t.subtree (u ++ w) hv)) hnp_uw := by
              apply RankedTree.ext; funext z
              cases h1 : (PreTerm.flatten (t.subtree (u ++ w) hv)).label z with
              | none =>
                have h2 : ((PreTerm.flatten t).subtree x hx_node).label z = none := by rw [hfl, h1]
                have hL : (PreTerm.toRankedTree _ hnp_x).label z = none := by
                  cases hl : (PreTerm.toRankedTree _ hnp_x).label z with
                  | none => rfl
                  | some y =>
                    rcases y with ⟨d, σ⟩
                    have := (PreTerm.toRankedTree_label_eq hnp_x z).mp hl
                    rw [h2] at this; cases this
                have hR : (PreTerm.toRankedTree (PreTerm.flatten (t.subtree (u ++ w) hv))
                    hnp_uw).label z = none := by
                  cases hl : (PreTerm.toRankedTree _ hnp_uw).label z with
                  | none => rfl
                  | some y =>
                    rcases y with ⟨d, σ⟩
                    have := (PreTerm.toRankedTree_label_eq hnp_uw z).mp hl
                    rw [h1] at this; cases this
                rw [hL, hR]
              | some y =>
                rcases y with ⟨d, sym'⟩
                cases sym' with
                | port i =>
                  rw [← hfl] at h1
                  exact absurd ((PreTerm.hasPort_iff _).mpr ⟨z, i, h1⟩) hnp_x
                | sym σ =>
                  rw [(PreTerm.toRankedTree_label_eq hnp_x z).mpr (by rw [hfl]; exact h1),
                    (PreTerm.toRankedTree_label_eq hnp_uw z).mpr h1]
            rwa [heq_rt] at hda_x
        · -- Otherwise, nodes of Kind 3 are dense in `t|_u`, contradicting dense antiregularity!
          exfalso
          -- First note no node of `t` is Kind 1 (already proved, or prove inline for `u ++ w`).
          have hno1 : ∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
              t.label v = some ⟨k, .sym r⟩ → termKind r ≠ .kind1 := by
            intro v k r htv hr1
            rcases (isKind1_iff r).mp ((termKind_eq_kind1_iff r).mp hr1) with ⟨w, hw, hnp_w, hnda_w⟩
            rcases PreTerm.flatPos_reach_node t v (RankedTree.isNode_of_label_eq_some htv) with
              ⟨u₀, hu₀⟩
            rw [htv] at hu₀
            rcases (r.tree.isNode_iff_exists w).mp hw with ⟨d, sym, hwl⟩
            cases sym with
            | port j =>
              exact hnp_w ((PreTerm.hasPort_iff _).mpr
                ⟨[], j, by rw [RankedTree.subtree_label]; simpa using hwl⟩)
            | sym σ =>
              have hpos_uw : PreTerm.flatPos t (u₀ ++ w) = some (.inside v w) := by
                rw [PreTerm.flatPos_append, hu₀, Option.bind_some]
                simpa using PreTerm.foldlM_flatStep_inside (w := []) htv (by simpa using hwl)
              have huw_node : (PreTerm.flatten t).IsNode (u₀ ++ w) := by
                rw [PreTerm.flatten_isNode_iff, hpos_uw]; rfl
              rcases PreTerm.flatten_subtree_of_portFree_in_label hpos_uw huw_node htv hw hnp_w with
                ⟨hno', heq⟩
              rcases toRankedTree_subtree (PreTerm.flatten t) hnp_flat huw_node with
                ⟨huw', hno'', hsub⟩
              have hda_sub := isDenselyAntiregular_subtree hda huw'
              rw [hsub] at hda_sub
              have heq2 :
                  PreTerm.toRankedTree ((PreTerm.flatten t).subtree (u₀ ++ w) huw_node) hno'' =
                  PreTerm.toRankedTree ((PreTerm.flatten t).subtree (u₀ ++ w) huw_node) hno' := rfl
              rw [heq2, heq] at hda_sub
              exact hnda_w hda_sub
          -- Reach `u` in `flatten t`.
          rcases PreTerm.flatPos_reach_node t u hu with ⟨x₀, hx₀⟩
          rcases (t.isNode_iff_exists u).mp hu with ⟨k₀, sym₀, hlab₀⟩
          cases sym₀ with
          | port i => exact absurd ((PreTerm.hasPort_iff _).mpr ⟨u, i, hlab₀⟩) hnp
          | sym r₀ =>
            rw [hlab₀] at hx₀
            have hx₀_node : (PreTerm.flatten t).IsNode x₀ := by
              rw [PreTerm.flatten_isNode_iff, hx₀]; rfl
            rcases toRankedTree_subtree (PreTerm.flatten t) hnp_flat hx₀_node with
              ⟨hx₀', hnp_x₀, hsub_x₀⟩
            have hda_x₀ := isDenselyAntiregular_subtree hda hx₀'
            -- Pick an antiregular subtree of `flatten (t|_u)` at some path `y`.
            rcases isDenselyAntiregular_exists_antiregular hda_x₀ with ⟨y, hy_rt, hant_y⟩
            have hy_fl : ((PreTerm.flatten t).subtree x₀ hx₀_node).IsNode y := by
              rw [hsub_x₀] at hy_rt
              rcases (RankedTree.isNode_iff_exists _ _).mp hy_rt with ⟨d, σ, hlab⟩
              exact RankedTree.isNode_of_label_eq_some
                ((PreTerm.toRankedTree_label_eq hnp_x₀ y).mp hlab)
            have hfl_u := PreTerm.flatten_subtree_of_inside_nil hx₀ hx₀_node hu
            have hy_u : (PreTerm.flatten (t.subtree u hu)).IsNode y := hfl_u ▸ hy_fl
            have hsome_y := (PreTerm.flatten_isNode_iff _ y).mp hy_u
            rcases Option.isSome_iff_exists.mp hsome_y with ⟨py, hpos_y⟩
            cases py with
            | portLeaf v i =>
              have htv :=
                (PreTerm.flatPosValid_portLeaf_iff _ _ _).mp (PreTerm.flatPos_valid hpos_y)
              rw [RankedTree.subtree_label] at htv
              exact hnp ((PreTerm.hasPort_iff _).mpr ⟨u ++ v, i, htv⟩)
            | inside v w =>
              rcases (PreTerm.flatPosValid_inside_iff _ _ _).mp (PreTerm.flatPos_valid hpos_y) with
                ⟨k, r, d, σ, hv_sub, hw_lab⟩
              have hv_t : t.label (u ++ v) = some ⟨k, .sym r⟩ := by
                rwa [RankedTree.subtree_label] at hv_sub
              -- `r` cannot be Kind 1 or Kind 2, so `r` is Kind 3 or Kind 4: every subtree of `r`
              -- has a port!
              have hr_hp :
                  PreTerm.HasPort
                    (r.tree.subtree w (RankedTree.isNode_of_label_eq_some hw_lab)) := by
                cases hrk : termKind r with
                | kind1 => exact absurd hrk (hno1 (u ++ v) k r hv_t)
                | kind2 => exact absurd ⟨v, k, r, hv_t, hrk⟩ hex2
                | kind3 => exact ((isKind3_iff r).mp ((termKind_eq_kind3_iff r).mp hrk)).1 w _
                | kind4 => exact ((isKind4_iff r).mp ((termKind_eq_kind4_iff r).mp hrk)).1 w _
              rcases (PreTerm.hasPort_iff _).mp hr_hp with ⟨w', j, hj⟩
              rw [RankedTree.subtree_label] at hj
              rcases PreTerm.flatten_subtree_of_hasPort_in_label hpos_y hy_u hv_sub hj with
                ⟨_, hw'_node, hvj, hsub_vj⟩
              have hvj_t : t.IsNode (u ++ (v ++ [j.1])) := (t.subtree_isNode_iff u hu _).mp hvj
              have hex3 : ∃ (z : List ℕ) (k3 : ℕ) (r3 : Clone BinSym k3),
                  (t.subtree (u ++ (v ++ [j.1])) hvj_t).label z = some ⟨k3, .sym r3⟩ ∧
                  termKind r3 = .kind3 := by
                by_contra hno3
                push Not at hno3
                refine hex4 ⟨v ++ [j.1], hvj_t, fun z k' r' hz ↦ ?_⟩
                have hz_t : t.label (u ++ ((v ++ [j.1]) ++ z)) = some ⟨k', .sym r'⟩ := by
                  rw [RankedTree.subtree_label, List.append_assoc] at hz
                  exact hz
                cases hrk : termKind r' with
                | kind1 => exact absurd hrk (hno1 _ k' r' hz_t)
                | kind2 => exact absurd ⟨(v ++ [j.1]) ++ z, k', r', hz_t, hrk⟩ hex2
                | kind3 => exact absurd hrk (hno3 z k' r' hz)
                | kind4 => rfl
              rcases hex3 with ⟨z3, k3, r3, hz3, hr3⟩
              have hz3_node : (t.subtree (u ++ (v ++ [j.1])) hvj_t).IsNode z3 :=
                RankedTree.isNode_of_label_eq_some hz3
              rcases PreTerm.flatPos_reach_node _ z3 hz3_node with ⟨x3, hx3⟩
              rw [hz3] at hx3
              rcases (PreTerm.portOccursTwice_iff _).mp
                ((isKind3_iff r3).mp ((termKind_eq_kind3_iff r3).mp hr3)).2 with
                ⟨p, a₁, a₂, hane, ha₁, ha₂⟩
              have ha₁_ne : a₁ ≠ [] := fun hnil ↦
                (PreTerm.rootNotPort_iff r3.tree).mp r3.root_not_port p (hnil ▸ ha₁)
              have ha₂_ne : a₂ ≠ [] := fun hnil ↦
                (PreTerm.rootNotPort_iff r3.tree).mp r3.root_not_port p (hnil ▸ ha₂)
              have hz3p : (t.subtree (u ++ (v ++ [j.1])) hvj_t).IsNode (z3 ++ [p.1]) :=
                (RankedTree.isNode_append_singleton_iff _ z3 p.1).mpr ⟨k3, .sym r3, hz3, p.2⟩
              rcases (RankedTree.isNode_iff_exists _ _).mp hz3p with ⟨kp, symp, hzp⟩
              cases symp with
              | port i =>
                rw [RankedTree.subtree_label] at hzp
                exact hnp ((PreTerm.hasPort_iff _).mpr ⟨_, i, hzp⟩)
              | sym rp =>
                have hpos_a1 : PreTerm.flatPos (t.subtree (u ++ (v ++ [j.1])) hvj_t) (x3 ++ a₁) =
                    some (.inside (z3 ++ [p.1]) []) := by
                  rw [PreTerm.flatPos_append, hx3, Option.bind_some,
                    PreTerm.foldlM_flatStep_to_port (w := []) hz3 (by simpa using ha₁) ha₁_ne, hzp]
                have hpos_a2 : PreTerm.flatPos (t.subtree (u ++ (v ++ [j.1])) hvj_t) (x3 ++ a₂) =
                    some (.inside (z3 ++ [p.1]) []) := by
                  rw [PreTerm.flatPos_append, hx3, Option.bind_some,
                    PreTerm.foldlM_flatStep_to_port (w := []) hz3 (by simpa using ha₂) ha₂_ne, hzp]
                have hna1 :
                    (PreTerm.flatten (t.subtree (u ++ (v ++ [j.1])) hvj_t)).IsNode (x3 ++ a₁) := by
                  rw [PreTerm.flatten_isNode_iff, hpos_a1]; rfl
                have hna2 :
                    (PreTerm.flatten (t.subtree (u ++ (v ++ [j.1])) hvj_t)).IsNode (x3 ++ a₂) := by
                  rw [PreTerm.flatten_isNode_iff, hpos_a2]; rfl
                have hsub_a1 := PreTerm.flatten_subtree_of_inside_nil hpos_a1 hna1 hz3p
                have hsub_a2 := PreTerm.flatten_subtree_of_inside_nil hpos_a2 hna2 hz3p
                have hsub_eq_vj : (t.subtree u hu).subtree (v ++ [j.1]) hvj =
                    t.subtree (u ++ (v ++ [j.1])) hvj_t :=
                  t.subtree_subtree u hu (v ++ [j.1]) hvj
                rw [hsub_eq_vj] at hsub_vj
                let p1 := w' ++ (x3 ++ a₁)
                let p2 := w' ++ (x3 ++ a₂)
                have hp1_ne_p2 : p1 ≠ p2 := by
                  intro heq
                  exact hane (List.append_cancel_left (List.append_cancel_left heq))
                have hnode_y1 : ((PreTerm.flatten (t.subtree u hu)).subtree y hy_u).IsNode p1 := by
                  dsimp only [p1]
                  rw [← RankedTree.subtree_isNode_iff _ w' hw'_node, hsub_vj]
                  exact hna1
                have hnode_y2 : ((PreTerm.flatten (t.subtree u hu)).subtree y hy_u).IsNode p2 := by
                  dsimp only [p2]
                  rw [← RankedTree.subtree_isNode_iff _ w' hw'_node, hsub_vj]
                  exact hna2
                have hsub_y_eq :
                    ((PreTerm.flatten (t.subtree u hu)).subtree y hy_u).subtree p1 hnode_y1 =
                    ((PreTerm.flatten (t.subtree u hu)).subtree y hy_u).subtree p2 hnode_y2 := by
                  apply RankedTree.ext; funext q
                  dsimp only [p1, p2]
                  rw [RankedTree.subtree_label, RankedTree.subtree_label,
                    ← List.append_assoc, ← List.append_assoc]
                  have h1 :
                      (((PreTerm.flatten (t.subtree u hu)).subtree y hy_u).subtree
                        w' hw'_node).label ((x3 ++ a₁) ++ q) =
                      (((PreTerm.flatten (t.subtree u hu)).subtree y hy_u).subtree
                        w' hw'_node).label ((x3 ++ a₂) ++ q) := by
                    rw [hsub_vj]
                    have e1 := congrArg (fun T : PreTerm BinSym n ↦ T.label q)
                      (hsub_a1.trans hsub_a2.symm)
                    simpa [RankedTree.subtree_label] using e1
                  simpa [RankedTree.subtree_label, List.append_assoc] using h1
                let Ty :=
                  ((PreTerm.toRankedTree (PreTerm.flatten t) hnp_flat).subtree x₀ hx₀').subtree
                    y hy_rt
                have hTy_eq : ∀ q : List ℕ, ∀ (d' : ℕ) (σ' : BinSym d'),
                    Ty.label q = some ⟨d', σ'⟩ ↔
                      ((PreTerm.flatten (t.subtree u hu)).subtree y hy_u).label q =
                        some ⟨d', .sym σ'⟩ := by
                  intro q d' σ'
                  dsimp only [Ty]
                  rw [RankedTree.subtree_label, RankedTree.subtree_label,
                    PreTerm.toRankedTree_label_eq hnp_flat (x₀ ++ (y ++ q))]
                  have h1 : ((PreTerm.flatten t).subtree x₀ hx₀_node).label (y ++ q) =
                      (PreTerm.flatten (t.subtree u hu)).label (y ++ q) := by
                    rw [hfl_u]
                  rw [RankedTree.subtree_label] at h1 ⊢
                  rw [h1]
                have hp1_Ty : Ty.IsNode p1 := by
                  rcases (RankedTree.isNode_iff_exists _ _).mp hnode_y1 with ⟨d', sym', hlab⟩
                  cases sym' with
                  | port i =>
                    rw [RankedTree.subtree_label, ← hfl_u, RankedTree.subtree_label] at hlab
                    exact absurd ((PreTerm.hasPort_iff _).mpr ⟨x₀ ++ (y ++ p1), i, hlab⟩) hnp_flat
                  | sym σ' => exact RankedTree.isNode_of_label_eq_some ((hTy_eq p1 d' σ').mpr hlab)
                have hp2_Ty : Ty.IsNode p2 := by
                  rcases (RankedTree.isNode_iff_exists _ _).mp hnode_y2 with ⟨d', sym', hlab⟩
                  cases sym' with
                  | port i =>
                    rw [RankedTree.subtree_label, ← hfl_u, RankedTree.subtree_label] at hlab
                    exact absurd ((PreTerm.hasPort_iff _).mpr ⟨x₀ ++ (y ++ p2), i, hlab⟩) hnp_flat
                  | sym σ' => exact RankedTree.isNode_of_label_eq_some ((hTy_eq p2 d' σ').mpr hlab)
                have hTy_sub_eq : Ty.subtree p1 hp1_Ty = Ty.subtree p2 hp2_Ty := by
                  apply RankedTree.ext; funext q
                  have hsub_y_lab :
                      ((PreTerm.flatten (t.subtree u hu)).subtree y hy_u).label (p1 ++ q) =
                      ((PreTerm.flatten (t.subtree u hu)).subtree y hy_u).label (p2 ++ q) := by
                    have h := congrArg (fun T : PreTerm BinSym n ↦ T.label q) hsub_y_eq
                    simp only [RankedTree.subtree_label] at h ⊢
                    exact h
                  cases hL : (Ty.subtree p1 hp1_Ty).label q with
                  | none =>
                    rw [RankedTree.subtree_label] at hL
                    cases hR : (Ty.subtree p2 hp2_Ty).label q with
                    | none => rfl
                    | some y' =>
                      rcases y' with ⟨d', σ'⟩
                      rw [RankedTree.subtree_label] at hR
                      have h2 := (hTy_eq (p2 ++ q) d' σ').mp hR
                      rw [← hsub_y_lab] at h2
                      rw [(hTy_eq (p1 ++ q) d' σ').mpr h2] at hL
                      cases hL
                  | some y' =>
                    rcases y' with ⟨d', σ'⟩
                    rw [RankedTree.subtree_label] at hL ⊢
                    have h1 := (hTy_eq (p1 ++ q) d' σ').mp hL
                    rw [hsub_y_lab] at h1
                    exact ((hTy_eq (p2 ++ q) d' σ').mpr h1).symm
                exact hp1_ne_p2 ((isAntiregular_iff _).mp hant_y p1 p2 hp1_Ty hp2_Ty hTy_sub_eq)
  · -- "if" direction: `(i)` + `(ii)` implies `flatten t` is densely antiregular.
    rintro ⟨hno1, hcond2⟩
    rw [isDenselyAntiregular_iff]
    intro u hu_rt
    -- Show `u` is a node of `PreTerm.flatten t`.
    have hu : (PreTerm.flatten t).IsNode u := by
      rcases (RankedTree.isNode_iff_exists _ _).mp hu_rt with ⟨d, σ, hlab⟩
      exact RankedTree.isNode_of_label_eq_some ((PreTerm.toRankedTree_label_eq hnp_flat u).mp hlab)
    rcases toRankedTree_subtree (PreTerm.flatten t) hnp_flat hu with ⟨hu', hnp_u, hsub_u⟩
    have hroot_u : PreTerm.RootNotPort ((PreTerm.flatten t).subtree u hu) :=
      (PreTerm.rootNotPort_iff _).mpr fun i hi ↦ hnp_u ((PreTerm.hasPort_iff _).mpr ⟨[], i, hi⟩)
    rcases flattening_subtree t hu hroot_u with
      ⟨v, k, r, w, hw, hno_r, hno_s, htv, heq_rt⟩ | ⟨w', _, hw', v, hv, hsub_v⟩
    · -- Case (A): `s` is a port-free subtree of label `r` of `v`. Since `r` is not Kind 1,
      -- `r` must be Kind 2, so `s` is densely antiregular and contains an antiregular subtree!
      have hr2 : termKind r = .kind2 := by
        cases hrk : termKind r with
        | kind1 => exact absurd hrk (hno1 v k r htv)
        | kind2 => rfl
        | kind3 =>
          exact absurd (((isKind3_iff r).mp ((termKind_eq_kind3_iff r).mp hrk)).1 w hw) hno_r
        | kind4 =>
          exact absurd (((isKind4_iff r).mp ((termKind_eq_kind4_iff r).mp hrk)).1 w hw) hno_r
      have hda_r : IsDenselyAntiregular (PreTerm.toRankedTree (r.tree.subtree w hw) hno_r) :=
        ((isKind2_iff r).mp ((termKind_eq_kind2_iff r).mp hr2)).2 w hw hno_r
      have hda_s : IsDenselyAntiregular
          ((PreTerm.toRankedTree (PreTerm.flatten t) hnp_flat).subtree u hu_rt) := by
        have hsub_u' : (PreTerm.toRankedTree (PreTerm.flatten t) hnp_flat).subtree u hu_rt =
            PreTerm.toRankedTree ((PreTerm.flatten t).subtree u hu) hno_s := hsub_u
        rw [hsub_u', heq_rt]
        exact hda_r
      rcases isDenselyAntiregular_exists_antiregular hda_s with ⟨z, hz, hant⟩
      have huz : (PreTerm.toRankedTree (PreTerm.flatten t) hnp_flat).IsNode (u ++ z) :=
        (RankedTree.subtree_isNode_iff _ u hu_rt z).mp hz
      refine ⟨z, huz, ?_⟩
      rwa [RankedTree.subtree_subtree _ u hu_rt z hz] at hant
    · -- Case (B): `flatten (t|_v)` is a proper subtree of `s` at `w'`. By Condition (ii), `v` has
      -- a descendant `v ++ d` satisfying (a) or (b), giving an antiregular subtree!
      rcases (conditionII_iff t hnp).mp hcond2 v hv with ⟨d, hvd, hcaseA | hcaseB⟩
      · -- (a) `t.label (v ++ d) = some ⟨k, .sym r⟩` with `termKind r = .kind2`.
        rcases hcaseA with ⟨k, r, hvd_lab, hr2⟩
        rcases ((isKind2_iff r).mp ((termKind_eq_kind2_iff r).mp hr2)).1 with ⟨w, hw, hnp_w⟩
        have hda_w := ((isKind2_iff r).mp ((termKind_eq_kind2_iff r).mp hr2)).2 w hw hnp_w
        rcases isDenselyAntiregular_exists_antiregular hda_w with ⟨z, hz, hant⟩
        -- Reach `d` in `flatten (t|_v)`, then walk `w` inside `r`, then `z`!
        have hd_sub : (t.subtree v hv).IsNode d := (t.subtree_isNode_iff v hv d).mpr hvd
        have hd_lab : (t.subtree v hv).label d = some ⟨k, .sym r⟩ := by
          rw [RankedTree.subtree_label]; exact hvd_lab
        rcases PreTerm.flatPos_reach_node (t.subtree v hv) d hd_sub with ⟨x₀, hx₀⟩
        rw [hd_lab] at hx₀
        rcases (r.tree.isNode_iff_exists w).mp hw with ⟨r_ar, sym_w, hwl⟩
        cases sym_w with
        | port j =>
          exact absurd ((PreTerm.hasPort_iff _).mpr
            ⟨[], j, by rw [RankedTree.subtree_label]; simpa using hwl⟩) hnp_w
        | sym σ_w =>
          have hpos_xw : PreTerm.flatPos (t.subtree v hv) (x₀ ++ w) = some (.inside d w) := by
            rw [PreTerm.flatPos_append, hx₀, Option.bind_some]
            simpa using PreTerm.foldlM_flatStep_inside (w := []) hd_lab (by simpa using hwl)
          have hxw_node : (PreTerm.flatten (t.subtree v hv)).IsNode (x₀ ++ w) := by
            rw [PreTerm.flatten_isNode_iff, hpos_xw]; rfl
          rcases PreTerm.flatten_subtree_of_portFree_in_label hpos_xw hxw_node hd_lab hw hnp_w with
            ⟨hno_xw, heq_xw⟩
          -- `u ++ (w' ++ ((x₀ ++ w) ++ z))` has subtree equal to `(toRankedTree (r|_w)).subtree z`!
          let p := w' ++ ((x₀ ++ w) ++ z)
          have hnp_v : ¬ PreTerm.HasPort (PreTerm.flatten (t.subtree v hv)) := by
            rw [hasPort_flatten_iff]
            intro hp
            rcases (PreTerm.hasPort_iff _).mp hp with ⟨q, i, hq⟩
            rw [RankedTree.subtree_label] at hq
            exact hnp ((PreTerm.hasPort_iff _).mpr ⟨v ++ q, i, hq⟩)
          have hup_eq : ∀ q : List ℕ, ∀ (ar : ℕ) (σ : BinSym ar),
              (PreTerm.toRankedTree (PreTerm.flatten t) hnp_flat).label (u ++ (p ++ q)) =
                some ⟨ar, σ⟩ ↔
              ((PreTerm.toRankedTree (r.tree.subtree w hw) hnp_w).subtree z hz).label q =
                some ⟨ar, σ⟩ := by
            intro q ar σ
            rw [RankedTree.subtree_label, ← heq_xw, PreTerm.toRankedTree_label_eq hno_xw (z ++ q),
              PreTerm.toRankedTree_label_eq hnp_flat (u ++ (p ++ q))]
            dsimp only [p]
            have h1 : (PreTerm.flatten t).label (u ++ (w' ++ ((x₀ ++ w) ++ z) ++ q)) =
                ((PreTerm.flatten (t.subtree v hv)).subtree (x₀ ++ w) hxw_node).label (z ++ q) := by
              rw [RankedTree.subtree_label, ← hsub_v]
              simp only [RankedTree.subtree_label, List.append_assoc]
            rw [h1]
          have hup_node : (PreTerm.toRankedTree (PreTerm.flatten t) hnp_flat).IsNode (u ++ p) := by
            rcases (RankedTree.isNode_iff_exists _ _).mp
              (((PreTerm.toRankedTree (r.tree.subtree w hw) hnp_w).subtree z hz).isNode_nil) with
              ⟨ar, σ, hlab⟩
            have h1 := (hup_eq [] ar σ).mpr hlab
            rw [List.append_nil] at h1
            exact RankedTree.isNode_of_label_eq_some h1
          refine ⟨p, hup_node, ?_⟩
          have hsub_eq :
              (PreTerm.toRankedTree (PreTerm.flatten t) hnp_flat).subtree (u ++ p) hup_node =
              (PreTerm.toRankedTree (r.tree.subtree w hw) hnp_w).subtree z hz := by
            apply RankedTree.ext; funext q
            cases hR :
                ((PreTerm.toRankedTree (r.tree.subtree w hw) hnp_w).subtree z hz).label q with
            | none =>
              cases hL :
                  ((PreTerm.toRankedTree (PreTerm.flatten t) hnp_flat).subtree
                    (u ++ p) hup_node).label q with
              | none => rfl
              | some y =>
                rcases y with ⟨ar, σ⟩
                rw [RankedTree.subtree_label, List.append_assoc] at hL
                rw [(hup_eq q ar σ).mp hL] at hR; cases hR
            | some y =>
              rcases y with ⟨ar, σ⟩
              rw [RankedTree.subtree_label, List.append_assoc]
              exact (hup_eq q ar σ).mpr hR
          rwa [hsub_eq]
      · -- (b) `flatten (t|_{v ++ d})` is densely antiregular!
        rcases hcaseB with ⟨_, hda_vd⟩
        have hnp_vd : ¬ PreTerm.HasPort (PreTerm.flatten (t.subtree (v ++ d) hvd)) := by
          rw [hasPort_flatten_iff]
          intro hp
          rcases (PreTerm.hasPort_iff _).mp hp with ⟨z, i, hz⟩
          rw [RankedTree.subtree_label] at hz
          exact hnp ((PreTerm.hasPort_iff _).mpr ⟨(v ++ d) ++ z, i, hz⟩)
        rcases isDenselyAntiregular_exists_antiregular hda_vd with ⟨z, hz, hant⟩
        have hd_sub : (t.subtree v hv).IsNode d := (t.subtree_isNode_iff v hv d).mpr hvd
        rcases PreTerm.flatPos_reach_node (t.subtree v hv) d hd_sub with ⟨x₀, hx₀⟩
        rcases (RankedTree.isNode_iff_exists _ _).mp hd_sub with ⟨k, sym, hd_lab⟩
        cases sym with
        | port i =>
          rw [RankedTree.subtree_label] at hd_lab
          exact absurd ((PreTerm.hasPort_iff _).mpr ⟨v ++ d, i, hd_lab⟩) hnp
        | sym r =>
          rw [hd_lab] at hx₀
          have hx₀_node : (PreTerm.flatten (t.subtree v hv)).IsNode x₀ := by
            rw [PreTerm.flatten_isNode_iff, hx₀]; rfl
          have hfl_vd : (PreTerm.flatten (t.subtree v hv)).subtree x₀ hx₀_node =
              PreTerm.flatten (t.subtree (v ++ d) hvd) := by
            rw [PreTerm.flatten_subtree_of_inside_nil hx₀ hx₀_node hd_sub,
              t.subtree_subtree v hv d hd_sub]
          let p := w' ++ (x₀ ++ z)
          have hup_eq : ∀ q : List ℕ, ∀ (ar : ℕ) (σ : BinSym ar),
              (PreTerm.toRankedTree (PreTerm.flatten t) hnp_flat).label (u ++ (p ++ q)) =
                some ⟨ar, σ⟩ ↔
              ((PreTerm.toRankedTree (PreTerm.flatten (t.subtree (v ++ d) hvd))
                  hnp_vd).subtree z hz).label q = some ⟨ar, σ⟩ := by
            intro q ar σ
            rw [RankedTree.subtree_label, PreTerm.toRankedTree_label_eq hnp_vd (z ++ q),
              PreTerm.toRankedTree_label_eq hnp_flat (u ++ (p ++ q))]
            dsimp only [p]
            have h1 : (PreTerm.flatten t).label (u ++ (w' ++ (x₀ ++ z) ++ q)) =
                (PreTerm.flatten (t.subtree (v ++ d) hvd)).label (z ++ q) := by
              rw [← hfl_vd, RankedTree.subtree_label, ← hsub_v]
              simp only [RankedTree.subtree_label, List.append_assoc]
            rw [h1]
          have hup_node : (PreTerm.toRankedTree (PreTerm.flatten t) hnp_flat).IsNode (u ++ p) := by
            rcases (RankedTree.isNode_iff_exists _ _).mp
              (((PreTerm.toRankedTree (PreTerm.flatten (t.subtree (v ++ d) hvd))
                hnp_vd).subtree z hz).isNode_nil) with
              ⟨ar, σ, hlab⟩
            have h1 := (hup_eq [] ar σ).mpr hlab
            rw [List.append_nil] at h1
            exact RankedTree.isNode_of_label_eq_some h1
          refine ⟨p, hup_node, ?_⟩
          have hsub_eq :
              (PreTerm.toRankedTree (PreTerm.flatten t) hnp_flat).subtree (u ++ p) hup_node =
              (PreTerm.toRankedTree (PreTerm.flatten (t.subtree (v ++ d) hvd))
                hnp_vd).subtree z hz := by
            apply RankedTree.ext; funext q
            cases hR : ((PreTerm.toRankedTree (PreTerm.flatten (t.subtree (v ++ d) hvd))
                hnp_vd).subtree z hz).label q with
            | none =>
              cases hL : ((PreTerm.toRankedTree (PreTerm.flatten t) hnp_flat).subtree
                  (u ++ p) hup_node).label q with
              | none => rfl
              | some y =>
                rcases y with ⟨ar, σ⟩
                rw [RankedTree.subtree_label, List.append_assoc] at hL
                rw [(hup_eq q ar σ).mp hL] at hR; cases hR
            | some y =>
              rcases y with ⟨ar, σ⟩
              rw [RankedTree.subtree_label, List.append_assoc]
              exact (hup_eq q ar σ).mpr hR
          rwa [hsub_eq]

/-- Specialization of **Lemma 6** (`lem:antiregular`) to rank-0 terms `Clone (Clone BinSym) 0`. -/
theorem isDenselyAntiregular_mu_zero_iff (t : Clone (Clone BinSym) 0) :
    IsDenselyAntiregular ((rankedTreeEquivCloneZero BinSym).symm (Clone.mu 0 t)) ↔
      (∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
        t.tree.label v = some ⟨k, .sym r⟩ → termKind r ≠ .kind1) ∧
      ConditionII t.tree (by rw [PreTerm.hasPort_iff]; rintro ⟨_, i, _⟩; exact Fin.elim0 i) := by
  have hnp : ¬ PreTerm.HasPort t.tree := by
    rw [PreTerm.hasPort_iff]; rintro ⟨_, i, _⟩; exact Fin.elim0 i
  have hnp_fl : ¬ PreTerm.HasPort (PreTerm.flatten t.tree) := by
    rwa [hasPort_flatten_iff]
  have heq : (rankedTreeEquivCloneZero BinSym).symm (Clone.mu 0 t) =
      PreTerm.toRankedTree (PreTerm.flatten t.tree) hnp_fl := by
    apply RankedTree.ext; funext u
    cases h1 : (PreTerm.flatten t.tree).label u with
    | none =>
      have hL : ((rankedTreeEquivCloneZero BinSym).symm (Clone.mu 0 t)).label u = none := by
        cases h2 : ((rankedTreeEquivCloneZero BinSym).symm (Clone.mu 0 t)).label u with
        | none => rfl
        | some x =>
          rcases x with ⟨k, σ⟩
          have h3 := (rankedTreeEquivCloneZero_symm_label BinSym (Clone.mu 0 t) u k σ).mp h2
          rw [Clone.mu_tree, h1] at h3; cases h3
      have hR : (PreTerm.toRankedTree (PreTerm.flatten t.tree) hnp_fl).label u = none := by
        cases h2 : (PreTerm.toRankedTree (PreTerm.flatten t.tree) hnp_fl).label u with
        | none => rfl
        | some x =>
          rcases x with ⟨k, σ⟩
          have h3 := (PreTerm.toRankedTree_label_eq hnp_fl u).mp h2
          rw [h1] at h3; cases h3
      rw [hL, hR]
    | some x =>
      rcases x with ⟨k, sym⟩
      cases sym with
      | port i => exact Fin.elim0 i
      | sym σ =>
        rw [(rankedTreeEquivCloneZero_symm_label BinSym (Clone.mu 0 t) u k σ).mpr
            (by rw [Clone.mu_tree]; exact h1),
          (PreTerm.toRankedTree_label_eq hnp_fl u).mpr h1]
  rw [heq]
  exact isDenselyAntiregular_flatten_iff t.tree hnp

end Papers.arxiv_1804_06667
