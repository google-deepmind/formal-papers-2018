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

public import Papers.arxiv_1804_06667.FlatteningLemmas

/-!
# Classification of Flattened Composite Terms (Corollary 1)

Formalizes **Corollary 1** (`cor:classification`, `main.tex:414-460`) of Bojańczyk and Klin
(`arXiv:1804.06667`), together with structural helper lemmas for `PreTerm.map` and unique port
occurrences:

* `unique_ports_iff_not_portOccursTwice`: in a clone term, every port appears exactly once iff no
  port appears twice.
* `classification_a`–`classification_g`: the seven cases determining `termKind (Clone.mu n t)`
  from the kinds of node labels and external structure of `t : Clone (Clone BinSym) n`.
* `classification_exhaustive`: the seven cases `(a)`–`(g)` cover all terms
  `t : Clone (Clone BinSym) n`.
-/

namespace Papers.arxiv_1804_06667

public section

/-! ### Helper lemmas for unique port occurrences and `PreTerm.map` -/

/-- In a clone term `t : Clone S n`, every port occurs at least once, so every port occurs
**exactly once** iff no port occurs twice. -/
theorem unique_ports_iff_not_portOccursTwice {S : ℕ → Type*} {n : ℕ} (t : Clone S n) :
    (∀ i : Fin n, ∃! v : List ℕ, t.tree.label v = some ⟨0, .port i⟩) ↔
      ¬ PreTerm.PortOccursTwice t.tree := by
  constructor
  · intro huniq htw
    rcases (PreTerm.portOccursTwice_iff _).mp htw with ⟨i, v₁, v₂, hne, hv₁, hv₂⟩
    rcases huniq i with ⟨v, _, hveq⟩
    exact hne ((hveq v₁ hv₁).trans (hveq v₂ hv₂).symm)
  · intro hnot i
    rcases (PreTerm.allPortsUsed_iff _).mp t.allPortsUsed i with ⟨v, hv⟩
    refine ⟨v, hv, fun v' hv' ↦ ?_⟩
    by_contra hne
    exact hnot ((PreTerm.portOccursTwice_iff _).mpr ⟨i, v', v, hne, hv', hv⟩)

/-- `PreTerm.map` preserves node membership. -/
theorem isNode_map_iff {S T : ℕ → Type*} {n : ℕ} (f : RankedFun S T)
    (t : PreTerm S n) (u : List ℕ) :
    (PreTerm.map f n t).IsNode u ↔ t.IsNode u := by
  rw [RankedTree.isNode_iff_isSome, RankedTree.isNode_iff_isSome, PreTerm.map_label]
  cases t.label u <;> rfl

/-- `PreTerm.map` commutes with taking subtrees. -/
theorem subtree_map {S T : ℕ → Type*} {n : ℕ} (f : RankedFun S T)
    (t : PreTerm S n) {u : List ℕ} (hu : t.IsNode u) :
    (PreTerm.map f n t).subtree u ((isNode_map_iff f t u).mpr hu) =
      PreTerm.map f n (t.subtree u hu) := by
  apply RankedTree.ext
  funext z
  rw [RankedTree.subtree_label, PreTerm.map_label, PreTerm.map_label, RankedTree.subtree_label]

/-- `PreTerm.map` preserves `PreTerm.HasPort`. -/
theorem hasPort_map_iff {S T : ℕ → Type*} {n : ℕ} (f : RankedFun S T)
    (t : PreTerm S n) :
    PreTerm.HasPort (PreTerm.map f n t) ↔ PreTerm.HasPort t := by
  rw [PreTerm.hasPort_iff, PreTerm.hasPort_iff]
  constructor
  · rintro ⟨u, i, hu⟩
    rw [PreTerm.map_label] at hu
    cases h : t.label u with
    | none => simp [h] at hu
    | some x =>
      rcases x with ⟨k, s⟩
      cases s with
      | sym σ =>
        simp only [h, Option.map_some, PortSym.map_sym, Option.some.injEq,
          Sigma.mk.inj_iff] at hu
        rcases hu with ⟨rfl, hsym⟩
        cases hsym
      | port j =>
        simp only [h, Option.map_some, PortSym.map_port, Option.some.injEq,
          Sigma.mk.inj_iff, true_and, heq_eq_eq, PortSym.port.injEq] at hu
        subst hu
        exact ⟨u, j, h⟩
  · rintro ⟨u, i, hu⟩
    exact ⟨u, i, by rw [PreTerm.map_label, hu]; simp [PortSym.map_port]⟩

/-- `PreTerm.map` preserves `PreTerm.PortOccursTwice`. -/
theorem portOccursTwice_map_iff {S T : ℕ → Type*} {n : ℕ} (f : RankedFun S T)
    (t : PreTerm S n) :
    PreTerm.PortOccursTwice (PreTerm.map f n t) ↔ PreTerm.PortOccursTwice t := by
  rw [PreTerm.portOccursTwice_iff, PreTerm.portOccursTwice_iff]
  have hport : ∀ (u : List ℕ) (i : Fin n),
      (PreTerm.map f n t).label u = some ⟨0, .port i⟩ ↔ t.label u = some ⟨0, .port i⟩ := by
    intro u i
    rw [PreTerm.map_label]
    cases h : t.label u with
    | none => simp
    | some x =>
      rcases x with ⟨k, s⟩
      cases s with
      | sym σ =>
        simp only [Option.map_some, PortSym.map_sym, Option.some.injEq, Sigma.mk.inj_iff]
        constructor
        · rintro ⟨rfl, hsym⟩; cases hsym
        · rintro ⟨rfl, hsym⟩; cases hsym
      | port j => simp [PortSym.map_port]
  constructor
  · rintro ⟨i, u₁, u₂, hne, h1, h2⟩
    exact ⟨i, u₁, u₂, hne, (hport u₁ i).mp h1, (hport u₂ i).mp h2⟩
  · rintro ⟨i, u₁, u₂, hne, h1, h2⟩
    exact ⟨i, u₁, u₂, hne, (hport u₁ i).mpr h1, (hport u₂ i).mpr h2⟩

/-! ### Corollary 1 (`cor:classification`, `main.tex:414-460`) -/

/-- **Corollary 1(a)** (`cor:classification`, `main.tex:417`): if some node of `t` is of Kind 1,
then `Clone.mu n t` is of Kind 1. -/
theorem classification_a {n : ℕ} (t : Clone (Clone BinSym) n)
    (h1 : ∃ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
      t.tree.label v = some ⟨k, .sym r⟩ ∧ termKind r = .kind1) :
    termKind (Clone.mu n t) = .kind1 := by
  rcases h1 with ⟨v, k, r, htv, hr1⟩
  rcases (isKind1_iff r).mp ((termKind_eq_kind1_iff r).mp hr1) with ⟨w, hw, hnp_w, hnda_w⟩
  rcases PreTerm.flatPos_reach_node t.tree v (RankedTree.isNode_of_label_eq_some htv) with ⟨u₀, hu₀⟩
  rw [htv] at hu₀
  rcases (r.tree.isNode_iff_exists w).mp hw with ⟨d, sym, hwl⟩
  cases sym with
  | port j =>
    exact False.elim (hnp_w ((PreTerm.hasPort_iff _).mpr ⟨[], j,
      by rw [RankedTree.subtree_label]; simpa using hwl⟩))
  | sym σ =>
    have hpos_uw : PreTerm.flatPos t.tree (u₀ ++ w) = some (.inside v w) := by
      rw [PreTerm.flatPos_append, hu₀, Option.bind_some]
      simpa using PreTerm.foldlM_flatStep_inside (w := []) htv (by simpa using hwl)
    have huw_fl : (PreTerm.flatten t.tree).IsNode (u₀ ++ w) := by
      rw [PreTerm.flatten_isNode_iff, hpos_uw]; rfl
    have huw_mu : (Clone.mu n t).tree.IsNode (u₀ ++ w) := by
      rw [Clone.mu_tree]; exact huw_fl
    rcases PreTerm.flatten_subtree_of_portFree_in_label hpos_uw huw_fl htv hw hnp_w with
      ⟨hno', heq⟩
    have hsub_eq : (Clone.mu n t).tree.subtree (u₀ ++ w) huw_mu =
        (PreTerm.flatten t.tree).subtree (u₀ ++ w) huw_fl := by
      apply RankedTree.ext; funext z
      rw [RankedTree.subtree_label, RankedTree.subtree_label, Clone.mu_tree]
    have hno_mu : ¬ PreTerm.HasPort ((Clone.mu n t).tree.subtree (u₀ ++ w) huw_mu) := by
      rwa [hsub_eq]
    rw [termKind_eq_kind1_iff, isKind1_iff]
    refine ⟨u₀ ++ w, huw_mu, hno_mu, ?_⟩
    have hrt_eq : PreTerm.toRankedTree ((Clone.mu n t).tree.subtree (u₀ ++ w) huw_mu) hno_mu =
        PreTerm.toRankedTree (r.tree.subtree w hw) hnp_w := by
      rw [← heq]
      apply RankedTree.ext; funext z
      cases hl : ((PreTerm.flatten t.tree).subtree (u₀ ++ w) huw_fl).label z with
      | none =>
        have hL : (PreTerm.toRankedTree ((Clone.mu n t).tree.subtree (u₀ ++ w) huw_mu)
            hno_mu).label z = none := by
          cases h2 : (PreTerm.toRankedTree ((Clone.mu n t).tree.subtree (u₀ ++ w) huw_mu)
              hno_mu).label z with
          | none => rfl
          | some x =>
            rcases x with ⟨ar, σ'⟩
            have h3 := (PreTerm.toRankedTree_label_eq hno_mu z).mp h2
            rw [hsub_eq, hl] at h3; cases h3
        have hR : (PreTerm.toRankedTree ((PreTerm.flatten t.tree).subtree (u₀ ++ w) huw_fl)
            hno').label z = none := by
          cases h2 : (PreTerm.toRankedTree ((PreTerm.flatten t.tree).subtree (u₀ ++ w) huw_fl)
              hno').label z with
          | none => rfl
          | some x =>
            rcases x with ⟨ar, σ'⟩
            have h3 := (PreTerm.toRankedTree_label_eq hno' z).mp h2
            rw [hl] at h3; cases h3
        rw [hL, hR]
      | some x =>
        rcases x with ⟨ar, sym'⟩
        cases sym' with
        | port i => exact False.elim (hno' ((PreTerm.hasPort_iff _).mpr ⟨z, i, hl⟩))
        | sym σ' =>
          rw [(PreTerm.toRankedTree_label_eq hno_mu z).mpr (by rw [hsub_eq]; exact hl),
            (PreTerm.toRankedTree_label_eq hno' z).mpr hl]
    rw [hrt_eq]
    exact hnda_w

/-- **Corollary 1(b)** (`cor:classification`, `main.tex:418-419`): if some port-free subtree of `t`
fails `ConditionII`, then `Clone.mu n t` is of Kind 1. -/
theorem classification_b {n : ℕ} (t : Clone (Clone BinSym) n)
    (hb : ∃ (v : List ℕ) (hv : t.tree.IsNode v) (hnp : ¬ PreTerm.HasPort (t.tree.subtree v hv)),
      ¬ ConditionII (t.tree.subtree v hv) hnp) :
    termKind (Clone.mu n t) = .kind1 := by
  rcases hb with ⟨v, hv, hnp_v, hnot_ii⟩
  rcases (t.tree.isNode_iff_exists v).mp hv with ⟨k, sym, htv⟩
  cases sym with
  | port i =>
    exact False.elim (hnp_v ((PreTerm.hasPort_iff _).mpr ⟨[], i,
      by rw [RankedTree.subtree_label]; simpa using htv⟩))
  | sym r =>
    rcases PreTerm.flatPos_reach_node t.tree v hv with ⟨u₀, hu₀⟩
    rw [htv] at hu₀
    have hu₀_fl : (PreTerm.flatten t.tree).IsNode u₀ := by
      rw [PreTerm.flatten_isNode_iff, hu₀]; rfl
    have hu₀_mu : (Clone.mu n t).tree.IsNode u₀ := by
      rw [Clone.mu_tree]; exact hu₀_fl
    have hsub_fl := PreTerm.flatten_subtree_of_inside_nil hu₀ hu₀_fl hv
    have hsub_mu : (Clone.mu n t).tree.subtree u₀ hu₀_mu =
        PreTerm.flatten (t.tree.subtree v hv) := by
      rw [← hsub_fl]
      apply RankedTree.ext; funext z
      rw [RankedTree.subtree_label, RankedTree.subtree_label, Clone.mu_tree]
    have hnp_fl : ¬ PreTerm.HasPort (PreTerm.flatten (t.tree.subtree v hv)) := by
      rwa [hasPort_flatten_iff]
    have hnp_mu : ¬ PreTerm.HasPort ((Clone.mu n t).tree.subtree u₀ hu₀_mu) := by
      rwa [hsub_mu]
    have hnda : ¬ IsDenselyAntiregular
        (PreTerm.toRankedTree (PreTerm.flatten (t.tree.subtree v hv)) hnp_fl) := by
      intro hda
      exact hnot_ii ((isDenselyAntiregular_flatten_iff (t.tree.subtree v hv) hnp_v).mp hda).2
    rw [termKind_eq_kind1_iff, isKind1_iff]
    refine ⟨u₀, hu₀_mu, hnp_mu, ?_⟩
    have hrt_eq : PreTerm.toRankedTree ((Clone.mu n t).tree.subtree u₀ hu₀_mu) hnp_mu =
        PreTerm.toRankedTree (PreTerm.flatten (t.tree.subtree v hv)) hnp_fl := by
      apply RankedTree.ext; funext z
      cases hl : (PreTerm.flatten (t.tree.subtree v hv)).label z with
      | none =>
        have hL : (PreTerm.toRankedTree ((Clone.mu n t).tree.subtree u₀ hu₀_mu)
            hnp_mu).label z = none := by
          cases h2 : (PreTerm.toRankedTree ((Clone.mu n t).tree.subtree u₀ hu₀_mu)
              hnp_mu).label z with
          | none => rfl
          | some x =>
            rcases x with ⟨ar, σ'⟩
            have h3 := (PreTerm.toRankedTree_label_eq hnp_mu z).mp h2
            rw [hsub_mu, hl] at h3; cases h3
        have hR : (PreTerm.toRankedTree (PreTerm.flatten (t.tree.subtree v hv))
            hnp_fl).label z = none := by
          cases h2 : (PreTerm.toRankedTree (PreTerm.flatten (t.tree.subtree v hv))
              hnp_fl).label z with
          | none => rfl
          | some x =>
            rcases x with ⟨ar, σ'⟩
            have h3 := (PreTerm.toRankedTree_label_eq hnp_fl z).mp h2
            rw [hl] at h3; cases h3
        rw [hL, hR]
      | some x =>
        rcases x with ⟨ar, sym'⟩
        cases sym' with
        | port i => exact False.elim (hnp_fl ((PreTerm.hasPort_iff _).mpr ⟨z, i, hl⟩))
        | sym σ' =>
          rw [(PreTerm.toRankedTree_label_eq hnp_mu z).mpr (by rw [hsub_mu]; exact hl),
            (PreTerm.toRankedTree_label_eq hnp_fl z).mpr hl]
    rw [hrt_eq]
    exact hnda

/-- **Corollary 1(c)** (`cor:classification`, `main.tex:420-428`): if no node of `t` is of Kind 1,
some subtree of `t` has no ports, and every port-free subtree of `t` satisfies `ConditionII`, then
`Clone.mu n t` is of Kind 2. -/
theorem classification_c {n : ℕ} (t : Clone (Clone BinSym) n)
    (hno1 : ∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
      t.tree.label v = some ⟨k, .sym r⟩ → termKind r ≠ .kind1)
    (hex_np : ∃ (v : List ℕ) (hv : t.tree.IsNode v), ¬ PreTerm.HasPort (t.tree.subtree v hv))
    (hcond : ∀ (v : List ℕ) (hv : t.tree.IsNode v) (hnp : ¬ PreTerm.HasPort (t.tree.subtree v hv)),
      ConditionII (t.tree.subtree v hv) hnp) :
    termKind (Clone.mu n t) = .kind2 := by
  rw [termKind_eq_kind2_iff, isKind2_iff]
  constructor
  · rcases hex_np with ⟨v, hv, hnp_v⟩
    rcases (t.tree.isNode_iff_exists v).mp hv with ⟨k, sym, htv⟩
    cases sym with
    | port i =>
      exact False.elim (hnp_v ((PreTerm.hasPort_iff _).mpr ⟨[], i,
        by rw [RankedTree.subtree_label]; simpa using htv⟩))
    | sym r =>
      rcases PreTerm.flatPos_reach_node t.tree v hv with ⟨u₀, hu₀⟩
      rw [htv] at hu₀
      have hu₀_fl : (PreTerm.flatten t.tree).IsNode u₀ := by
        rw [PreTerm.flatten_isNode_iff, hu₀]; rfl
      have hu₀_mu : (Clone.mu n t).tree.IsNode u₀ := by
        rw [Clone.mu_tree]; exact hu₀_fl
      refine ⟨u₀, hu₀_mu, ?_⟩
      have hsub_mu : (Clone.mu n t).tree.subtree u₀ hu₀_mu =
          PreTerm.flatten (t.tree.subtree v hv) := by
        rw [← PreTerm.flatten_subtree_of_inside_nil hu₀ hu₀_fl hv]
        apply RankedTree.ext; funext z
        rw [RankedTree.subtree_label, RankedTree.subtree_label, Clone.mu_tree]
      rw [hsub_mu, hasPort_flatten_iff]
      exact hnp_v
  · intro u hu hnp_u
    rw [isDenselyAntiregular_iff]
    intro z hz
    have hu_fl : (PreTerm.flatten t.tree).IsNode u := by rwa [← Clone.mu_tree]
    have huz_mu : (Clone.mu n t).tree.IsNode (u ++ z) := by
      rcases ((PreTerm.toRankedTree ((Clone.mu n t).tree.subtree u hu) hnp_u).isNode_iff_exists
        z).mp hz with ⟨ar, σ, hlab⟩
      have h1 := (PreTerm.toRankedTree_label_eq hnp_u z).mp hlab
      rw [RankedTree.subtree_label] at h1
      exact RankedTree.isNode_of_label_eq_some h1
    have huz_fl : (PreTerm.flatten t.tree).IsNode (u ++ z) := by rwa [← Clone.mu_tree]
    have hnp_uz : ¬ PreTerm.HasPort ((PreTerm.flatten t.tree).subtree (u ++ z) huz_fl) := by
      intro hp
      rcases (PreTerm.hasPort_iff _).mp hp with ⟨q, i, hq⟩
      rw [RankedTree.subtree_label, List.append_assoc, ← Clone.mu_tree] at hq
      exact hnp_u ((PreTerm.hasPort_iff _).mpr ⟨z ++ q, i, by rwa [RankedTree.subtree_label]⟩)
    have hsub_rt_eq :
        (PreTerm.toRankedTree ((Clone.mu n t).tree.subtree u hu) hnp_u).subtree z hz =
        PreTerm.toRankedTree ((PreTerm.flatten t.tree).subtree (u ++ z) huz_fl) hnp_uz := by
      apply RankedTree.ext; funext q
      cases hl : ((PreTerm.flatten t.tree).subtree (u ++ z) huz_fl).label q with
      | none =>
        rw [RankedTree.subtree_label, List.append_assoc, ← Clone.mu_tree] at hl
        have hL : ((PreTerm.toRankedTree ((Clone.mu n t).tree.subtree u hu) hnp_u).subtree
            z hz).label q = none := by
          rw [RankedTree.subtree_label]
          cases h2 : (PreTerm.toRankedTree ((Clone.mu n t).tree.subtree u hu)
              hnp_u).label (z ++ q) with
          | none => rfl
          | some x =>
            rcases x with ⟨ar, σ⟩
            have h3 := (PreTerm.toRankedTree_label_eq hnp_u (z ++ q)).mp h2
            rw [RankedTree.subtree_label, hl] at h3; cases h3
        have hR : (PreTerm.toRankedTree ((PreTerm.flatten t.tree).subtree (u ++ z) huz_fl)
            hnp_uz).label q = none := by
          cases h2 : (PreTerm.toRankedTree ((PreTerm.flatten t.tree).subtree (u ++ z) huz_fl)
              hnp_uz).label q with
          | none => rfl
          | some x =>
            rcases x with ⟨ar, σ⟩
            have h3 := (PreTerm.toRankedTree_label_eq hnp_uz q).mp h2
            rw [RankedTree.subtree_label, List.append_assoc, ← Clone.mu_tree, hl] at h3; cases h3
        rw [hL, hR]
      | some x =>
        rcases x with ⟨ar, sym⟩
        cases sym with
        | port i => exact False.elim (hnp_uz ((PreTerm.hasPort_iff _).mpr ⟨q, i, hl⟩))
        | sym σ =>
          have hl' : ((Clone.mu n t).tree.subtree u hu).label (z ++ q) = some ⟨ar, .sym σ⟩ := by
            rw [RankedTree.subtree_label, Clone.mu_tree, ← List.append_assoc]
            rwa [RankedTree.subtree_label] at hl
          rw [RankedTree.subtree_label, (PreTerm.toRankedTree_label_eq hnp_u (z ++ q)).mpr hl',
            (PreTerm.toRankedTree_label_eq hnp_uz q).mpr hl]
    have hroot : PreTerm.RootNotPort ((PreTerm.flatten t.tree).subtree (u ++ z) huz_fl) :=
      (PreTerm.rootNotPort_iff _).mpr fun i hi ↦
        hnp_uz ((PreTerm.hasPort_iff _).mpr ⟨[], i, hi⟩)
    rcases flattening_subtree t.tree huz_fl hroot with
      ⟨v, k, r, w, hw, hno_r, hno_s, htv, heq⟩ | ⟨w', _, hw', v, hv, hsub⟩
    · have hr2 : termKind r = .kind2 := by
        cases hrk : termKind r with
        | kind1 => exact absurd hrk (hno1 v k r htv)
        | kind2 => rfl
        | kind3 =>
          exact absurd (((isKind3_iff r).mp ((termKind_eq_kind3_iff r).mp hrk)).1 w hw) hno_r
        | kind4 =>
          exact absurd (((isKind4_iff r).mp ((termKind_eq_kind4_iff r).mp hrk)).1 w hw) hno_r
      have hda_r := ((isKind2_iff r).mp ((termKind_eq_kind2_iff r).mp hr2)).2 w hw hno_r
      rw [← heq] at hda_r
      have hda_uz : IsDenselyAntiregular
          (PreTerm.toRankedTree ((PreTerm.flatten t.tree).subtree (u ++ z) huz_fl) hnp_uz) := hda_r
      rcases isDenselyAntiregular_exists_antiregular hda_uz with ⟨q, hq, hanti⟩
      have hq' : (PreTerm.toRankedTree ((Clone.mu n t).tree.subtree u hu) hnp_u).IsNode
          (z ++ q) := by
        rw [← RankedTree.subtree_isNode_iff _ z hz, hsub_rt_eq]
        exact hq
      refine ⟨q, hq', ?_⟩
      have heq_sub :
          (PreTerm.toRankedTree ((Clone.mu n t).tree.subtree u hu) hnp_u).subtree (z ++ q) hq' =
          (PreTerm.toRankedTree ((PreTerm.flatten t.tree).subtree (u ++ z) huz_fl)
            hnp_uz).subtree q hq := by
        apply RankedTree.ext; funext p
        rw [RankedTree.subtree_label, RankedTree.subtree_label, List.append_assoc,
          ← RankedTree.subtree_label (hu := hz), hsub_rt_eq]
      rwa [heq_sub]
    · have hnp_fl_v : ¬ PreTerm.HasPort (PreTerm.flatten (t.tree.subtree v hv)) := by
        intro hp
        rw [← hsub] at hp
        rcases (PreTerm.hasPort_iff _).mp hp with ⟨q, i, hq⟩
        rw [RankedTree.subtree_label] at hq
        exact hnp_uz ((PreTerm.hasPort_iff _).mpr ⟨w' ++ q, i, hq⟩)
      have hnp_v : ¬ PreTerm.HasPort (t.tree.subtree v hv) := by
        rwa [← hasPort_flatten_iff]
      have hno1_v : ∀ (v' : List ℕ) (k : ℕ) (r : Clone BinSym k),
          (t.tree.subtree v hv).label v' = some ⟨k, .sym r⟩ → termKind r ≠ .kind1 := by
        intro v' k r hlab
        rw [RankedTree.subtree_label] at hlab
        exact hno1 (v ++ v') k r hlab
      have hda_v : IsDenselyAntiregular
          (PreTerm.toRankedTree (PreTerm.flatten (t.tree.subtree v hv)) hnp_fl_v) :=
        (isDenselyAntiregular_flatten_iff (t.tree.subtree v hv) hnp_v).mpr
          ⟨hno1_v, hcond v hv hnp_v⟩
      rcases isDenselyAntiregular_exists_antiregular hda_v with ⟨q, hq, hanti⟩
      rcases toRankedTree_subtree ((PreTerm.flatten t.tree).subtree (u ++ z) huz_fl) hnp_uz hw' with
        ⟨hw'_rt, hnp_w', hsub_w'⟩
      have hrt_v_eq :
          (PreTerm.toRankedTree ((PreTerm.flatten t.tree).subtree (u ++ z) huz_fl) hnp_uz).subtree
            w' hw'_rt =
          PreTerm.toRankedTree (PreTerm.flatten (t.tree.subtree v hv)) hnp_fl_v := by
        rw [hsub_w']
        apply RankedTree.ext; funext p
        cases hl : (PreTerm.flatten (t.tree.subtree v hv)).label p with
        | none =>
          have hL : (PreTerm.toRankedTree (((PreTerm.flatten t.tree).subtree (u ++ z)
              huz_fl).subtree w' hw') hnp_w').label p = none := by
            cases h2 : (PreTerm.toRankedTree (((PreTerm.flatten t.tree).subtree (u ++ z)
                huz_fl).subtree w' hw') hnp_w').label p with
            | none => rfl
            | some x =>
              rcases x with ⟨ar, σ⟩
              have h3 := (PreTerm.toRankedTree_label_eq hnp_w' p).mp h2
              rw [hsub, hl] at h3; cases h3
          have hR : (PreTerm.toRankedTree (PreTerm.flatten (t.tree.subtree v hv))
              hnp_fl_v).label p = none := by
            cases h2 : (PreTerm.toRankedTree (PreTerm.flatten (t.tree.subtree v hv))
                hnp_fl_v).label p with
            | none => rfl
            | some x =>
              rcases x with ⟨ar, σ⟩
              have h3 := (PreTerm.toRankedTree_label_eq hnp_fl_v p).mp h2
              rw [hl] at h3; cases h3
          rw [hL, hR]
        | some x =>
          rcases x with ⟨ar, sym⟩
          cases sym with
          | port i => exact False.elim (hnp_fl_v ((PreTerm.hasPort_iff _).mpr ⟨p, i, hl⟩))
          | sym σ =>
            rw [(PreTerm.toRankedTree_label_eq hnp_w' p).mpr (by rw [hsub]; exact hl),
              (PreTerm.toRankedTree_label_eq hnp_fl_v p).mpr hl]
      have hwq_node :
          (PreTerm.toRankedTree ((PreTerm.flatten t.tree).subtree (u ++ z) huz_fl) hnp_uz).IsNode
            (w' ++ q) := by
        rw [← RankedTree.subtree_isNode_iff _ w' hw'_rt, hrt_v_eq]
        exact hq
      have hzwq_node :
          (PreTerm.toRankedTree ((Clone.mu n t).tree.subtree u hu) hnp_u).IsNode
            (z ++ (w' ++ q)) := by
        rw [← RankedTree.subtree_isNode_iff _ z hz, hsub_rt_eq]
        exact hwq_node
      refine ⟨w' ++ q, hzwq_node, ?_⟩
      have heq1 :
          (PreTerm.toRankedTree ((Clone.mu n t).tree.subtree u hu) hnp_u).subtree
            (z ++ (w' ++ q)) hzwq_node =
          (PreTerm.toRankedTree (PreTerm.flatten (t.tree.subtree v hv)) hnp_fl_v).subtree q hq := by
        apply RankedTree.ext; funext p
        rw [RankedTree.subtree_label, RankedTree.subtree_label, List.append_assoc,
          ← RankedTree.subtree_label (hu := hz), hsub_rt_eq, List.append_assoc,
          ← RankedTree.subtree_label (hu := hw'_rt), hrt_v_eq]
      rwa [heq1]

/-- **Corollary 1(d)** (`cor:classification`, `main.tex:429-436`): if no node of `t` is of Kind 1,
every subtree of `t` has a port, and some node of `t` is of Kind 2, then `Clone.mu n t` is of
Kind 2. -/
theorem classification_d {n : ℕ} (t : Clone (Clone BinSym) n)
    (hno1 : ∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
      t.tree.label v = some ⟨k, .sym r⟩ → termKind r ≠ .kind1)
    (hall : ∀ (v : List ℕ) (hv : t.tree.IsNode v), PreTerm.HasPort (t.tree.subtree v hv))
    (hex2 : ∃ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
      t.tree.label v = some ⟨k, .sym r⟩ ∧ termKind r = .kind2) :
    termKind (Clone.mu n t) = .kind2 := by
  rw [termKind_eq_kind2_iff, isKind2_iff]
  constructor
  · rcases hex2 with ⟨v, k, r, htv, hr2⟩
    rcases ((isKind2_iff r).mp ((termKind_eq_kind2_iff r).mp hr2)).1 with ⟨w, hw, hnp_w⟩
    rcases PreTerm.flatPos_reach_node t.tree v (RankedTree.isNode_of_label_eq_some htv) with
      ⟨u₀, hu₀⟩
    rw [htv] at hu₀
    rcases (r.tree.isNode_iff_exists w).mp hw with ⟨d, sym, hwl⟩
    cases sym with
    | port j =>
      exact False.elim (hnp_w ((PreTerm.hasPort_iff _).mpr ⟨[], j,
        by rw [RankedTree.subtree_label]; simpa using hwl⟩))
    | sym σ =>
      have hpos_uw : PreTerm.flatPos t.tree (u₀ ++ w) = some (.inside v w) := by
        rw [PreTerm.flatPos_append, hu₀, Option.bind_some]
        simpa using PreTerm.foldlM_flatStep_inside (w := []) htv (by simpa using hwl)
      have huw_fl : (PreTerm.flatten t.tree).IsNode (u₀ ++ w) := by
        rw [PreTerm.flatten_isNode_iff, hpos_uw]; rfl
      have huw_mu : (Clone.mu n t).tree.IsNode (u₀ ++ w) := by
        rw [Clone.mu_tree]; exact huw_fl
      rcases PreTerm.flatten_subtree_of_portFree_in_label hpos_uw huw_fl htv hw hnp_w with
        ⟨hno', _⟩
      refine ⟨u₀ ++ w, huw_mu, ?_⟩
      have hsub_eq : (Clone.mu n t).tree.subtree (u₀ ++ w) huw_mu =
          (PreTerm.flatten t.tree).subtree (u₀ ++ w) huw_fl := by
        apply RankedTree.ext; funext z
        rw [RankedTree.subtree_label, RankedTree.subtree_label, Clone.mu_tree]
      rwa [hsub_eq]
  · intro u hu hnp_u
    have hu_fl : (PreTerm.flatten t.tree).IsNode u := by rwa [← Clone.mu_tree]
    have hsub_eq : (Clone.mu n t).tree.subtree u hu = (PreTerm.flatten t.tree).subtree u hu_fl := by
      apply RankedTree.ext; funext z
      rw [RankedTree.subtree_label, RankedTree.subtree_label, Clone.mu_tree]
    have hnp_fl : ¬ PreTerm.HasPort ((PreTerm.flatten t.tree).subtree u hu_fl) := by
      rwa [← hsub_eq]
    have hroot : PreTerm.RootNotPort ((PreTerm.flatten t.tree).subtree u hu_fl) :=
      (PreTerm.rootNotPort_iff _).mpr fun i hi ↦ hnp_fl ((PreTerm.hasPort_iff _).mpr ⟨[], i, hi⟩)
    rcases flattening_subtree t.tree hu_fl hroot with
      ⟨v, k, r, w, hw, hno_r, hno_s, htv, heq⟩ | ⟨w', _, hw', v, hv, hsub⟩
    · have hr2 : termKind r = .kind2 := by
        cases hrk : termKind r with
        | kind1 => exact absurd hrk (hno1 v k r htv)
        | kind2 => rfl
        | kind3 =>
          exact absurd (((isKind3_iff r).mp ((termKind_eq_kind3_iff r).mp hrk)).1 w hw) hno_r
        | kind4 =>
          exact absurd (((isKind4_iff r).mp ((termKind_eq_kind4_iff r).mp hrk)).1 w hw) hno_r
      have hda_r := ((isKind2_iff r).mp ((termKind_eq_kind2_iff r).mp hr2)).2 w hw hno_r
      rw [← heq] at hda_r
      have hrt_eq : PreTerm.toRankedTree ((Clone.mu n t).tree.subtree u hu) hnp_u =
          PreTerm.toRankedTree ((PreTerm.flatten t.tree).subtree u hu_fl) hno_s := by
        apply RankedTree.ext; funext z
        cases hl : ((PreTerm.flatten t.tree).subtree u hu_fl).label z with
        | none =>
          have hL : (PreTerm.toRankedTree ((Clone.mu n t).tree.subtree u hu)
              hnp_u).label z = none := by
            cases h2 : (PreTerm.toRankedTree ((Clone.mu n t).tree.subtree u hu)
                hnp_u).label z with
            | none => rfl
            | some x =>
              rcases x with ⟨ar, σ'⟩
              have h3 := (PreTerm.toRankedTree_label_eq hnp_u z).mp h2
              rw [hsub_eq, hl] at h3; cases h3
          have hR : (PreTerm.toRankedTree ((PreTerm.flatten t.tree).subtree u hu_fl)
              hno_s).label z = none := by
            cases h2 : (PreTerm.toRankedTree ((PreTerm.flatten t.tree).subtree u hu_fl)
                hno_s).label z with
            | none => rfl
            | some x =>
              rcases x with ⟨ar, σ'⟩
              have h3 := (PreTerm.toRankedTree_label_eq hno_s z).mp h2
              rw [hl] at h3; cases h3
          rw [hL, hR]
        | some x =>
          rcases x with ⟨ar, sym⟩
          cases sym with
          | port i => exact False.elim (hno_s ((PreTerm.hasPort_iff _).mpr ⟨z, i, hl⟩))
          | sym σ =>
            rw [(PreTerm.toRankedTree_label_eq hnp_u z).mpr (by rw [hsub_eq]; exact hl),
              (PreTerm.toRankedTree_label_eq hno_s z).mpr hl]
      rwa [hrt_eq]
    · have hp_v : PreTerm.HasPort (PreTerm.flatten (t.tree.subtree v hv)) :=
        (hasPort_flatten_iff _).mpr (hall v hv)
      rw [← hsub] at hp_v
      rcases (PreTerm.hasPort_iff _).mp hp_v with ⟨q, i, hq⟩
      rw [RankedTree.subtree_label] at hq
      exact False.elim (hnp_fl ((PreTerm.hasPort_iff _).mpr ⟨w' ++ q, i, hq⟩))

/-- **Corollary 1(e)** (`cor:classification`, `main.tex:437-443`): if all nodes of `t` are of Kind
3 or Kind 4, every subtree of `t` has a port, and some node of `t` is of Kind 3, then
`Clone.mu n t` is of Kind 3. -/
theorem classification_e {n : ℕ} (t : Clone (Clone BinSym) n)
    (h34 : ∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
      t.tree.label v = some ⟨k, .sym r⟩ → termKind r = .kind3 ∨ termKind r = .kind4)
    (hall : ∀ (v : List ℕ) (hv : t.tree.IsNode v), PreTerm.HasPort (t.tree.subtree v hv))
    (hex3 : ∃ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
      t.tree.label v = some ⟨k, .sym r⟩ ∧ termKind r = .kind3) :
    termKind (Clone.mu n t) = .kind3 := by
  have hall_fl := (every_subtree_hasPort_flatten_iff t).mpr ⟨hall, h34⟩
  rw [termKind_eq_kind3_iff, isKind3_iff]
  exact ⟨hall_fl, (port_occurs_twice_flatten_iff t hall_fl).mpr (Or.inr hex3)⟩

/-- **Corollary 1(f)** (`cor:classification`, `main.tex:444-450`): if all nodes of `t` are of Kind
4, every subtree of `t` has a port, and some port occurs more than once in `t`, then
`Clone.mu n t` is of Kind 3. -/
theorem classification_f {n : ℕ} (t : Clone (Clone BinSym) n)
    (h4 : ∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
      t.tree.label v = some ⟨k, .sym r⟩ → termKind r = .kind4)
    (hall : ∀ (v : List ℕ) (hv : t.tree.IsNode v), PreTerm.HasPort (t.tree.subtree v hv))
    (htw : PreTerm.PortOccursTwice t.tree) :
    termKind (Clone.mu n t) = .kind3 := by
  have hall_fl := (every_subtree_hasPort_flatten_iff t).mpr
    ⟨hall, fun v k r hv ↦ Or.inr (h4 v k r hv)⟩
  rw [termKind_eq_kind3_iff, isKind3_iff]
  exact ⟨hall_fl, (port_occurs_twice_flatten_iff t hall_fl).mpr (Or.inl htw)⟩

/-- **Corollary 1(g)** (`cor:classification`, `main.tex:451-457`): if all nodes of `t` are of Kind
4, every subtree of `t` has a port, and every port occurs in `t` exactly once, then `Clone.mu n t`
is of Kind 4. -/
theorem classification_g {n : ℕ} (t : Clone (Clone BinSym) n)
    (h4 : ∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
      t.tree.label v = some ⟨k, .sym r⟩ → termKind r = .kind4)
    (hall : ∀ (v : List ℕ) (hv : t.tree.IsNode v), PreTerm.HasPort (t.tree.subtree v hv))
    (huniq : ∀ i : Fin n, ∃! v : List ℕ, t.tree.label v = some ⟨0, .port i⟩) :
    termKind (Clone.mu n t) = .kind4 := by
  have hall_fl := (every_subtree_hasPort_flatten_iff t).mpr
    ⟨hall, fun v k r hv ↦ Or.inr (h4 v k r hv)⟩
  have hnot_tw : ¬ PreTerm.PortOccursTwice t.tree :=
    (unique_ports_iff_not_portOccursTwice t).mp huniq
  rw [termKind_eq_kind4_iff, isKind4_iff]
  refine ⟨hall_fl, ?_⟩
  rw [port_occurs_twice_flatten_iff t hall_fl]
  rintro (htw | ⟨v, k, r, htv, hr3⟩)
  · exact hnot_tw htw
  · rw [h4 v k r htv] at hr3; cases hr3

/-- Exhaustiveness remark of **Corollary 1** (`cor:classification`, `main.tex:459`): cases
`(a)`–`(g)` cover all terms `t : Clone (Clone BinSym) n`. -/
theorem classification_exhaustive {n : ℕ} (t : Clone (Clone BinSym) n) :
    (∃ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
      t.tree.label v = some ⟨k, .sym r⟩ ∧ termKind r = .kind1) ∨
    (∃ (v : List ℕ) (hv : t.tree.IsNode v) (hnp : ¬ PreTerm.HasPort (t.tree.subtree v hv)),
      ¬ ConditionII (t.tree.subtree v hv) hnp) ∨
    ((∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
        t.tree.label v = some ⟨k, .sym r⟩ → termKind r ≠ .kind1) ∧
      (∃ (v : List ℕ) (hv : t.tree.IsNode v), ¬ PreTerm.HasPort (t.tree.subtree v hv)) ∧
      (∀ (v : List ℕ) (hv : t.tree.IsNode v) (hnp : ¬ PreTerm.HasPort (t.tree.subtree v hv)),
        ConditionII (t.tree.subtree v hv) hnp)) ∨
    ((∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
        t.tree.label v = some ⟨k, .sym r⟩ → termKind r ≠ .kind1) ∧
      (∀ (v : List ℕ) (hv : t.tree.IsNode v), PreTerm.HasPort (t.tree.subtree v hv)) ∧
      (∃ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
        t.tree.label v = some ⟨k, .sym r⟩ ∧ termKind r = .kind2)) ∨
    ((∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
        t.tree.label v = some ⟨k, .sym r⟩ → termKind r = .kind3 ∨ termKind r = .kind4) ∧
      (∀ (v : List ℕ) (hv : t.tree.IsNode v), PreTerm.HasPort (t.tree.subtree v hv)) ∧
      (∃ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
        t.tree.label v = some ⟨k, .sym r⟩ ∧ termKind r = .kind3)) ∨
    ((∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
        t.tree.label v = some ⟨k, .sym r⟩ → termKind r = .kind4) ∧
      (∀ (v : List ℕ) (hv : t.tree.IsNode v), PreTerm.HasPort (t.tree.subtree v hv)) ∧
      PreTerm.PortOccursTwice t.tree) ∨
    ((∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
        t.tree.label v = some ⟨k, .sym r⟩ → termKind r = .kind4) ∧
      (∀ (v : List ℕ) (hv : t.tree.IsNode v), PreTerm.HasPort (t.tree.subtree v hv)) ∧
      (∀ i : Fin n, ∃! v : List ℕ, t.tree.label v = some ⟨0, .port i⟩)) := by
  by_cases h1 : ∃ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
      t.tree.label v = some ⟨k, .sym r⟩ ∧ termKind r = .kind1
  · exact Or.inl h1
  · have hno1 : ∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
        t.tree.label v = some ⟨k, .sym r⟩ → termKind r ≠ .kind1 := fun v k r hv hr ↦
      h1 ⟨v, k, r, hv, hr⟩
    by_cases hall : ∀ (v : List ℕ) (hv : t.tree.IsNode v), PreTerm.HasPort (t.tree.subtree v hv)
    · by_cases h2 : ∃ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
          t.tree.label v = some ⟨k, .sym r⟩ ∧ termKind r = .kind2
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hno1, hall, h2⟩)))
      · have h34 : ∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
            t.tree.label v = some ⟨k, .sym r⟩ → termKind r = .kind3 ∨ termKind r = .kind4 := by
          intro v k r hv
          cases hrk : termKind r with
          | kind1 => exact absurd hrk (hno1 v k r hv)
          | kind2 => exact absurd ⟨v, k, r, hv, hrk⟩ h2
          | kind3 => exact Or.inl rfl
          | kind4 => exact Or.inr rfl
        by_cases h3 : ∃ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
            t.tree.label v = some ⟨k, .sym r⟩ ∧ termKind r = .kind3
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h34, hall, h3⟩))))
        · have h4 : ∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
              t.tree.label v = some ⟨k, .sym r⟩ → termKind r = .kind4 := fun v k r hv ↦
            (h34 v k r hv).resolve_left (fun hr3 ↦ h3 ⟨v, k, r, hv, hr3⟩)
          by_cases htw : PreTerm.PortOccursTwice t.tree
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, hall, htw⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨h4, hall, (unique_ports_iff_not_portOccursTwice t).mpr htw⟩)))))
    · have hex_np : ∃ (v : List ℕ) (hv : t.tree.IsNode v),
          ¬ PreTerm.HasPort (t.tree.subtree v hv) := by
        push Not at hall
        exact hall
      by_cases hcond : ∀ (v : List ℕ) (hv : t.tree.IsNode v)
          (hnp : ¬ PreTerm.HasPort (t.tree.subtree v hv)), ConditionII (t.tree.subtree v hv) hnp
      · exact Or.inr (Or.inr (Or.inl ⟨hno1, hex_np, hcond⟩))
      · push Not at hcond
        exact Or.inr (Or.inl hcond)

end

end Papers.arxiv_1804_06667
