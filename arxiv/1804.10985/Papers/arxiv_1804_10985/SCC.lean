module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Brázdil, Krishnendu Chatterjee,
   Antonín Kučera, Petr Novotný, Dominik Velan, Florian Zuleger, "Efficient Algorithms for
   Asymptotic Bounds on Termination Time in VASS", arXiv:1804.10985,
   https://arxiv.org/abs/1804.10985. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_10985.Cycles
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strongly Connected Components and SCC Path Bounds

Formalizes strongly connected components (SCCs) of a VASS `A` and of transition-restricted
pairs `(S, T')` (`main.tex:595, 1030, 1041-1042`), proves exact characterization and pairwise
disjointness of SCCs, proves every VASS has at least one SCC, and proves `scc_path_bound`
bounding the length and counter growth of arbitrary valid computations from per-SCC bounds.

## Main definitions

* `Papers.arxiv_1804_10985.VASS.ReachesIn`, `Papers.arxiv_1804_10985.VASS.PosReachesIn`:
  zero-or-more and positive-length reachability inside `(S, T')`.
* `Papers.arxiv_1804_10985.VASS.sccOfState`, `Papers.arxiv_1804_10985.VASS.sccsOf`,
  `Papers.arxiv_1804_10985.VASS.sccs`: the finite set of strongly connected components.

## Main results

* `Papers.arxiv_1804_10985.VASS.mem_sccsOf_iff`, `Papers.arxiv_1804_10985.VASS.mem_sccs_iff`:
  membership in `sccsOf`/`sccs` characterizes maximal strongly connected sub-VASSs.
* `Papers.arxiv_1804_10985.VASS.disjoint_states_of_sccsOf`: distinct SCCs are state-disjoint.
* `Papers.arxiv_1804_10985.VASS.sccs_nonempty`: every VASS has at least one SCC.
* `Papers.arxiv_1804_10985.VASS.scc_path_bound`: lifts per-SCC length and counter-size bounds
  to arbitrary computations across the SCC DAG.
-/

public section

namespace Papers.arxiv_1804_10985

open Finset

namespace VASS

variable {d : ℕ} {Q : Type*}

/-- Reachability inside a transition-restricted pair `(S, T')` via zero or more transitions. -/
@[expose] def ReachesIn (S : Finset Q) (T' : Finset (Transition d Q)) (p q : Q) : Prop :=
  p ∈ S ∧ q ∈ S ∧ ∃ l : List (Transition d Q),
    (∀ t ∈ l, t ∈ T' ∧ t.src ∈ S ∧ t.dst ∈ S) ∧ IsChainFrom p l ∧ chainEnd p l = q

/-- Positive-length reachability inside `(S, T')` via one or more transitions. -/
@[expose] def PosReachesIn (S : Finset Q) (T' : Finset (Transition d Q)) (p q : Q) : Prop :=
  p ∈ S ∧ q ∈ S ∧ ∃ l : List (Transition d Q),
    1 ≤ l.length ∧ (∀ t ∈ l, t ∈ T' ∧ t.src ∈ S ∧ t.dst ∈ S) ∧
      IsChainFrom p l ∧ chainEnd p l = q

theorem reachesIn_refl {S : Finset Q} {T' : Finset (Transition d Q)} {p : Q} (hp : p ∈ S) :
    ReachesIn S T' p p :=
  ⟨hp, hp, [], by simp, trivial, rfl⟩

theorem reachesIn_of_posReachesIn {S : Finset Q} {T' : Finset (Transition d Q)} {p q : Q}
    (h : PosReachesIn S T' p q) : ReachesIn S T' p q :=
  ⟨h.1, h.2.1, h.2.2.imp fun _ hl => hl.2⟩

theorem posReachesIn_trans {S : Finset Q} {T' : Finset (Transition d Q)} {p q r : Q}
    (h₁ : PosReachesIn S T' p q) (h₂ : PosReachesIn S T' q r) : PosReachesIn S T' p r := by
  rcases h₁ with ⟨hp, _, l₁, hl₁len, hl₁mem, hl₁ch, hl₁end⟩
  rcases h₂ with ⟨_, hr, l₂, _, hl₂mem, hl₂ch, hl₂end⟩
  refine ⟨hp, hr, l₁ ++ l₂, by simp; omega, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hl₁mem t h
    · exact hl₂mem t h
  · exact isChainFrom_append.mpr ⟨hl₁ch, hl₁end.symm ▸ hl₂ch⟩
  · rw [chainEnd_append, hl₁end, hl₂end]

theorem reachesIn_trans {S : Finset Q} {T' : Finset (Transition d Q)} {p q r : Q}
    (h₁ : ReachesIn S T' p q) (h₂ : ReachesIn S T' q r) : ReachesIn S T' p r := by
  rcases h₁ with ⟨hp, _, l₁, hl₁mem, hl₁ch, hl₁end⟩
  rcases h₂ with ⟨_, hr, l₂, hl₂mem, hl₂ch, hl₂end⟩
  refine ⟨hp, hr, l₁ ++ l₂, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hl₁mem t h
    · exact hl₂mem t h
  · exact isChainFrom_append.mpr ⟨hl₁ch, hl₁end.symm ▸ hl₂ch⟩
  · rw [chainEnd_append, hl₁end, hl₂end]

private theorem posReachesIn_of_pos_of_reaches {S : Finset Q} {T' : Finset (Transition d Q)}
    {p q r : Q} (h₁ : PosReachesIn S T' p q) (h₂ : ReachesIn S T' q r) :
    PosReachesIn S T' p r := by
  rcases h₁ with ⟨hp, _, l₁, hl₁len, hl₁mem, hl₁ch, hl₁end⟩
  rcases h₂ with ⟨_, hr, l₂, hl₂mem, hl₂ch, hl₂end⟩
  refine ⟨hp, hr, l₁ ++ l₂, by simp; omega, ?_, ?_, ?_⟩
  · intro t ht
    exact (List.mem_append.mp ht).elim (hl₁mem t) (hl₂mem t)
  · exact isChainFrom_append.mpr ⟨hl₁ch, hl₁end.symm ▸ hl₂ch⟩
  · rw [chainEnd_append, hl₁end, hl₂end]

private theorem posReachesIn_of_reaches_of_pos {S : Finset Q} {T' : Finset (Transition d Q)}
    {p q r : Q} (h₁ : ReachesIn S T' p q) (h₂ : PosReachesIn S T' q r) :
    PosReachesIn S T' p r := by
  rcases h₁ with ⟨hp, _, l₁, hl₁mem, hl₁ch, hl₁end⟩
  rcases h₂ with ⟨_, hr, l₂, hl₂len, hl₂mem, hl₂ch, hl₂end⟩
  refine ⟨hp, hr, l₁ ++ l₂, by simp; omega, ?_, ?_, ?_⟩
  · intro t ht
    exact (List.mem_append.mp ht).elim (hl₁mem t) (hl₂mem t)
  · exact isChainFrom_append.mpr ⟨hl₁ch, hl₁end.symm ▸ hl₂ch⟩
  · rw [chainEnd_append, hl₁end, hl₂end]

private theorem posReachesIn_single {S : Finset Q} {T' : Finset (Transition d Q)}
    {t : Transition d Q} (ht : t ∈ T' ∧ t.src ∈ S ∧ t.dst ∈ S) :
    PosReachesIn S T' t.src t.dst :=
  ⟨ht.2.1, ht.2.2, [t], le_rfl, fun x hx => by rw [List.mem_singleton.mp hx]; exact ht,
    ⟨rfl, trivial⟩, rfl⟩

/-- Build the SCC sub-VASS of `(S, T')` containing a recurrent state `p`
(`PosReachesIn S T' p p`). -/
noncomputable def sccOfState (S : Finset Q) (T' : Finset (Transition d Q)) (p : Q)
    (hp : PosReachesIn S T' p p) : VASS d Q := by
  classical
  let Q' := S.filter fun q => PosReachesIn S T' p q ∧ PosReachesIn S T' q p
  let T'' := T'.filter fun t => t.src ∈ Q' ∧ t.dst ∈ Q'
  refine ⟨Q', ⟨p, Finset.mem_filter.mpr ⟨hp.1, hp, hp⟩⟩, T'', ?_, ?_, ?_⟩
  · intro t ht; exact (Finset.mem_filter.mp ht).2.1
  · intro t ht; exact (Finset.mem_filter.mp ht).2.2
  · intro q hq
    have hq' := Finset.mem_filter.mp hq
    obtain ⟨_, _, l, hllen, hlmem, hlch, hlend⟩ := hq'.2.2
    cases l with
    | nil => simp at hllen
    | cons t ts =>
      have htMem := hlmem t List.mem_cons_self
      have htsrc : t.src = q := hlch.1
      have hdstQ' : t.dst ∈ Q' := by
        refine Finset.mem_filter.mpr ⟨htMem.2.2, ?_, ?_⟩
        · exact posReachesIn_trans hq'.2.1 (htsrc ▸ posReachesIn_single htMem)
        · cases ts with
          | nil =>
            have : t.dst = p := hlend
            rw [this]; exact hp
          | cons t₂ ts₂ =>
            exact ⟨htMem.2.2, hp.1, t₂ :: ts₂, by simp,
              fun x hx => hlmem x (List.mem_cons_of_mem t hx), hlch.2, hlend⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨htMem.1, htsrc.symm ▸ hq, hdstQ'⟩, htsrc⟩

theorem mem_sccOfState_states {S : Finset Q} {T' : Finset (Transition d Q)} {p : Q}
    (hp : PosReachesIn S T' p p) {q : Q} :
    q ∈ (sccOfState S T' p hp).states ↔
      q ∈ S ∧ PosReachesIn S T' p q ∧ PosReachesIn S T' q p := by
  classical
  simp [sccOfState]

theorem mem_sccOfState_transitions {S : Finset Q} {T' : Finset (Transition d Q)} {p : Q}
    (hp : PosReachesIn S T' p p) {t : Transition d Q} :
    t ∈ (sccOfState S T' p hp).transitions ↔
      t ∈ T' ∧ t.src ∈ (sccOfState S T' p hp).states ∧ t.dst ∈ (sccOfState S T' p hp).states := by
  classical
  simp [sccOfState]

private theorem edge_split_reaches {S : Finset Q} {T' : Finset (Transition d Q)}
    {u v : Q} (hu : u ∈ S) (hv : v ∈ S) {l : List (Transition d Q)}
    (hlmem : ∀ t ∈ l, t ∈ T' ∧ t.src ∈ S ∧ t.dst ∈ S)
    (hlch : IsChainFrom u l) (hlend : chainEnd u l = v)
    {t : Transition d Q} (ht : t ∈ l) :
    ReachesIn S T' u t.src ∧ ReachesIn S T' t.dst v := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ht
  have hmem := hlmem t ht
  have hsrcEq : t.src = chainEnd u (l.take k) := by
    rw [← hget]
    exact src_eq_chainEnd_take hlch hk
  have hpre : ReachesIn S T' u t.src :=
    ⟨hu, hmem.2.1, l.take k, fun x hx => hlmem x (List.mem_of_mem_take hx),
      isChainFrom_take k hlch, hsrcEq.symm⟩
  have hdrop : l.drop k = t :: l.drop (k + 1) := by
    rw [List.drop_eq_getElem_cons hk, hget]
  have hchDrop := isChainFrom_drop k hlch
  rw [hdrop] at hchDrop
  have hendDrop : chainEnd t.dst (l.drop (k + 1)) = v := by
    have hfull := congrArg (chainEnd u) (List.take_append_drop k l)
    rw [chainEnd_append, hdrop] at hfull
    exact hfull.trans hlend
  have hsuf : ReachesIn S T' t.dst v :=
    ⟨hmem.2.2, hv, l.drop (k + 1), fun x hx => hlmem x (List.mem_of_mem_drop hx),
      hchDrop.2, hendDrop⟩
  exact ⟨hpre, hsuf⟩

theorem sccOfState_isSCCOf {S : Finset Q} {T' : Finset (Transition d Q)} {p : Q}
    (hp : PosReachesIn S T' p p) : (sccOfState S T' p hp).IsSCCOf S T' := by
  classical
  have hsub : (sccOfState S T' p hp).IsSubVASSOf S T' :=
    ⟨fun q hq => ((mem_sccOfState_states hp).mp hq).1,
     fun t ht => ((mem_sccOfState_transitions hp).mp ht).1⟩
  have hSC : (sccOfState S T' p hp).StronglyConnected := by
    intro u hu v hv
    have hu' := (mem_sccOfState_states hp).mp hu
    have hv' := (mem_sccOfState_states hp).mp hv
    obtain ⟨_, _, l, hllen, hlmem, hlch, hlend⟩ := posReachesIn_trans hu'.2.2 hv'.2.1
    have hlInT'' : ∀ t ∈ l, t ∈ (sccOfState S T' p hp).transitions := by
      intro t ht
      have hmem := hlmem t ht
      obtain ⟨hpre, hsuf⟩ := edge_split_reaches hu'.1 hv'.1 hlmem hlch hlend ht
      have hsrcQ' : t.src ∈ (sccOfState S T' p hp).states := by
        rw [mem_sccOfState_states]
        exact ⟨hmem.2.1, posReachesIn_of_pos_of_reaches hu'.2.1 hpre,
          posReachesIn_trans (posReachesIn_single hmem)
            (posReachesIn_of_reaches_of_pos hsuf hv'.2.2)⟩
      have hdstQ' : t.dst ∈ (sccOfState S T' p hp).states := by
        rw [mem_sccOfState_states]
        exact ⟨hmem.2.2,
          posReachesIn_trans (posReachesIn_of_pos_of_reaches hu'.2.1 hpre)
            (posReachesIn_single hmem),
          posReachesIn_of_reaches_of_pos hsuf hv'.2.2⟩
      exact (mem_sccOfState_transitions hp).mpr ⟨hmem.1, hsrcQ', hdstQ'⟩
    exact ⟨⟨u, hu, l, hlInT'', hlch⟩, rfl, hlend, hllen⟩
  refine ⟨hsub, hSC, ?_⟩
  intro B hBsub hBSC hAB
  have hpB : p ∈ B.states := hAB.1 ((mem_sccOfState_states hp).mpr ⟨hp.1, hp, hp⟩)
  have hQsub : B.states ⊆ (sccOfState S T' p hp).states := by
    intro q hqB
    rw [mem_sccOfState_states]
    refine ⟨hBsub.1 hqB, ?_, ?_⟩
    · obtain ⟨π, hs, he, hlen⟩ := hBSC p hpB q hqB
      exact ⟨hp.1, hBsub.1 hqB, π.edges, hlen,
        fun t ht => ⟨hBsub.2 (π.edges_mem t ht), hBsub.1 (B.src_mem t (π.edges_mem t ht)),
          hBsub.1 (B.dst_mem t (π.edges_mem t ht))⟩, hs ▸ π.chain, hs ▸ he⟩
    · obtain ⟨π, hs, he, hlen⟩ := hBSC q hqB p hpB
      exact ⟨hBsub.1 hqB, hp.1, π.edges, hlen,
        fun t ht => ⟨hBsub.2 (π.edges_mem t ht), hBsub.1 (B.src_mem t (π.edges_mem t ht)),
          hBsub.1 (B.dst_mem t (π.edges_mem t ht))⟩, hs ▸ π.chain, hs ▸ he⟩
  have hTsub : B.transitions ⊆ (sccOfState S T' p hp).transitions := fun t ht =>
    (mem_sccOfState_transitions hp).mpr ⟨hBsub.2 ht, hQsub (B.src_mem t ht), hQsub (B.dst_mem t ht)⟩
  exact IsSubVASS.antisymm ⟨hQsub, hTsub⟩ hAB

/-- The finite set of all SCCs of `(S, T')` (`main.tex:595, 1030, 1042`). -/
noncomputable def sccsOf (S : Finset Q) (T' : Finset (Transition d Q)) : Finset (VASS d Q) := by
  classical
  exact (S.filter fun p => PosReachesIn S T' p p).attach.image fun p =>
    sccOfState S T' p.1 ((Finset.mem_filter (p := fun q => PosReachesIn S T' q q)).mp p.2).2

/-- The finite set of all SCCs of a VASS `A`. -/
noncomputable def sccs (A : VASS d Q) : Finset (VASS d Q) :=
  sccsOf A.states A.transitions

private theorem eq_sccOfState_of_isSCCOf {S : Finset Q} {T' : Finset (Transition d Q)}
    {A' : VASS d Q} (hSCC : A'.IsSCCOf S T') {p : Q} (hpA' : p ∈ A'.states) :
    ∃ hpPos : PosReachesIn S T' p p, A' = sccOfState S T' p hpPos := by
  classical
  obtain ⟨π, hs, he, hlen⟩ := hSCC.2.1 p hpA' p hpA'
  have hpPos : PosReachesIn S T' p p :=
    ⟨hSCC.1.1 hpA', hSCC.1.1 hpA', π.edges, hlen,
      fun t ht => ⟨hSCC.1.2 (π.edges_mem t ht), hSCC.1.1 (A'.src_mem t (π.edges_mem t ht)),
        hSCC.1.1 (A'.dst_mem t (π.edges_mem t ht))⟩, hs ▸ π.chain, hs ▸ he⟩
  have hsub : A'.IsSubVASS (sccOfState S T' p hpPos) := by
    have hQ : A'.states ⊆ (sccOfState S T' p hpPos).states := by
      intro q hq
      rw [mem_sccOfState_states]
      refine ⟨hSCC.1.1 hq, ?_, ?_⟩
      · obtain ⟨α, hαs, hαe, hαl⟩ := hSCC.2.1 p hpA' q hq
        exact ⟨hSCC.1.1 hpA', hSCC.1.1 hq, α.edges, hαl,
          fun t ht => ⟨hSCC.1.2 (α.edges_mem t ht),
            hSCC.1.1 (A'.src_mem t (α.edges_mem t ht)),
            hSCC.1.1 (A'.dst_mem t (α.edges_mem t ht))⟩, hαs ▸ α.chain, hαs ▸ hαe⟩
      · obtain ⟨α, hαs, hαe, hαl⟩ := hSCC.2.1 q hq p hpA'
        exact ⟨hSCC.1.1 hq, hSCC.1.1 hpA', α.edges, hαl,
          fun t ht => ⟨hSCC.1.2 (α.edges_mem t ht),
            hSCC.1.1 (A'.src_mem t (α.edges_mem t ht)),
            hSCC.1.1 (A'.dst_mem t (α.edges_mem t ht))⟩, hαs ▸ α.chain, hαs ▸ hαe⟩
    exact ⟨hQ, fun t ht => (mem_sccOfState_transitions hpPos).mpr
      ⟨hSCC.1.2 ht, hQ (A'.src_mem t ht), hQ (A'.dst_mem t ht)⟩⟩
  exact ⟨hpPos, (hSCC.2.2 _ (sccOfState_isSCCOf hpPos).1 (sccOfState_isSCCOf hpPos).2.1 hsub).symm⟩

theorem mem_sccsOf_iff {S : Finset Q} {T' : Finset (Transition d Q)} {A' : VASS d Q} :
    A' ∈ sccsOf S T' ↔ A'.IsSCCOf S T' := by
  classical
  constructor
  · intro h
    simp only [sccsOf, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at h
    rcases h with ⟨p, hp, rfl⟩
    exact sccOfState_isSCCOf (Finset.mem_filter.mp hp).2
  · intro hSCC
    obtain ⟨p, hpA'⟩ := A'.states_nonempty
    obtain ⟨hpPos, hEq⟩ := eq_sccOfState_of_isSCCOf hSCC hpA'
    rw [hEq]
    simp only [sccsOf, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨p, Finset.mem_filter.mpr ⟨hpPos.1, hpPos⟩, rfl⟩

theorem mem_sccs_iff {A' A : VASS d Q} : A' ∈ A.sccs ↔ A'.IsSCC A :=
  mem_sccsOf_iff

/-- Distinct SCCs of `(S, T')` have disjoint state sets. -/
theorem disjoint_states_of_sccsOf {S : Finset Q} {T' : Finset (Transition d Q)}
    {A₁ A₂ : VASS d Q} (h₁ : A₁ ∈ sccsOf S T') (h₂ : A₂ ∈ sccsOf S T') (hne : A₁ ≠ A₂) :
    Disjoint A₁.states A₂.states := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨hp1, hEq1⟩ := eq_sccOfState_of_isSCCOf (mem_sccsOf_iff.mp h₁) hp₁
  obtain ⟨hp2, hEq2⟩ := eq_sccOfState_of_isSCCOf (mem_sccsOf_iff.mp h₂) hp₂
  exact hne (hEq1.trans hEq2.symm)

/-- Every VASS has at least one SCC (since every state has an outgoing transition). -/
theorem sccs_nonempty (A : VASS d Q) : A.sccs.Nonempty := by
  suffices h : ∀ k, ∃ π : VPath A, π.length = k by
    obtain ⟨π, hlen⟩ := h A.states.card
    have hdup : ¬ π.visitedStates.Nodup := fun hnd => by
      have := π.visitedStates_nodup_length_lt hnd
      omega
    obtain ⟨γ, _, _, _, _, _, _⟩ := exists_remove_simple_cycle π hdup
    have hpPos : PosReachesIn A.states A.transitions γ.1.start γ.1.start :=
      ⟨γ.1.start_mem, γ.1.start_mem, γ.1.edges, γ.2.1.1,
        fun t ht => ⟨γ.1.edges_mem t ht, A.src_mem t (γ.1.edges_mem t ht),
          A.dst_mem t (γ.1.edges_mem t ht)⟩, γ.1.chain, γ.2.1.2⟩
    exact ⟨sccOfState A.states A.transitions γ.1.start hpPos,
      mem_sccs_iff.mpr (sccOfState_isSCCOf hpPos)⟩
  intro k
  induction k with
  | zero =>
    obtain ⟨q, hq⟩ := A.states_nonempty
    exact ⟨VPath.nil A q hq, rfl⟩
  | succ k ih =>
    obtain ⟨π, hlen⟩ := ih
    obtain ⟨t, ht, hsrc⟩ := A.out_exists π.endState π.endState_mem
    have hconn : π.endState = (VPath.single A t ht).start := hsrc.symm
    exact ⟨π.append (VPath.single A t ht) hconn, by
      rw [VPath.append_length, VPath.single_length, hlen]⟩

/-- If a path in `A` uses only transitions from `T'` and starts and ends in the same SCC
`R ∈ sccsOf A.states T'`, then every edge of the path lies in `R.transitions`. -/
theorem path_inside_scc_of_endpoints {A : VASS d Q} {T' : Finset (Transition d Q)}
    {R : VASS d Q} (hR : R ∈ sccsOf A.states T')
    {π : VPath A} (hT' : ∀ t ∈ π.edges, t ∈ T')
    (hs : π.start ∈ R.states) (he : π.endState ∈ R.states) :
    ∀ t ∈ π.edges, t ∈ R.transitions := by
  have hRscc := mem_sccsOf_iff.mp hR
  obtain ⟨hpPos, hReq⟩ := eq_sccOfState_of_isSCCOf hRscc hs
  obtain ⟨β, hβs, hβe, hβl⟩ := hRscc.2.1 π.endState he π.start hs
  have hEndToStart : PosReachesIn A.states T' π.endState π.start :=
    ⟨hRscc.1.1 he, hRscc.1.1 hs, β.edges, hβl,
      fun t ht => ⟨hRscc.1.2 (β.edges_mem t ht), hRscc.1.1 (R.src_mem t (β.edges_mem t ht)),
        hRscc.1.1 (R.dst_mem t (β.edges_mem t ht))⟩, hβs ▸ β.chain, hβs ▸ hβe⟩
  intro t ht
  have hlmem : ∀ x ∈ π.edges, x ∈ T' ∧ x.src ∈ A.states ∧ x.dst ∈ A.states :=
    fun x hx => ⟨hT' x hx, A.src_mem x (π.edges_mem x hx), A.dst_mem x (π.edges_mem x hx)⟩
  obtain ⟨hpre, hsuf⟩ := edge_split_reaches π.start_mem π.endState_mem hlmem π.chain rfl ht
  have htMem := hlmem t ht
  have hsrcR : t.src ∈ R.states := by
    rw [hReq, mem_sccOfState_states]
    exact ⟨htMem.2.1, posReachesIn_of_pos_of_reaches hpPos hpre,
      posReachesIn_trans (posReachesIn_single htMem)
        (posReachesIn_of_reaches_of_pos hsuf hEndToStart)⟩
  have hdstR : t.dst ∈ R.states := by
    rw [hReq, mem_sccOfState_states]
    exact ⟨htMem.2.2,
      posReachesIn_trans (posReachesIn_of_pos_of_reaches hpPos hpre) (posReachesIn_single htMem),
      posReachesIn_of_reaches_of_pos hsuf hEndToStart⟩
  rw [hReq, mem_sccOfState_transitions]
  exact ⟨htMem.1, hReq ▸ hsrcR, hReq ▸ hdstR⟩

/-- Bound the length and final counter size of any valid computation in `(A.states, T')`
from per-SCC length and counter-size bounds `B_len` and `B_size`. -/
theorem scc_path_bound {A : VASS d Q} {T' : Finset (Transition d Q)}
    {B_len B_size : ℕ → ℕ}
    (hLenMono : Monotone B_len) (hSizeMono : Monotone B_size)
    (hSizeGe : ∀ s, s ≤ B_size s)
    (hSCC : ∀ R ∈ sccsOf A.states T', ∀ (v₀ : Fin d → ℕ) (π : VPath R),
      R.IsValidComp v₀ π →
        π.length ≤ B_len (vecSize v₀) ∧ vecSize (R.compEndVec v₀ π) ≤ B_size (vecSize v₀))
    (v₀ : Fin d → ℕ) (π : VPath A) (hT' : ∀ t ∈ π.edges, t ∈ T') (hv : A.IsValidComp v₀ π) :
    π.length ≤ A.states.card *
        (B_len ((fun s => B_size s + A.maxUpdate)^[A.states.card] (vecSize v₀)) + 1) ∧
      vecSize (A.compEndVec v₀ π) ≤
        (fun s => B_size s + A.maxUpdate)^[A.states.card] (vecSize v₀) := by
  classical
  let step : ℕ → ℕ := fun s => B_size s + A.maxUpdate
  have hStepMono : Monotone step := fun a b hab => Nat.add_le_add_right (hSizeMono hab) _
  have hStepGe : ∀ s, s ≤ step s := fun s => (hSizeGe s).trans (Nat.le_add_right _ _)
  have hIterMono : ∀ k, Monotone (step^[k]) := fun k => hStepMono.iterate k
  have hIterLe : ∀ {k₁ k₂} s, k₁ ≤ k₂ → step^[k₁] s ≤ step^[k₂] s := by
    intro k₁ k₂ s hle
    induction hle with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hStepGe _)
  suffices h : ∀ (m : ℕ) (S : Finset Q), S.card ≤ m → S ⊆ A.states →
      ∀ (v₀ : Fin d → ℕ) (π : VPath A),
        (∀ t ∈ π.edges, t ∈ T') →
        (∀ q ∈ π.visitedStates, q ∈ S) →
        A.IsValidComp v₀ π →
        π.length ≤ m * (B_len (step^[m] (vecSize v₀)) + 1) ∧
          vecSize (A.compEndVec v₀ π) ≤ step^[m] (vecSize v₀) from
    h A.states.card A.states le_rfl Subset.rfl v₀ π hT' π.visitedStates_mem_states hv
  intro m
  induction m with
  | zero =>
    intro S hcard _ v₀ π _ hvis _
    have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have : π.start ∈ (∅ : Finset Q) := h0 ▸ hvis π.start List.mem_cons_self
    simp at this
  | succ m ih =>
    intro S hcard hSA v₀ π hT' hvis hv
    have hstartS : π.start ∈ S := hvis π.start List.mem_cons_self
    have hSingleVec : ∀ (v : Fin d → ℕ) (e : Transition d Q) (he : e ∈ A.transitions)
        (hve : A.IsValidComp v (VPath.single A e he)),
        vecSize (A.compEndVec v (VPath.single A e he)) ≤ vecSize v + A.maxUpdate := by
      intro v e he hve
      rw [vecSize_le_iff]
      intro i
      have hcast : (A.compEndVec v (VPath.single A e he) i : ℤ) = (v i : ℤ) + e.update i := by
        simpa using A.compEndVec_cast hve i
      have hup : e.update i ≤ (A.maxUpdate : ℤ) := A.update_le_maxUpdate he i
      have hvi : v i ≤ vecSize v := le_vecSize v i
      omega
    by_cases hRec : PosReachesIn A.states T' π.start π.start
    · let R := sccOfState A.states T' π.start hRec
      have hRmem : R ∈ sccsOf A.states T' := mem_sccsOf_iff.mpr (sccOfState_isSCCOf hRec)
      have hStartR : π.start ∈ R.states :=
        (mem_sccOfState_states hRec).mpr ⟨hRec.1, hRec, hRec⟩
      let idxs := (Finset.range (π.length + 1)).filter fun k => (π.take k).endState ∈ R.states
      have h0mem : 0 ∈ idxs := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.succ_pos _),
          by simpa [VPath.take_start, VPath.take_edges, VPath.endState_eq_chainEnd,
            chainEnd_nil] using hStartR⟩
      let k := idxs.max' ⟨0, h0mem⟩
      have hkMem : k ∈ idxs := Finset.max'_mem idxs ⟨0, h0mem⟩
      have hkLe : k ≤ π.length :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hkMem).1)
      have hkInR : (π.take k).endState ∈ R.states := (Finset.mem_filter.mp hkMem).2
      have hkMax : ∀ j ≤ π.length, (π.take j).endState ∈ R.states → j ≤ k := fun j hj hR' =>
        Finset.le_max' idxs j
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hR'⟩)
      have hPreEdges : ∀ t ∈ (π.take k).edges, t ∈ R.transitions :=
        path_inside_scc_of_endpoints hRmem (fun t ht => hT' t (List.mem_of_mem_take ht))
          hStartR hkInR
      let πR : VPath R := ⟨π.start, hStartR, (π.take k).edges, hPreEdges, (π.take k).chain⟩
      have hvSplit := (isValidComp_append_iff (α := π.take k) (β := π.drop k) rfl).mp
        (by rw [π.take_append_drop k]; exact hv)
      have hRbound := hSCC R hRmem v₀ πR hvSplit.1
      have hPreLen : (π.take k).length ≤ B_len (vecSize v₀) := hRbound.1
      have hPreEnd : vecSize (A.compEndVec v₀ (π.take k)) ≤ B_size (vecSize v₀) := hRbound.2
      by_cases hkeq : k = π.length
      · have htakeAll : π.take k = π := by
          rw [hkeq, VPath.take_length_self]
        rw [htakeAll] at hPreLen hPreEnd
        refine ⟨?_, ?_⟩
        · have hBmono : B_len (vecSize v₀) ≤ B_len (step^[m + 1] (vecSize v₀)) :=
            hLenMono (hIterLe (vecSize v₀) (Nat.zero_le _))
          have h1 : B_len (step^[m + 1] (vecSize v₀)) ≤
              (m + 1) * (B_len (step^[m + 1] (vecSize v₀)) + 1) := by
            calc B_len (step^[m + 1] (vecSize v₀))
                ≤ B_len (step^[m + 1] (vecSize v₀)) + 1 := Nat.le_succ _
              _ = 1 * (B_len (step^[m + 1] (vecSize v₀)) + 1) := (Nat.one_mul _).symm
              _ ≤ (m + 1) * (B_len (step^[m + 1] (vecSize v₀)) + 1) :=
                  Nat.mul_le_mul_right _ (Nat.succ_pos m)
          exact hPreLen.trans (hBmono.trans h1)
        · exact hPreEnd.trans ((Nat.le_add_right _ _).trans (hIterLe (vecSize v₀) (Nat.succ_pos m)))
      · have hkLt : k < π.length := Nat.lt_of_le_of_ne hkLe hkeq
        let e : Transition d Q := π.edges[k]'hkLt
        have heA : e ∈ A.transitions := π.edges_mem e (List.getElem_mem hkLt)
        let π₂ : VPath A := π.drop (k + 1)
        have hDropEq : (π.drop k).edges = e :: π₂.edges := by
          simp only [VPath.drop_edges, π₂, e]
          exact List.drop_eq_getElem_cons hkLt
        have hSrcE : e.src = (π.take k).endState := src_eq_chainEnd_take π.chain hkLt
        have hDstE : (VPath.single A e heA).endState = π₂.start := by
          have htake1 : (π.take (k + 1)).edges = (π.take k).edges ++ [e] := by
            simp only [VPath.take_edges, e]
            exact List.take_succ_eq_append_getElem hkLt
          change e.dst = (π.take (k + 1)).endState
          simp only [VPath.endState_eq_chainEnd, htake1, chainEnd_append]
          rfl
        have hSplitDrop : π.drop k = (VPath.single A e heA).append π₂ hDstE :=
          VPath.ext hSrcE.symm hDropEq
        let v₁ := A.compEndVec v₀ (π.take k)
        have hvDrop : A.IsValidComp v₁ ((VPath.single A e heA).append π₂ hDstE) :=
          hSplitDrop ▸ hvSplit.2
        have hvE2 := (isValidComp_append_iff (α := VPath.single A e heA) (β := π₂) hDstE).mp hvDrop
        let v₂ := A.compEndVec v₁ (VPath.single A e heA)
        have hv₂Le : vecSize v₂ ≤ step (vecSize v₀) :=
          (hSingleVec v₁ e heA hvE2.1).trans (Nat.add_le_add_right hPreEnd _)
        have hvis₂ : ∀ q ∈ π₂.visitedStates, q ∈ S.erase π.start := by
          intro q hq
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hq
          have hjLe : j ≤ π₂.length := by rw [π₂.length_visitedStates] at hj; omega
          have hπ₂len : π₂.length = π.length - (k + 1) := by simp [π₂, VPath.drop_length]
          have hkjLe : k + 1 + j ≤ π.length := by omega
          have hqEq : q = (π.take (k + 1 + j)).endState := by
            rw [← hget, π₂.visitedStates_getElem_eq_endState_take hjLe]
            have h1 :
                (π.take (k + 1 + j)).edges = (π.take (k + 1)).edges ++ (π₂.take j).edges := by
              simp only [VPath.take_edges, π₂, VPath.drop_edges]
              conv_lhs => rw [← List.take_append_drop (k + 1) π.edges]
              rw [List.take_append, List.take_of_length_le (by simp)]
              have hm : (π.edges.take (k + 1)).length = k + 1 := by
                rw [List.length_take]
                exact Nat.min_eq_left (by change k + 1 ≤ π.length; omega)
              rw [hm, Nat.add_sub_cancel_left]
            simp only [VPath.endState_eq_chainEnd, h1, chainEnd_append]
            rfl
          have hqS : q ∈ S := by
            apply hvis q
            rw [hqEq, ← π.visitedStates_getElem_eq_endState_take hkjLe]
            exact List.getElem_mem _
          refine Finset.mem_erase.mpr ⟨?_, hqS⟩
          intro hqStart
          have hLeK := hkMax (k + 1 + j) hkjLe (by rw [← hqEq, hqStart]; exact hStartR)
          omega
        have hCardErase : (S.erase π.start).card ≤ m := by
          rw [Finset.card_erase_of_mem hstartS]
          omega
        have hIH := ih (S.erase π.start) hCardErase
          ((Finset.erase_subset _ _).trans hSA) v₂ π₂
          (fun t ht => hT' t (List.mem_of_mem_drop ht)) hvis₂ hvE2.2
        have hEdgesSplit : π.edges = (π.take k).edges ++ e :: π₂.edges := by
          rw [← hDropEq]
          exact (List.take_append_drop k π.edges).symm
        have hEndEq : A.compEndVec v₀ π = A.compEndVec v₂ π₂ := by
          funext i
          have h1 : π.effect i = (π.take k).effect i + e.update i + π₂.effect i := by
            simp only [VPath.effect_eq_sum, hEdgesSplit, List.map_append, List.map_cons,
              List.sum_append, List.sum_cons]
            ring
          have hc1 := A.compEndVec_cast hvSplit.1 i
          have hc2 := A.compEndVec_cast hvE2.1 i
          have hce : (v₂ i : ℤ) = (v₀ i : ℤ) + (π.take k).effect i + e.update i := by
            change (A.compEndVec v₁ (VPath.single A e heA) i : ℤ) = _
            rw [hc2, VPath.single_effect]
            change (A.compEndVec v₀ (π.take k) i : ℤ) + e.update i = _
            rw [hc1]
          simp only [VASS.compEndVec_eq_toNat]
          rw [h1, hce]
          congr 1
          ring
        have hLenEq : π.length = (π.take k).length + 1 + π₂.length := by
          simp only [VPath.length_eq_edges_length, hEdgesSplit, List.length_append,
            List.length_cons]
          omega
        have hStepIter : step^[m] (vecSize v₂) ≤ step^[m + 1] (vecSize v₀) := by
          rw [Function.iterate_succ_apply]
          exact hIterMono m hv₂Le
        refine ⟨?_, ?_⟩
        · have hB1 : B_len (vecSize v₀) ≤ B_len (step^[m + 1] (vecSize v₀)) :=
            hLenMono (hIterLe (vecSize v₀) (Nat.zero_le _))
          have hB2 : B_len (step^[m] (vecSize v₂)) ≤ B_len (step^[m + 1] (vecSize v₀)) :=
            hLenMono hStepIter
          have hIHlen : π₂.length ≤ m * (B_len (step^[m + 1] (vecSize v₀)) + 1) :=
            hIH.1.trans (Nat.mul_le_mul_left m (Nat.add_le_add_right hB2 1))
          have hMul : (m + 1) * (B_len (step^[m + 1] (vecSize v₀)) + 1) =
              B_len (step^[m + 1] (vecSize v₀)) + 1 +
                m * (B_len (step^[m + 1] (vecSize v₀)) + 1) := by ring
          omega
        · rw [hEndEq]
          exact hIH.2.trans hStepIter
    · cases hEd : π.edges with
      | nil =>
        have hlen0 : π.length = 0 := by simp [VPath.length_eq_edges_length, hEd]
        have hend0 : A.compEndVec v₀ π = v₀ := by
          funext i
          simp [VASS.compEndVec_eq_toNat, VPath.effect_eq_sum, hEd]
        rw [hlen0, hend0]
        exact ⟨Nat.zero_le _, hIterLe (vecSize v₀) (Nat.zero_le _)⟩
      | cons e rest =>
        have heA : e ∈ A.transitions := π.edges_mem e (by rw [hEd]; exact List.mem_cons_self)
        have hSrcE : e.src = π.start := by
          have hc := π.chain
          rw [hEd] at hc
          exact hc.1
        let π₂ : VPath A := π.drop 1
        have hDrop1 : π₂.edges = rest := by simp [π₂, VPath.drop_edges, hEd]
        have hDstE : (VPath.single A e heA).endState = π₂.start := by
          simp [π₂, VPath.drop_start, VPath.take_edges, VPath.endState_eq_chainEnd,
            VPath.single_edges, hEd, chainEnd_cons, chainEnd_nil]
        have hSplit : π = (VPath.single A e heA).append π₂ hDstE :=
          VPath.ext hSrcE.symm (by simp [VPath.append_edges, VPath.single_edges, hDrop1, hEd])
        have hv12 := (isValidComp_append_iff (α := VPath.single A e heA) (β := π₂) hDstE).mp
          (hSplit ▸ hv)
        let v₁ := A.compEndVec v₀ (VPath.single A e heA)
        have hv₁Le : vecSize v₁ ≤ step (vecSize v₀) :=
          (hSingleVec v₀ e heA hv12.1).trans (Nat.add_le_add_right (hSizeGe _) _)
        have hvis₂ : ∀ q ∈ π₂.visitedStates, q ∈ S.erase π.start := by
          intro q hq
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hq
          have hjLe : j ≤ π₂.length := by rw [π₂.length_visitedStates] at hj; omega
          have h1jLe : 1 + j ≤ π.length := by
            have : π.length = 1 + π₂.length := by
              simp [VPath.length_eq_edges_length, hEd, hDrop1]; omega
            omega
          have hqEq : q = (π.take (1 + j)).endState := by
            rw [← hget, π₂.visitedStates_getElem_eq_endState_take hjLe]
            have h1 : (π.take (1 + j)).edges = e :: (π₂.take j).edges := by
              simp [VPath.take_edges, hEd, hDrop1, Nat.add_comm]
            change chainEnd π₂.start (π₂.take j).edges = chainEnd π.start (π.take (1 + j)).edges
            rw [h1, chainEnd_cons]
            exact congrArg (fun q => chainEnd q (π₂.take j).edges) hDstE.symm
          have hqS : q ∈ S := by
            apply hvis q
            rw [hqEq, ← π.visitedStates_getElem_eq_endState_take h1jLe]
            exact List.getElem_mem _
          refine Finset.mem_erase.mpr ⟨?_, hqS⟩
          intro hqStart
          apply hRec
          refine ⟨π.start_mem, π.start_mem, (π.take (1 + j)).edges, ?_, ?_, (π.take (1 + j)).chain,
            by change (π.take (1 + j)).endState = π.start; rw [← hqEq, hqStart]⟩
          · simp [VPath.take_edges, hEd, Nat.add_comm]
          · intro x hx
            have hxπ : x ∈ π.edges := List.mem_of_mem_take hx
            exact ⟨hT' x hxπ, A.src_mem x (π.edges_mem x hxπ), A.dst_mem x (π.edges_mem x hxπ)⟩
        have hCardErase : (S.erase π.start).card ≤ m := by
          rw [Finset.card_erase_of_mem hstartS]
          omega
        have hIH := ih (S.erase π.start) hCardErase
          ((Finset.erase_subset _ _).trans hSA) v₁ π₂
          (fun t ht => hT' t (List.mem_of_mem_drop ht)) hvis₂ hv12.2
        have hStepIter : step^[m] (vecSize v₁) ≤ step^[m + 1] (vecSize v₀) := by
          rw [Function.iterate_succ_apply]
          exact hIterMono m hv₁Le
        have hEndEq : A.compEndVec v₀ π = A.compEndVec v₁ π₂ := by
          funext i
          have h1 : π.effect i = e.update i + π₂.effect i := by
            have hE := congrFun (congrArg VPath.effect hSplit) i
            rw [VPath.append_effect, Pi.add_apply, VPath.single_effect] at hE
            exact hE
          have hc1 := A.compEndVec_cast hv12.1 i
          have hce : (v₁ i : ℤ) = (v₀ i : ℤ) + e.update i := by
            change (A.compEndVec v₀ (VPath.single A e heA) i : ℤ) = _
            rw [hc1, VPath.single_effect]
          simp only [VASS.compEndVec_eq_toNat]
          rw [h1, hce]
          congr 1
          ring
        have hLenEq : π.length = 1 + π₂.length := by
          have hL := congrArg VPath.length hSplit
          rw [VPath.append_length, VPath.single_length] at hL
          exact hL
        refine ⟨?_, ?_⟩
        · have hB2 : B_len (step^[m] (vecSize v₁)) ≤ B_len (step^[m + 1] (vecSize v₀)) :=
            hLenMono hStepIter
          have hIHlen : π₂.length ≤ m * (B_len (step^[m + 1] (vecSize v₀)) + 1) :=
            hIH.1.trans (Nat.mul_le_mul_left m (Nat.add_le_add_right hB2 1))
          have hMul : (m + 1) * (B_len (step^[m + 1] (vecSize v₀)) + 1) =
              B_len (step^[m + 1] (vecSize v₀)) + 1 +
                m * (B_len (step^[m + 1] (vecSize v₀)) + 1) := by ring
          omega
        · rw [hEndEq]
          exact hIH.2.trans hStepIter

end VASS

end Papers.arxiv_1804_10985
