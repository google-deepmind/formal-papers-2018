/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.DeltaSeparation
public import Papers.arxiv_1802_10163.Maximal

/-!
# Markov properties

Section B of the supplementary material of arXiv:1802.10163v2: the pairwise and global Markov
properties (Definitions B.1 and B.2), the sets `S_d` and `S` of triples and the bijection
`s : S_d → S`, the correspondence between `δ`-separation and `μ`-separation and between the
two definitions of local independence models under this bijection, and the claim that for
DMGs with all directed and bidirected loops the independence model is determined by its
restriction to `S`.

The source states the last claim without proof ("one can show"). The proof given here rests on
`DMG.not_muSep_iff_of_hasAllLoops`, which expresses a separation statement outside `S` by
statements in `S`.
-/

namespace Papers.arxiv_1802_10163

public section

universe u

variable {V : Type u}

namespace IndepModel

/-- The pairwise Markov property (Definition B.1): `I` satisfies the pairwise Markov property
with respect to the DG `D` if `⟨α, β | V \ {α}⟩ ∈ I` whenever there is no directed edge from
`α` to `β` in `D`. -/
def PairwiseMarkov (I : IndepModel V) (D : DMG V) : Prop :=
  ∀ α β : V, ¬ D.dir α β → (({α} : Set V), ({β} : Set V), ({α}ᶜ : Set V)) ∈ I

theorem pairwiseMarkov_iff {I : IndepModel V} {D : DMG V} :
    I.PairwiseMarkov D ↔
      ∀ α β : V, ¬ D.dir α β → (({α} : Set V), ({β} : Set V), ({α}ᶜ : Set V)) ∈ I := Iff.rfl

/-- The global Markov property (Definition B.2): `I` satisfies the global Markov property with
respect to the DMG `G` if `I(G) ⊆ I`. -/
def GlobalMarkov (I : IndepModel V) (G : DMG V) : Prop := G.indepModel ⊆ I

theorem globalMarkov_iff {I : IndepModel V} {G : DMG V} :
    I.GlobalMarkov G ↔ ∀ A B C : Set V, G.MuSep A B C → (A, B, C) ∈ I :=
  ⟨fun h _ _ _ hs => h (DMG.mem_indepModel.2 hs),
    fun h ⟨A, B, C⟩ hs => h A B C (DMG.mem_indepModel.1 hs)⟩

/-- The set `S_d` of Section B: the triples `(A, B, C)` of disjoint sets with `A` and `B`
nonempty. -/
def triplesD (V : Type u) : Set (Set V × Set V × Set V) :=
  {t | Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2 ∧ t.1.Nonempty ∧
    t.2.1.Nonempty}

/-- The set `S` of Section B: the triples `(A, B, C)` with `B ⊆ C`, `A` and `C` disjoint, and
`A` and `B` nonempty. -/
def triplesS (V : Type u) : Set (Set V × Set V × Set V) :=
  {t | t.2.1 ⊆ t.2.2 ∧ Disjoint t.1 t.2.2 ∧ t.1.Nonempty ∧ t.2.1.Nonempty}

theorem mem_triplesD {A B C : Set V} :
    (A, B, C) ∈ triplesD V ↔
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A.Nonempty ∧ B.Nonempty := Iff.rfl

theorem mem_triplesS {A B C : Set V} :
    (A, B, C) ∈ triplesS V ↔ B ⊆ C ∧ Disjoint A C ∧ A.Nonempty ∧ B.Nonempty := Iff.rfl

/-- The map `s((A, B, C)) = (A, B, C ∪ B)` of Section B. -/
def condUnion (t : Set V × Set V × Set V) : Set V × Set V × Set V := (t.1, t.2.1, t.2.2 ∪ t.2.1)

theorem condUnion_apply (A B C : Set V) : condUnion (A, B, C) = (A, B, C ∪ B) := by rfl

/-- The map `s` is a bijection from `S_d` to `S`. -/
theorem bijOn_condUnion : Set.BijOn condUnion (triplesD V) (triplesS V) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, B, C⟩ ⟨hAB, hAC, -, hA, hB⟩
    exact ⟨Set.subset_union_right, Set.disjoint_union_right.2 ⟨hAC, hAB⟩, hA, hB⟩
  · rintro ⟨A, B, C⟩ ⟨-, -, hBC, -, -⟩ ⟨A', B', C'⟩ ⟨-, -, hBC', -, -⟩ h
    simp only [condUnion, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, hC⟩ := h
    have h1 : (C ∪ B) \ B = C := Set.union_sdiff_cancel_right (Set.disjoint_iff.1 hBC.symm)
    have h2 : (C' ∪ B) \ B = C' := Set.union_sdiff_cancel_right (Set.disjoint_iff.1 hBC'.symm)
    rw [← h1, hC, h2]
  · rintro ⟨A, B, C⟩ ⟨hBC, hAC, hA, hB⟩
    refine ⟨(A, B, C \ B), ⟨hAC.mono_right hBC, hAC.mono_right Set.sdiff_subset,
      Set.disjoint_sdiff_right, hA, hB⟩, ?_⟩
    simp only [condUnion, Set.sdiff_union_of_subset hBC]

/-- The local independence model in the sense of Didelez associated with an independence
model `I` (Section B): for disjoint sets, `⟨A, B | C⟩ ∈ I^d` if and only if
`⟨A, B | C ∪ B⟩ ∈ I`, that is, `I^d = s⁻¹(I)`. -/
def didelez (I : IndepModel V) : IndepModel V := triplesD V ∩ condUnion ⁻¹' I

theorem mem_didelez {I : IndepModel V} {A B C : Set V} :
    (A, B, C) ∈ I.didelez ↔ (A, B, C) ∈ triplesD V ∧ (A, B, C ∪ B) ∈ I := Iff.rfl

end IndepModel

namespace DMG

variable {G : DMG V}

open IndepModel

/-- For `(A, B, C) ∈ S_d`, `B` is `δ`-separated from `A` by `C` if and only if `B` is
`μ`-separated from `A` by `C ∪ B` (Equation (A.1)). -/
theorem deltaSep_iff_condUnion_mem (G : DMG V) {t : Set V × Set V × Set V}
    (ht : t ∈ triplesD V) : G.DeltaSep t.1 t.2.1 t.2.2 ↔ condUnion t ∈ G.indepModel :=
  (G.muSep_union_iff_deltaSep t.2.2 ht.1).symm.trans mem_indepModel.symm

/-- The triples of `S_d` for which `δ`-separation holds are the preimage under `s` of the
triples of `S` for which `μ`-separation holds (Section B). -/
theorem setOf_deltaSep_eq (G : DMG V) :
    {t | t ∈ triplesD V ∧ G.DeltaSep t.1 t.2.1 t.2.2} =
      triplesD V ∩ condUnion ⁻¹' (G.indepModel ∩ triplesS V) := by
  ext t
  constructor
  · rintro ⟨ht, hδ⟩
    exact ⟨ht, (G.deltaSep_iff_condUnion_mem ht).1 hδ, bijOn_condUnion.mapsTo ht⟩
  · rintro ⟨ht, hμ, -⟩
    exact ⟨ht, (G.deltaSep_iff_condUnion_mem ht).2 hμ⟩

/-- Equivalence of the global Markov properties in the two formulations (Section B): every
`δ`-separation in `G` between sets in `S_d` is in the model `I^d = s⁻¹(I)` if and only if
every `μ`-separation in `G` between sets in `S` is in `I`. -/
theorem forall_deltaSep_mem_didelez_iff (G : DMG V) (I : IndepModel V) :
    (∀ t ∈ triplesD V, G.DeltaSep t.1 t.2.1 t.2.2 → t ∈ I.didelez) ↔
      G.indepModel ∩ triplesS V ⊆ I := by
  constructor
  · rintro h t ⟨htG, htS⟩
    obtain ⟨t₀, ht₀, rfl⟩ := bijOn_condUnion.surjOn htS
    exact (h t₀ ht₀ ((G.deltaSep_iff_condUnion_mem ht₀).2 htG)).2
  · intro h t ht hδ
    exact ⟨ht, h ⟨(G.deltaSep_iff_condUnion_mem ht).1 hδ, bijOn_condUnion.mapsTo ht⟩⟩

/-! ### DMGs with all loops -/

/-- The class `𝔾` of Section B: all directed and bidirected loops are present. -/
def HasAllLoops (G : DMG V) : Prop := (∀ a : V, G.dir a a) ∧ ∀ a : V, G.bi a a

theorem hasAllLoops_iff : G.HasAllLoops ↔ (∀ a : V, G.dir a a) ∧ ∀ a : V, G.bi a a := Iff.rfl

private theorem interiorFrom_anti {D C C' : Set V} (hC : C' ⊆ C) :
    ∀ {a b : V} {h : Prop} {w : G.Walk a b}, w.InteriorFrom D C h → w.InteriorFrom D C' h
  | _, _, _, .nil _, _ => Walk.interiorFrom_nil.2 trivial
  | _, _, _, .cons t w, hw => by
    rw [Walk.interiorFrom_cons] at hw ⊢
    exact ⟨hw.1, fun hn hx => hw.2.1 hn (hC hx), interiorFrom_anti hC hw.2.2⟩

private theorem interiorFrom_mono {D D' C : Set V} (hD : D ⊆ D') :
    ∀ {a b : V} {h : Prop} {w : G.Walk a b}, w.InteriorFrom D C h → w.InteriorFrom D' C h
  | _, _, _, .nil _, _ => Walk.interiorFrom_nil.2 trivial
  | _, _, _, .cons t w, hw => by
    rw [Walk.interiorFrom_cons] at hw ⊢
    exact ⟨fun hh => hD (hw.1 hh), hw.2.1, interiorFrom_mono hD hw.2.2⟩

/-- With a bidirected loop at `y ∉ C`, a walk from `x` to `y` on which every collider is in
`An(C)` and no noncollider is in `C` gives a `μ`-connecting walk from `x` to `y` given `C`:
if the walk ends with a tail at `y`, the loop is appended. -/
private theorem exists_muConnecting_of_interiorFrom {C : Set V} {x y : V} (hloop : G.bi y y)
    (hy : y ∉ C) (w : G.Walk x y) (hw : w.InteriorFrom (G.An C) C False) :
    ∃ w' : G.Walk x y, w'.MuConnecting C := by
  by_cases hl : w.LastHead False
  · exact ⟨w, Walk.muConnecting_iff_interiorFrom.2 ⟨hw, hl⟩⟩
  · refine ⟨w.append (.cons (.bi hloop) (.nil _)), Walk.muConnecting_iff_interiorFrom.2 ⟨?_, ?_⟩⟩
    · rw [Walk.interiorFrom_append, Walk.interiorFrom_cons]
      exact ⟨hw, fun hh => absurd hh.1 hl, fun _ => hy, Walk.interiorFrom_nil.2 trivial⟩
    · rw [Walk.lastHead_append, Step.headAtTarget_bi]
      trivial

/-- From a collider `k ∈ An(C)`, a directed path leads to a node `c ∈ C`; every walk into `k`
with a head at `k` can be prolonged along this path to a `μ`-connecting walk into `c`. -/
private theorem exists_muConnecting_to_cond {C : Set V} {k : V} (hk : k ∈ G.An C) :
    ∃ c ∈ C, ∀ {z : V} (P : G.Walk z k), P.InteriorFrom (G.An C) C False → P.LastHead False →
      ∃ w : G.Walk z c, w.MuConnecting C := by
  obtain ⟨c₀, hc₀, hpath⟩ := mem_An.1 hk
  clear hk
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨c₀, hc₀, fun P hP hl => ⟨P, Walk.muConnecting_iff_interiorFrom.2 ⟨hP, hl⟩⟩⟩
  | @head k k₁ hkk₁ _ ih =>
    by_cases hkC : k ∈ C
    · exact ⟨k, hkC, fun P hP hl => ⟨P, Walk.muConnecting_iff_interiorFrom.2 ⟨hP, hl⟩⟩⟩
    · obtain ⟨c, hc, hall⟩ := ih
      refine ⟨c, hc, fun P hP hl => hall (P.append (.cons (.fwd hkk₁) (.nil _))) ?_ ?_⟩
      · rw [Walk.interiorFrom_append, Walk.interiorFrom_cons]
        exact ⟨hP, fun hh => absurd hh.2 (by simp), fun _ => hkC,
          Walk.interiorFrom_nil.2 trivial⟩
      · rw [Walk.lastHead_append, Step.headAtTarget_fwd]
        trivial

/-- A walk without colliders that is entered with a head has a head at its final node. -/
private theorem lastHead_of_interiorFrom_empty {C : Set V} :
    ∀ {a b : V} (w : G.Walk a b) (h : Prop), w.InteriorFrom ∅ C h → h → w.LastHead h
  | _, _, .nil _, _, _, hh => hh
  | _, _, .cons t w, h, hw, hh => by
    rw [Walk.interiorFrom_cons] at hw
    have ht : ¬ t.HeadAtSource := fun hs => Set.notMem_empty _ (hw.1 ⟨hh, hs⟩)
    exact lastHead_of_interiorFrom_empty w _ hw.2.2 (t.headAtTarget_of_not_headAtSource ht)

/-- The main step for DMGs with all loops. Let `x ≠ y` be nodes outside `C` that are joined by
a walk on which every collider is in `An(C)` and no noncollider is in `C`. Take such a walk on
which `x` and `y` are not non-endpoint nodes. If it has a head at `y`, it is `μ`-connecting
from `x` to `y` given `C ∪ {y}`. If it has a head at `x`, its inverse is `μ`-connecting from
`y` to `x` given `C ∪ {x}`. Otherwise it has a collider `k`, and with `c ∈ C` the first node
of `C` on a directed path from `k`, there are `μ`-connecting walks from `x` to `c` and from
`y` to `c` given `C`. -/
private theorem exists_of_interiorFrom {C : Set V} (n : ℕ) :
    ∀ {x y : V} (w : G.Walk x y), w.length ≤ n → x ≠ y → x ∉ C → y ∉ C →
      w.InteriorFrom (G.An C) C False →
      (∃ w' : G.Walk x y, w'.MuConnecting (C ∪ {y})) ∨
      (∃ w' : G.Walk y x, w'.MuConnecting (C ∪ {x})) ∨
      ∃ c ∈ C, (∃ w₁ : G.Walk x c, w₁.MuConnecting C) ∧ ∃ w₂ : G.Walk y c, w₂.MuConnecting C := by
  induction n with
  | zero =>
    intro x y w hlen hxy
    cases w with
    | nil => exact absurd rfl hxy
    | cons s w₀ => simp at hlen
  | succ n ih =>
    intro x y w hlen hxy hx hy hw
    cases w with
    | nil => exact absurd rfl hxy
    | cons s w₀ =>
      rw [Walk.interiorFrom_cons] at hw
      have hw₀ := hw.2.2
      by_cases hyi : y ∈ w₀.sources
      · -- `y` is a non-endpoint node: use the subwalk to its first occurrence
        obtain ⟨p, z', t, q, rfl⟩ := exists_split w₀ hyi
        rw [Walk.interiorFrom_append] at hw₀
        refine ih (.cons s p) ?_ hxy hx hy
          ((Walk.interiorFrom_cons s p).2 ⟨hw.1, hw.2.1, hw₀.1⟩)
        simp only [Walk.length_cons, Walk.length_append] at hlen ⊢
        omega
      · by_cases hxi : x ∈ w₀.sources
        · -- `x` is a non-endpoint node: use the subwalk from this occurrence
          obtain ⟨p, z', t, q, rfl⟩ := exists_split w₀ hxi
          rw [Walk.interiorFrom_append, Walk.interiorFrom_cons] at hw₀
          refine ih (.cons t q) ?_ hxy hx hy
            ((Walk.interiorFrom_cons t q).2 ⟨fun hh => hh.1.elim, fun _ => hx, hw₀.2.2.2⟩)
          simp only [Walk.length_cons, Walk.length_append] at hlen ⊢
          omega
        · by_cases hl : w₀.LastHead s.HeadAtTarget
          · -- a head at `y`
            refine .inl ⟨.cons s w₀, (Walk.muConnecting_cons s w₀).2
              ⟨?_, Walk.openFrom_iff_interiorFrom_lastHead.2
                ⟨interiorFrom_union_of_not_mem hw₀ hyi, hl⟩⟩⟩
            rintro (h | h)
            · exact hx h
            · exact hxy h
          · by_cases hs : s.HeadAtSource
            · -- a head at `x`: the inverse walk
              obtain ⟨z', r, K', hK', -, hK'l⟩ := Walk.exists_reverse_interiorFrom s w₀ (.nil x)
                (interiorFrom_union_of_not_mem hw₀ hxi) (Walk.interiorFrom_nil.2 trivial)
              refine .inr (.inl ⟨.cons r K', (Walk.muConnecting_cons r K').2
                ⟨?_, Walk.openFrom_iff_interiorFrom_lastHead.2 ⟨hK', hK'l.2 hs⟩⟩⟩)
              rintro (h | h)
              · exact hy h
              · exact hxy (Eq.symm h)
            · -- tails at both ends: there is a collider
              have hst := s.headAtTarget_of_not_headAtSource hs
              rcases Walk.exists_first_collider_notMem (D := ∅) w₀ s.HeadAtTarget hw₀ with
                hfree | ⟨k, y', A, t, B, rfl, hA, hAl, ht, hk, -, hB⟩
              · exact absurd (lastHead_of_interiorFrom_empty w₀ _ hfree hst) hl
              · obtain ⟨c, hc, hall⟩ := exists_muConnecting_to_cond hk
                obtain ⟨z', r, K', hK', -, hK'l⟩ := Walk.exists_reverse_interiorFrom t B
                  (.nil k) hB (Walk.interiorFrom_nil.2 trivial)
                exact .inr (.inr ⟨c, hc,
                  hall (.cons s A) ((Walk.interiorFrom_cons s A).2
                    ⟨hw.1, hw.2.1, interiorFrom_mono (Set.empty_subset _) hA⟩) hAl,
                  hall (.cons r K') ((Walk.interiorFrom_cons r K').2
                    ⟨fun hh => hh.1.elim, fun _ => hy, hK'⟩) (hK'l.2 ht)⟩)

/-- A `μ`-connecting walk from `x` to `y` given `C ∪ {y}` gives one given `C`: if a collider
is an ancestor of `y` but not of `C`, the walk is rerouted at the first such collider along a
directed path to `y`. -/
private theorem exists_muConnecting_of_union_singleton {C : Set V} {x y : V} (w : G.Walk x y)
    (hw : w.MuConnecting (C ∪ {y})) : ∃ w' : G.Walk x y, w'.MuConnecting C := by
  rw [Walk.muConnecting_iff_interiorFrom] at hw
  have hw' := interiorFrom_anti (C' := C) Set.subset_union_left hw.1
  rcases Walk.exists_first_collider_notMem (D := G.An C) w False hw' with
    h | ⟨k, y', A, t, B, -, hA, hAl, -, hk, hk', -⟩
  · exact ⟨w, Walk.muConnecting_iff_interiorFrom.2 ⟨h, hw.2⟩⟩
  · obtain ⟨c, hc, hkc⟩ := mem_An.1 hk
    rcases hc with hc | hc
    · exact absurd (mem_An.2 ⟨c, hc, hkc⟩) hk'
    · exact exists_muConnecting_down ((hc : c = y) ▸ hkc) hk' A hA hAl

private theorem exists_interiorFrom_reverse {C : Set V} {x y : V} (hx : x ∉ C)
    (w : G.Walk y x) (hw : w.MuConnecting C) :
    ∃ w' : G.Walk x y, w'.InteriorFrom (G.An C) C False := by
  cases w with
  | nil => exact (Walk.not_muConnecting_nil hw).elim
  | cons s w₀ =>
    rw [Walk.muConnecting_cons, Walk.openFrom_iff_interiorFrom_lastHead] at hw
    obtain ⟨z, r, K', hK', -, -⟩ := Walk.exists_reverse_interiorFrom s w₀ (.nil y) hw.2.1
      (Walk.interiorFrom_nil.2 trivial)
    exact ⟨.cons r K', (Walk.interiorFrom_cons r K').2 ⟨fun hh => hh.1.elim, fun _ => hx, hK'⟩⟩

private theorem exists_interiorFrom_of_common {C : Set V} {x y c : V} (hc : c ∈ C)
    (w₁ : G.Walk x c) (h₁ : w₁.MuConnecting C) (w₂ : G.Walk y c) (h₂ : w₂.MuConnecting C) :
    ∃ w' : G.Walk x y, w'.InteriorFrom (G.An C) C False := by
  cases w₂ with
  | nil => exact (Walk.not_muConnecting_nil h₂).elim
  | cons s w₀ =>
    rw [Walk.muConnecting_cons, Walk.openFrom_iff_interiorFrom_lastHead] at h₂
    obtain ⟨z, r, K', hK', hr, -⟩ := Walk.exists_reverse_interiorFrom s w₀ (.nil y) h₂.2.1
      (Walk.interiorFrom_nil.2 trivial)
    rw [Walk.muConnecting_iff_interiorFrom] at h₁
    refine ⟨w₁.append (.cons r K'), ?_⟩
    rw [Walk.interiorFrom_append, Walk.interiorFrom_cons]
    exact ⟨h₁.1, fun _ => G.subset_An C hc, fun hn => absurd ⟨h₁.2, hr.2 h₂.2.2⟩ hn, hK'⟩

/-- In a DMG with all loops, a separation statement `⟨x, y | C⟩` with `x ≠ y` and `x, y ∉ C`
is expressed by statements in `S`: `y` is not `μ`-separated from `x` given `C` if and only if
`y` is not `μ`-separated from `x` given `C ∪ {y}`, or `x` is not `μ`-separated from `y` given
`C ∪ {x}`, or there is `c ∈ C` such that `c` is `μ`-separated neither from `x` nor from `y`
given `C`. -/
theorem not_muSep_iff_of_hasAllLoops (hG : G.HasAllLoops) {C : Set V} {x y : V} (hxy : x ≠ y)
    (hx : x ∉ C) (hy : y ∉ C) :
    ¬ G.MuSep {x} {y} C ↔
      ¬ G.MuSep {x} {y} (C ∪ {y}) ∨ ¬ G.MuSep {y} {x} (C ∪ {x}) ∨
        ∃ c ∈ C, ¬ G.MuSep {x} {c} C ∧ ¬ G.MuSep {y} {c} C := by
  simp only [muSep_singleton_iff, not_not]
  constructor
  · rintro ⟨w, hw⟩
    exact exists_of_interiorFrom _ w le_rfl hxy hx hy
      (Walk.muConnecting_iff_interiorFrom.1 hw).1
  · rintro (⟨w, hw⟩ | ⟨w, hw⟩ | ⟨c, hc, ⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩)
    · exact exists_muConnecting_of_union_singleton w hw
    · obtain ⟨w', hw'⟩ := exists_muConnecting_of_union_singleton w hw
      obtain ⟨w'', hw''⟩ := exists_interiorFrom_reverse hx w' hw'
      exact exists_muConnecting_of_interiorFrom (hG.2 y) hy w'' hw''
    · obtain ⟨w', hw'⟩ := exists_interiorFrom_of_common hc w₁ h₁ w₂ h₂
      exact exists_muConnecting_of_interiorFrom (hG.2 y) hy w' hw'

private theorem muSep_iff_forall_singleton {A B C : Set V} :
    G.MuSep A B C ↔ ∀ α ∈ A, ∀ β ∈ B, G.MuSep {α} {β} C := by
  rw [muSep_iff]
  constructor
  · intro h α hα β hβ
    rw [muSep_singleton_iff]
    rintro ⟨w, hw⟩
    exact h α hα β hβ w hw
  · intro h α hα β hβ w hw
    exact muSep_singleton_iff.1 (h α hα β hβ) ⟨w, hw⟩

/-- For two DMGs `G₁`, `G₂` that both have all directed and bidirected loops,
`I(G₁) ∩ S = I(G₂) ∩ S` if and only if `I(G₁) = I(G₂)` (Section B). -/
theorem indepModel_inter_triplesS_eq_iff {G₁ G₂ : DMG V} (h₁ : G₁.HasAllLoops)
    (h₂ : G₂.HasAllLoops) :
    G₁.indepModel ∩ triplesS V = G₂.indepModel ∩ triplesS V ↔
      G₁.indepModel = G₂.indepModel := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have hS : ∀ (α β : V) (C : Set V), α ∉ C → β ∈ C →
      (G₁.MuSep {α} {β} C ↔ G₂.MuSep {α} {β} C) := by
    intro α β C hα hβ
    have hmem : (({α} : Set V), ({β} : Set V), C) ∈ triplesS V :=
      ⟨Set.singleton_subset_iff.2 hβ, Set.disjoint_singleton_left.2 hα,
        Set.singleton_nonempty α, Set.singleton_nonempty β⟩
    have hiff := Set.ext_iff.1 h ({α}, {β}, C)
    simp only [Set.mem_inter_iff, hmem, and_true, mem_indepModel] at hiff
    exact hiff
  have key : ∀ (α β : V) (C : Set V), G₁.MuSep {α} {β} C ↔ G₂.MuSep {α} {β} C := by
    intro α β C
    by_cases hα : α ∈ C
    · exact ⟨fun _ => muSep_of_subset (Set.singleton_subset_iff.2 hα),
        fun _ => muSep_of_subset (Set.singleton_subset_iff.2 hα)⟩
    · by_cases hβ : β ∈ C
      · exact hS α β C hα hβ
      · by_cases hαβ : α = β
        · have hloop : ∀ {G : DMG V}, G.HasAllLoops → ¬ G.MuSep {α} {β} C := by
            intro G hG hsep
            rw [← hαβ] at hsep
            refine muSep_iff.1 hsep α rfl α rfl (.cons (.fwd (hG.1 α)) (.nil _)) ?_
            rw [Walk.muConnecting_cons, Walk.openFrom_nil, Step.headAtTarget_fwd]
            exact ⟨hα, trivial⟩
          exact ⟨fun h => absurd h (hloop h₁), fun h => absurd h (hloop h₂)⟩
        · have e1 := hS α β (C ∪ {β}) (fun h => h.elim hα hαβ) (Or.inr rfl)
          have e2 := hS β α (C ∪ {α}) (fun h => h.elim hβ fun h' => hαβ (Eq.symm h'))
            (Or.inr rfl)
          rw [← not_iff_not, not_muSep_iff_of_hasAllLoops h₁ hαβ hα hβ,
            not_muSep_iff_of_hasAllLoops h₂ hαβ hα hβ, e1, e2]
          refine or_congr Iff.rfl (or_congr Iff.rfl
            (exists_congr fun c => and_congr_right fun hc => ?_))
          rw [hS α c C hα hc, hS β c C hβ hc]
  ext ⟨A, B, C⟩
  rw [mem_indepModel, mem_indepModel, muSep_iff_forall_singleton (G := G₁),
    muSep_iff_forall_singleton (G := G₂)]
  exact forall_congr' fun α => forall_congr' fun _ => forall_congr' fun β =>
    forall_congr' fun _ => key α β C

/-- The maximal element `N(I(G))` of the Markov equivalence class of a DMG `G` with all loops
also has all loops (Section B). -/
theorem HasAllLoops.maximalGraph (hG : G.HasAllLoops) :
    G.indepModel.maximalGraph.HasAllLoops :=
  ⟨fun a => (le_iff.1 G.le_maximalGraph).1 a a (hG.1 a),
    fun a => (le_iff.1 G.le_maximalGraph).2 a a (hG.2 a)⟩

end DMG

end

end Papers.arxiv_1802_10163
