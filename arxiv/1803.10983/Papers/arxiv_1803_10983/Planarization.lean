module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine Dahn, Nils M. Kriege, Petra
   Mutzel, "A Fixed-Parameter Algorithm for the Max-Cut Problem on Embedded 1-Planar Graphs",
   arXiv:1803.10983v1, https://arxiv.org/abs/1803.10983v1, DOI:
   https://doi.org/10.1007/978-3-319-94667-2_12. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_10983.Defs

import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
import PaperLib.Topology.Path.Arc
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Exact Equivalence Between Topological 1-Planar Drawings and Planarizations

Establishes the topological-combinatorial equivalence underlying Section 2 (`main.tex` lines
362–368) of Dahn, Kriege, and Mutzel (`arXiv:1803.10983`):

- `onePlanarEmbedding_of_isKPlanarDrawing`: every topological `1`-planar simple drawing
  (`SimpleGraph.IsKPlanarDrawing G 1 ν γ`) of a finite simple graph `G` yields a combinatorial
  `OnePlanarEmbedding G` whose crossing set matches `G.EdgePairCrosses ν γ` and has cardinality
  `G.crossingCount ν γ`.
- `exists_isKPlanarDrawing_of_onePlanarEmbedding`: conversely, every `OnePlanarEmbedding G`
  induces a topological `1`-planar simple drawing of `G` in `ℂ` with exact crossing set
  `E.crossings` and crossing count `E.crossings.card`.
- `isKAlmostPlanar_iff_exists_onePlanarEmbedding`: `IsKAlmostPlanar G k` holds if and only if `G`
  admits a `OnePlanarEmbedding G` with at most `k` crossings.
-/

public section

namespace Papers.arxiv_1803_10983

open Complex Function Set SimpleGraph
open scoped unitInterval

section PlanarizationEquiv

variable {V : Type*}

private def crossingIncidenceSet' (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Set (Sym2 (Sym2 V) × ℂ) :=
  { q : Sym2 (Sym2 V) × ℂ |
    ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
      q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
        q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1) }

private lemma finite_crossingIncidenceSet' [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsSimpleDrawing ν γ) :
    (crossingIncidenceSet' G ν γ).Finite := by
  classical
  have hsub : crossingIncidenceSet' G ν γ ⊆ ⋃ p₁ : V × V, ⋃ p₂ : V × V,
      if h : G.Adj p₁.1 p₁.2 ∧ G.Adj p₂.1 p₂.2 ∧ s(p₁.1, p₁.2) ≠ s(p₂.1, p₂.2) then
        ({s(s(p₁.1, p₁.2), s(p₂.1, p₂.2))} : Set (Sym2 (Sym2 V))) ×ˢ
          ((γ h.1 '' Ioo (0 : I) 1) ∩ (γ h.2.1 '' Ioo (0 : I) 1))
      else ∅ := by
    rintro ⟨p, z⟩ ⟨u, v, u', v', h, h', rfl, hne, hz⟩
    refine Set.mem_iUnion.mpr ⟨(u, v), Set.mem_iUnion.mpr ⟨(u', v'), ?_⟩⟩
    have hc : G.Adj u v ∧ G.Adj u' v' ∧ s(u, v) ≠ s(u', v') := ⟨h, h', hne⟩
    split_ifs
    · exact ⟨rfl, hz⟩
    · contradiction
  refine (Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ ?_).subset hsub
  split_ifs with hc
  · exact (Set.finite_singleton _).prod (hD.2.1 hc.1 hc.2.1 hc.2.2)
  · exact Set.finite_empty

private lemma eq_of_mem_crossingIncidenceSet'_of_onePlanar [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (h1 : G.IsKPlanarDrawing 1 ν γ) {e : Sym2 V} (he : e ∈ G.edgeSet)
    {q₁ q₂ : Sym2 (Sym2 V) × ℂ} (hq₁ : q₁ ∈ crossingIncidenceSet' G ν γ)
    (hq₂ : q₂ ∈ crossingIncidenceSet' G ν γ) (he₁ : e ∈ q₁.1) (he₂ : e ∈ q₂.1) :
    q₁ = q₂ := by
  have h1' := SimpleGraph.isKPlanarDrawing_iff.mp h1
  have hle : G.edgeCrossingCount ν γ e ≤ 1 := h1'.2 e he
  rw [SimpleGraph.edgeCrossingCount_def] at hle
  let T : Set (Sym2 (Sym2 V) × ℂ) := { q | q ∈ crossingIncidenceSet' G ν γ ∧ e ∈ q.1 }
  have hfin : T.Finite := (finite_crossingIncidenceSet' h1'.1).subset fun _ h ↦ h.1
  have hsub : ({q₁, q₂} : Set (Sym2 (Sym2 V) × ℂ)) ⊆ T := by
    intro q hq
    rcases hq with rfl | rfl
    · exact ⟨hq₁, he₁⟩
    · exact ⟨hq₂, he₂⟩
  by_contra hne
  have hcard2 : ({q₁, q₂} : Set (Sym2 (Sym2 V) × ℂ)).ncard = 2 := Set.ncard_pair hne
  have hle2 : 2 ≤ T.ncard := hcard2 ▸ Set.ncard_le_ncard hsub hfin
  exact absurd (hle2.trans hle) (by decide)

private lemma subpath_zero_image_Ioo {x y : ℂ} (γ : _root_.Path x y) (hγ : Injective γ)
    {t : I} (ht0 : 0 < t) :
    (γ.subpath 0 t) '' Ioo (0 : I) 1 = γ '' Ioo (0 : I) t := by
  have hne : (0 : I) ≠ t := ne_of_lt ht0
  have _ : Injective (γ.subpath 0 t) := (_root_.Path.injective_subpath_iff hγ 0 t).mpr hne
  ext z
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨Icc.convexComb (0 : I) t s, ⟨?_, ?_⟩, rfl⟩
    · change (0 : ℝ) < (1 - (s : ℝ)) * (0 : ℝ) + (s : ℝ) * (t : ℝ)
      have hs0' : (0 : ℝ) < s := hs0
      have ht0' : (0 : ℝ) < t := ht0
      nlinarith
    · change (1 - (s : ℝ)) * (0 : ℝ) + (s : ℝ) * (t : ℝ) < (t : ℝ)
      have hs1' : (s : ℝ) < 1 := hs1
      have ht0' : (0 : ℝ) < t := ht0
      nlinarith
  · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
    have ht0' : (0 : ℝ) < t := ht0
    have hr0' : (0 : ℝ) < r := hr0
    have hr1' : (r : ℝ) < t := hr1
    let s : I :=
      ⟨(r : ℝ) / (t : ℝ), ⟨div_nonneg hr0'.le ht0'.le, (div_le_one ht0').mpr hr1'.le⟩⟩
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · change (0 : ℝ) < (r : ℝ) / (t : ℝ)
      exact div_pos hr0' ht0'
    · change (r : ℝ) / (t : ℝ) < 1
      exact (div_lt_one ht0').mpr hr1'
    · change γ (Icc.convexComb 0 t s) = γ r
      congr 1
      apply Subtype.ext
      change (1 - (r : ℝ) / (t : ℝ)) * 0 + (r : ℝ) / (t : ℝ) * (t : ℝ) = (r : ℝ)
      rw [mul_zero, zero_add, div_mul_cancel₀ _ ht0'.ne']

private lemma image_Ioo_symm_of_inj {x y : ℂ} {γ : _root_.Path x y} (hγ : Injective γ) :
    γ.symm '' Ioo (0 : I) 1 = γ '' Ioo (0 : I) 1 := by
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo ((_root_.Path.injective_symm_iff γ).mpr hγ),
    ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hγ, _root_.Path.symm_range, Set.pair_comm]

private lemma disjoint_opposite_subpaths {u v : ℂ} {γ₁ : _root_.Path u v} {γ₂ : _root_.Path v u}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hrange : Set.range γ₁ = Set.range γ₂)
    {t₁ t₂ : I} (hmeet : γ₁ t₁ = γ₂ t₂) :
    Disjoint (γ₁ '' Ioo (0 : I) t₁) (γ₂ '' Ioo (0 : I) t₂) := by
  refine Set.disjoint_left.mpr fun z ⟨s₁, hs₁, hzs₁⟩ ⟨s₂, hs₂, hzs₂⟩ ↦ ?_
  have hrange' : Set.range γ₁ = Set.range γ₂.symm := by
    rw [_root_.Path.symm_range]; exact hrange
  have hγ₂s : Injective γ₂.symm := (_root_.Path.injective_symm_iff γ₂).mpr hγ₂
  let φ := _root_.Path.arcReparamHomeomorph hγ₁ hγ₂s hrange'
  have hstrict : StrictMono φ := _root_.Path.strictMono_arcReparamHomeomorph _ _ _
  have hcomp : ∀ r : I, γ₂.symm r = γ₁ (φ r) := fun r ↦ by
    have hrep := _root_.Path.reparam_arcReparamHomeomorph hγ₁ hγ₂s hrange'
    exact (congrArg (fun p : _root_.Path u v ↦ p r) hrep).symm
  have hφ_t2 : φ (σ t₂) = t₁ := by
    apply hγ₁
    rw [← hcomp (σ t₂), _root_.Path.symm_apply]
    simp only [Function.comp_apply, unitInterval.symm_symm, ← hmeet]
  have hφ_s2 : φ (σ s₂) = s₁ := by
    apply hγ₁
    rw [← hcomp (σ s₂), _root_.Path.symm_apply]
    simp only [Function.comp_apply, unitInterval.symm_symm, hzs₂, hzs₁]
  have hlt : t₁ < s₁ := by
    rw [← hφ_t2, ← hφ_s2]
    exact hstrict (show σ t₂ < σ s₂ by
      change 1 - (t₂ : ℝ) < 1 - (s₂ : ℝ)
      have : (s₂ : ℝ) < t₂ := hs₂.2
      linarith)
  exact lt_asymm hs₁.2 hlt

/-- Forward planarization theorem: every topological `1`-planar simple drawing `(ν, γ)` of a
finite simple graph `G` yields a combinatorial `OnePlanarEmbedding G` whose crossing set `X`
matches `G.EdgePairCrosses ν γ` and has cardinality `G.crossingCount ν γ`. -/
noncomputable def onePlanarEmbedding_of_isKPlanarDrawing [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (h1 : G.IsKPlanarDrawing 1 ν γ) :
    { E : OnePlanarEmbedding G //
      E.crossings.card = G.crossingCount ν γ ∧
      ∀ χ, χ ∈ E.crossings ↔ G.EdgePairCrosses ν γ χ } := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have h1' := SimpleGraph.isKPlanarDrawing_iff.mp h1
  let X : Finset (Sym2 (Sym2 V)) := Finset.univ.filter fun χ ↦ G.EdgePairCrosses ν γ χ
  have hX_mem : ∀ χ, χ ∈ X ↔ G.EdgePairCrosses ν γ χ := fun χ ↦ by simp [X]
  have hvalid : IsOnePlanarCrossingSet G X := by
    rw [isOnePlanarCrossingSet_iff]
    refine ⟨fun χ hχ ↦ ?_, fun χ₁ hχ₁ χ₂ hχ₂ e he₁ he₂ ↦ ?_⟩
    · have hc : G.EdgePairCrosses ν γ χ := (hX_mem χ).mp hχ
      obtain ⟨u, v, u', v', h, h', rfl, hne, z, hz⟩ := hc
      have hdisj := h1'.1.1.disjoint_of_edgePairCrosses ⟨u, v, u', v', h, h', rfl, hne, z, hz⟩
      exact isCrossingPair_iff.mpr ⟨s(u, v), s(u', v'), rfl, h, h', hdisj⟩
    · obtain ⟨u₁, v₁, u₁', v₁', h₁, h₁', hp₁, hne₁, z₁, hz₁⟩ := (hX_mem χ₁).mp hχ₁
      obtain ⟨u₂, v₂, u₂', v₂', h₂, h₂', hp₂, hne₂, z₂, hz₂⟩ := (hX_mem χ₂).mp hχ₂
      have heG : e ∈ G.edgeSet := by
        rw [hp₁, Sym2.mem_iff] at he₁
        rcases he₁ with rfl | rfl
        · exact h₁
        · exact h₁'
      have hq₁ : (χ₁, z₁) ∈ crossingIncidenceSet' G ν γ :=
        ⟨u₁, v₁, u₁', v₁', h₁, h₁', hp₁, hne₁, hz₁⟩
      have hq₂ : (χ₂, z₂) ∈ crossingIncidenceSet' G ν γ :=
        ⟨u₂, v₂, u₂', v₂', h₂, h₂', hp₂, hne₂, hz₂⟩
      exact congrArg Prod.fst
        (eq_of_mem_crossingIncidenceSet'_of_onePlanar h1 heG hq₁ hq₂ he₁ he₂)
  have hpoint_ex : ∀ χ : { χ // χ ∈ X }, ∃ z : ℂ, (χ.1, z) ∈ crossingIncidenceSet' G ν γ := by
    intro χ
    obtain ⟨u, v, u', v', h, h', hp, hne, z, hz⟩ := (hX_mem χ.1).mp χ.2
    exact ⟨z, u, v, u', v', h, h', hp, hne, hz⟩
  let pt : { χ // χ ∈ X } → ℂ := fun χ ↦ (hpoint_ex χ).choose
  have hpt_mem : ∀ χ : { χ // χ ∈ X }, (χ.1, pt χ) ∈ crossingIncidenceSet' G ν γ :=
    fun χ ↦ (hpoint_ex χ).choose_spec
  have hpt_on_edge : ∀ (χ : { χ // χ ∈ X }) {u v : V} (h : G.Adj u v),
      s(u, v) ∈ χ.1 → pt χ ∈ γ h '' Ioo (0 : I) 1 := by
    intro χ u v h hmem
    obtain ⟨a, b, c, d, hab, hcd, hp, _, hz⟩ := hpt_mem χ
    dsimp only at hp hz
    rw [hp, Sym2.mem_iff] at hmem
    rcases hmem with h1e | h2e
    · rw [h1'.1.1.image_Ioo_eq_of_mk_eq h hab h1e]; exact hz.1
    · rw [h1'.1.1.image_Ioo_eq_of_mk_eq h hcd h2e]; exact hz.2
  have hcard : X.card = G.crossingCount ν γ := by
    rw [SimpleGraph.crossingCount_def]
    let f : { χ // χ ∈ X } → Sym2 (Sym2 V) × ℂ := fun χ ↦ (χ.1, pt χ)
    have hf_inj : Injective f := fun a b hab ↦ Subtype.ext (congrArg Prod.fst hab)
    have hrange : crossingIncidenceSet' G ν γ = Set.range f := by
      ext ⟨p, z⟩
      constructor
      · intro hq
        obtain ⟨u, v, u', v', h, h', hp, hne, hz⟩ := hq
        dsimp only at hp hz
        have hpX : p ∈ X := (hX_mem p).mpr ⟨u, v, u', v', h, h', hp, hne, z, hz⟩
        have hq' := hpt_mem ⟨p, hpX⟩
        have heG : s(u, v) ∈ G.edgeSet := h
        have he_mem : s(u, v) ∈ p := hp ▸ Sym2.mem_mk_left _ _
        have hq₂ : (p, z) ∈ crossingIncidenceSet' G ν γ :=
          ⟨u, v, u', v', h, h', hp, hne, hz⟩
        have heq := eq_of_mem_crossingIncidenceSet'_of_onePlanar h1 heG hq' hq₂ he_mem he_mem
        exact ⟨⟨p, hpX⟩, heq⟩
      · rintro ⟨χ, hfx⟩
        rw [← hfx]
        exact hpt_mem χ
    change X.card = (crossingIncidenceSet' G ν γ).ncard
    rw [hrange, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_coe]
  let ν' : V ⊕ { χ // χ ∈ X } → ℂ := Sum.elim ν pt
  have hν'_inj : Injective ν' := by
    intro a b hab
    cases a with
    | inl u =>
      cases b with
      | inl v => exact congrArg Sum.inl (h1'.1.1.injective_vertex hab)
      | inr χ =>
        dsimp only [ν', Sum.elim_inl, Sum.elim_inr] at hab
        obtain ⟨a, b, _, _, h, _, _, _, hz⟩ := hpt_mem χ
        dsimp only at hz
        exact (h1'.1.1.vertex_notMem_image_Ioo h u (hab ▸ hz.1)).elim
    | inr χ =>
      cases b with
      | inl v =>
        dsimp only [ν', Sum.elim_inl, Sum.elim_inr] at hab
        obtain ⟨a, b, _, _, h, _, _, _, hz⟩ := hpt_mem χ
        dsimp only at hz
        exact (h1'.1.1.vertex_notMem_image_Ioo h v (hab.symm ▸ hz.1)).elim
      | inr χ' =>
        dsimp only [ν', Sum.elim_inr] at hab
        by_contra hne
        have hne1 : χ.1 ≠ χ'.1 := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))
        obtain ⟨a₁, b₁, c₁, d₁, h₁, h₁', hp₁, hne₁, hz₁⟩ := hpt_mem χ
        obtain ⟨a₂, b₂, c₂, d₂, h₂, h₂', hp₂, hne₂, hz₂⟩ := hpt_mem χ'
        dsimp only at hp₁ hz₁ hp₂ hz₂
        have hdisj_e : ∀ e ∈ χ.1, e ∉ χ'.1 := fun e he1 he2 ↦
          hne1 (hvalid.eq_of_mem χ.2 χ'.2 he1 he2)
        have hne13 : s(a₁, b₁) ≠ s(a₂, b₂) := fun heq ↦
          hdisj_e s(a₁, b₁) (hp₁ ▸ Sym2.mem_mk_left _ _) (heq ▸ hp₂ ▸ Sym2.mem_mk_left _ _)
        have hne23 : s(c₁, d₁) ≠ s(a₂, b₂) := fun heq ↦
          hdisj_e s(c₁, d₁) (hp₁ ▸ Sym2.mem_mk_right _ _) (heq ▸ hp₂ ▸ Sym2.mem_mk_left _ _)
        have h3 := h1'.1.2.2 h₁ h₁' h₂ hne₁ hne13 hne23
        have hmem3 : pt χ ∈ (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₁' '' Ioo (0 : I) 1) ∩
            (γ h₂ '' Ioo (0 : I) 1) := ⟨hz₁, hab ▸ hz₂.1⟩
        rw [h3] at hmem3
        exact hmem3
  have half_data : ∀ (u : V) (χ : { χ // χ ∈ X }), (∃ e ∈ χ.1, u ∈ e) →
      ∃ (v : V) (h : G.Adj u v) (t : I), s(u, v) ∈ χ.1 ∧ t ∈ Ioo (0 : I) 1 ∧ γ h t = pt χ := by
    intro u χ ⟨e, heχ, hue⟩
    obtain ⟨e₁, e₂, hp, hG₁, hG₂, _⟩ := isCrossingPair_iff.mp (hvalid.isCrossingPair χ.2)
    have heG : e ∈ G.edgeSet := by
      rw [hp, Sym2.mem_iff] at heχ
      rcases heχ with rfl | rfl <;> assumption
    induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hue with hua | hub
    · subst hua
      obtain ⟨t, ht, htz⟩ := hpt_on_edge χ heG heχ
      exact ⟨b, heG, t, heχ, ht, htz⟩
    · subst hub
      have hua : G.Adj u a := heG.symm
      have heχ' : s(u, a) ∈ χ.1 := Sym2.eq_swap ▸ heχ
      obtain ⟨t, ht, htz⟩ := hpt_on_edge χ hua heχ'
      exact ⟨a, hua, t, heχ', ht, htz⟩
  let halfPath : ∀ (u : V) (χ : { χ // χ ∈ X }) (h : ∃ e ∈ χ.1, u ∈ e),
      _root_.Path (ν u) (pt χ) := fun u χ h ↦
    let hd := half_data u χ h
    let hadj := hd.choose_spec.choose
    let t := hd.choose_spec.choose_spec.choose
    let htz := hd.choose_spec.choose_spec.choose_spec.2.2
    ((γ hadj).subpath 0 t).cast (by simp) htz.symm
  have halfPath_inj : ∀ (u : V) (χ : { χ // χ ∈ X }) (h : ∃ e ∈ χ.1, u ∈ e),
      Injective (halfPath u χ h) := fun u χ h ↦ by
    dsimp only [halfPath]
    rw [_root_.Path.injective_cast_iff, _root_.Path.injective_subpath_iff (h1'.1.1.injective_arc _)]
    exact ne_of_lt (half_data u χ h).choose_spec.choose_spec.choose_spec.2.1.1
  have halfPath_ioo : ∀ (u : V) (χ : { χ // χ ∈ X }) (h : ∃ e ∈ χ.1, u ∈ e),
      let hd := half_data u χ h
      let hadj := hd.choose_spec.choose
      let t := hd.choose_spec.choose_spec.choose
      halfPath u χ h '' Ioo (0 : I) 1 = γ hadj '' Ioo (0 : I) t := fun u χ h ↦ by
    change ((γ _).subpath 0 _) '' Ioo (0 : I) 1 = _
    exact subpath_zero_image_Ioo (γ _) (h1'.1.1.injective_arc _)
      (half_data u χ h).choose_spec.choose_spec.choose_spec.2.1.1
  have halfPath_ioo_sub : ∀ (u : V) (χ : { χ // χ ∈ X }) (h : ∃ e ∈ χ.1, u ∈ e),
      let hd := half_data u χ h
      let hadj := hd.choose_spec.choose
      halfPath u χ h '' Ioo (0 : I) 1 ⊆ γ hadj '' Ioo (0 : I) 1 \ {pt χ} := fun u χ h ↦ by
    dsimp only
    rw [halfPath_ioo u χ h]
    rintro z ⟨s, ⟨hs0, hst⟩, rfl⟩
    have ht := (half_data u χ h).choose_spec.choose_spec.choose_spec.2.1
    have htz := (half_data u χ h).choose_spec.choose_spec.choose_spec.2.2
    refine ⟨⟨s, ⟨hs0, hst.trans ht.2⟩, rfl⟩, fun heq ↦ ?_⟩
    exact (ne_of_lt hst) (h1'.1.1.injective_arc _ (heq.trans htz.symm))
  let γ' : ∀ ⦃a b : V ⊕ { χ // χ ∈ X }⦄,
      (planarization G X).Adj a b → _root_.Path (ν' a) (ν' b) := fun a b h ↦
    match a, b, h with
    | Sum.inl u, Sum.inl v, h => γ h.1
    | Sum.inl u, Sum.inr χ, h => halfPath u χ h
    | Sum.inr χ, Sum.inl u, h => (halfPath u χ h).symm
    | Sum.inr _, Sum.inr _, h => h.elim
  have hplan : (planarization G X).IsTopologicallyPlanar := by
    refine SimpleGraph.IsPlanarDrawing.of_unsymmetrized hν'_inj γ' ?_ ?_ ?_
    · intro a b h
      cases a with
      | inl u =>
        cases b with
        | inl v => exact h1'.1.1.injective_arc h.1
        | inr χ => exact halfPath_inj u χ h
      | inr χ =>
        cases b with
        | inl u => exact (_root_.Path.injective_symm_iff _).mpr (halfPath_inj u χ h)
        | inr _ => exact h.elim
    · intro a b h w hw
      have hnot_pt : ∀ {u v : V} (hadj : G.Adj u v) (χ : { χ // χ ∈ X }),
          pt χ ∈ γ hadj '' Ioo (0 : I) 1 → s(u, v) ∈ χ.1 := by
        intro u v hadj χ hz
        obtain ⟨a, b, c, d, hab, hcd, hp, hne, hzc⟩ := hpt_mem χ
        dsimp only at hp hzc
        by_contra hnot
        have hne1 : s(u, v) ≠ s(a, b) := fun h ↦ hnot (h ▸ hp ▸ Sym2.mem_mk_left _ _)
        have hne2 : s(u, v) ≠ s(c, d) := fun h ↦ hnot (h ▸ hp ▸ Sym2.mem_mk_right _ _)
        have h3 := h1'.1.2.2 hadj hab hcd hne1 hne2 hne
        have hmem3 : pt χ ∈ (γ hadj '' Ioo (0 : I) 1) ∩ (γ hab '' Ioo (0 : I) 1) ∩
            (γ hcd '' Ioo (0 : I) 1) := ⟨⟨hz, hzc.1⟩, hzc.2⟩
        rw [h3] at hmem3
        exact hmem3
      cases a with
      | inl u =>
        cases b with
        | inl v =>
          cases w with
          | inl x => exact h1'.1.1.vertex_notMem_image_Ioo h.1 x hw
          | inr χ => exact h.2 χ.1 χ.2 (hnot_pt h.1 χ hw)
        | inr χ =>
          have hsub := halfPath_ioo_sub u χ h hw
          cases w with
          | inl x => exact h1'.1.1.vertex_notMem_image_Ioo _ x hsub.1
          | inr χ' =>
            have hmem1 := (half_data u χ h).choose_spec.choose_spec.choose_spec.1
            have hmem2 := hnot_pt (half_data u χ h).choose_spec.choose χ' hsub.1
            have heq : χ' = χ := Subtype.ext (hvalid.eq_of_mem χ'.2 χ.2 hmem2 hmem1)
            subst heq
            exact hsub.2 rfl
      | inr χ =>
        cases b with
        | inl u =>
          have h' : ∃ e ∈ χ.1, u ∈ e := h
          have hw' : ν' w ∈ halfPath u χ h' '' Ioo (0 : I) 1 := by
            have hw0 : ν' w ∈ (halfPath u χ h').symm '' Ioo (0 : I) 1 := hw
            rwa [image_Ioo_symm_of_inj (halfPath_inj u χ h')] at hw0
          have hsub := halfPath_ioo_sub u χ h' hw'
          cases w with
          | inl x => exact h1'.1.1.vertex_notMem_image_Ioo _ x hsub.1
          | inr χ' =>
            have hmem1 := (half_data u χ h').choose_spec.choose_spec.choose_spec.1
            have hmem2 := hnot_pt (half_data u χ h').choose_spec.choose χ' hsub.1
            have heq : χ' = χ := Subtype.ext (hvalid.eq_of_mem χ'.2 χ.2 hmem2 hmem1)
            subst heq
            exact hsub.2 rfl
        | inr _ => exact h.elim
    · intro a₁ b₁ a₂ b₂ h₁ h₂ hne
      have hdisj_uncrossed_edge : ∀ {u₁ v₁ u₂ v₂ : V} (e₁ : G.Adj u₁ v₁) (e₂ : G.Adj u₂ v₂),
          (∀ χ ∈ X, s(u₁, v₁) ∉ χ) → s(u₁, v₁) ≠ s(u₂, v₂) →
          Disjoint (γ e₁ '' Ioo (0 : I) 1) (γ e₂ '' Ioo (0 : I) 1) := by
        intro u₁ v₁ u₂ v₂ e₁ e₂ hunc hne'
        refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
        have hmemX : s(s(u₁, v₁), s(u₂, v₂)) ∈ X :=
          (hX_mem _).mpr ⟨u₁, v₁, u₂, v₂, e₁, e₂, rfl, hne', z, hz₁, hz₂⟩
        exact hunc _ hmemX (Sym2.mem_mk_left _ _)
      have hdisj_halves : ∀ (u₁ : V) (χ₁ : { χ // χ ∈ X }) (ha₁ : ∃ e ∈ χ₁.1, u₁ ∈ e)
          (u₂ : V) (χ₂ : { χ // χ ∈ X }) (ha₂ : ∃ e ∈ χ₂.1, u₂ ∈ e),
          (u₁, χ₁) ≠ (u₂, χ₂) →
          Disjoint (halfPath u₁ χ₁ ha₁ '' Ioo (0 : I) 1)
            (halfPath u₂ χ₂ ha₂ '' Ioo (0 : I) 1) := by
        intro u₁ χ₁ ha₁ u₂ χ₂ ha₂ hne_pair
        refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
        have hs₁ := halfPath_ioo_sub u₁ χ₁ ha₁ hz₁
        have hs₂ := halfPath_ioo_sub u₂ χ₂ ha₂ hz₂
        set v₁ := (half_data u₁ χ₁ ha₁).choose
        set e₁ := (half_data u₁ χ₁ ha₁).choose_spec.choose
        set t₁ := (half_data u₁ χ₁ ha₁).choose_spec.choose_spec.choose
        set he₁χ := (half_data u₁ χ₁ ha₁).choose_spec.choose_spec.choose_spec.1
        set htz₁ := (half_data u₁ χ₁ ha₁).choose_spec.choose_spec.choose_spec.2.2
        set v₂ := (half_data u₂ χ₂ ha₂).choose
        set e₂ := (half_data u₂ χ₂ ha₂).choose_spec.choose
        set t₂ := (half_data u₂ χ₂ ha₂).choose_spec.choose_spec.choose
        set he₂χ := (half_data u₂ χ₂ ha₂).choose_spec.choose_spec.choose_spec.1
        set htz₂ := (half_data u₂ χ₂ ha₂).choose_spec.choose_spec.choose_spec.2.2
        by_cases hsame_e : s(u₁, v₁) = s(u₂, v₂)
        · have hχeq : χ₁ = χ₂ :=
            Subtype.ext (hvalid.eq_of_mem χ₁.2 χ₂.2 he₁χ (hsame_e ▸ he₂χ))
          subst hχeq
          have hu_ne : u₁ ≠ u₂ := fun h ↦ hne_pair (Prod.ext h rfl)
          rcases Sym2.eq_iff.mp hsame_e with ⟨h1u, _⟩ | ⟨h12, h21⟩
          · exact hu_ne h1u
          · rw [halfPath_ioo u₁ χ₁ ha₁] at hz₁
            rw [halfPath_ioo u₂ χ₁ ha₂] at hz₂
            have hdisj_opp : ∀ {a b c d : V} (ea : G.Adj a b) (eb : G.Adj c d)
                {ta tb : I}, a = d → b = c → γ ea ta = γ eb tb →
                Disjoint (γ ea '' Ioo (0 : I) ta) (γ eb '' Ioo (0 : I) tb) := by
              rintro a b _ _ ea eb ta tb rfl rfl hmeet
              exact disjoint_opposite_subpaths (h1'.1.1.injective_arc ea)
                (h1'.1.1.injective_arc eb) (h1'.1.1.range_symm eb) hmeet
            exact Set.disjoint_left.mp (hdisj_opp e₁ e₂ h12 h21 (htz₁.trans htz₂.symm)) hz₁ hz₂
        · have hq : (s(s(u₁, v₁), s(u₂, v₂)), z) ∈ crossingIncidenceSet' G ν γ :=
            ⟨u₁, v₁, u₂, v₂, e₁, e₂, rfl, hsame_e, hs₁.1, hs₂.1⟩
          have hq₁ := hpt_mem χ₁
          have heq := eq_of_mem_crossingIncidenceSet'_of_onePlanar h1 e₁ hq hq₁
            (Sym2.mem_mk_left _ _) he₁χ
          exact hs₁.2 (congrArg Prod.snd heq)
      have hsym_half : ∀ (u : V) (χ : { χ // χ ∈ X }) (ha : ∃ e ∈ χ.1, u ∈ e),
          (halfPath u χ ha).symm '' Ioo (0 : I) 1 = halfPath u χ ha '' Ioo (0 : I) 1 :=
        fun u χ ha ↦ image_Ioo_symm_of_inj (halfPath_inj u χ ha)
      rcases a₁ with u₁ | χ₁ <;> rcases b₁ with v₁ | χ₁' <;>
        rcases a₂ with u₂ | χ₂ <;> rcases b₂ with v₂ | χ₂'
      · exact hdisj_uncrossed_edge h₁.1 h₂.1 h₁.2 fun heq ↦ hne (by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap)
      · have h₁' : G.Adj u₁ v₁ ∧ ∀ χ ∈ X, s(u₁, v₁) ∉ χ := h₁
        have h₂' : ∃ e ∈ χ₂'.1, u₂ ∈ e := h₂
        change Disjoint (γ h₁'.1 '' Ioo (0 : I) 1) (halfPath u₂ χ₂' h₂' '' Ioo (0 : I) 1)
        exact (hdisj_uncrossed_edge h₁'.1 _ h₁'.2 fun heq ↦
          h₁'.2 χ₂'.1 χ₂'.2
            (heq.symm ▸ (half_data _ _ h₂').choose_spec.choose_spec.choose_spec.1)).mono_right
          ((halfPath_ioo_sub _ _ h₂').trans Set.sdiff_subset)
      · have h₁' : G.Adj u₁ v₁ ∧ ∀ χ ∈ X, s(u₁, v₁) ∉ χ := h₁
        have h₂' : ∃ e ∈ χ₂.1, v₂ ∈ e := h₂
        change Disjoint (γ h₁'.1 '' Ioo (0 : I) 1) ((halfPath v₂ χ₂ h₂').symm '' Ioo (0 : I) 1)
        rw [hsym_half v₂ χ₂ h₂']
        exact (hdisj_uncrossed_edge h₁'.1 _ h₁'.2 fun heq ↦
          h₁'.2 χ₂.1 χ₂.2
            (heq.symm ▸ (half_data _ _ h₂').choose_spec.choose_spec.choose_spec.1)).mono_right
          ((halfPath_ioo_sub _ _ h₂').trans Set.sdiff_subset)
      · exact h₂.elim
      · have h₁' : ∃ e ∈ χ₁'.1, u₁ ∈ e := h₁
        have h₂' : G.Adj u₂ v₂ ∧ ∀ χ ∈ X, s(u₂, v₂) ∉ χ := h₂
        change Disjoint (halfPath u₁ χ₁' h₁' '' Ioo (0 : I) 1) (γ h₂'.1 '' Ioo (0 : I) 1)
        exact ((hdisj_uncrossed_edge h₂'.1 _ h₂'.2 fun heq ↦
          h₂'.2 χ₁'.1 χ₁'.2
            (heq.symm ▸ (half_data _ _ h₁').choose_spec.choose_spec.choose_spec.1)).mono_right
          ((halfPath_ioo_sub _ _ h₁').trans Set.sdiff_subset)).symm
      · have h₁' : ∃ e ∈ χ₁'.1, u₁ ∈ e := h₁
        have h₂' : ∃ e ∈ χ₂'.1, u₂ ∈ e := h₂
        change Disjoint (halfPath u₁ χ₁' h₁' '' Ioo (0 : I) 1)
          (halfPath u₂ χ₂' h₂' '' Ioo (0 : I) 1)
        exact hdisj_halves _ _ h₁' _ _ h₂' fun heq ↦ hne (by cases heq; rfl)
      · have h₁' : ∃ e ∈ χ₁'.1, u₁ ∈ e := h₁
        have h₂' : ∃ e ∈ χ₂.1, v₂ ∈ e := h₂
        change Disjoint (halfPath u₁ χ₁' h₁' '' Ioo (0 : I) 1)
          ((halfPath v₂ χ₂ h₂').symm '' Ioo (0 : I) 1)
        rw [hsym_half v₂ χ₂ h₂']
        exact hdisj_halves _ _ h₁' _ _ h₂' fun heq ↦ hne (by cases heq; exact Sym2.eq_swap)
      · exact h₂.elim
      · have h₁' : ∃ e ∈ χ₁.1, v₁ ∈ e := h₁
        have h₂' : G.Adj u₂ v₂ ∧ ∀ χ ∈ X, s(u₂, v₂) ∉ χ := h₂
        change Disjoint ((halfPath v₁ χ₁ h₁').symm '' Ioo (0 : I) 1) (γ h₂'.1 '' Ioo (0 : I) 1)
        rw [hsym_half v₁ χ₁ h₁']
        exact ((hdisj_uncrossed_edge h₂'.1 _ h₂'.2 fun heq ↦
          h₂'.2 χ₁.1 χ₁.2
            (heq.symm ▸ (half_data _ _ h₁').choose_spec.choose_spec.choose_spec.1)).mono_right
          ((halfPath_ioo_sub _ _ h₁').trans Set.sdiff_subset)).symm
      · have h₁' : ∃ e ∈ χ₁.1, v₁ ∈ e := h₁
        have h₂' : ∃ e ∈ χ₂'.1, u₂ ∈ e := h₂
        change Disjoint ((halfPath v₁ χ₁ h₁').symm '' Ioo (0 : I) 1)
          (halfPath u₂ χ₂' h₂' '' Ioo (0 : I) 1)
        rw [hsym_half v₁ χ₁ h₁']
        exact hdisj_halves _ _ h₁' _ _ h₂' fun heq ↦ hne (by cases heq; exact Sym2.eq_swap)
      · have h₁' : ∃ e ∈ χ₁.1, v₁ ∈ e := h₁
        have h₂' : ∃ e ∈ χ₂.1, v₂ ∈ e := h₂
        change Disjoint ((halfPath v₁ χ₁ h₁').symm '' Ioo (0 : I) 1)
          ((halfPath v₂ χ₂ h₂').symm '' Ioo (0 : I) 1)
        rw [hsym_half v₁ χ₁ h₁', hsym_half v₂ χ₂ h₂']
        exact hdisj_halves _ _ h₁' _ _ h₂' fun heq ↦ hne (by cases heq; rfl)
      · exact h₂.elim
      · exact h₁.elim
      · exact h₁.elim
      · exact h₁.elim
      · exact h₁.elim
  exact ⟨⟨X, hvalid, hplan⟩, hcard, hX_mem⟩

/-- Backward planarization theorem: every combinatorial `OnePlanarEmbedding G` induces a genuine
topological `1`-planar simple drawing `(ν, γ)` of `G` in `ℂ` whose crossing set is `E.crossings`
and whose crossing count equals `E.crossings.card`. -/
theorem exists_isKPlanarDrawing_of_onePlanarEmbedding [Finite V] {G : SimpleGraph V}
    (E : OnePlanarEmbedding G) :
    ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      G.IsKPlanarDrawing 1 ν γ ∧
      G.crossingCount ν γ = E.crossings.card ∧
      ∀ χ, G.EdgePairCrosses ν γ χ ↔ χ ∈ E.crossings := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨ν₀, γ₀, hP⟩ := SimpleGraph.isTopologicallyPlanar_iff.mp E.planar_planarization
  let P := planarization G E.crossings
  let ν : V → ℂ := fun u ↦ ν₀ (Sum.inl u)
  have hν_inj : Injective ν := hP.injective_vertex.comp Sum.inl_injective
  have hadj_uncrossed : ∀ {u v : V}, G.Adj u v → (∀ χ ∈ E.crossings, s(u, v) ∉ χ) →
      P.Adj (Sum.inl u) (Sum.inl v) := fun h hnot ↦ ⟨h, hnot⟩
  have hadj_half : ∀ {u v : V} {χ : { χ // χ ∈ E.crossings }}, s(u, v) ∈ χ.1 →
      P.Adj (Sum.inl u) (Sum.inr χ) := fun hmem ↦ ⟨s(_, _), hmem, Sym2.mem_mk_left _ _⟩
  let γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v) := fun u v h ↦
    if hx : ∃ χ ∈ E.crossings, s(u, v) ∈ χ then
      let χ : { χ // χ ∈ E.crossings } := ⟨hx.choose, hx.choose_spec.1⟩
      (γ₀ (hadj_half (χ := χ) hx.choose_spec.2)).trans
        (γ₀ (hadj_half (u := v) (v := u) (χ := χ)
          (Sym2.eq_swap (a := v) (b := u) ▸ hx.choose_spec.2)).symm)
    else
      γ₀ (hadj_uncrossed h (by push Not at hx; exact hx))
  have hγ_ioo_crossed : ∀ {u v : V} (h : G.Adj u v) (χ : { χ // χ ∈ E.crossings })
      (hmem : s(u, v) ∈ χ.1),
      γ h '' Ioo (0 : I) 1 =
        γ₀ (hadj_half (χ := χ) hmem) '' Ioo (0 : I) 1 ∪ {ν₀ (Sum.inr χ)} ∪
          γ₀ (hadj_half (u := v) (v := u) (χ := χ)
            (Sym2.eq_swap (a := v) (b := u) ▸ hmem)).symm '' Ioo (0 : I) 1 := by
    intro u v h χ hmem
    have hx : ∃ χ' ∈ E.crossings, s(u, v) ∈ χ' := ⟨χ.1, χ.2, hmem⟩
    have hχeq : (⟨hx.choose, hx.choose_spec.1⟩ : { χ // χ ∈ E.crossings }) = χ :=
      Subtype.ext (E.valid.eq_of_mem hx.choose_spec.1 χ.2 hx.choose_spec.2 hmem)
    dsimp only [γ]
    simp only [hx, ↓reduceDIte]
    have hne : (Sum.inl u : V ⊕ { χ // χ ∈ E.crossings }) ≠ Sum.inl v :=
      fun heq ↦ h.ne (Sum.inl.inj heq)
    have himg := hP.image_Ioo_trans_of_ne (hadj_half (χ := ⟨hx.choose, hx.choose_spec.1⟩)
      hx.choose_spec.2)
      (hadj_half (u := v) (v := u) (χ := ⟨hx.choose, hx.choose_spec.1⟩)
        (Eq.mp (congrArg (· ∈ hx.choose) (Sym2.eq_swap (a := u) (b := v))) hx.choose_spec.2)).symm
        hne
    rw [himg]
    have hcongr : ∀ (a b : { χ // χ ∈ E.crossings }) (ha : s(u, v) ∈ a.1) (hb : s(u, v) ∈ b.1),
        a = b →
        γ₀ (hadj_half (χ := a) ha) '' Ioo (0 : I) 1 ∪ {ν₀ (Sum.inr a)} ∪
          γ₀ (hadj_half (u := v) (v := u) (χ := a)
            (Sym2.eq_swap (a := v) (b := u) ▸ ha)).symm '' Ioo (0 : I) 1 =
        γ₀ (hadj_half (χ := b) hb) '' Ioo (0 : I) 1 ∪ {ν₀ (Sum.inr b)} ∪
          γ₀ (hadj_half (u := v) (v := u) (χ := b)
            (Sym2.eq_swap (a := v) (b := u) ▸ hb)).symm '' Ioo (0 : I) 1 := by
      rintro a _ ha hb rfl; rfl
    exact hcongr _ χ hx.choose_spec.2 hmem hχeq
  have hγ_ioo_uncrossed : ∀ {u v : V} (h : G.Adj u v) (hnot : ∀ χ ∈ E.crossings, s(u, v) ∉ χ),
      γ h '' Ioo (0 : I) 1 = γ₀ (hadj_uncrossed h hnot) '' Ioo (0 : I) 1 := by
    intro u v h hnot
    have hx : ¬ ∃ χ ∈ E.crossings, s(u, v) ∈ χ := by push Not; exact hnot
    dsimp only [γ]
    simp only [hx, ↓reduceDIte]
  have hγ_inj : ∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h) := by
    intro u v h
    by_cases hx : ∃ χ ∈ E.crossings, s(u, v) ∈ χ
    · dsimp only [γ]; simp only [hx, ↓reduceDIte]
      exact hP.injective_trans_of_ne _ _ (fun heq ↦ h.ne (Sum.inl.inj heq))
    · dsimp only [γ]; simp only [hx, ↓reduceDIte]
      exact hP.injective_arc _
  have hγ_symm : ∀ ⦃u v : V⦄ (h : G.Adj u v), Set.range (γ h.symm) = Set.range (γ h) := by
    intro u v h
    by_cases hx : ∃ χ ∈ E.crossings, s(u, v) ∈ χ
    · obtain ⟨χ, hχ, hmem⟩ := hx
      have hx' : ∃ χ' ∈ E.crossings, s(v, u) ∈ χ' :=
        ⟨χ, hχ, Sym2.eq_swap (a := v) (b := u) ▸ hmem⟩
      have hx₀ : ∃ χ' ∈ E.crossings, s(u, v) ∈ χ' := ⟨χ, hχ, hmem⟩
      dsimp only [γ]; simp only [hx', hx₀, ↓reduceDIte]
      have hχeq : (⟨hx'.choose, hx'.choose_spec.1⟩ : { χ // χ ∈ E.crossings }) =
          ⟨hx₀.choose, hx₀.choose_spec.1⟩ :=
        Subtype.ext (E.valid.eq_of_mem hx'.choose_spec.1 hx₀.choose_spec.1
          (Eq.mp (congrArg (· ∈ hx'.choose) (Sym2.eq_swap (a := v) (b := u))) hx'.choose_spec.2)
          hx₀.choose_spec.2)
      rw [_root_.Path.trans_range, _root_.Path.trans_range]
      have hrange_eq : ∀ (a b : { χ // χ ∈ E.crossings }) (ha : s(v, u) ∈ a.1) (hb : s(u, v) ∈ b.1),
          a = b →
          Set.range (γ₀ (hadj_half (χ := a) ha)) ∪
            Set.range (γ₀ (hadj_half (u := u) (v := v) (χ := a)
              (Sym2.eq_swap (a := u) (b := v) ▸ ha)).symm) =
          Set.range (γ₀ (hadj_half (χ := b) hb)) ∪
            Set.range (γ₀ (hadj_half (u := v) (v := u) (χ := b)
              (Sym2.eq_swap (a := v) (b := u) ▸ hb)).symm) := by
        rintro a _ ha hb rfl
        rw [hP.range_symm (hadj_half (u := u) (v := v) (χ := a)
              (Sym2.eq_swap (a := u) (b := v) ▸ ha)),
            hP.range_symm (hadj_half (u := v) (v := u) (χ := a)
              (Sym2.eq_swap (a := v) (b := u) ▸ hb)),
            Set.union_comm]
      exact hrange_eq _ _ hx'.choose_spec.2 hx₀.choose_spec.2 hχeq
    · have hx' : ¬ ∃ χ ∈ E.crossings, s(v, u) ∈ χ := by
        intro ⟨χ, hχ, hmem⟩; exact hx ⟨χ, hχ, Sym2.eq_swap ▸ hmem⟩
      dsimp only [γ]; simp only [hx', hx, ↓reduceDIte]
      exact hP.range_symm _
  have hγ_avoid : ∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : I) 1 := by
    intro u v h w hw
    by_cases hx : ∃ χ ∈ E.crossings, s(u, v) ∈ χ
    · obtain ⟨χ, hχ, hmem⟩ := hx
      rw [hγ_ioo_crossed h ⟨χ, hχ⟩ hmem] at hw
      rcases hw with (h1 | h2) | h3
      · exact hP.vertex_notMem_image_Ioo _ (Sum.inl w) h1
      · exact Sum.inl_ne_inr (hP.injective_vertex h2)
      · exact hP.vertex_notMem_image_Ioo _ (Sum.inl w) h3
    · push Not at hx
      rw [hγ_ioo_uncrossed h hx] at hw
      exact hP.vertex_notMem_image_Ioo _ (Sum.inl w) hw
  have h_inter : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) →
      (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1) =
        if hχ : s(s(u₁, v₁), s(u₂, v₂)) ∈ E.crossings then
          {ν₀ (Sum.inr ⟨s(s(u₁, v₁), s(u₂, v₂)), hχ⟩)}
        else ∅ := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    have hsub_disj : ∀ {a₁ b₁ a₂ b₂ : V ⊕ { χ // χ ∈ E.crossings }}
        (e₁ : P.Adj a₁ b₁) (e₂ : P.Adj a₂ b₂), s(a₁, b₁) ≠ s(a₂, b₂) →
        Disjoint (γ₀ e₁ '' Ioo (0 : I) 1) (γ₀ e₂ '' Ioo (0 : I) 1) :=
      fun e₁ e₂ hne' ↦ hP.disjoint_image_Ioo e₁ e₂ hne'
    by_cases hx₁ : ∃ χ₁ ∈ E.crossings, s(u₁, v₁) ∈ χ₁
    · obtain ⟨χ₁, hχ₁, hm₁⟩ := hx₁
      by_cases hx₂ : ∃ χ₂ ∈ E.crossings, s(u₂, v₂) ∈ χ₂
      · obtain ⟨χ₂, hχ₂, hm₂⟩ := hx₂
        rw [hγ_ioo_crossed h₁ ⟨χ₁, hχ₁⟩ hm₁, hγ_ioo_crossed h₂ ⟨χ₂, hχ₂⟩ hm₂]
        by_cases hsame : χ₁ = χ₂
        · subst hsame
          have hpair : χ₁ = s(s(u₁, v₁), s(u₂, v₂)) := by
            obtain ⟨e₁, e₂, rfl, _, _, _⟩ := isCrossingPair_iff.mp (E.valid.isCrossingPair hχ₁)
            rw [Sym2.mem_iff] at hm₁ hm₂
            rcases hm₁ with h1e | h1e <;> rcases hm₂ with h2e | h2e
            · exact (hne (h1e.trans h2e.symm)).elim
            · rw [h1e, h2e]
            · rw [h1e, h2e, Sym2.eq_swap]
            · exact (hne (h1e.trans h2e.symm)).elim
          have hpair_mem : s(s(u₁, v₁), s(u₂, v₂)) ∈ E.crossings := hpair ▸ hχ₁
          simp only [hpair_mem, ↓reduceDIte]
          have hdisj_ends : ∀ w : V, ¬ (w ∈ s(u₁, v₁) ∧ w ∈ s(u₂, v₂)) := by
            obtain ⟨e₁, e₂, heq, _, _, hdisj⟩ :=
              isCrossingPair_iff.mp (E.valid.isCrossingPair hχ₁)
            rw [hpair] at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hdisj
            · intro w ⟨h1w, h2w⟩; exact hdisj w ⟨h2w, h1w⟩
          have hu1u2 : u₁ ≠ u₂ := fun h ↦
            hdisj_ends u₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
          have hu1v2 : u₁ ≠ v₂ := fun h ↦
            hdisj_ends u₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_right _ _⟩
          have hv1u2 : v₁ ≠ u₂ := fun h ↦
            hdisj_ends v₁ ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩
          have hv1v2 : v₁ ≠ v₂ := fun h ↦
            hdisj_ends v₁ ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩
          ext z
          simp only [mem_inter_iff, mem_union, mem_singleton_iff]
          constructor
          · rintro ⟨(hA | rfl) | hB, (hC | hD) | hE⟩
            · exact (Set.disjoint_left.mp (hsub_disj _ _ (by simp [hu1u2])) hA hC).elim
            · exact (hP.vertex_notMem_image_Ioo _ _ (hD ▸ hA)).elim
            · exact (Set.disjoint_left.mp (hsub_disj _ _ (by simp [hu1v2])) hA hE).elim
            · exact (hP.vertex_notMem_image_Ioo _ _ hC).elim
            · congr 1; congr 1; exact Subtype.ext hpair
            · exact (hP.vertex_notMem_image_Ioo _ _ hE).elim
            · exact (Set.disjoint_left.mp (hsub_disj _ _ (by simp [hv1u2])) hB hC).elim
            · exact (hP.vertex_notMem_image_Ioo _ _ (hD ▸ hB)).elim
            · exact (Set.disjoint_left.mp (hsub_disj _ _ (by simp [hv1v2])) hB hE).elim
          · rintro rfl
            have heq_sub : (⟨χ₁, hχ₁⟩ : { χ // χ ∈ E.crossings }) =
                ⟨s(s(u₁, v₁), s(u₂, v₂)), hpair_mem⟩ := Subtype.ext hpair
            have hpt_eq : ν₀ (Sum.inr ⟨s(s(u₁, v₁), s(u₂, v₂)), hpair_mem⟩) =
                ν₀ (Sum.inr ⟨χ₁, hχ₁⟩) := congrArg (fun c ↦ ν₀ (Sum.inr c)) heq_sub.symm
            exact ⟨Or.inl (Or.inr hpt_eq), Or.inl (Or.inr hpt_eq)⟩
        · have hnot_mem : s(s(u₁, v₁), s(u₂, v₂)) ∉ E.crossings := fun hm ↦ by
            have h1eq := E.valid.eq_of_mem hm hχ₁ (Sym2.mem_mk_left _ _) hm₁
            have h2eq := E.valid.eq_of_mem hm hχ₂ (Sym2.mem_mk_right _ _) hm₂
            exact hsame (h1eq.symm.trans h2eq)
          simp only [hnot_mem, ↓reduceDIte]
          have hsub_ne : (⟨χ₁, hχ₁⟩ : { χ // χ ∈ E.crossings }) ≠ ⟨χ₂, hχ₂⟩ :=
            fun h ↦ hsame (congrArg Subtype.val h)
          ext z
          simp only [mem_inter_iff, mem_union, mem_singleton_iff, mem_empty_iff_false, iff_false]
          rintro ⟨(hA | rfl) | hB, (hC | hD) | hE⟩
          · exact Set.disjoint_left.mp (hsub_disj _ _ (by simp [hsub_ne])) hA hC
          · exact hP.vertex_notMem_image_Ioo _ _ (hD ▸ hA)
          · exact Set.disjoint_left.mp (hsub_disj _ _ (by simp [hsub_ne])) hA hE
          · exact hP.vertex_notMem_image_Ioo _ _ hC
          · exact hsub_ne (Sum.inr.inj (hP.injective_vertex hD))
          · exact hP.vertex_notMem_image_Ioo _ _ hE
          · exact Set.disjoint_left.mp (hsub_disj _ _ (by simp [hsub_ne])) hB hC
          · exact hP.vertex_notMem_image_Ioo _ _ (hD ▸ hB)
          · exact Set.disjoint_left.mp (hsub_disj _ _ (by simp [hsub_ne])) hB hE
      · push Not at hx₂
        have hnot_mem : s(s(u₁, v₁), s(u₂, v₂)) ∉ E.crossings := fun hm ↦
          hx₂ _ hm (Sym2.mem_mk_right _ _)
        simp only [hnot_mem, ↓reduceDIte]
        rw [hγ_ioo_crossed h₁ ⟨χ₁, hχ₁⟩ hm₁, hγ_ioo_uncrossed h₂ hx₂]
        ext z
        simp only [mem_inter_iff, mem_union, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨(hA | rfl) | hB, hC⟩
        · exact Set.disjoint_left.mp (hsub_disj _ _ (by simp)) hA hC
        · exact hP.vertex_notMem_image_Ioo _ _ hC
        · exact Set.disjoint_left.mp (hsub_disj _ _ (by simp)) hB hC
    · push Not at hx₁
      have hnot_mem : s(s(u₁, v₁), s(u₂, v₂)) ∉ E.crossings := fun hm ↦
        hx₁ _ hm (Sym2.mem_mk_left _ _)
      simp only [hnot_mem, ↓reduceDIte]
      rw [hγ_ioo_uncrossed h₁ hx₁]
      by_cases hx₂ : ∃ χ₂ ∈ E.crossings, s(u₂, v₂) ∈ χ₂
      · obtain ⟨χ₂, hχ₂, hm₂⟩ := hx₂
        rw [hγ_ioo_crossed h₂ ⟨χ₂, hχ₂⟩ hm₂]
        ext z
        simp only [mem_inter_iff, mem_union, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨hA, (hC | rfl) | hE⟩
        · exact Set.disjoint_left.mp (hsub_disj _ _ (by simp)) hA hC
        · exact hP.vertex_notMem_image_Ioo _ _ hA
        · exact Set.disjoint_left.mp (hsub_disj _ _ (by simp)) hA hE
      · push Not at hx₂
        rw [hγ_ioo_uncrossed h₂ hx₂]
        exact Set.disjoint_iff_inter_eq_empty.mp (hsub_disj _ _ fun heq ↦ hne (by
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Sum.inl.inj h1, Sum.inl.inj h2]
          · rw [Sum.inl.inj h1, Sum.inl.inj h2, Sym2.eq_swap]))
  have hgood : G.IsGoodDrawing ν γ := by
    refine ⟨hν_inj, hγ_inj, hγ_symm, hγ_avoid, fun u₁ v₁ u₂ v₂ h₁ h₂ hne ⟨w, hw₁, hw₂⟩ ↦ ?_⟩
    rw [Set.disjoint_iff_inter_eq_empty, h_inter h₁ h₂ hne]
    split_ifs with hχ
    · obtain ⟨e₁, e₂, heq, _, _, hdisj⟩ := isCrossingPair_iff.mp (E.valid.isCrossingPair hχ)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hdisj w ⟨hw₁, hw₂⟩).elim
      · exact (hdisj w ⟨hw₂, hw₁⟩).elim
    · rfl
  have hsimple : G.IsSimpleDrawing ν γ := by
    refine ⟨hgood, fun u₁ v₁ u₂ v₂ h₁ h₂ hne ↦ ?_,
      fun u₁ v₁ u₂ v₂ u₃ v₃ h₁ h₂ h₃ h12 h13 h23 ↦ ?_⟩
    · rw [h_inter h₁ h₂ hne]
      split_ifs
      · exact Set.finite_singleton _
      · exact Set.finite_empty
    · rw [h_inter h₁ h₂ h12]
      split_ifs with hχ
      · ext z
        simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨rfl, hz₃⟩
        have h13_mem : ν₀ (Sum.inr ⟨s(s(u₁, v₁), s(u₂, v₂)), hχ⟩) ∈
            (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₃ '' Ioo (0 : I) 1) := by
          refine ⟨?_, hz₃⟩
          rw [hγ_ioo_crossed h₁ ⟨s(s(u₁, v₁), s(u₂, v₂)), hχ⟩ (Sym2.mem_mk_left _ _)]
          exact Or.inl (Or.inr rfl)
        rw [h_inter h₁ h₃ h13] at h13_mem
        split_ifs at h13_mem with hχ'
        · have heq := E.valid.eq_of_mem hχ hχ' (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
          rcases Sym2.eq_iff.mp heq with ⟨_, h23'⟩ | ⟨h13', _⟩
          · exact h23 h23'
          · exact h13 h13'
        · exact h13_mem
      · exact Set.empty_inter _
  have hcross_iff : ∀ χ, G.EdgePairCrosses ν γ χ ↔ χ ∈ E.crossings := by
    intro χ
    constructor
    · rintro ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, z, hz⟩
      rw [h_inter h₁ h₂ hne] at hz
      split_ifs at hz with hχ
      · exact hχ
      · exact hz.elim
    · intro hχ
      obtain ⟨e₁, e₂, rfl, he₁, he₂, hdisj⟩ := isCrossingPair_iff.mp (E.valid.isCrossingPair hχ)
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      have hne : s(u₁, v₁) ≠ s(u₂, v₂) := fun heq ↦
        hdisj u₁ ⟨Sym2.mem_mk_left _ _, heq ▸ Sym2.mem_mk_left _ _⟩
      refine ⟨u₁, v₁, u₂, v₂, he₁, he₂, rfl, hne,
        ν₀ (Sum.inr ⟨s(s(u₁, v₁), s(u₂, v₂)), hχ⟩), ?_⟩
      rw [h_inter he₁ he₂ hne]
      simp only [hχ, ↓reduceDIte]
      rfl
  have hinc_eq : crossingIncidenceSet' G ν γ =
      Set.range (fun χ : { χ // χ ∈ E.crossings } ↦ (χ.1, ν₀ (Sum.inr χ))) := by
    ext ⟨p, z⟩
    constructor
    · rintro ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hz⟩
      rw [h_inter h₁ h₂ hne] at hz
      split_ifs at hz with hχ
      · exact ⟨⟨s(s(u₁, v₁), s(u₂, v₂)), hχ⟩, Prod.ext rfl hz.symm⟩
      · exact hz.elim
    · rintro ⟨χ, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      obtain ⟨e₁, e₂, heq, he₁, he₂, hdisj⟩ := isCrossingPair_iff.mp (E.valid.isCrossingPair χ.2)
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      have hne : s(u₁, v₁) ≠ s(u₂, v₂) := fun h ↦
        hdisj u₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
      have hχ' : s(s(u₁, v₁), s(u₂, v₂)) ∈ E.crossings := heq ▸ χ.2
      refine ⟨u₁, v₁, u₂, v₂, he₁, he₂, heq, hne, ?_⟩
      rw [h_inter he₁ he₂ hne]
      simp only [hχ', ↓reduceDIte]
      exact Set.mem_singleton_iff.mpr (congrArg (fun c ↦ ν₀ (Sum.inr c)) (Subtype.ext heq))
  have hcount : G.crossingCount ν γ = E.crossings.card := by
    change (crossingIncidenceSet' G ν γ).ncard = E.crossings.card
    rw [hinc_eq, Set.ncard_range_of_injective (fun a b h ↦ Subtype.ext (congrArg Prod.fst h)),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  have h1 : G.IsKPlanarDrawing 1 ν γ := by
    rw [SimpleGraph.isKPlanarDrawing_iff]
    refine ⟨hsimple, fun e _ ↦ ?_⟩
    rw [SimpleGraph.edgeCrossingCount_def]
    change { q : Sym2 (Sym2 V) × ℂ | q ∈ crossingIncidenceSet' G ν γ ∧ e ∈ q.1 }.ncard ≤ 1
    rw [hinc_eq]
    by_cases hx : ∃ χ ∈ E.crossings, e ∈ χ
    · obtain ⟨χ₀, hχ₀, he₀⟩ := hx
      have hsub : { q : Sym2 (Sym2 V) × ℂ |
          q ∈ Set.range (fun χ : { χ // χ ∈ E.crossings } ↦ (χ.1, ν₀ (Sum.inr χ))) ∧
            e ∈ q.1 } ⊆ {(χ₀, ν₀ (Sum.inr ⟨χ₀, hχ₀⟩))} := by
        rintro q ⟨⟨χ, rfl⟩, heχ⟩
        have hχeq : χ = ⟨χ₀, hχ₀⟩ := Subtype.ext (E.valid.eq_of_mem χ.2 hχ₀ heχ he₀)
        subst hχeq
        rfl
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
    · have hempty : { q : Sym2 (Sym2 V) × ℂ |
          q ∈ Set.range (fun χ : { χ // χ ∈ E.crossings } ↦ (χ.1, ν₀ (Sum.inr χ))) ∧
            e ∈ q.1 } = ∅ := by
        ext q
        simp only [mem_ofPred_eq, mem_range, mem_empty_iff_false, iff_false]
        rintro ⟨⟨χ, rfl⟩, heχ⟩
        exact hx ⟨χ.1, χ.2, heχ⟩
      rw [hempty, Set.ncard_empty]
      exact Nat.zero_le 1
  exact ⟨ν, γ, h1, hcount, hcross_iff⟩

/-- A finite simple graph `G` is `$k$-almost-planar` if and only if it admits a combinatorial
`OnePlanarEmbedding G` with at most `k` crossings. -/
theorem isKAlmostPlanar_iff_exists_onePlanarEmbedding [Finite V] (G : SimpleGraph V) (k : ℕ) :
    IsKAlmostPlanar G k ↔ ∃ E : OnePlanarEmbedding G, E.crossings.card ≤ k := by
  rw [isKAlmostPlanar_iff]
  constructor
  · rintro ⟨ν, γ, h1, hc⟩
    obtain ⟨E, hcard, _⟩ := onePlanarEmbedding_of_isKPlanarDrawing h1
    exact ⟨E, hcard.symm ▸ hc⟩
  · rintro ⟨E, hk⟩
    obtain ⟨ν, γ, h1, hc, _⟩ := exists_isKPlanarDrawing_of_onePlanarEmbedding E
    exact ⟨ν, γ, h1, hc.symm ▸ hk⟩

end PlanarizationEquiv

end Papers.arxiv_1803_10983
