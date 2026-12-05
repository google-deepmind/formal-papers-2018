module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weicai Wu, Shouchuan Zhang, Zhengtang Tan,
   "The relationship between graphs and Nichols braided Lie algebras", arXiv:1810.05951,
   https://arxiv.org/abs/1810.05951v1. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_05951.Defs
public import Papers.arxiv_1810_05951.GraphCut
public import Mathlib.Tactic.FinCases

/-!
# Pure Generalized Dynkin Graph $\Gamma(V)$ and Nichols Braided Lie Algebra $\mathfrak{L}(V)$

Formalization of Section 1 (`main.tex`, lines 145–168):

1. **Connectedness invariant of $\mathfrak{L}(V)$**: every element of `braidedLieSubalgebra q`
   lies in the span of multi-degree components `nicholsMultiDegSubmodule q d` whose supports
   `d.support` are nonempty and connected in `diagramGraph q`. Consequently every nonzero monomial
   in `braidedLieSubalgebra q` has nonempty connected support.
2. **Squarefree monomials are nonzero**: for any `Nodup` list `l : List I` over a nontrivial
   commutative ring `R`, `(l.map (ι q)).prod ≠ 0` (by `iteratedSkewDeriv q l.reverse`).
3. **Connected Squarefree Monomial Lemma**: for `q : Matrix I I Fˣ` over a field `F`, any
   nonempty connected finset `S : Finset I` in `diagramGraph (valMatrix q)` and any `Nodup` list
   `l` with `l.toFinset = S` satisfy `(l.map (ι (valMatrix q))).prod ∈ braidedLieSubalgebra _`.
4. **Graph realization (`main.tex` lines 147–149)** and **Theorem `6.1`(i)–(ii)**,
   both on `NicholsAlgebra (valMatrix q)` (and concrete `Fin n`) and transported to
   `BraidedNicholsAlgebra F V` under `IsDiagonalBraiding b (valMatrix q)`, plus a joint
   intended-domain non-vacuity witness on `Fin 3` over `ℚ`.

## Main declarations

- `Papers.arxiv_1810_05951.list_prod_ι_ne_zero_of_nodup`
- `Papers.arxiv_1810_05951.isConnected_monomialSupport_of_mem_braidedLieSubalgebra`
- `Papers.arxiv_1810_05951.list_prod_ι_mem_braidedLieSubalgebra_of_connected`
- `Papers.arxiv_1810_05951.graphBraiding`,
  `Papers.arxiv_1810_05951.diagramGraph_graphBraiding`
- `Papers.arxiv_1810_05951.theorem_6_1_i`,
  `Papers.arxiv_1810_05951.theorem_6_1_ii`,
  `Papers.arxiv_1810_05951.theorem_6_1_ii_fin`,
  `Papers.arxiv_1810_05951.theorem_6_1_i_space`,
  `Papers.arxiv_1810_05951.theorem_6_1_ii_space`,
  `Papers.arxiv_1810_05951.finThree_path_nonvacuity_witness`

## Source correspondence

- `main.tex` (`arXiv:1810.05951`): Section 1 (`lines 147–168`),
  Theorem `6.1`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1810_05951

open NicholsAlgebra

/-! ### 1. Connectedness invariant for `braidedLieSubalgebra` -/

section ConnectednessInvariant

variable {I R : Type*} [CommRing R]

private def IsConnectedMultiDeg (q : Matrix I I R) (d : I →₀ ℕ) : Prop :=
  d.support.Nonempty ∧ IsInducedConnected (diagramGraph q) d.support

private lemma bichar_eq_one_pair_comm_mul (q : Matrix I I R)
    {d₁ d₂ : I →₀ ℕ}
    (hno : ∀ a ∈ d₁.support, ∀ b ∈ d₂.support, a ≠ b ∧ ¬ (diagramGraph q).Adj a b)
    {x y : NicholsAlgebra q} (hx : x ∈ nicholsMultiDegSubmodule q d₁)
    (hy : y ∈ nicholsMultiDegSubmodule q d₂) :
    y * x = bichar q d₂ d₁ • (x * y) := by
  classical
  have hba : ∀ (b : I) (l : List I), (∀ a ∈ l, b ≠ a ∧ ¬ (diagramGraph q).Adj b a) →
      ι q b * (l.map (ι q)).prod =
        bichar q (Finsupp.single b 1) (wordMultiDeg (FreeMonoid.ofList l)) •
          ((l.map (ι q)).prod * ι q b) := by
    intro b l hl
    induction l with
    | nil =>
      rw [List.map_nil, List.prod_nil, mul_one, one_mul, wordMultiDeg_ofList_nil,
        bichar_zero_right, one_smul]
    | cons a l ihl =>
      have hpair := hl a (List.mem_cons_self ..)
      have hswap : ι q b * ι q a = q b a • (ι q a * ι q b) :=
        (mul_ι_eq_smul_comm_iff_not_adj q hpair.1).mpr hpair.2
      have ih_rest := ihl fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
      rw [List.map_cons, List.prod_cons, ← mul_assoc, hswap, Algebra.smul_mul_assoc,
        mul_assoc, ih_rest, Algebra.mul_smul_comm, smul_smul, wordMultiDeg_ofList_cons,
        bichar_add_right, bichar_single_single, mul_assoc]
  have hfree : ∀ (l₂ l₁ : List I),
      (∀ b ∈ l₂, ∀ a ∈ l₁, b ≠ a ∧ ¬ (diagramGraph q).Adj b a) →
      (l₂.map (ι q)).prod * (l₁.map (ι q)).prod =
        bichar q (wordMultiDeg (FreeMonoid.ofList l₂)) (wordMultiDeg (FreeMonoid.ofList l₁)) •
          ((l₁.map (ι q)).prod * (l₂.map (ι q)).prod) := by
    intro l₂
    induction l₂ with
    | nil =>
      intro l₁ _
      rw [List.map_nil, List.prod_nil, one_mul, mul_one, wordMultiDeg_ofList_nil,
        bichar_zero_left, one_smul]
    | cons b l₂ ih₂ =>
      intro l₁ hno'
      have hno_rest : ∀ b' ∈ l₂, ∀ a ∈ l₁, b' ≠ a ∧ ¬ (diagramGraph q).Adj b' a :=
        fun b' hb' a ha ↦ hno' b' (List.mem_cons_of_mem b hb') a ha
      have ih_rec := ih₂ l₁ hno_rest
      have hleft := hba b l₁ fun a ha ↦ hno' b (List.mem_cons_self ..) a ha
      rw [List.map_cons, List.prod_cons, mul_assoc, ih_rec, Algebra.mul_smul_comm, ← mul_assoc,
        hleft, Algebra.smul_mul_assoc, smul_smul, wordMultiDeg_ofList_cons, bichar_add_left,
        mul_comm (bichar q (Finsupp.single b 1) _)
          (bichar q (wordMultiDeg (FreeMonoid.ofList l₂)) _),
        mul_assoc]
  have hdeg_span : ∀ (d : I →₀ ℕ) (u : FreeAlgebra R I), u ∈ multiDegSubmodule R I d →
      mk q u ∈ Submodule.span R
        { z : NicholsAlgebra q | ∃ l : List I,
          wordMultiDeg (FreeMonoid.ofList l) = d ∧ z = (l.map (ι q)).prod } := by
    intro d u hu
    rw [mem_multiDegSubmodule_iff] at hu
    have hsum := ((FreeAlgebra.basisFreeMonoid R I).linearCombination_repr u)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
    have hproj : u = ∑ w ∈ ((FreeAlgebra.basisFreeMonoid R I).repr u).support,
        ((FreeAlgebra.basisFreeMonoid R I).repr u) w •
          multiDegProj R I d (FreeAlgebra.basisFreeMonoid R I w) := by
      conv_lhs => rw [← hu, ← hsum, map_sum]
      simp only [map_smul]
    rw [hproj, map_sum]
    refine sum_mem fun w _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hw : wordMultiDeg w = d
    · rw [multiDegProj_basisFreeMonoid_of_eq R I hw]
      refine Submodule.subset_span ⟨w.toList, ?_, ?_⟩
      · simpa [FreeMonoid.ofList_toList] using hw
      · rw [TauCeti.basisFreeMonoid_apply]
        induction w.toList with
        | nil => simp
        | cons a l ihl => simp [ihl, ← mk_ι]
    · rw [multiDegProj_basisFreeMonoid_of_ne R I hw, map_zero]
      exact zero_mem _
  rcases hx with ⟨x', rfl⟩
  rcases hy with ⟨y', rfl⟩
  rcases mk_surjective q x' with ⟨u, rfl⟩
  rcases mk_surjective q y' with ⟨v, rfl⟩
  rw [nicholsMultiDegProj_mk, nicholsMultiDegProj_mk]
  have hxS := hdeg_span d₁ _ (multiDegProj_mem_multiDegSubmodule R I d₁ u)
  have hyS := hdeg_span d₂ _ (multiDegProj_mem_multiDegSubmodule R I d₂ v)
  refine Submodule.span_induction (p := fun y0 _ ↦
      y0 * mk q (multiDegProj R I d₁ u) = bichar q d₂ d₁ • (mk q (multiDegProj R I d₁ u) * y0))
    ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [add_mul, mul_add, ha, hb, smul_add])
    (fun r a _ ha ↦ by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ha, smul_comm]) hyS
  rintro y0 ⟨l₂, hl₂, rfl⟩
  refine Submodule.span_induction (p := fun x0 _ ↦
      (l₂.map (ι q)).prod * x0 = bichar q d₂ d₁ • (x0 * (l₂.map (ι q)).prod))
    ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [mul_add, add_mul, ha, hb, smul_add])
    (fun r a _ ha ↦ by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ha, smul_comm]) hxS
  rintro x0 ⟨l₁, hl₁, rfl⟩
  have hmem_deg : ∀ (l : List I) (d : I →₀ ℕ),
      wordMultiDeg (FreeMonoid.ofList l) = d → ∀ a ∈ l, a ∈ d.support := fun l d hld a ha ↦ by
    rw [← hld, Finsupp.mem_support_iff]
    induction l generalizing d with
    | nil => simp at ha
    | cons b l ihl =>
      rw [wordMultiDeg_ofList_cons, Finsupp.add_apply]
      rcases List.mem_cons.mp ha with rfl | hal
      · simp
      · have := ihl (wordMultiDeg (FreeMonoid.ofList l)) rfl hal
        omega
  have hno' : ∀ b ∈ l₂, ∀ a ∈ l₁, b ≠ a ∧ ¬ (diagramGraph q).Adj b a := fun b hb a ha ↦ by
    have ha1 := hmem_deg l₁ d₁ hl₁ a ha
    have hb2 := hmem_deg l₂ d₂ hl₂ b hb
    have hp := hno a ha1 b hb2
    exact ⟨hp.1.symm, fun hadj ↦ hp.2 hadj.symm⟩
  simpa [hl₁, hl₂] using hfree l₂ l₁ hno'

private noncomputable def connectedMultiDegSpan (q : Matrix I I R) :
    Submodule R (NicholsAlgebra q) :=
  Submodule.span R { x : NicholsAlgebra q |
    ∃ d : I →₀ ℕ, IsConnectedMultiDeg q d ∧ x ∈ nicholsMultiDegSubmodule q d }

private lemma braidedLieSubalgebra_le_connectedMultiDegSpan (q : Matrix I I R) :
    braidedLieSubalgebra q ≤ connectedMultiDegSpan q := by
  classical
  refine braidedLieSubalgebra_le_of_closed q (connectedMultiDegSpan q) ?_ ?_
  · intro i
    refine Submodule.subset_span ⟨Finsupp.single i 1, ?_, ι_mem_nicholsMultiDegSubmodule q i⟩
    have hsupp : (Finsupp.single i 1 : I →₀ ℕ).support = {i} :=
      Finsupp.support_single i one_ne_zero
    exact ⟨hsupp ▸ Finset.singleton_nonempty i,
      hsupp ▸ isInducedConnected_singleton (diagramGraph q) i⟩
  · have hpiece : ∀ {d₁ d₂ : I →₀ ℕ} {x y : NicholsAlgebra q},
        IsConnectedMultiDeg q d₁ → x ∈ nicholsMultiDegSubmodule q d₁ →
        IsConnectedMultiDeg q d₂ → y ∈ nicholsMultiDegSubmodule q d₂ →
        braidedBracket q x y ∈ connectedMultiDegSpan q := by
      intro d₁ d₂ x y hd₁ hx hd₂ hy
      rcases isInducedConnected_union_or_disjoint hd₁.2 hd₂.2 with hconn | hdisj
      · have hsupp_eq : (d₁ + d₂).support = d₁.support ∪ d₂.support := by
          ext a; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]
          omega
        have hconn' : IsConnectedMultiDeg q (d₁ + d₂) := by
          unfold IsConnectedMultiDeg
          rw [hsupp_eq]
          obtain ⟨a, ha⟩ := hd₁.1
          exact ⟨⟨a, Finset.mem_union_left _ ha⟩, hconn⟩
        exact Submodule.subset_span ⟨d₁ + d₂, hconn',
          braidedBracket_mem_multiDegSubmodule q hx hy⟩
      · have hcomm := bichar_eq_one_pair_comm_mul q hdisj hx hy
        rw [braidedBracket_of_mem_multiDeg q hx hy, hcomm, sub_self]
        exact zero_mem _
    have hleft : ∀ {x y : NicholsAlgebra q} {d₂ : I →₀ ℕ},
        x ∈ connectedMultiDegSpan q →
        IsConnectedMultiDeg q d₂ → y ∈ nicholsMultiDegSubmodule q d₂ →
        braidedBracket q x y ∈ connectedMultiDegSpan q := by
      intro x y d₂ hx hd₂ hy
      refine Submodule.span_induction
        (p := fun z _ ↦ braidedBracket q z y ∈ connectedMultiDegSpan q)
        ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply]; exact add_mem ha hb)
        (fun r a _ ha ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha)
        hx
      rintro z ⟨d₁, hd₁, hz⟩
      exact hpiece hd₁ hz hd₂ hy
    intro x hx y hy
    refine Submodule.span_induction
      (p := fun w _ ↦ braidedBracket q x w ∈ connectedMultiDegSpan q)
      ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hy
    rintro w ⟨d₂, hd₂, hw⟩
    exact hleft hx hd₂ hw

private lemma mk_list_prod_ι (q : Matrix I I R) (l : List I) :
    mk q (l.map (FreeAlgebra.ι R)).prod = (l.map (ι q)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, ← mk_ι]

private lemma list_prod_ι_mem_multiDegSubmodule' (q : Matrix I I R) (l : List I) :
    (l.map (ι q)).prod ∈
      nicholsMultiDegSubmodule q (wordMultiDeg (FreeMonoid.ofList l)) := by
  have hw : (l.map (FreeAlgebra.ι R)).prod =
      FreeAlgebra.basisFreeMonoid R I (FreeMonoid.ofList l) := by
    simp [TauCeti.basisFreeMonoid_apply]
  rw [← mk_list_prod_ι q l, hw]
  exact mk_mem_nicholsMultiDegSubmodule q (basisFreeMonoid_mem_multiDegSubmodule R I rfl)

private lemma support_wordMultiDeg [DecidableEq I] (l : List I) :
    (wordMultiDeg (FreeMonoid.ofList l)).support = l.toFinset := by
  ext a
  simp only [Finsupp.mem_support_iff, List.mem_toFinset]
  induction l with
  | nil =>
    rw [wordMultiDeg_ofList_nil, Finsupp.zero_apply]
    simp
  | cons b l ihl =>
    rw [wordMultiDeg_ofList_cons, Finsupp.add_apply, List.mem_cons]
    have hsin : (Finsupp.single b 1 a ≠ 0) ↔ a = b := by
      rw [Finsupp.single_apply]
      by_cases hba : b = a
      · subst hba; simp
      · simp [hba, Ne.symm hba]
    constructor
    · intro hsum
      by_cases h0 : Finsupp.single b 1 a = 0
      · right; exact ihl.mp (by omega)
      · left; exact hsin.mp h0
    · rintro (rfl | ha)
      · simp
      · have := ihl.mpr ha; omega

/-- Every nonzero monomial in `braidedLieSubalgebra q` has nonempty letter support whose induced
subgraph in `diagramGraph q` is connected. -/
theorem isConnected_monomialSupport_of_mem_braidedLieSubalgebra (q : Matrix I I R)
    {l : List I} (hmem : (l.map (ι q)).prod ∈ braidedLieSubalgebra q)
    (hne : (l.map (ι q)).prod ≠ 0) :
    let _ := Classical.decEq I
    l.toFinset.Nonempty ∧ IsInducedConnected (diagramGraph q) l.toFinset := by
  classical
  have hspan : (l.map (ι q)).prod ∈ connectedMultiDegSpan q :=
    braidedLieSubalgebra_le_connectedMultiDegSpan q hmem
  let d := wordMultiDeg (FreeMonoid.ofList l)
  have hdeg_supp : d.support = l.toFinset := support_wordMultiDeg l
  have hmul_deg := list_prod_ι_mem_multiDegSubmodule' q l
  have hproj_ne : nicholsMultiDegProj q d (l.map (ι q)).prod ≠ 0 := by
    have hm := (mem_nicholsMultiDegSubmodule_iff q).mp hmul_deg
    rwa [hm]
  have hconn_d : IsConnectedMultiDeg q d := by
    by_contra hnot
    have hzero : nicholsMultiDegProj q d (l.map (ι q)).prod = 0 := by
      refine Submodule.span_induction (p := fun z _ ↦ nicholsMultiDegProj q d z = 0)
        ?_ (map_zero _) (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [map_smul, ha, smul_zero]) hspan
      rintro z ⟨d', hd', hz⟩
      have hdd' : d ≠ d' := fun h ↦ hnot (h ▸ hd')
      rw [← (mem_nicholsMultiDegSubmodule_iff q).mp hz, nicholsMultiDegProj_comp_of_ne q hdd']
    exact hproj_ne hzero
  have hres : l.toFinset.Nonempty ∧ IsInducedConnected (diagramGraph q) l.toFinset := by
    rw [← hdeg_supp]
    exact hconn_d
  exact hres

end ConnectednessInvariant

/-! ### 2. Nonvanishing of squarefree monomials -/

section SquarefreeNonvanishing

variable {I R : Type*} [CommRing R]

private lemma skewDeriv_list_prod_map_ι_eq_zero_of_not_mem (q : Matrix I I R) {k : I}
    {l : List I} (hk : k ∉ l) : skewDeriv q k (l.map (FreeAlgebra.ι R)).prod = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hak : a ≠ k := fun h ↦ hk (h ▸ List.mem_cons_self ..)
    have hkl : k ∉ l := fun h ↦ hk (List.mem_cons_of_mem a h)
    rw [List.map_cons, List.prod_cons, skewDeriv_mul, skewDeriv_ι_of_ne q hak, zero_mul,
      ih hkl, mul_zero, add_zero]

private lemma iteratedSkewDeriv_reverse_list_prod_map_ι (q : Matrix I I R) {l : List I}
    (hnodup : l.Nodup) :
    iteratedSkewDeriv q l.reverse (l.map (FreeAlgebra.ι R)).prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases List.nodup_cons.mp hnodup with ⟨ha_not, hl_nodup⟩
    rw [List.reverse_cons, iteratedSkewDeriv_append, LinearMap.comp_apply,
      iteratedSkewDeriv_cons_apply, iteratedSkewDeriv_nil, LinearMap.id_apply,
      List.map_cons, List.prod_cons, skewDeriv_mul, skewDeriv_ι_self, one_mul,
      skewDeriv_list_prod_map_ι_eq_zero_of_not_mem q ha_not, mul_zero, add_zero]
    exact ih hl_nodup

/-- Every squarefree product `(l.map (ι q)).prod` (`l.Nodup`) is nonzero in `NicholsAlgebra q` over
any nontrivial commutative ring `R`. -/
theorem list_prod_ι_ne_zero_of_nodup [Nontrivial R] (q : Matrix I I R) {l : List I}
    (hnodup : l.Nodup) : (l.map (ι q)).prod ≠ 0 := by
  intro hzero
  have hmk : mk q (l.map (FreeAlgebra.ι R)).prod = 0 := by
    rw [mk_list_prod_ι, hzero]
  rw [mk_eq_zero_iff] at hmk
  have h1 := hmk l.reverse
  rw [iteratedSkewDeriv_reverse_list_prod_map_ι q hnodup, map_one] at h1
  exact one_ne_zero h1

end SquarefreeNonvanishing

/-! ### 3. Connected squarefree monomials lie in `braidedLieSubalgebra` -/

section ConnectedSquarefreeMonomial

variable {I F : Type*} [Field F]

private lemma wordMultiDeg_filter_eq [DecidableEq I] {l : List I} (hnodup : l.Nodup)
    (P : I → Bool) (a : I) :
    wordMultiDeg (FreeMonoid.ofList (l.filter P)) a =
      if a ∈ l ∧ P a = true then 1 else 0 := by
  induction l with
  | nil =>
    rw [List.filter_nil, wordMultiDeg_ofList_nil, Finsupp.zero_apply]
    simp
  | cons b l ih =>
    have hb_not : b ∉ l := (List.nodup_cons.mp hnodup).1
    have hl_nodup : l.Nodup := (List.nodup_cons.mp hnodup).2
    have iha := ih hl_nodup
    by_cases hPb : P b = true
    · rw [List.filter_cons_of_pos hPb, wordMultiDeg_ofList_cons,
        Finsupp.add_apply, iha, Finsupp.single_apply]
      by_cases hab : b = a
      · subst hab
        simp [hb_not, hPb]
      · simp [hab, Ne.symm hab]
    · rw [List.filter_cons_of_neg hPb, iha]
      by_cases hab : a = b
      · subst hab
        simp [hb_not, hPb]
      · simp [hab]

private lemma bichar_nodup_filter_prod [DecidableEq I] (q : Matrix I I Fˣ)
    {l : List I} (hnodup : l.Nodup) (X Y : Finset I) (hdisj : Disjoint X Y)
    (hXsub : X ⊆ l.toFinset) (hYsub : Y ⊆ l.toFinset)
    (huniq : UniqueEdgeBetween (diagramGraph (valMatrix q)) X Y) :
    let dX := wordMultiDeg (FreeMonoid.ofList (l.filter (· ∈ X)))
    let dY := wordMultiDeg (FreeMonoid.ofList (l.filter (· ∈ Y)))
    bichar (valMatrix q) dX dY * bichar (valMatrix q) dY dX ≠ 1 := by
  intro dX dY
  have hdX : ∀ a : I, dX a = if a ∈ X then 1 else 0 := fun a ↦ by
    rw [wordMultiDeg_filter_eq hnodup (fun z ↦ decide (z ∈ X)) a]
    by_cases ha : a ∈ X
    · simp [ha, List.mem_toFinset.mp (hXsub ha)]
    · simp [ha]
  have hdY : ∀ b : I, dY b = if b ∈ Y then 1 else 0 := fun b ↦ by
    rw [wordMultiDeg_filter_eq hnodup (fun z ↦ decide (z ∈ Y)) b]
    by_cases hb : b ∈ Y
    · simp [hb, List.mem_toFinset.mp (hYsub hb)]
    · simp [hb]
  have hbichar_prod : ∀ (A B : Finset I) (dA dB : I →₀ ℕ),
      (∀ a : I, dA a = if a ∈ A then 1 else 0) →
      (∀ b : I, dB b = if b ∈ B then 1 else 0) →
      bichar (valMatrix q) dA dB = ∏ a ∈ A, ∏ b ∈ B, (q a b : F) := by
    intro A B dA dB hA hB
    have hsuppA : dA.support = A := by
      ext a; rw [Finsupp.mem_support_iff, hA a]; split_ifs with ha <;> simp [ha]
    have hsuppB : dB.support = B := by
      ext b; rw [Finsupp.mem_support_iff, hB b]; split_ifs with hb <;> simp [hb]
    rw [bichar_def, Finsupp.prod, hsuppA]
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    rw [hA a, ite_eq_left ha, pow_one, Finsupp.prod, hsuppB]
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [hB b, ite_eq_left hb, pow_one, valMatrix_apply]
  rw [hbichar_prod X Y dX dY hdX hdY, hbichar_prod Y X dY dX hdY hdX,
    Finset.prod_comm (s := Y), ← Finset.prod_mul_distrib]
  simp_rw [← Finset.prod_mul_distrib]
  rcases huniq with ⟨x₀, hx₀, y₀, hy₀, hadj₀, huniq_edge⟩
  rw [Finset.prod_eq_single x₀, Finset.prod_eq_single y₀]
  · rw [diagramGraph_adj, mutualBraiding_def, valMatrix_apply, valMatrix_apply] at hadj₀
    exact hadj₀.2
  · intro y hy hy_ne
    have hnot : ¬ (diagramGraph (valMatrix q)).Adj x₀ y :=
      fun h ↦ hy_ne (huniq_edge x₀ hx₀ y hy h).2
    have hxy_ne : x₀ ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hx₀ (h ▸ hy)
    rw [diagramGraph_adj, not_and, Classical.not_not] at hnot
    simpa [mutualBraiding_def, valMatrix_apply] using hnot hxy_ne
  · intro hy₀_not; exact False.elim (hy₀_not hy₀)
  · intro x hx hx_ne
    refine Finset.prod_eq_one fun y hy ↦ ?_
    have hnot : ¬ (diagramGraph (valMatrix q)).Adj x y :=
      fun h ↦ hx_ne (huniq_edge x hx y hy h).1
    have hxy_ne : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hy)
    rw [diagramGraph_adj, not_and, Classical.not_not] at hnot
    simpa [mutualBraiding_def, valMatrix_apply] using hnot hxy_ne
  · intro hx₀_not; exact False.elim (hx₀_not hx₀)

private lemma split_filter_prod_ι_eq_smul [DecidableEq I] (q : Matrix I I Fˣ)
    (P : I → Bool) (l : List I) (hnodup : l.Nodup)
    (hno : ∀ x ∈ l, ∀ y ∈ l, P x = true → P y = false →
      l.idxOf y < l.idxOf x → ¬ (diagramGraph (valMatrix q)).Adj x y) :
    ∃ c : F, c ≠ 0 ∧
      (l.map (ι (valMatrix q))).prod =
        c • (((l.filter P).map (ι (valMatrix q))).prod *
          ((l.filter (fun z ↦ ! P z)).map (ι (valMatrix q))).prod) := by
  induction l with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | cons a l ih =>
    rcases List.nodup_cons.mp hnodup with ⟨ha_not, hl_nodup⟩
    have hno' : ∀ x ∈ l, ∀ y ∈ l, P x = true → P y = false →
        l.idxOf y < l.idxOf x → ¬ (diagramGraph (valMatrix q)).Adj x y := by
      intro x hx y hy hPx hPy hidx hadj
      have hxa : x ≠ a := fun h ↦ ha_not (h ▸ hx)
      have hya : y ≠ a := fun h ↦ ha_not (h ▸ hy)
      have hyx : (a :: l).idxOf y < (a :: l).idxOf x := by
        rw [List.idxOf_cons_ne _ hya.symm, List.idxOf_cons_ne _ hxa.symm]
        exact Nat.succ_lt_succ hidx
      exact hno x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hPx hPy hyx hadj
    rcases ih hl_nodup hno' with ⟨c₁, hc₁, hrec⟩
    by_cases hPa : P a = true
    · refine ⟨c₁, hc₁, ?_⟩
      have hPa_f : ¬ (! P a) = true := by simp [hPa]
      have hflt1 : (a :: l).filter P = a :: l.filter P := List.filter_cons_of_pos hPa
      have hflt2 : (a :: l).filter (fun z ↦ ! P z) = l.filter (fun z ↦ ! P z) :=
        List.filter_cons_of_neg hPa_f
      rw [List.map_cons, List.prod_cons, hflt1, hflt2, List.map_cons, List.prod_cons, hrec,
        Algebra.mul_smul_comm, mul_assoc]
    · have hPa_eq : P a = false := Bool.eq_false_iff.mpr hPa
      have hcomm_list : ∀ x ∈ l, P x = true → x ≠ a ∧ ¬ (diagramGraph (valMatrix q)).Adj x a := by
        intro x hx hPx
        have hxa : x ≠ a := fun h ↦ by subst h; simp [hPa_eq] at hPx
        refine ⟨hxa, hno x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) hPx hPa_eq ?_⟩
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hxa.symm]
        exact Nat.zero_lt_succ _
      have hmove : ∃ c₂ : F, c₂ ≠ 0 ∧
          ι (valMatrix q) a * ((l.filter P).map (ι (valMatrix q))).prod =
            c₂ • (((l.filter P).map (ι (valMatrix q))).prod * ι (valMatrix q) a) := by
        have hba : ∀ m : List I,
            (∀ x ∈ m, x ≠ a ∧ ¬ (diagramGraph (valMatrix q)).Adj x a) →
            ∃ c₂ : F, c₂ ≠ 0 ∧
              ι (valMatrix q) a * (m.map (ι (valMatrix q))).prod =
                c₂ • ((m.map (ι (valMatrix q))).prod * ι (valMatrix q) a) := by
          intro m hm
          induction m with
          | nil => exact ⟨1, one_ne_zero, by simp⟩
          | cons x m ihm =>
            have hx := hm x (List.mem_cons_self ..)
            have hswap : ι (valMatrix q) a * ι (valMatrix q) x =
                (q a x : F) • (ι (valMatrix q) x * ι (valMatrix q) a) :=
              (mul_ι_eq_smul_comm_iff_not_adj (valMatrix q) hx.1.symm).mpr
                (fun h ↦ hx.2 h.symm)
            rcases ihm (fun y hy ↦ hm y (List.mem_cons_of_mem x hy)) with ⟨c₂, hc₂, hceq⟩
            refine ⟨(q a x : F) * c₂, mul_ne_zero (Units.ne_zero (q a x)) hc₂, ?_⟩
            rw [List.map_cons, List.prod_cons, ← mul_assoc, hswap, Algebra.smul_mul_assoc,
              mul_assoc, hceq, Algebra.mul_smul_comm, smul_smul, mul_assoc]
        exact hba (l.filter P) fun x hx ↦ by
          have hx' := List.mem_filter.mp hx
          exact hcomm_list x hx'.1 hx'.2
      rcases hmove with ⟨c₂, hc₂, hmove_eq⟩
      refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
      have hPa_nt : (! P a) = true := by simp [hPa_eq]
      have hflt1 : (a :: l).filter P = l.filter P := List.filter_cons_of_neg hPa
      have hflt2 : (a :: l).filter (fun z ↦ ! P z) = a :: l.filter (fun z ↦ ! P z) :=
        List.filter_cons_of_pos hPa_nt
      rw [List.map_cons, List.prod_cons, hrec, hflt1, hflt2, List.map_cons, List.prod_cons,
        Algebra.mul_smul_comm, ← mul_assoc, hmove_eq, Algebra.smul_mul_assoc, smul_smul, mul_assoc]

private lemma idxOf_filter_lt_of_idxOf_lt [DecidableEq I] (Q : I → Bool) (l : List I)
    {u v : I} (hu : u ∈ l.filter Q) (hv : v ∈ l.filter Q)
    (hidx : (l.filter Q).idxOf u < (l.filter Q).idxOf v) :
    l.idxOf u < l.idxOf v := by
  induction l with
  | nil => simp at hu
  | cons a l ih =>
    by_cases hQa : Q a = true
    · rw [List.filter_cons_of_pos hQa] at hu hv hidx
      by_cases hua : u = a
      · have hua' : u = a := hua
        subst hua'
        have hva : v ≠ u := fun h ↦ by subst h; simp at hidx
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hva)]
        exact Nat.zero_lt_succ _
      · by_cases hva : v = a
        · subst hva
          simp [List.idxOf_cons_self] at hidx
        · have hidx' : (l.filter Q).idxOf u < (l.filter Q).idxOf v := by
            simpa [List.idxOf_cons_ne _ (Ne.symm hua),
              List.idxOf_cons_ne _ (Ne.symm hva)] using hidx
          have hu' : u ∈ l.filter Q := (List.mem_cons.mp hu).resolve_left hua
          have hv' : v ∈ l.filter Q := (List.mem_cons.mp hv).resolve_left hva
          rw [List.idxOf_cons_ne _ (Ne.symm hua), List.idxOf_cons_ne _ (Ne.symm hva)]
          exact Nat.succ_lt_succ (ih hu' hv' hidx')
    · rw [List.filter_cons_of_neg hQa] at hu hv hidx
      have huQ : Q u = true := (List.mem_filter.mp hu).2
      have hvQ : Q v = true := (List.mem_filter.mp hv).2
      have hua : u ≠ a := fun h ↦ hQa (h ▸ huQ)
      have hva : v ≠ a := fun h ↦ hQa (h ▸ hvQ)
      rw [List.idxOf_cons_ne _ (Ne.symm hua), List.idxOf_cons_ne _ (Ne.symm hva)]
      exact Nat.succ_lt_succ (ih hu hv hidx)

private lemma filter_and_eq (l : List I) (P Q : I → Bool)
    (himp : ∀ x ∈ l, P x = true → Q x = true) :
    (l.filter Q).filter P = l.filter P := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun x hx ↦ himp x (List.mem_cons_of_mem a hx)
    by_cases hQa : Q a = true
    · rw [List.filter_cons_of_pos hQa]
      by_cases hPa : P a = true
      · rw [List.filter_cons_of_pos hPa, List.filter_cons_of_pos hPa, ih']
      · rw [List.filter_cons_of_neg hPa, List.filter_cons_of_neg hPa, ih']
    · have hPa : ¬ P a = true := fun h ↦ hQa (himp a (List.mem_cons_self ..) h)
      rw [List.filter_cons_of_neg hQa, List.filter_cons_of_neg hPa, ih']

private lemma split_three_filter_prod_ι_eq_smul [DecidableEq I] (q : Matrix I I Fˣ)
    (A B C : Finset I)
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hCA : Disjoint C A)
    (l : List I) (hnodup : l.Nodup) (hcov : ∀ x ∈ l, x ∈ A ∨ x ∈ B ∨ x ∈ C)
    (hAdown : ∀ a ∈ A, ∀ x ∈ l, l.idxOf x < l.idxOf a →
      (diagramGraph (valMatrix q)).Adj x a → x ∈ A)
    (hCup : ∀ c ∈ C, ∀ y ∈ l, l.idxOf c < l.idxOf y →
      (diagramGraph (valMatrix q)).Adj c y → y ∈ C) :
    ∃ c : F, c ≠ 0 ∧
      (l.map (ι (valMatrix q))).prod =
        c • (((l.filter (· ∈ A)).map (ι (valMatrix q))).prod *
          ((l.filter (· ∈ B)).map (ι (valMatrix q))).prod *
          ((l.filter (· ∈ C)).map (ι (valMatrix q))).prod) := by
  have h1 : ∃ c₁ : F, c₁ ≠ 0 ∧
      (l.map (ι (valMatrix q))).prod =
        c₁ • (((l.filter (· ∈ A)).map (ι (valMatrix q))).prod *
          ((l.filter (fun z ↦ ! decide (z ∈ A))).map (ι (valMatrix q))).prod) := by
    refine split_filter_prod_ι_eq_smul q (fun z ↦ decide (z ∈ A)) l hnodup
      fun x hx y hy hxA hyA hidx hadj ↦ ?_
    have hxA' : x ∈ A := of_decide_eq_true hxA
    have hyA' : y ∉ A := by simpa using hyA
    exact hyA' (hAdown x hxA' y hy hidx hadj.symm)
  rcases h1 with ⟨c₁, hc₁, h1eq⟩
  let l' := l.filter (fun z ↦ ! decide (z ∈ A))
  have hl'_nodup : l'.Nodup := hnodup.filter _
  have hl'_mem : ∀ z ∈ l', z ∈ l := fun z hz ↦ (List.mem_filter.mp hz).1
  have hl'_notA : ∀ z ∈ l', z ∉ A := fun z hz ↦ by
    have h2 := (List.mem_filter.mp hz).2
    simpa using h2
  have h2 : ∃ c₂ : F, c₂ ≠ 0 ∧
      (l'.map (ι (valMatrix q))).prod =
        c₂ • (((l'.filter (fun z ↦ decide (z ∉ C))).map (ι (valMatrix q))).prod *
          ((l'.filter (fun z ↦ ! decide (z ∉ C))).map (ι (valMatrix q))).prod) := by
    refine split_filter_prod_ι_eq_smul q (fun z ↦ decide (z ∉ C)) l' hl'_nodup
      fun x hx y hy hxC hyC hidx hadj ↦ ?_
    have hyC' : y ∈ C := by simpa using hyC
    have hxC' : x ∉ C := of_decide_eq_true hxC
    have hlt : l.idxOf y < l.idxOf x :=
      idxOf_filter_lt_of_idxOf_lt (fun z ↦ ! decide (z ∈ A)) l hy hx hidx
    exact hxC' (hCup y hyC' x (hl'_mem x hx) hlt hadj.symm)
  rcases h2 with ⟨c₂, hc₂, h2eq⟩
  have hfilterB : l'.filter (fun z ↦ decide (z ∉ C)) = l.filter (· ∈ B) := by
    have hnotC : l'.filter (fun z ↦ decide (z ∉ C)) = l'.filter (fun z ↦ decide (z ∈ B)) := by
      refine List.filter_congr fun z hz ↦ ?_
      have hz_l := hl'_mem z hz
      have hz_nA := hl'_notA z hz
      rcases hcov z hz_l with hzA | hzB | hzC
      · exact False.elim (hz_nA hzA)
      · have hz_nC : z ∉ C := Finset.disjoint_left.mp hBC hzB
        simp [hzB, hz_nC]
      · have hz_nB : z ∉ B := Finset.disjoint_right.mp hBC hzC
        simp [hz_nB, hzC]
    rw [hnotC]
    refine filter_and_eq l (fun z ↦ decide (z ∈ B)) (fun z ↦ ! decide (z ∈ A)) fun z _ hzB ↦ ?_
    have hzB' : z ∈ B := of_decide_eq_true hzB
    have hz_nA : z ∉ A := Finset.disjoint_right.mp hAB hzB'
    simp [hz_nA]
  have hfilterC : l'.filter (fun z ↦ ! decide (z ∉ C)) = l.filter (· ∈ C) := by
    have hC : l'.filter (fun z ↦ ! decide (z ∉ C)) = l'.filter (fun z ↦ decide (z ∈ C)) := by
      refine List.filter_congr fun z _ ↦ by simp
    rw [hC]
    refine filter_and_eq l (fun z ↦ decide (z ∈ C)) (fun z ↦ ! decide (z ∈ A)) fun z _ hzC ↦ ?_
    have hzC' : z ∈ C := of_decide_eq_true hzC
    have hz_nA : z ∉ A := Finset.disjoint_left.mp hCA hzC'
    simp [hz_nA]
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
  rw [h1eq]
  change c₁ • (((l.filter (· ∈ A)).map (ι (valMatrix q))).prod *
    (l'.map (ι (valMatrix q))).prod) = _
  rw [h2eq, hfilterB, hfilterC, Algebra.mul_smul_comm, smul_smul, mul_assoc]

private lemma filter_nodup_toFinset [DecidableEq I] {l : List I} (hnodup : l.Nodup)
    (P : I → Bool) (X : Finset I) (hsub : X ⊆ l.toFinset)
    (hiff : ∀ a ∈ l, P a = true ↔ a ∈ X) :
    (l.filter P).Nodup ∧ (l.filter P).toFinset = X := by
  refine ⟨hnodup.filter P, ?_⟩
  ext a
  simp only [List.mem_toFinset, List.mem_filter]
  constructor
  · rintro ⟨ha, hP⟩; exact (hiff a ha).mp hP
  · intro haX
    have hal : a ∈ l := List.mem_toFinset.mp (hsub haX)
    exact ⟨hal, (hiff a hal).mpr haX⟩

private lemma list_prod_ι_mem_of_connected_subtype [DecidableEq I] (q : Matrix I I Fˣ) :
    ∀ (k : ℕ) (S : Finset I), S.card = k →
      S.Nonempty → IsInducedConnected (diagramGraph (valMatrix q)) S →
      ∀ l : List I, l.Nodup → l.toFinset = S →
      (l.map (ι (valMatrix q))).prod ∈ braidedLieSubalgebra (valMatrix q) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hSk hSne hSconn l hnodup hl
    by_cases hk1 : k = 1
    · subst hk1
      have hlen : l.length = 1 := by
        rw [← List.toFinset_card_of_nodup hnodup, hl, hSk]
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
      simpa using ι_mem_braidedLieSubalgebra (valMatrix q) a
    · by_cases hk2 : k = 2
      · subst hk2
        have hlen : l.length = 2 := by
          rw [← List.toFinset_card_of_nodup hnodup, hl, hSk]
        obtain ⟨a, b, rfl⟩ : ∃ a b : I, l = [a, b] := by
          rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at hlen
          exact ⟨a, b, rfl⟩
        have hab : a ≠ b := by
          have := (List.nodup_cons.mp hnodup).1
          exact fun h ↦ this (by simp [h])
        have hadj : (diagramGraph (valMatrix q)).Adj a b := by
          obtain ⟨w⟩ := hSconn.preconnected ⟨a, by simp [← hl]⟩ ⟨b, by simp [← hl]⟩
          cases w with
          | nil => exact False.elim (hab rfl)
          | @cons _ u _ hadj' _ =>
            have hu_mem : u.1 ∈ ([a, b] : List I).toFinset := by simpa [← hl] using u.2
            simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu_mem
            rcases hu_mem with ha' | hb'
            · exact False.elim ((SimpleGraph.Adj.ne hadj') (Subtype.ext ha'.symm))
            · simpa [hb'] using hadj'
        have hmut : bichar (valMatrix q) (Finsupp.single a 1) (Finsupp.single b 1) *
            bichar (valMatrix q) (Finsupp.single b 1) (Finsupp.single a 1) ≠ 1 := by
          rw [bichar_single_single, bichar_single_single]
          exact ((diagramGraph_adj (valMatrix q) a b).mp hadj).2
        have hm := mul_mem_braidedLieSubalgebra_of_mutual_ne_one (valMatrix q)
          (ι_mem_nicholsMultiDegSubmodule (valMatrix q) a)
          (ι_mem_nicholsMultiDegSubmodule (valMatrix q) b)
          (ι_mem_braidedLieSubalgebra (valMatrix q) a)
          (ι_mem_braidedLieSubalgebra (valMatrix q) b) hmut
        simpa [List.map_cons, List.prod_cons, mul_one] using hm.1
      · have hk3 : 3 ≤ k := by
          have hkpos : 0 < k := hSk ▸ Finset.Nonempty.card_pos hSne
          omega
        let _ : Fintype S := Finset.fintypeCoeSort S
        let _ : DecidableEq S := Subtype.instDecidableEq
        let ordS : LinearOrder S :=
          LinearOrder.lift' (fun x : S ↦ l.idxOf x.1) fun x y hxy ↦ Subtype.ext <| by
            have hx_l : x.1 ∈ l := List.mem_toFinset.mp (hl ▸ x.2)
            have hy_l : y.1 ∈ l := List.mem_toFinset.mp (hl ▸ y.2)
            have hlt1 := List.idxOf_lt_length_iff.mpr hx_l
            have hlt2 := List.idxOf_lt_length_iff.mpr hy_l
            have hxy' : l.idxOf x.1 = l.idxOf y.1 := hxy
            calc x.1 = l[l.idxOf x.1]'hlt1 := (List.getElem_idxOf hlt1).symm
              _ = l[l.idxOf y.1]'hlt2 := by simp_rw [hxy']
              _ = y.1 := List.getElem_idxOf hlt2
        let GS : SimpleGraph S := (diagramGraph (valMatrix q)).induce (S : Set I)
        have hGS_conn : GS.Connected := hSconn
        have hGS_card : 3 ≤ Fintype.card S := by simpa [Fintype.card_coe, hSk] using hk3
        let emb : S ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
        have hlt_idx : ∀ x y : S, x < y ↔ l.idxOf x.1 < l.idxOf y.1 := fun _ _ ↦ Iff.rfl
        have huniq_lift : ∀ {X Y : Finset S}, UniqueEdgeBetween GS X Y →
            UniqueEdgeBetween (diagramGraph (valMatrix q)) (X.map emb) (Y.map emb) := by
          rintro X Y ⟨x, hx, y, hy, hadj, hu⟩
          refine ⟨x.1, Finset.mem_map.mpr ⟨x, hx, rfl⟩,
            y.1, Finset.mem_map.mpr ⟨y, hy, rfl⟩, hadj, fun x' hx' y' hy' hadj' ↦ ?_⟩
          rcases Finset.mem_map.mp hx' with ⟨xS, hxSX, rfl⟩
          rcases Finset.mem_map.mp hy' with ⟨yS, hySY, rfl⟩
          have heq := hu xS hxSX yS hySY hadj'
          exact ⟨congrArg Subtype.val heq.1, congrArg Subtype.val heq.2⟩
        have hmem_of_filter : ∀ {X : Finset S},
            X.Nonempty → IsInducedConnected GS X → X.card < k →
            ((l.filter (· ∈ X.map emb)).map (ι (valMatrix q))).prod ∈
              braidedLieSubalgebra (valMatrix q) := by
          intro X hXne hXconn hXlt
          have hsub : X.map emb ⊆ l.toFinset := by
            intro a ha
            rcases Finset.mem_map.mp ha with ⟨x, _, rfl⟩
            exact hl ▸ x.2
          have hfn := filter_nodup_toFinset hnodup (fun z ↦ decide (z ∈ X.map emb)) (X.map emb)
            hsub fun a _ ↦ by simp
          exact ih (X.map emb).card (by simpa [Finset.card_map] using hXlt)
            (X.map emb) rfl hXne.map (isInducedConnected_subtype_map hXconn)
            (l.filter (· ∈ X.map emb)) hfn.1 hfn.2
        have hsub_of_map : ∀ {X : Finset S}, X.map emb ⊆ l.toFinset := fun {X} a ha ↦ by
          rcases Finset.mem_map.mp ha with ⟨x, _, rfl⟩
          exact hl ▸ x.2
        rcases exists_goodCutPair_or_goodThreeCycle (G := GS) hGS_conn hGS_card with
          ⟨AS, hAne, hA'ne, hAdown, hcA, hcA', huniq⟩ |
          ⟨AS, BS, CS, hAne, hBne, hCne, hAB, hBC, hCA, hcov, hAdown, hCup,
            hcA, hcB, hcC, hcAB, hcBC, hcCA, hedge⟩
        · let A := AS.map emb
          let B := ASᶜ.map emb
          have hdisj : Disjoint A B := (Finset.disjoint_map emb).mpr disjoint_compl_right
          have hsplit : ∃ c : F, c ≠ 0 ∧
              (l.map (ι (valMatrix q))).prod =
                c • (((l.filter (· ∈ A)).map (ι (valMatrix q))).prod *
                  ((l.filter (fun z ↦ ! decide (z ∈ A))).map (ι (valMatrix q))).prod) := by
            refine split_filter_prod_ι_eq_smul q (fun z ↦ decide (z ∈ A)) l hnodup
              fun x hx y hy hxA hyA hidx hadj ↦ ?_
            have hxA' : x ∈ A := of_decide_eq_true hxA
            have hyA' : y ∉ A := by simpa using hyA
            have hyS : y ∈ S := hl ▸ List.mem_toFinset.mpr hy
            rcases Finset.mem_map.mp hxA' with ⟨xS, hxAS, rfl⟩
            have hadjS : GS.Adj ⟨y, hyS⟩ xS := by simpa [GS, emb] using hadj.symm
            exact hyA' (Finset.mem_map.mpr
              ⟨⟨y, hyS⟩, hAdown xS hxAS ⟨y, hyS⟩ ((hlt_idx ⟨y, hyS⟩ xS).mpr hidx) hadjS, rfl⟩)
          have hcompl_eq : l.filter (fun z ↦ ! decide (z ∈ A)) = l.filter (· ∈ B) := by
            refine List.filter_congr fun z hz ↦ ?_
            have hzS : z ∈ S := hl ▸ List.mem_toFinset.mpr (by simpa using hz)
            have hzB : z ∈ B ↔ z ∉ A := by
              constructor
              · intro hzm hza
                exact Finset.disjoint_right.mp hdisj hzm hza
              · intro hna
                refine Finset.mem_map.mpr ⟨⟨z, hzS⟩, Finset.mem_compl.mpr ?_, rfl⟩
                intro hzAS
                exact hna (Finset.mem_map.mpr ⟨⟨z, hzS⟩, hzAS, rfl⟩)
            by_cases hza : z ∈ A
            · simp [hza, (mt hzB.mp) (not_not.mpr hza)]
            · simp [hza, hzB.mpr hza]
          have hAS_lt : AS.card < k := by
            have hsum : AS.card + ASᶜ.card = Fintype.card S := Finset.card_add_card_compl AS
            have hpos := Finset.Nonempty.card_pos hA'ne
            have hcardS : Fintype.card S = k := by simpa [Fintype.card_coe] using hSk
            omega
          have hA'S_lt : ASᶜ.card < k := by
            have hsum : AS.card + ASᶜ.card = Fintype.card S := Finset.card_add_card_compl AS
            have hpos := Finset.Nonempty.card_pos hAne
            have hcardS : Fintype.card S = k := by simpa [Fintype.card_coe] using hSk
            omega
          have hmemA := hmem_of_filter hAne hcA hAS_lt
          have hmemB := hmem_of_filter hA'ne hcA' hA'S_lt
          have hmut := bichar_nodup_filter_prod q hnodup A B hdisj hsub_of_map hsub_of_map
            (huniq_lift huniq)
          have hmul := mul_mem_braidedLieSubalgebra_of_mutual_ne_one (valMatrix q)
            (list_prod_ι_mem_multiDegSubmodule' _ _) (list_prod_ι_mem_multiDegSubmodule' _ _)
            hmemA hmemB hmut
          rcases hsplit with ⟨c, _, heq⟩
          rw [heq, hcompl_eq]
          exact (braidedLieSubalgebra _).smul_mem c hmul.1
        · let A := AS.map emb
          let B := BS.map emb
          let C := CS.map emb
          have hdisjAB : Disjoint A B := (Finset.disjoint_map emb).mpr hAB
          have hdisjBC : Disjoint B C := (Finset.disjoint_map emb).mpr hBC
          have hdisjCA : Disjoint C A := (Finset.disjoint_map emb).mpr hCA
          have hcovABC : ∀ x ∈ l, x ∈ A ∨ x ∈ B ∨ x ∈ C := fun x hx ↦ by
            have hxS : x ∈ S := hl ▸ List.mem_toFinset.mpr hx
            rcases hcov ⟨x, hxS⟩ with h | h | h
            · left; exact Finset.mem_map.mpr ⟨⟨x, hxS⟩, h, rfl⟩
            · right; left; exact Finset.mem_map.mpr ⟨⟨x, hxS⟩, h, rfl⟩
            · right; right; exact Finset.mem_map.mpr ⟨⟨x, hxS⟩, h, rfl⟩
          have hAdown' : ∀ a ∈ A, ∀ x ∈ l, l.idxOf x < l.idxOf a →
              (diagramGraph (valMatrix q)).Adj x a → x ∈ A := fun a ha x hx hidx hadj ↦ by
            have hxS : x ∈ S := hl ▸ List.mem_toFinset.mpr hx
            rcases Finset.mem_map.mp ha with ⟨aS, haAS, haeq⟩
            have hidx' : l.idxOf (⟨x, hxS⟩ : S).1 < l.idxOf aS.1 := by
              change l.idxOf x < l.idxOf (emb aS)
              rw [haeq]; exact hidx
            have hadjS : GS.Adj ⟨x, hxS⟩ aS := by
              change (diagramGraph (valMatrix q)).Adj x aS.1
              have haeq' : aS.1 = a := haeq
              rw [haeq']; exact hadj
            exact Finset.mem_map.mpr
              ⟨⟨x, hxS⟩, hAdown aS haAS ⟨x, hxS⟩ ((hlt_idx ⟨x, hxS⟩ aS).mpr hidx') hadjS, rfl⟩
          have hCup' : ∀ c ∈ C, ∀ y ∈ l, l.idxOf c < l.idxOf y →
              (diagramGraph (valMatrix q)).Adj c y → y ∈ C := fun c hc y hy hidx hadj ↦ by
            have hyS : y ∈ S := hl ▸ List.mem_toFinset.mpr hy
            rcases Finset.mem_map.mp hc with ⟨cS, hcCS, hceq⟩
            have hidx' : l.idxOf cS.1 < l.idxOf (⟨y, hyS⟩ : S).1 := by
              change l.idxOf (emb cS) < l.idxOf y
              rw [hceq]; exact hidx
            have hadjS : GS.Adj cS ⟨y, hyS⟩ := by
              change (diagramGraph (valMatrix q)).Adj cS.1 y
              have hceq' : cS.1 = c := hceq
              rw [hceq']; exact hadj
            exact Finset.mem_map.mpr
              ⟨⟨y, hyS⟩, hCup cS hcCS ⟨y, hyS⟩ ((hlt_idx cS ⟨y, hyS⟩).mpr hidx') hadjS, rfl⟩
          rcases split_three_filter_prod_ι_eq_smul q A B C hdisjAB hdisjBC hdisjCA l hnodup
            hcovABC hAdown' hCup' with ⟨c, _, hsplit⟩
          have hcard_sum : AS.card + BS.card + CS.card = k := by
            have hU : AS ∪ BS ∪ CS = Finset.univ := by
              ext x; simp [hcov x]
            have hdisjAB_C : Disjoint (AS ∪ BS) CS :=
              Finset.disjoint_union_left.mpr ⟨hCA.symm, hBC⟩
            have hcu := Finset.card_union_of_disjoint hdisjAB_C
            rw [Finset.card_union_of_disjoint hAB, hU, Finset.card_univ] at hcu
            have hcardS : Fintype.card S = k := by simpa [Fintype.card_coe] using hSk
            exact hcu.symm.trans hcardS
          have hposA := Finset.Nonempty.card_pos hAne
          have hposB := Finset.Nonempty.card_pos hBne
          have hposC := Finset.Nonempty.card_pos hCne
          have hltA : AS.card < k := by omega
          have hltB : BS.card < k := by omega
          have hltC : CS.card < k := by omega
          have hltAB : (AS ∪ BS).card < k := by
            rw [Finset.card_union_of_disjoint hAB]; omega
          have hltBC : (BS ∪ CS).card < k := by
            rw [Finset.card_union_of_disjoint hBC]; omega
          have hltCA : (CS ∪ AS).card < k := by
            rw [Finset.card_union_of_disjoint hCA]; omega
          have hmemA := hmem_of_filter hAne hcA hltA
          have hmemB := hmem_of_filter hBne hcB hltB
          have hmemC := hmem_of_filter hCne hcC hltC
          have hpair : ∀ {X Y : Finset S} {lX lY : List I},
              X.Nonempty → Y.Nonempty → Disjoint X Y →
              IsInducedConnected GS (X ∪ Y) → (X ∪ Y).card < k →
              lX.Nodup → lX.toFinset = X.map emb →
              lY.Nodup → lY.toFinset = Y.map emb →
              (lX.map (ι (valMatrix q))).prod ∈ braidedLieSubalgebra (valMatrix q) →
              (lY.map (ι (valMatrix q))).prod ∈ braidedLieSubalgebra (valMatrix q) →
              (lX.map (ι (valMatrix q))).prod * (lY.map (ι (valMatrix q))).prod ∈
                braidedLieSubalgebra (valMatrix q) := by
            intro X Y lX lY hXne _ hXY hcXY hXYlt hlXn hlXf hlYn hlYf _ _
            have hmem_lX_Y : ∀ z ∈ lX, z ∉ lY := fun z hzX hzY ↦
              Finset.disjoint_left.mp ((Finset.disjoint_map emb).mpr hXY)
                (hlXf ▸ List.mem_toFinset.mpr hzX) (hlYf ▸ List.mem_toFinset.mpr hzY)
            have hconc_nd : (lX ++ lY).Nodup :=
              List.nodup_append.mpr ⟨hlXn, hlYn, fun a ha b hb hab ↦ hmem_lX_Y a ha (hab ▸ hb)⟩
            have hconc_toF : (lX ++ lY).toFinset = (X ∪ Y).map emb := by
              rw [List.toFinset_append, hlXf, hlYf, Finset.map_union]
            have hne_XY : (X ∪ Y).Nonempty :=
              ⟨hXne.choose, Finset.mem_union_left Y hXne.choose_spec⟩
            have hmem_conc : ((lX ++ lY).map (ι (valMatrix q))).prod ∈
                braidedLieSubalgebra (valMatrix q) :=
              ih ((X ∪ Y).map emb).card (by simpa [Finset.card_map] using hXYlt)
                ((X ∪ Y).map emb) rfl hne_XY.map
                (isInducedConnected_subtype_map hcXY) (lX ++ lY) hconc_nd hconc_toF
            simpa [List.map_append, List.prod_append] using hmem_conc
          have hfnA := filter_nodup_toFinset hnodup (fun z ↦ decide (z ∈ A)) A hsub_of_map
            fun a _ ↦ by simp
          have hfnB := filter_nodup_toFinset hnodup (fun z ↦ decide (z ∈ B)) B hsub_of_map
            fun a _ ↦ by simp
          have hfnC := filter_nodup_toFinset hnodup (fun z ↦ decide (z ∈ C)) C hsub_of_map
            fun a _ ↦ by simp
          have hAB_mem := hpair hAne hBne hAB hcAB hltAB hfnA.1 hfnA.2 hfnB.1 hfnB.2 hmemA hmemB
          have hBC_mem := hpair hBne hCne hBC hcBC hltBC hfnB.1 hfnB.2 hfnC.1 hfnC.2 hmemB hmemC
          have hCA_mem := hpair hCne hAne hCA hcCA hltCA hfnC.1 hfnC.2 hfnA.1 hfnA.2 hmemC hmemA
          have hm_disj :
              bichar (valMatrix q) (wordMultiDeg (FreeMonoid.ofList (l.filter (· ∈ A))))
                (wordMultiDeg (FreeMonoid.ofList (l.filter (· ∈ B)))) *
              bichar (valMatrix q) (wordMultiDeg (FreeMonoid.ofList (l.filter (· ∈ B))))
                (wordMultiDeg (FreeMonoid.ofList (l.filter (· ∈ A)))) ≠ 1 ∨
              bichar (valMatrix q) (wordMultiDeg (FreeMonoid.ofList (l.filter (· ∈ B))))
                (wordMultiDeg (FreeMonoid.ofList (l.filter (· ∈ C)))) *
              bichar (valMatrix q) (wordMultiDeg (FreeMonoid.ofList (l.filter (· ∈ C))))
                (wordMultiDeg (FreeMonoid.ofList (l.filter (· ∈ B)))) ≠ 1 ∨
              bichar (valMatrix q) (wordMultiDeg (FreeMonoid.ofList (l.filter (· ∈ C))))
                (wordMultiDeg (FreeMonoid.ofList (l.filter (· ∈ A)))) *
              bichar (valMatrix q) (wordMultiDeg (FreeMonoid.ofList (l.filter (· ∈ A))))
                (wordMultiDeg (FreeMonoid.ofList (l.filter (· ∈ C)))) ≠ 1 := by
            rcases hedge with h12 | h23 | h31
            · left
              exact bichar_nodup_filter_prod q hnodup A B hdisjAB hsub_of_map hsub_of_map
                (huniq_lift h12)
            · right; left
              exact bichar_nodup_filter_prod q hnodup B C hdisjBC hsub_of_map hsub_of_map
                (huniq_lift h23)
            · right; right
              exact bichar_nodup_filter_prod q hnodup C A hdisjCA hsub_of_map hsub_of_map
                (huniq_lift h31)
          have h3prod := mul_three_mem_braidedLieSubalgebra q
            (list_prod_ι_mem_multiDegSubmodule' _ _) (list_prod_ι_mem_multiDegSubmodule' _ _)
            (list_prod_ι_mem_multiDegSubmodule' _ _)
            hmemA hmemB hmemC hAB_mem hBC_mem hCA_mem hm_disj
          rw [hsplit]
          exact (braidedLieSubalgebra _).smul_mem c h3prod

/-- Any squarefree monomial over a nonempty connected component of `diagramGraph (valMatrix q)`
lies in `braidedLieSubalgebra (valMatrix q)`. -/
theorem list_prod_ι_mem_braidedLieSubalgebra_of_connected (q : Matrix I I Fˣ)
    {S : Finset I} (hSne : S.Nonempty) (hSconn : IsInducedConnected (diagramGraph (valMatrix q)) S)
    {l : List I} (hnodup : l.Nodup) (hl : let _ := Classical.decEq I; l.toFinset = S) :
    (l.map (ι (valMatrix q))).prod ∈ braidedLieSubalgebra (valMatrix q) := by
  classical
  exact list_prod_ι_mem_of_connected_subtype q S.card S rfl hSne hSconn l hnodup
    (by convert hl)

end ConnectedSquarefreeMonomial

/-! ### 4. Graph realization (Section 1, lines 147–149) -/

section GraphRealization

/-- Realizing a simple graph `G : SimpleGraph I` as the pure generalized Dynkin graph of a
diagonal braiding matrix `graphBraiding F G` over a field `F` with `(2 : F) ≠ 0` and `(4 : F) ≠ 1`
(as in `arXiv:1810.05951` lines 147–149). -/
noncomputable def graphBraiding (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) {I : Type*}
    (G : SimpleGraph I) : Matrix I I Fˣ := by
  classical
  exact Matrix.of fun i j ↦ if G.Adj i j ∨ i = j then Units.mk0 (2 : F) h2 else 1

theorem graphBraiding_def (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) {I : Type*}
    (G : SimpleGraph I) :
    graphBraiding F h2 G =
      @Matrix.of I I Fˣ (fun i j ↦ by
        classical exact if G.Adj i j ∨ i = j then Units.mk0 (2 : F) h2 else 1) := rfl

theorem graphBraiding_diag (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) {I : Type*}
    (G : SimpleGraph I) (i : I) :
    (graphBraiding F h2 G i i : F) = 2 := by
  classical
  simp [graphBraiding]

/-- Over a field `F` with `(2 : F) ≠ 0` and `(2 : F) * 2 ≠ 1` (in particular any `CharZero F`),
the pure generalized Dynkin graph of `graphBraiding F h2 G` equals `G`. -/
theorem diagramGraph_graphBraiding {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (h4 : (2 : F) * 2 ≠ 1) {I : Type*} (G : SimpleGraph I) :
    diagramGraph (valMatrix (graphBraiding F h2 G)) = G := by
  classical
  ext i j
  rw [diagramGraph_adj, mutualBraiding_def, valMatrix_apply, valMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases hadj : G.Adj i j
    · have hadj' : G.Adj j i := hadj.symm
      simp [graphBraiding, hij, hadj, hadj', h4]
    · have hadj' : ¬ G.Adj j i := fun h ↦ hadj h.symm
      have hji : j ≠ i := fun h ↦ hij h.symm
      simp [graphBraiding, hij, hji, hadj, hadj']

end GraphRealization

/-! ### 5. Theorem `6.1` on `NicholsAlgebra` -/

section Theorem61

variable {I F : Type*} [Field F]

private lemma walk_induce_of_connectedComponent {G : SimpleGraph I}
    {c : G.ConnectedComponent} {S : Finset I} (hS : (S : Set I) = c.supp)
    {a b : I} (ha : a ∈ S) (hb : b ∈ S) :
    Nonempty ((G.induce (S : Set I)).Walk ⟨a, ha⟩ ⟨b, hb⟩) := by
  classical
  have hac : G.connectedComponentMk a = c := by
    rw [← c.mem_supp_iff, ← hS]; exact ha
  have hbc : G.connectedComponentMk b = c := by
    rw [← c.mem_supp_iff, ← hS]; exact hb
  have hreach : G.Reachable a b := SimpleGraph.ConnectedComponent.eq.mp (hac.trans hbc.symm)
  obtain ⟨w⟩ := hreach
  have hw_supp : ∀ z ∈ w.support, z ∈ (S : Set I) := fun z hz ↦ by
    have hrz : G.Reachable a z := ⟨w.takeUntil z hz⟩
    have hzc : G.connectedComponentMk z = c :=
      (SimpleGraph.ConnectedComponent.eq.mpr hrz.symm).trans hac
    rw [hS]
    exact (c.mem_supp_iff z).mpr hzc
  exact ⟨w.induce (S : Set I) hw_supp⟩

private lemma list_prod_ι_mem_braidedLieSubalgebra_iff_connected_aux
    (q : Matrix I I Fˣ) {S : Finset I} (hSne : S.Nonempty)
    (hSconn : IsInducedConnected (diagramGraph (valMatrix q)) S) :
    ∃ v : NicholsAlgebra (valMatrix q),
      IsMonomial (valMatrix q) v ∧ v ≠ 0 ∧ v ∈ braidedLieSubalgebra (valMatrix q) ∧
      monomialSupport (valMatrix q) v = S := by
  classical
  obtain ⟨l, hnodup, hl⟩ := S.exists_list_nodup_eq
  refine ⟨(l.map (ι (valMatrix q))).prod, isMonomial_list_prod _ l,
    list_prod_ι_ne_zero_of_nodup (valMatrix q) hnodup,
    list_prod_ι_mem_braidedLieSubalgebra_of_connected q hSne hSconn hnodup hl, ?_⟩
  rw [monomialSupport_list_prod (valMatrix q) (list_prod_ι_ne_zero_of_nodup _ hnodup), hl]

/-- **Theorem `6.1`(i)** (, `main.tex` line 155): for any nonzero monomial `u` in
`NicholsAlgebra (valMatrix q)` on a finite index type `I`, the induced subgraph `Γ(u)` is a
connected component of `Γ(V) = diagramGraph (valMatrix q)` if and only if
`μ(u) = monomialSupport (valMatrix q) u` is a maximal element under `⊆` in
`{μ(v) | v is a nonzero monomial in L(V)}`. -/
theorem theorem_6_1_i [Finite I] (q : Matrix I I Fˣ)
    {u : NicholsAlgebra (valMatrix q)} (hu_mono : IsMonomial (valMatrix q) u) (hu_ne : u ≠ 0) :
    (∃ c : (diagramGraph (valMatrix q)).ConnectedComponent,
      (monomialSupport (valMatrix q) u : Set I) = c.supp) ↔
      (∃ v ∈ braidedLieSubalgebra (valMatrix q),
        IsMonomial (valMatrix q) v ∧ v ≠ 0 ∧
        monomialSupport (valMatrix q) v = monomialSupport (valMatrix q) u) ∧
      ∀ v ∈ braidedLieSubalgebra (valMatrix q),
        IsMonomial (valMatrix q) v → v ≠ 0 →
        monomialSupport (valMatrix q) u ⊆ monomialSupport (valMatrix q) v →
        monomialSupport (valMatrix q) v = monomialSupport (valMatrix q) u := by
  classical
  let _ := Fintype.ofFinite I
  rcases hu_mono with ⟨lu, rfl⟩
  rw [monomialSupport_list_prod (valMatrix q) hu_ne]
  constructor
  · rintro ⟨c, hc⟩
    have hSne : lu.toFinset.Nonempty := by
      obtain ⟨x, hx⟩ := c.nonempty_supp
      rw [← hc, Finset.mem_coe] at hx
      exact ⟨x, hx⟩
    have hSconn : IsInducedConnected (diagramGraph (valMatrix q)) lu.toFinset := by
      have : Nonempty (lu.toFinset : Set I) := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
      exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ walk_induce_of_connectedComponent hc ha hb⟩
    obtain ⟨v₀, hv₀_mono, hv₀_ne, hv₀_mem, hv₀_supp⟩ :=
      list_prod_ι_mem_braidedLieSubalgebra_iff_connected_aux q hSne hSconn
    refine ⟨⟨v₀, hv₀_mem, hv₀_mono, hv₀_ne, hv₀_supp⟩, ?_⟩
    rintro v hv_mem ⟨lv, rfl⟩ hv_ne hsub
    rw [monomialSupport_list_prod (valMatrix q) hv_ne] at hsub ⊢
    obtain ⟨_, hv_conn⟩ := isConnected_monomialSupport_of_mem_braidedLieSubalgebra
      (valMatrix q) hv_mem hv_ne
    ext z
    constructor
    · intro hz
      obtain ⟨w⟩ := hv_conn.preconnected ⟨z, hz⟩ ⟨hSne.choose, hsub hSne.choose_spec⟩
      have hw_reach : (diagramGraph (valMatrix q)).Reachable z hSne.choose :=
        ⟨w.map ⟨Subtype.val, fun h ↦ h⟩⟩
      have hzc : (diagramGraph (valMatrix q)).connectedComponentMk z = c := by
        calc (diagramGraph (valMatrix q)).connectedComponentMk z
            = (diagramGraph (valMatrix q)).connectedComponentMk hSne.choose :=
                SimpleGraph.ConnectedComponent.eq.mpr hw_reach
          _ = c := by
              rw [← c.mem_supp_iff, ← hc, Finset.mem_coe]; exact hSne.choose_spec
      rw [← Finset.mem_coe, hc]
      exact (c.mem_supp_iff z).mpr hzc
    · exact fun hz ↦ hsub hz
  · rintro ⟨⟨v, hv_mem, ⟨lv, rfl⟩, hv_ne, hv_supp⟩, hmax⟩
    rw [monomialSupport_list_prod (valMatrix q) hv_ne] at hv_supp
    obtain ⟨hv_ne_supp, hv_conn⟩ :=
      isConnected_monomialSupport_of_mem_braidedLieSubalgebra (valMatrix q) hv_mem hv_ne
    have hSne : lu.toFinset.Nonempty := hv_supp ▸ hv_ne_supp
    let a₀ := hSne.choose
    let c := (diagramGraph (valMatrix q)).connectedComponentMk a₀
    have hc_sub : (lu.toFinset : Set I) ⊆ c.supp := fun x hx ↦ by
      rw [← hv_supp] at hx
      have hx' : x ∈ lv.toFinset := hx
      have ha₀' : a₀ ∈ lv.toFinset := hv_supp ▸ hSne.choose_spec
      obtain ⟨w⟩ := hv_conn.preconnected ⟨x, hx'⟩ ⟨a₀, ha₀'⟩
      have hreach : (diagramGraph (valMatrix q)).Reachable x a₀ :=
        ⟨w.map ⟨Subtype.val, fun h ↦ h⟩⟩
      exact (c.mem_supp_iff x).mpr (SimpleGraph.ConnectedComponent.eq.mpr hreach)
    let cFin : Finset I := Finset.univ.filter fun x ↦ x ∈ c.supp
    have hcFin_coe : (cFin : Set I) = c.supp := by
      ext x; simp [cFin]
    have ha₀_cFin : a₀ ∈ cFin := by
      rw [← Finset.mem_coe, hcFin_coe]
      exact (c.mem_supp_iff a₀).mpr rfl
    have hcFin_ne : cFin.Nonempty := ⟨a₀, ha₀_cFin⟩
    have hcFin_conn : IsInducedConnected (diagramGraph (valMatrix q)) cFin := by
      have : Nonempty (cFin : Set I) := ⟨⟨a₀, ha₀_cFin⟩⟩
      exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ walk_induce_of_connectedComponent hcFin_coe ha hb⟩
    obtain ⟨vc, hvc_mono, hvc_ne, hvc_mem, hvc_supp⟩ :=
      list_prod_ι_mem_braidedLieSubalgebra_iff_connected_aux q hcFin_ne hcFin_conn
    have hlu_sub_cFin : lu.toFinset ⊆ cFin := fun x hx ↦ by
      rw [← Finset.mem_coe, hcFin_coe]
      exact hc_sub hx
    have heq := hmax vc hvc_mem hvc_mono hvc_ne (hvc_supp ▸ hlu_sub_cFin)
    rw [hvc_supp] at heq
    refine ⟨c, ?_⟩
    rw [← heq, hcFin_coe]

/-- **Theorem `6.1`(ii)** (, `main.tex` lines 158–166) on any finite index type `I`:
connectedness of `diagramGraph (valMatrix q)` is equivalent to `(l.map (ι _)).prod ∈ L(V)` for any
(or some) spanning `Nodup` list `l`, and to existence of a nonzero monomial `u ∈ L(V)` with
`(monomialSupport (valMatrix q) u).card = Fintype.card I`. -/
theorem theorem_6_1_ii [Fintype I] (q : Matrix I I Fˣ) :
    let Γ := diagramGraph (valMatrix q)
    (Γ.Connected ↔ ∀ l : List I, l.Nodup → (let _ := Classical.decEq I; l.toFinset = Finset.univ) →
        (l.map (ι (valMatrix q))).prod ∈ braidedLieSubalgebra (valMatrix q)) ∧
    ((∀ l : List I, l.Nodup → (let _ := Classical.decEq I; l.toFinset = Finset.univ) →
        (l.map (ι (valMatrix q))).prod ∈ braidedLieSubalgebra (valMatrix q)) ↔
      ∃ l : List I, l.Nodup ∧ (let _ := Classical.decEq I; l.toFinset = Finset.univ) ∧
        (l.map (ι (valMatrix q))).prod ∈ braidedLieSubalgebra (valMatrix q)) ∧
    ((∃ l : List I, l.Nodup ∧ (let _ := Classical.decEq I; l.toFinset = Finset.univ) ∧
        (l.map (ι (valMatrix q))).prod ∈ braidedLieSubalgebra (valMatrix q)) ↔
      ∃ u ∈ braidedLieSubalgebra (valMatrix q), IsMonomial (valMatrix q) u ∧ u ≠ 0 ∧
        (monomialSupport (valMatrix q) u).card = Fintype.card I) := by
  classical
  intro Γ
  have hAB : Γ.Connected →
      ∀ l : List I, l.Nodup → (let _ := Classical.decEq I; l.toFinset = Finset.univ) →
        (l.map (ι (valMatrix q))).prod ∈ braidedLieSubalgebra (valMatrix q) := by
    intro hconn l hnodup hl
    have hSne : (Finset.univ : Finset I).Nonempty := by
      have := hconn.nonempty
      exact Finset.univ_nonempty
    have hSconn : IsInducedConnected Γ Finset.univ := by
      have : Nonempty ((Finset.univ : Finset I) : Set I) :=
        ⟨⟨hSne.choose, Finset.mem_univ _⟩⟩
      refine ⟨fun ⟨a, _⟩ ⟨b, _⟩ ↦ ?_⟩
      obtain ⟨w⟩ := hconn.preconnected a b
      exact ⟨w.induce _ fun _ _ ↦ Finset.mem_univ _⟩
    exact list_prod_ι_mem_braidedLieSubalgebra_of_connected q hSne hSconn hnodup (by convert hl)
  have hBC : (∀ l : List I, l.Nodup → (let _ := Classical.decEq I; l.toFinset = Finset.univ) →
        (l.map (ι (valMatrix q))).prod ∈ braidedLieSubalgebra (valMatrix q)) →
      ∃ l : List I, l.Nodup ∧ (let _ := Classical.decEq I; l.toFinset = Finset.univ) ∧
        (l.map (ι (valMatrix q))).prod ∈ braidedLieSubalgebra (valMatrix q) := by
    intro hforall
    obtain ⟨l, hnodup, hl⟩ := (Finset.univ : Finset I).exists_list_nodup_eq
    exact ⟨l, hnodup, by convert hl, hforall l hnodup (by convert hl)⟩
  have hCD : (∃ l : List I, l.Nodup ∧ (let _ := Classical.decEq I; l.toFinset = Finset.univ) ∧
        (l.map (ι (valMatrix q))).prod ∈ braidedLieSubalgebra (valMatrix q)) →
      ∃ u ∈ braidedLieSubalgebra (valMatrix q), IsMonomial (valMatrix q) u ∧ u ≠ 0 ∧
        (monomialSupport (valMatrix q) u).card = Fintype.card I := by
    rintro ⟨l, hnodup, hl, hmem⟩
    have hne := list_prod_ι_ne_zero_of_nodup (valMatrix q) hnodup
    refine ⟨(l.map (ι (valMatrix q))).prod, hmem, isMonomial_list_prod _ l, hne, ?_⟩
    rw [monomialSupport_list_prod (valMatrix q) hne]
    convert congrArg Finset.card hl
    simp
  have hDA : (∃ u ∈ braidedLieSubalgebra (valMatrix q), IsMonomial (valMatrix q) u ∧ u ≠ 0 ∧
        (monomialSupport (valMatrix q) u).card = Fintype.card I) → Γ.Connected := by
    rintro ⟨u, hu_mem, ⟨l, rfl⟩, hu_ne, hcard⟩
    rw [monomialSupport_list_prod (valMatrix q) hu_ne] at hcard
    have hto : l.toFinset = Finset.univ := Finset.eq_univ_of_card l.toFinset hcard
    obtain ⟨hne, hconn⟩ :=
      isConnected_monomialSupport_of_mem_braidedLieSubalgebra (valMatrix q) hu_mem hu_ne
    have : Nonempty I := ⟨hne.choose⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨w⟩ := hconn.preconnected ⟨a, hto ▸ Finset.mem_univ a⟩ ⟨b, hto ▸ Finset.mem_univ b⟩
    exact ⟨w.map ⟨Subtype.val, fun h ↦ h⟩⟩
  exact ⟨⟨hAB, fun h ↦ hDA (hCD (hBC h))⟩,
    ⟨hBC, fun h ↦ hAB (hDA (hCD h))⟩,
    ⟨hCD, fun h ↦ hBC (hAB (hDA h))⟩⟩

/-- **Theorem `6.1`(ii)** (, `main.tex` lines 158–166) specialized to `Fin n` matching
verbatim conditions `(a)` `Γ(V)` connected, `(b)` `x_n x_{n-1} ⋯ x_1 ∈ L(V)`,
`(c)` `x_1 x_2 ⋯ x_n ∈ L(V)`, and `(d)` `∃` nonzero monomial `u ∈ L(V)` with `|μ(u)| = n`. -/
theorem theorem_6_1_ii_fin (n : ℕ) (q : Matrix (Fin n) (Fin n) Fˣ) :
    let Γ := diagramGraph (valMatrix q)
    let prodForward := ((List.finRange n).map (ι (valMatrix q))).prod
    let prodReverse := (((List.finRange n).reverse).map (ι (valMatrix q))).prod
    (Γ.Connected ↔ prodReverse ∈ braidedLieSubalgebra (valMatrix q)) ∧
    (prodReverse ∈ braidedLieSubalgebra (valMatrix q) ↔
      prodForward ∈ braidedLieSubalgebra (valMatrix q)) ∧
    (prodForward ∈ braidedLieSubalgebra (valMatrix q) ↔
      ∃ u ∈ braidedLieSubalgebra (valMatrix q), IsMonomial (valMatrix q) u ∧ u ≠ 0 ∧
        (monomialSupport (valMatrix q) u).card = n) := by
  classical
  intro Γ prodForward prodReverse
  have hmain := theorem_6_1_ii q
  have hnd_fwd : (List.finRange n).Nodup := List.nodup_finRange n
  have htf_fwd : (List.finRange n).toFinset = Finset.univ := by
    ext x; simp
  have hnd_rev : (List.finRange n).reverse.Nodup := List.nodup_reverse.mpr hnd_fwd
  have htf_rev : (List.finRange n).reverse.toFinset = Finset.univ := by
    ext x; simp
  have hA_B : Γ.Connected → prodReverse ∈ braidedLieSubalgebra (valMatrix q) := fun h ↦
    hmain.1.mp h (List.finRange n).reverse hnd_rev (by convert htf_rev)
  have hB_D : prodReverse ∈ braidedLieSubalgebra (valMatrix q) →
      ∃ u ∈ braidedLieSubalgebra (valMatrix q), IsMonomial (valMatrix q) u ∧ u ≠ 0 ∧
        (monomialSupport (valMatrix q) u).card = n := fun h ↦ by
    simpa [Fintype.card_fin] using hmain.2.2.mp ⟨_, hnd_rev, by convert htf_rev, h⟩
  have hC_D : prodForward ∈ braidedLieSubalgebra (valMatrix q) →
      ∃ u ∈ braidedLieSubalgebra (valMatrix q), IsMonomial (valMatrix q) u ∧ u ≠ 0 ∧
        (monomialSupport (valMatrix q) u).card = n := fun h ↦ by
    simpa [Fintype.card_fin] using hmain.2.2.mp ⟨_, hnd_fwd, by convert htf_fwd, h⟩
  have hD_A : (∃ u ∈ braidedLieSubalgebra (valMatrix q), IsMonomial (valMatrix q) u ∧ u ≠ 0 ∧
      (monomialSupport (valMatrix q) u).card = n) → Γ.Connected := fun h ↦
    hmain.1.mpr (hmain.2.1.mpr (hmain.2.2.mpr (by simpa [Fintype.card_fin] using h)))
  have hB_A : prodReverse ∈ braidedLieSubalgebra (valMatrix q) → Γ.Connected := fun h ↦
    hD_A (hB_D h)
  have hA_C : Γ.Connected → prodForward ∈ braidedLieSubalgebra (valMatrix q) := fun h ↦
    hmain.1.mp h (List.finRange n) hnd_fwd (by convert htf_fwd)
  have hB_C : prodReverse ∈ braidedLieSubalgebra (valMatrix q) →
      prodForward ∈ braidedLieSubalgebra (valMatrix q) := fun h ↦ hA_C (hB_A h)
  exact ⟨⟨hA_B, hB_A⟩, ⟨hB_C, fun h ↦ hA_B (hD_A (hC_D h))⟩,
    ⟨hC_D, fun h ↦ hA_C (hD_A h)⟩⟩

end Theorem61

/-! ### 6. Coordinate-free transport to `BraidedNicholsAlgebra F V` -/

section BraidedSpaceTheorem61

variable {I F V : Type*} [Field F] [AddCommGroup V] [Module F V] [BraidedVectorSpace F V]

/-- **Theorem `6.1`(i)** transported to `BraidedNicholsAlgebra F V` under a diagonal basis `b`
with braiding matrix `valMatrix q`. -/
theorem theorem_6_1_i_space [Finite I] (b : Module.Basis I F V) (q : Matrix I I Fˣ)
    (hdiag : IsDiagonalBraiding b (valMatrix q))
    {u : BraidedNicholsAlgebra F V}
    (hu_mono : IsMonomial (valMatrix q) (BraidedNicholsAlgebra.equivDiagonalNichols b
      (valMatrix q) hdiag u))
    (hu_ne : u ≠ 0) :
    let e := BraidedNicholsAlgebra.equivDiagonalNichols b (valMatrix q) hdiag
    (∃ c : (diagramGraph (valMatrix q)).ConnectedComponent,
      (monomialSupport (valMatrix q) (e u) : Set I) = c.supp) ↔
      (∃ v ∈ braidedLieSubalgebraSpace b q hdiag,
        IsMonomial (valMatrix q) (e v) ∧ v ≠ 0 ∧
        monomialSupport (valMatrix q) (e v) = monomialSupport (valMatrix q) (e u)) ∧
      ∀ v ∈ braidedLieSubalgebraSpace b q hdiag,
        IsMonomial (valMatrix q) (e v) → v ≠ 0 →
        monomialSupport (valMatrix q) (e u) ⊆ monomialSupport (valMatrix q) (e v) →
        monomialSupport (valMatrix q) (e v) = monomialSupport (valMatrix q) (e u) := by
  intro e
  have heu_ne : e u ≠ 0 := by rwa [map_ne_zero_iff e e.injective]
  have hm := theorem_6_1_i q hu_mono heu_ne
  constructor
  · intro h
    rcases hm.mp h with ⟨⟨v', hv'_mem, hv'_mono, hv'_ne, hv'_supp⟩, hmax⟩
    refine ⟨⟨e.symm v', ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa [mem_braidedLieSubalgebraSpace_iff, e] using hv'_mem
    · simpa [e] using hv'_mono
    · simp [e, hv'_ne]
    · simpa [e] using hv'_supp
    · intro v hv_mem hv_mono hv_ne hsub
      exact hmax (e v) ((mem_braidedLieSubalgebraSpace_iff b q hdiag v).mp hv_mem) hv_mono
        (by rwa [map_ne_zero_iff e e.injective]) hsub
  · rintro ⟨⟨v, hv_mem, hv_mono, hv_ne, hv_supp⟩, hmax⟩
    refine hm.mpr ⟨⟨e v, (mem_braidedLieSubalgebraSpace_iff b q hdiag v).mp hv_mem, hv_mono,
      by rwa [map_ne_zero_iff e e.injective], hv_supp⟩, ?_⟩
    intro v' hv'_mem hv'_mono hv'_ne hsub
    simpa [e] using hmax (e.symm v')
      (by simpa [mem_braidedLieSubalgebraSpace_iff, e] using hv'_mem)
      (by simpa [e] using hv'_mono) (by simp [e, hv'_ne]) (by simpa [e] using hsub)

/-- **Theorem `6.1`(ii)** transported to `BraidedNicholsAlgebra F V` with
`|μ(u)| = Module.finrank F V`. -/
theorem theorem_6_1_ii_space [Fintype I] (b : Module.Basis I F V) (q : Matrix I I Fˣ)
    (hdiag : IsDiagonalBraiding b (valMatrix q)) :
    let e := BraidedNicholsAlgebra.equivDiagonalNichols b (valMatrix q) hdiag
    let Γ := diagramGraph (valMatrix q)
    (Γ.Connected ↔ ∀ l : List I, l.Nodup → (let _ := Classical.decEq I; l.toFinset = Finset.univ) →
        (l.map (fun i ↦ BraidedNicholsAlgebra.ι F V (b i))).prod ∈
          braidedLieSubalgebraSpace b q hdiag) ∧
    ((∀ l : List I, l.Nodup → (let _ := Classical.decEq I; l.toFinset = Finset.univ) →
        (l.map (fun i ↦ BraidedNicholsAlgebra.ι F V (b i))).prod ∈
          braidedLieSubalgebraSpace b q hdiag) ↔
      ∃ l : List I, l.Nodup ∧ (let _ := Classical.decEq I; l.toFinset = Finset.univ) ∧
        (l.map (fun i ↦ BraidedNicholsAlgebra.ι F V (b i))).prod ∈
          braidedLieSubalgebraSpace b q hdiag) ∧
    ((∃ l : List I, l.Nodup ∧ (let _ := Classical.decEq I; l.toFinset = Finset.univ) ∧
        (l.map (fun i ↦ BraidedNicholsAlgebra.ι F V (b i))).prod ∈
          braidedLieSubalgebraSpace b q hdiag) ↔
      ∃ u ∈ braidedLieSubalgebraSpace b q hdiag, IsMonomial (valMatrix q) (e u) ∧ u ≠ 0 ∧
        (monomialSupport (valMatrix q) (e u)).card = Module.finrank F V) := by
  classical
  intro e Γ
  have hmain := theorem_6_1_ii q
  have he_prod : ∀ l : List I,
      e (l.map (fun i ↦ BraidedNicholsAlgebra.ι F V (b i))).prod =
        (l.map (ι (valMatrix q))).prod := fun l ↦ by
    induction l with
    | nil => simp
    | cons a l ih => simp [e, ih]
  have hmem_iff : ∀ l : List I,
      (l.map (fun i ↦ BraidedNicholsAlgebra.ι F V (b i))).prod ∈
        braidedLieSubalgebraSpace b q hdiag ↔
      (l.map (ι (valMatrix q))).prod ∈ braidedLieSubalgebra (valMatrix q) := fun l ↦ by
    rw [mem_braidedLieSubalgebraSpace_iff, he_prod]
  have hrank : Module.finrank F V = Fintype.card I := Module.finrank_eq_card_basis b
  have hex_iff : (∃ u ∈ braidedLieSubalgebraSpace b q hdiag, IsMonomial (valMatrix q) (e u) ∧
        u ≠ 0 ∧ (monomialSupport (valMatrix q) (e u)).card = Module.finrank F V) ↔
      ∃ u ∈ braidedLieSubalgebra (valMatrix q), IsMonomial (valMatrix q) u ∧ u ≠ 0 ∧
        (monomialSupport (valMatrix q) u).card = Fintype.card I := by
    rw [hrank]
    constructor
    · rintro ⟨u, hu_mem, hu_mono, hu_ne, hcard⟩
      exact ⟨e u, (mem_braidedLieSubalgebraSpace_iff b q hdiag u).mp hu_mem, hu_mono,
        by rwa [map_ne_zero_iff e e.injective], hcard⟩
    · rintro ⟨u', hu'_mem, hu'_mono, hu'_ne, hcard⟩
      exact ⟨e.symm u', by simpa [mem_braidedLieSubalgebraSpace_iff, e] using hu'_mem,
        by simpa [e] using hu'_mono, by simp [e, hu'_ne], by simpa [e] using hcard⟩
  have hforall_iff : (∀ l : List I, l.Nodup → (l.toFinset = Finset.univ) →
        (l.map (fun i ↦ BraidedNicholsAlgebra.ι F V (b i))).prod ∈
          braidedLieSubalgebraSpace b q hdiag) ↔
      (∀ l : List I, l.Nodup → (l.toFinset = Finset.univ) →
        (l.map (ι (valMatrix q))).prod ∈ braidedLieSubalgebra (valMatrix q)) := by
    simp only [hmem_iff]
  have hexL_iff : (∃ l : List I, l.Nodup ∧ (l.toFinset = Finset.univ) ∧
        (l.map (fun i ↦ BraidedNicholsAlgebra.ι F V (b i))).prod ∈
          braidedLieSubalgebraSpace b q hdiag) ↔
      (∃ l : List I, l.Nodup ∧ (l.toFinset = Finset.univ) ∧
        (l.map (ι (valMatrix q))).prod ∈ braidedLieSubalgebra (valMatrix q)) := by
    simp only [hmem_iff]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hforall_iff] using hmain.1
  · simpa only [hforall_iff, hexL_iff] using hmain.2.1
  · simpa only [hexL_iff, hex_iff] using hmain.2.2

end BraidedSpaceTheorem61

/-! ### 7. Intended-domain joint non-vacuity witness -/

section NonVacuity

/-- Concrete non-degenerate intended-domain witness (`Fin 3` path graph over `ℚ` with braiding
matrix constructed by `graphBraiding`): `diagramGraph` equals the path graph on `Fin 3`, which is
connected, and both `ι _ 0 * ι _ 1 * ι _ 2` and `ι _ 2 * ι _ 1 * ι _ 0` are nonzero elements of
`braidedLieSubalgebra`. -/
theorem finThree_path_nonvacuity_witness :
    let h2 : (2 : ℚ) ≠ 0 := by norm_num
    let G : SimpleGraph (Fin 3) :=
      SimpleGraph.fromRel fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)
    let q := graphBraiding ℚ h2 G
    diagramGraph (valMatrix q) = G ∧
      (diagramGraph (valMatrix q)).Connected ∧
      (([0, 1, 2] : List (Fin 3)).map (ι (valMatrix q))).prod ≠ 0 ∧
      (([0, 1, 2] : List (Fin 3)).map (ι (valMatrix q))).prod ∈
        braidedLieSubalgebra (valMatrix q) ∧
      (([2, 1, 0] : List (Fin 3)).map (ι (valMatrix q))).prod ∈
        braidedLieSubalgebra (valMatrix q) := by
  intro h2 G q
  have h4 : (2 : ℚ) * 2 ≠ 1 := by norm_num
  have hdiag : diagramGraph (valMatrix q) = G := diagramGraph_graphBraiding h2 h4 G
  have h01 : G.Adj 0 1 := by simp [G]
  have h12 : G.Adj 1 2 := by simp [G]
  have hconn : G.Connected := by
    refine G.connected_iff_exists_forall_reachable.mpr ⟨0, fun j ↦ ?_⟩
    fin_cases j
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable h01
    · exact (SimpleGraph.Adj.reachable h01).trans (SimpleGraph.Adj.reachable h12)
  have hconn' : (diagramGraph (valMatrix q)).Connected := hdiag ▸ hconn
  have h61 := theorem_6_1_ii_fin 3 q
  have hrev := h61.1.mp hconn'
  have hfwd := h61.2.1.mp hrev
  have hne : (([0, 1, 2] : List (Fin 3)).map (ι (valMatrix q))).prod ≠ 0 :=
    list_prod_ι_ne_zero_of_nodup (valMatrix q) (by decide)
  have hl_fwd : List.finRange 3 = [0, 1, 2] := by decide
  have hl_rev : (List.finRange 3).reverse = [2, 1, 0] := by decide
  refine ⟨hdiag, hconn', hne, ?_, ?_⟩
  · rwa [hl_fwd] at hfwd
  · rwa [hl_rev] at hrev

end NonVacuity

end Papers.arxiv_1810_05951
