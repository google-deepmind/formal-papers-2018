module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Anton
Dochtermann and Westin King, "Trees, parking functions, and standard monomials of skeleton ideals",
arXiv:1806.04289 (v4), https://arxiv.org/abs/1806.04289. Original paper copyright (c) 2018-2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1806_04289.TuSubgraphs
public import PaperLib.LinearAlgebra.Determinant.CauchyBinet

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proposition 4.5: Bapat's Theorem 7.8 on Rooted Spanning `TU`-Subgraphs

This module proves **Proposition 4.5** (Bapat, Theorem 7.8) of Dochtermann & King
(`arXiv:1806.04289v4`): for every finite simple graph `G` on `V` with distinguished root vertex
`r : V`,

`det (reducedSignlessLapMatrix G ℤ r) =
∑ H ∈ spanningTUSubgraphs G r, 4 ^ (numUnicyclicComponents H r)`.

## Main declarations

- `det_reducedSignlessLapMatrix_eq_sum_tuSubgraphs`: Proposition 4.5 (Bapat, Theorem 7.8).
-/

public section

namespace Papers.arxiv_1806_04289

open SimpleGraph
open scoped Matrix

/-! #### 3.3 Core Minor Evaluation by Strong Induction on `n` -/

/-- The `n × n` reduced signless incidence matrix of an edge subset `S` on `(V, r)` relative to
enumerations `eV : Fin n ≃ {v : V // v ≠ r}` and `eE : Fin n ≃ ↥S`. -/
private def subIncidenceMatrix {V : Type*} [DecidableEq V] (r : V) {n : ℕ}
    (eV : Fin n ≃ {v : V // v ≠ r}) (eE : Fin n → Sym2 V) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if (eV i).1 ∈ eE j then 1 else 0

/-- Reindexing rows and columns of an `n × n` integer matrix preserves `det^2`. -/
private lemma det_submatrix_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (σ τ : Equiv.Perm (Fin n)) :
    (M.submatrix σ τ).det ^ 2 = M.det ^ 2 := by
  have h1 : (M.submatrix σ τ).det = (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) * M.det := by
    have hsplit : M.submatrix σ τ = (M.submatrix σ id).submatrix id τ := rfl
    rw [hsplit, Matrix.det_permute', Matrix.det_permute]
    change ((Equiv.Perm.sign τ : ℤ) * ((Equiv.Perm.sign σ : ℤ) * M.det)) = _
    ring
  rw [h1]
  have hs : ((Equiv.Perm.sign σ : ℤ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have ht : ((Equiv.Perm.sign τ : ℤ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  calc ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) * M.det) ^ 2
      = ((Equiv.Perm.sign σ : ℤ) ^ 2) * ((Equiv.Perm.sign τ : ℤ) ^ 2) * M.det ^ 2 := by ring
    _ = M.det ^ 2 := by rw [hs, ht]; ring

/-- **Core Bapat minor evaluation**: for any `n`-edge loopless subset `S` on an `(n + 1)`-vertex
type `V` with root `r : V` and `H = SimpleGraph.fromEdgeSet S`, the squared determinant of the
`n × n` reduced signless incidence matrix equals `4 ^ (numUnicyclicComponents H r)` if `H` is a
rooted spanning `TU`-subgraph of `(⊤, r)`, and `0` otherwise. -/
private lemma det_subIncidenceMatrix_sq :
    ∀ (n : ℕ) {V : Type*} [Finite V] [DecidableEq V] (r : V) (S : Finset (Sym2 V))
      (_hloopless : ∀ e ∈ S, ¬ e.IsDiag) (eV : Fin n ≃ {v : V // v ≠ r}) (eE : Fin n ≃ ↥S)
      [Decidable (IsRootedSpanningTUSubgraph ⊤ r (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))))],
      (subIncidenceMatrix r eV (fun j ↦ (eE j).1)).det ^ 2 =
        if IsRootedSpanningTUSubgraph ⊤ r (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))) then
          (4 : ℤ) ^ (numUnicyclicComponents (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))) r)
        else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V hFinV _ r S hloopless eV eE _
    have _ : Fintype V := Fintype.ofFinite V
    classical
    let H : SimpleGraph V := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
    have hH_edge : H.edgeFinset = S := by
      ext e
      simp only [H, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
        Finset.mem_coe]
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, hloopless e h⟩
    have hcard_S : S.card = n := by
      rw [← Fintype.card_coe, ← Fintype.card_congr eE, Fintype.card_fin]
    have hcard_V : Fintype.card V = n + 1 := by
      have h1 : Fintype.card {v : V // v ≠ r} = n := by
        rw [← Fintype.card_congr eV, Fintype.card_fin]
      have h2 : Fintype.card {v : V // v ≠ r} = Fintype.card V - 1 := by
        have hc := Fintype.card_subtype_compl (fun v : V ↦ v = r)
        rw [Fintype.card_unique (α := {v : V // v = r})] at hc
        exact hc
      have h3 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
      omega
    -- Base case `n = 0`:
    cases n with
    | zero =>
      have hM : (subIncidenceMatrix r eV (fun j ↦ (eE j).1)).det = 1 := by simp
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have htu : IsRootedSpanningTUSubgraph ⊤ r H := by
        rw [isRootedSpanningTUSubgraph_iff]
        refine ⟨le_top, ⟨connected_induce_supp _, fun u p hp ↦ ?_⟩,
          fun c hc ↦ (hc (SimpleGraph.ConnectedComponent.ind
            (fun x ↦ by rw [Subsingleton.elim x r]) c)).elim⟩
        have hlen := hp.three_le_length
        have hle : p.support.tail.length ≤ Fintype.card (H.connectedComponentMk r).supp :=
          hp.support_nodup.length_le_card
        have hcard_c : Fintype.card (H.connectedComponentMk r).supp ≤ 1 := by
          have hsub_le : Fintype.card (H.connectedComponentMk r).supp ≤ Fintype.card V :=
            Fintype.card_subtype_le _
          omega
        have htail : p.support.tail.length = p.length := by
          rw [List.length_tail, p.length_support]; omega
        omega
      have hnum0 : numUnicyclicComponents H r = 0 := by
        rw [numUnicyclicComponents_eq_natCard]
        have hemp : IsEmpty {c : H.ConnectedComponent // c ≠ H.connectedComponentMk r} :=
          ⟨fun ⟨c, hc⟩ ↦ hc (SimpleGraph.ConnectedComponent.ind
            (fun x ↦ by rw [Subsingleton.elim x r]) c)⟩
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
      rw [hM, ite_eq_left htu, hnum0]
      norm_num
    | succ n' =>
      -- Case 1: some `v ≠ r` has `H.degree v = 0`:
      by_cases hdeg0 : ∃ v : V, v ≠ r ∧ H.degree v = 0
      · rcases hdeg0 with ⟨v, hvr, hv0⟩
        let i₀ : Fin (n' + 1) := eV.symm ⟨v, hvr⟩
        have hrow0 : ∀ j : Fin (n' + 1), subIncidenceMatrix r eV (fun j ↦ (eE j).1) i₀ j = 0 := by
          intro j
          simp only [subIncidenceMatrix, Matrix.of_apply, i₀, Equiv.apply_symm_apply]
          rw [ite_eq_right]
          intro hv_in
          have he_mem : (eE j).1 ∈ H.edgeSet := by
            rw [← SimpleGraph.mem_edgeFinset, hH_edge]; exact (eE j).2
          obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv_in
          have hvw : H.Adj v w := by
            rw [← SimpleGraph.mem_edgeSet, ← hw]; exact he_mem
          have hpos : 0 < H.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset H v w).mpr hvw⟩
          omega
        have hdet0 : (subIncidenceMatrix r eV (fun j ↦ (eE j).1)).det = 0 :=
          Matrix.det_eq_zero_of_row_eq_zero i₀ hrow0
        have hnot_tu : ¬ IsRootedSpanningTUSubgraph ⊤ r H := by
          intro htu
          let cv := H.connectedComponentMk v
          have hcv_supp : cv.supp = {v} := by
            ext x
            simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
            constructor
            · intro hreach
              obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp hreach.symm
              cases p with
              | nil => rfl
              | @cons _ w _ hvw _ =>
                have hpos : 0 < H.degree v := by
                  rw [← SimpleGraph.card_neighborFinset_eq_degree]
                  exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset H v w).mpr hvw⟩
                omega
            · rintro rfl; rfl
          have hne_r : cv ≠ H.connectedComponentMk r := by
            intro heq
            have hr_in : r ∈ cv.supp := by rw [heq]; rfl
            rw [hcv_supp, Set.mem_singleton_iff] at hr_in
            exact hvr hr_in.symm
          have huni := ((isRootedSpanningTUSubgraph_iff ⊤ r H).mp htu).2.2 cv hne_r
          have hE0 : Nat.card (H.induce cv.supp).edgeSet = 0 := by
            rw [card_edgeSet_induce_component H cv, Finset.card_eq_zero]
            ext e
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            rintro he ⟨u, hu, hue⟩
            rw [hcv_supp, Set.mem_singleton_iff] at hu
            subst hu
            obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hue
            have hvw : H.Adj u w := by
              rw [← SimpleGraph.mem_edgeSet, ← hw]
              exact (@SimpleGraph.mem_edgeFinset V H e H.fintypeEdgeSet).mp he
            have hpos : 0 < H.degree u := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset H u w).mpr hvw⟩
            omega
          have hV1 : Nat.card cv.supp = 1 := by rw [hcv_supp]; simp
          have hEq := ((isOddUnicyclic_iff _).mp huni).2.1
          omega
        rw [hdet0, ite_eq_right hnot_tu]
        norm_num
      -- Case 2: some `v ≠ r` has `H.degree v = 1` (leaf peeling!):
      · by_cases hdeg1 : ∃ v : V, v ≠ r ∧ H.degree v = 1
        · rcases hdeg1 with ⟨v, hvr, hv1⟩
          obtain ⟨w, hw_nb⟩ := Finset.card_eq_one.mp
            (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := H) (v := v)]; exact hv1)
          have hvw : H.Adj v w :=
            (SimpleGraph.mem_neighborFinset H v w).mp (hw_nb ▸ Finset.mem_singleton_self w)
          have he₀_mem : s(v, w) ∈ S := by
            rw [← hH_edge, SimpleGraph.mem_edgeFinset]; exact hvw
          let i₀ : Fin (n' + 1) := eV.symm ⟨v, hvr⟩
          let j₀ : Fin (n' + 1) := eE.symm ⟨s(v, w), he₀_mem⟩
          -- Swap row `i₀` to `0` and col `j₀` to `0`:
          let σ : Equiv.Perm (Fin (n' + 1)) := Equiv.swap 0 i₀
          let τ : Equiv.Perm (Fin (n' + 1)) := Equiv.swap 0 j₀
          let M' := (subIncidenceMatrix r eV (fun j ↦ (eE j).1)).submatrix σ τ
          have hM'_sq : (subIncidenceMatrix r eV (fun j ↦ (eE j).1)).det ^ 2 = M'.det ^ 2 :=
            (det_submatrix_sq _ σ τ).symm
          have hrow0 : ∀ j : Fin (n' + 1), M' 0 j = if j = 0 then 1 else 0 := by
            intro j
            simp only [M', Matrix.submatrix_apply, subIncidenceMatrix, Matrix.of_apply,
              σ, τ, Equiv.swap_apply_left]
            by_cases hj : j = 0
            · subst hj
              simp only [Equiv.swap_apply_left, i₀, j₀, Equiv.apply_symm_apply, ↓reduceIte]
              exact ite_eq_left (Sym2.mem_mk_left v w)
            · rw [ite_eq_right hj]
              simp only [i₀, Equiv.apply_symm_apply]
              rw [ite_eq_right]
              intro hv_in
              have hne_j : Equiv.swap 0 j₀ j ≠ j₀ := by
                intro h
                exact hj ((Equiv.swap 0 j₀).injective (h.trans (Equiv.swap_apply_left 0 j₀).symm))
              have hne_e : (eE (Equiv.swap 0 j₀ j)).1 ≠ s(v, w) := fun h ↦
                hne_j (eE.injective (Subtype.ext
                  (h.trans (congrArg Subtype.val
                    (eE.apply_symm_apply ⟨s(v, w), he₀_mem⟩)).symm)))
              have he_H : (eE (Equiv.swap 0 j₀ j)).1 ∈ H.edgeSet := by
                rw [← SimpleGraph.mem_edgeFinset, hH_edge]; exact (eE _).2
              obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hv_in
              have hvz : H.Adj v z := by rw [← SimpleGraph.mem_edgeSet, ← hz]; exact he_H
              have hzw : z = w := by
                have hmem : z ∈ H.neighborFinset v := (SimpleGraph.mem_neighborFinset H v z).mpr hvz
                rw [hw_nb, Finset.mem_singleton] at hmem; exact hmem
              exact hne_e (hz.trans (hzw ▸ rfl))
          have hdet_lap : M'.det = (M'.submatrix Fin.succ Fin.succ).det := by
            rw [Matrix.det_succ_row_zero]
            have hterm : ∀ j : Fin (n' + 1),
                (-1 : ℤ) ^ j.1 * M' 0 j * (M'.submatrix Fin.succ j.succAbove).det =
                  if j = 0 then (M'.submatrix Fin.succ Fin.succ).det else 0 := fun j ↦ by
              rw [hrow0 j]
              by_cases hj : j = 0
              · subst hj; simp [Fin.succAbove_zero]
              · simp [hj]
            simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          -- Identify `M'.submatrix Fin.succ Fin.succ` with `subIncidenceMatrix` on `V'`:
          let V' := {x : V // x ≠ v}
          let r' : V' := ⟨r, hvr.symm⟩
          have hno_v_other : ∀ e ∈ S.erase s(v, w), ∀ x ∈ e, x ≠ v := by
            intro e he x hx hxv
            subst hxv
            have he_H : e ∈ H.edgeSet := by
              rw [← SimpleGraph.mem_edgeFinset, hH_edge]; exact Finset.mem_of_mem_erase he
            obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hx
            have hvz : H.Adj x z := by rw [← SimpleGraph.mem_edgeSet, ← hz]; exact he_H
            have hzw : z = w := by
              have hmem : z ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset H x z).mpr hvz
              rw [hw_nb, Finset.mem_singleton] at hmem; exact hmem
            exact (Finset.mem_erase.mp he).1 (hz.trans (hzw ▸ rfl))
          let liftEdge (e : {e : Sym2 V // e ∈ S.erase s(v, w)}) : Sym2 V' :=
            Sym2.pmap (fun x hx ↦ (⟨x, hx⟩ : V')) e.1 (hno_v_other e.1 e.2)
          have hlift_inj : Function.Injective liftEdge := by
            intro ⟨e₁, _⟩ ⟨e₂, _⟩ h
            apply Subtype.ext
            have h' := congrArg (Sym2.map Subtype.val) h
            have hmap : ∀ (e : Sym2 V) (he : e ∈ S.erase s(v, w)),
                Sym2.map Subtype.val (liftEdge ⟨e, he⟩) = e := fun e _ ↦ by
              induction e using Sym2.ind with | _ a b => rfl
            rwa [hmap, hmap] at h'
          let S' : Finset (Sym2 V') := (S.erase s(v, w)).attach.image liftEdge
          have hS'_loopless : ∀ e' ∈ S', ¬ e'.IsDiag := by
            intro e' he'
            rcases Finset.mem_image.mp he' with ⟨⟨e, he⟩, _, rfl⟩
            intro hd
            apply hloopless e (Finset.mem_of_mem_erase he)
            induction e using Sym2.ind with
            | _ a b =>
              change a = b
              exact congrArg Subtype.val hd
          have hH'_eq : SimpleGraph.fromEdgeSet (S' : Set (Sym2 V')) =
              H.induce {x : V | x ≠ v} := by
            ext a b
            simp only [SimpleGraph.fromEdgeSet_adj, SimpleGraph.induce_adj, Finset.mem_coe, S',
              Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · rintro ⟨⟨e, he, hle⟩, hab⟩
              have he_map : e = s(a.1, b.1) := by
                have h' := congrArg (Sym2.map Subtype.val) hle
                have hmap : Sym2.map Subtype.val (liftEdge ⟨e, he⟩) = e := by
                  induction e using Sym2.ind with | _ x y => rfl
                rw [hmap] at h'
                exact h'
              have he_H : e ∈ H.edgeSet := by
                rw [← SimpleGraph.mem_edgeFinset, hH_edge]; exact Finset.mem_of_mem_erase he
              rw [he_map] at he_H; exact he_H
            · intro hab
              have hne : a ≠ b := fun h ↦ hab.ne (congrArg Subtype.val h)
              have hmemS : s(a.1, b.1) ∈ S := by
                rw [← hH_edge, SimpleGraph.mem_edgeFinset]; exact hab
              have hne_e0 : s(a.1, b.1) ≠ s(v, w) := by
                intro h
                rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact a.2 h1
                · exact b.2 h2
              refine ⟨⟨s(a.1, b.1), Finset.mem_erase.mpr ⟨hne_e0, hmemS⟩, rfl⟩, hne⟩
          let eV' : Fin n' ≃ {x : V' // x ≠ r'} :=
            { toFun := fun i ↦
                let u := eV (σ i.succ)
                have huv : u.1 ≠ v := fun h ↦ by
                  have h1 : σ i.succ = i₀ := eV.injective (Subtype.ext
                    (h.trans (congrArg Subtype.val (eV.apply_symm_apply ⟨v, hvr⟩)).symm))
                  have h2 : i.succ = 0 := σ.injective (h1.trans (Equiv.swap_apply_left 0 i₀).symm)
                  exact Fin.succ_ne_zero i h2
                ⟨⟨u.1, huv⟩, fun h ↦ u.2 (congrArg Subtype.val h)⟩
              invFun := fun ⟨⟨x, hxv⟩, hxr⟩ ↦
                have hne : σ.symm (eV.symm ⟨x, fun h ↦ hxr (Subtype.ext h)⟩) ≠ 0 := by
                  intro h
                  have h1 : eV.symm ⟨x, fun h ↦ hxr (Subtype.ext h)⟩ = i₀ := by
                    simpa [σ] using congrArg σ h
                  exact hxv (congrArg Subtype.val (eV.symm.injective h1))
                (σ.symm (eV.symm ⟨x, fun h ↦ hxr (Subtype.ext h)⟩)).pred hne
              left_inv := fun i ↦ by
                dsimp only
                have h1 : (⟨(eV (σ i.succ)).1, _⟩ : {u : V // u ≠ r}) = eV (σ i.succ) :=
                  Subtype.ext rfl
                simp only [h1, Equiv.symm_apply_apply, Fin.pred_succ]
              right_inv := fun ⟨⟨x, hxv⟩, hxr⟩ ↦ by
                apply Subtype.ext; apply Subtype.ext
                dsimp only
                rw [Fin.succ_pred, Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
          have hmap_gen : ∀ (e₀ : Sym2 V) (h : e₀ ∈ S.erase s(v, w)),
              Sym2.map Subtype.val (liftEdge ⟨e₀, h⟩) = e₀ := fun e₀ _ ↦ by
            induction e₀ using Sym2.ind with | _ a b => rfl
          let eE' : Fin n' ≃ ↥S' :=
            { toFun := fun j ↦
                let e := eE (τ j.succ)
                have hne : e.1 ≠ s(v, w) := fun h ↦ by
                  have h1 : τ j.succ = j₀ := eE.injective (Subtype.ext
                    (h.trans (congrArg Subtype.val
                      (eE.apply_symm_apply ⟨s(v, w), he₀_mem⟩)).symm))
                  have h2 : j.succ = 0 := τ.injective (h1.trans (Equiv.swap_apply_left 0 j₀).symm)
                  exact Fin.succ_ne_zero j h2
                ⟨liftEdge ⟨e.1, Finset.mem_erase.mpr ⟨hne, e.2⟩⟩,
                  Finset.mem_image.mpr ⟨_, Finset.mem_attach _ _, rfl⟩⟩
              invFun := fun ⟨e', he'⟩ ↦
                let e := Sym2.map Subtype.val e'
                have he_er : e ∈ S.erase s(v, w) := by
                  rcases Finset.mem_image.mp he' with ⟨⟨e₀, he₀⟩, _, rfl⟩
                  dsimp only [e]; rwa [hmap_gen e₀ he₀]
                have hne : τ.symm (eE.symm ⟨e, Finset.mem_of_mem_erase he_er⟩) ≠ 0 := by
                  intro h
                  have h1 : eE.symm ⟨e, Finset.mem_of_mem_erase he_er⟩ = j₀ := by
                    simpa [τ] using congrArg τ h
                  exact (Finset.mem_erase.mp he_er).1 (congrArg Subtype.val (eE.symm.injective h1))
                (τ.symm (eE.symm ⟨e, Finset.mem_of_mem_erase he_er⟩)).pred hne
              left_inv := fun j ↦ by
                dsimp only
                have hsub : ∀ h1 h2,
                    (⟨Sym2.map Subtype.val (liftEdge ⟨(eE (τ j.succ)).1, h1⟩), h2⟩ : ↥S) =
                    eE (τ j.succ) := fun h1 _ ↦ Subtype.ext (hmap_gen _ h1)
                simp only [hsub, Equiv.symm_apply_apply, Fin.pred_succ]
              right_inv := fun ⟨e', he'⟩ ↦ by
                apply Subtype.ext
                dsimp only
                rcases Finset.mem_image.mp he' with ⟨⟨e₀, he₀⟩, _, rfl⟩
                congr 1
                apply Subtype.ext
                dsimp only
                rw [Fin.succ_pred, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                exact hmap_gen e₀ he₀ }
          have hsub_eq : M'.submatrix Fin.succ Fin.succ =
              subIncidenceMatrix r' eV' (fun j ↦ (eE' j).1) := by
            ext i j
            simp only [M', Matrix.submatrix_apply, subIncidenceMatrix, Matrix.of_apply,
              eV', eE', Equiv.coe_fn_mk]
            have hmem_iff : ∀ (u : V) (hu : u ≠ v) (e₀ : Sym2 V) (he : e₀ ∈ S.erase s(v, w)),
                u ∈ e₀ ↔ (⟨u, hu⟩ : V') ∈ liftEdge ⟨e₀, he⟩ := fun u hu e₀ he ↦ by
              induction e₀ using Sym2.ind with
              | _ a b =>
                change u ∈ s(a, b) ↔ (⟨u, hu⟩ : V') ∈ s(⟨a, _⟩, ⟨b, _⟩)
                simp only [Sym2.mem_iff, Subtype.mk.injEq]
            exact if_congr (hmem_iff _ _ _ _) rfl rfl
          have hIH := ih n' (Nat.lt_succ_self n') r' S' hS'_loopless eV' eE'
          have hleaf := leaf_deletion_tu_iff H hvr hv1
          rw [hM'_sq, hdet_lap, hsub_eq, hIH]
          have h1 : IsRootedSpanningTUSubgraph ⊤ r H ↔
              IsRootedSpanningTUSubgraph ⊤ r' (H.induce {x : V | x ≠ v}) := hleaf.1
          have h2 : numUnicyclicComponents H r =
              numUnicyclicComponents (H.induce {x : V | x ≠ v}) r' := hleaf.2
          change (if IsRootedSpanningTUSubgraph ⊤ r' (SimpleGraph.fromEdgeSet (S' : Set (Sym2 V')))
              then (4 : ℤ) ^ numUnicyclicComponents
                (SimpleGraph.fromEdgeSet (S' : Set (Sym2 V'))) r'
              else 0) =
            if IsRootedSpanningTUSubgraph ⊤ r H then (4 : ℤ) ^ numUnicyclicComponents H r else 0
          rw [hH'_eq]
          simp only [h1, h2]
        -- Case 3: every `v ≠ r` has `H.degree v ≥ 2`, forcing `deg r = 0` and `deg v = 2`:
        · have hge2 : ∀ v : V, v ≠ r → 2 ≤ H.degree v := by
            intro v hvr
            by_contra hlt
            have hcases : H.degree v = 0 ∨ H.degree v = 1 := by omega
            rcases hcases with h0 | h1
            · exact hdeg0 ⟨v, hvr, h0⟩
            · exact hdeg1 ⟨v, hvr, h1⟩
          have hsum_deg : ∑ v : V, H.degree v = 2 * (n' + 1) := by
            rw [SimpleGraph.sum_degrees_eq_twice_card_edges H, ← hcard_S]
            congr 1
            congr 1
            ext e
            simp only [SimpleGraph.mem_edgeFinset, H, SimpleGraph.edgeSet_fromEdgeSet,
              Set.mem_sdiff, Finset.mem_coe]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hloopless e h⟩⟩
          have hsum_split : H.degree r + ∑ v ∈ Finset.univ.erase r, H.degree v = 2 * (n' + 1) := by
            rw [← hsum_deg]
            exact Finset.add_sum_erase Finset.univ (fun v ↦ H.degree v) (Finset.mem_univ r)
          have hcard_er : (Finset.univ.erase r).card = n' + 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, hcard_V]; omega
          have hsum_ge : 2 * (n' + 1) ≤ ∑ v ∈ Finset.univ.erase r, H.degree v := by
            calc 2 * (n' + 1) = ∑ _v ∈ Finset.univ.erase r, 2 := by
                  rw [Finset.sum_const, hcard_er, smul_eq_mul, mul_comm]
              _ ≤ ∑ v ∈ Finset.univ.erase r, H.degree v :=
                  Finset.sum_le_sum fun v hv ↦ hge2 v (Finset.mem_erase.mp hv).1
          have hdeg_r : H.degree r = 0 := by omega
          have hdeg_2 : ∀ v : V, v ≠ r → H.degree v = 2 := by
            intro v hvr
            by_contra hne2
            have hge3 : 3 ≤ H.degree v := by have := hge2 v hvr; omega
            have hv_er : v ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩
            have h1 : H.degree v + ∑ u ∈ (Finset.univ.erase r).erase v, H.degree u =
                ∑ u ∈ Finset.univ.erase r, H.degree u :=
              Finset.add_sum_erase (Finset.univ.erase r) (fun u ↦ H.degree u) hv_er
            have h2 : 2 * n' ≤ ∑ u ∈ (Finset.univ.erase r).erase v, H.degree u := by
              calc 2 * n' = ∑ _u ∈ (Finset.univ.erase r).erase v, 2 := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem hv_er, hcard_er,
                      Nat.add_sub_cancel, smul_eq_mul, mul_comm]
                _ ≤ ∑ u ∈ (Finset.univ.erase r).erase v, H.degree u :=
                    Finset.sum_le_sum fun u hu ↦
                      hge2 u (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
            omega
          -- Pick a non-root vertex `v₀ = (eV 0).1`, let `C = H.connectedComponentMk v₀`:
          let v₀ : V := (eV 0).1
          let C : H.ConnectedComponent := H.connectedComponentMk v₀
          have hr_not_C : r ∉ C.supp := by
            intro hr_in
            obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp hr_in
            have hwalk_deg : ∀ {a b : V}, H.Walk a b → a = r → b ≠ r → 0 < H.degree r := by
              rintro a b q rfl hne
              cases q with
              | nil => exact (hne rfl).elim
              | @cons _ w _ hrw _ =>
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset H a w).mpr hrw⟩
            have hpos := hwalk_deg p rfl (eV 0).2
            omega
          have hC_reg : ∀ v ∈ C.supp, H.degree v = 2 := fun v hv ↦
            hdeg_2 v (fun h ↦ hr_not_C (h ▸ hv))
          obtain ⟨k, hk3, eC, hadjC_step, hadjC_iff, hC_odd_iff⟩ :=
            two_regular_component_cycle H C hC_reg
          -- Define the `k` edges of `C` inside `S`:
          let edgeC (i : Fin k) : Sym2 V :=
            s((eC i).1, (eC ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1)
          have hedgeC_mem : ∀ i : Fin k, edgeC i ∈ S := fun i ↦ by
            rw [← hH_edge, SimpleGraph.mem_edgeFinset]; exact hadjC_step i
          have hedgeC_inj : Function.Injective edgeC := by
            intro a b hab
            rcases Sym2.eq_iff.mp hab with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact eC.injective (Subtype.ext h1)
            · have h1' := congrArg Fin.val (eC.injective (Subtype.ext h1))
              have h2' := congrArg Fin.val (eC.injective (Subtype.ext h2))
              dsimp only at h1' h2'
              have ha := a.2; have hb := b.2
              have hmod2 : (b.1 + 2) % k = b.1 := by
                calc (b.1 + 2) % k = (b.1 + 1 + 1) % k := rfl
                  _ = ((b.1 + 1) % k + 1) % k := by simp only [Nat.add_mod, Nat.mod_mod]
                  _ = (a.1 + 1) % k := by rw [← h1']
                  _ = b.1 := h2'
              by_cases hlt : b.1 + 2 < k
              · rw [Nat.mod_eq_of_lt hlt] at hmod2; omega
              · rw [show b.1 + 2 = (b.1 + 2 - k) + k by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)] at hmod2; omega
          let C_fin : Finset V := Finset.univ.filter fun v ↦ v ∈ C.supp
          let E_C : Finset (Sym2 V) := Finset.univ.image edgeC
          have hC_card : C_fin.card = k := by
            have hbij : C_fin.card = Fintype.card (Fin k) :=
              Eq.symm <| Finset.card_bij (fun (i : Fin k) _ ↦ (eC i).1)
                (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eC i).2⟩)
                (fun _ _ _ _ h ↦ eC.injective (Subtype.ext h))
                (fun v hv ↦ ⟨eC.symm ⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _,
                  congrArg Subtype.val (eC.apply_symm_apply _)⟩)
            simpa using hbij
          have hEC_card : E_C.card = k := by
            rw [Finset.card_image_of_injective _ hedgeC_inj, Finset.card_univ, Fintype.card_fin]
          have hEC_sub : E_C ⊆ S := by
            intro e he
            rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
            exact hedgeC_mem i
          have hEC_iff : ∀ e ∈ S, e ∈ E_C ↔ ∃ v ∈ C.supp, v ∈ e := by
            intro e he
            constructor
            · intro h
              rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩
              exact ⟨(eC i).1, (eC i).2, Sym2.mem_mk_left _ _⟩
            · rintro ⟨v, hv, hve⟩
              have he_H : e ∈ H.edgeSet := by rw [← SimpleGraph.mem_edgeFinset, hH_edge]; exact he
              obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hve
              have hvw : H.Adj v w := by rw [← SimpleGraph.mem_edgeSet, ← hw]; exact he_H
              have hwC : w ∈ C.supp := by
                rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv ⊢
                exact (SimpleGraph.ConnectedComponent.eq.mpr hvw.reachable).symm.trans hv
              let i := eC.symm ⟨v, hv⟩
              let j := eC.symm ⟨w, hwC⟩
              have hij : H.Adj (eC i).1 (eC j).1 := by
                have hi : (eC i).1 = v := congrArg Subtype.val (eC.apply_symm_apply _)
                have hj : (eC j).1 = w := congrArg Subtype.val (eC.apply_symm_apply _)
                rwa [hi, hj]
              rcases (hadjC_iff i j).mp hij with h1 | h2
              · refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
                have hi : (eC i).1 = v := congrArg Subtype.val (eC.apply_symm_apply _)
                have hj : (eC ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 = w := by
                  have : (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := Fin.ext h1
                  rw [this]; exact congrArg Subtype.val (eC.apply_symm_apply _)
                rw [hw, ← hi, ← hj]
              · refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
                have hj : (eC j).1 = w := congrArg Subtype.val (eC.apply_symm_apply _)
                have hi : (eC ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 = v := by
                  have : (⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i := Fin.ext h2
                  rw [this]; exact congrArg Subtype.val (eC.apply_symm_apply _)
                dsimp only [edgeC]; rw [hw, hi, hj, Sym2.eq_swap]
          -- Remaining vertices `V' = {x : V // x ∉ C.supp}` and edges `S' = S \ E_C`:
          have hk_le : k ≤ n' + 1 := by
            have := Finset.card_le_card hEC_sub
            rw [hEC_card, hcard_S] at this; exact this
          let m := n' + 1 - k
          have hkm : k + m = n' + 1 := by omega
          let V' := {x : V // x ∉ C.supp}
          let r' : V' := ⟨r, hr_not_C⟩
          have hcard_V' : Fintype.card {x : V' // x ≠ r'} = m := by
            have h1 : Fintype.card V' = Fintype.card V - k := by
              rw [Fintype.card_subtype_compl, ← hC_card, Fintype.card_subtype]
            have h2 : Fintype.card {x : V' // x ≠ r'} = Fintype.card V' - 1 := by
              have hc := Fintype.card_subtype_compl (fun x : V' ↦ x = r')
              rw [Fintype.card_unique (α := {x : V' // x = r'})] at hc
              exact hc
            have h3 : 1 ≤ Fintype.card V' := Fintype.card_pos_iff.mpr ⟨r'⟩
            omega
          let eV' : Fin m ≃ {x : V' // x ≠ r'} :=
            (Fintype.equivFinOfCardEq hcard_V').symm
          have hno_C_other : ∀ e ∈ S \ E_C, ∀ x ∈ e, x ∉ C.supp := by
            intro e he x hx hxC
            exact (Finset.mem_sdiff.mp he).2
              ((hEC_iff e (Finset.mem_sdiff.mp he).1).mpr ⟨x, hxC, hx⟩)
          let liftE (e : {e : Sym2 V // e ∈ S \ E_C}) : Sym2 V' :=
            Sym2.pmap (fun x hx ↦ (⟨x, hx⟩ : V')) e.1 (hno_C_other e.1 e.2)
          have hliftE_inj : Function.Injective liftE := by
            intro ⟨e₁, _⟩ ⟨e₂, _⟩ h
            apply Subtype.ext
            have h' := congrArg (Sym2.map Subtype.val) h
            have hm : ∀ (e : Sym2 V) (he : e ∈ S \ E_C),
                Sym2.map Subtype.val (liftE ⟨e, he⟩) = e := fun e _ ↦ by
              induction e using Sym2.ind with | _ a b => rfl
            rwa [hm, hm] at h'
          let S' : Finset (Sym2 V') := (S \ E_C).attach.image liftE
          have hS'_card : S'.card = m := by
            rw [Finset.card_image_of_injective _ hliftE_inj, Finset.card_attach,
              Finset.card_sdiff, Finset.inter_eq_left.mpr hEC_sub, hcard_S, hEC_card]
          have hS'_loopless : ∀ e' ∈ S', ¬ e'.IsDiag := by
            intro e' he'
            rcases Finset.mem_image.mp he' with ⟨⟨e, he⟩, _, rfl⟩
            intro hd
            apply hloopless e (Finset.mem_sdiff.mp he).1
            induction e using Sym2.ind with
            | _ a b => exact congrArg Subtype.val hd
          let eE' : Fin m ≃ ↥S' :=
            (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS'_card])).symm
          -- Block-diagonal reindexing `Fin k ⊕ Fin m ≃ Fin (n' + 1)`:
          let rowSplit : Fin k ⊕ Fin m ≃ {v : V // v ≠ r} :=
            { toFun := fun s ↦ match s with
                | Sum.inl i => ⟨(eC i).1, fun h ↦ hr_not_C (h ▸ (eC i).2)⟩
                | Sum.inr i => ⟨(eV' i).1.1, fun h ↦ (eV' i).2 (Subtype.ext h)⟩
              invFun := fun ⟨v, hvr⟩ ↦
                if hv : v ∈ C.supp then Sum.inl (eC.symm ⟨v, hv⟩)
                else Sum.inr (eV'.symm ⟨⟨v, hv⟩, fun h ↦ hvr (congrArg Subtype.val h)⟩)
              left_inv := fun s ↦ by
                cases s with
                | inl i => simp [(eC i).2]
                | inr i =>
                  simp only [(eV' i).1.2, ↓reduceDIte]
                  congr 1
                  have hsub : (⟨⟨(eV' i).1.1, (eV' i).1.2⟩, _⟩ : {x : V' // x ≠ r'}) = eV' i :=
                    Subtype.ext (Subtype.ext rfl)
                  rw [hsub, Equiv.symm_apply_apply]
              right_inv := fun ⟨v, hvr⟩ ↦ by
                by_cases hv : v ∈ C.supp
                · simp only [hv, ↓reduceDIte]
                  exact Subtype.ext (congrArg (fun x : C.supp ↦ x.1) (eC.apply_symm_apply _))
                · simp only [hv, ↓reduceDIte]
                  exact Subtype.ext (congrArg (fun x : {y : V' // y ≠ r'} ↦ x.1.1)
                    (eV'.apply_symm_apply _)) }
          let colSplit : Fin k ⊕ Fin m ≃ ↥S :=
            { toFun := fun s ↦ match s with
                | Sum.inl j => ⟨edgeC j, hedgeC_mem j⟩
                | Sum.inr j =>
                  let e' := eE' j
                  ⟨Sym2.map Subtype.val e'.1, by
                    rcases Finset.mem_image.mp e'.2 with ⟨⟨e₀, he₀⟩, _, heq⟩
                    have hmap : Sym2.map Subtype.val (liftE ⟨e₀, he₀⟩) = e₀ := by
                      induction e₀ using Sym2.ind with | _ a b => rfl
                    rw [← heq, hmap]; exact (Finset.mem_sdiff.mp he₀).1⟩
              invFun := fun ⟨e, he⟩ ↦
                if hC : e ∈ E_C then
                  Sum.inl (Classical.choose (Finset.mem_image.mp hC))
                else
                  let e' := liftE ⟨e, Finset.mem_sdiff.mpr ⟨he, hC⟩⟩
                  Sum.inr (eE'.symm ⟨e', Finset.mem_image.mpr ⟨_, Finset.mem_attach _ _, rfl⟩⟩)
              left_inv := fun s ↦ by
                cases s with
                | inl j =>
                  have hmem : edgeC j ∈ E_C := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
                  simp only [hmem, ↓reduceDIte]
                  congr 1
                  exact hedgeC_inj (Classical.choose_spec (Finset.mem_image.mp hmem)).2
                | inr j =>
                  have hnot : Sym2.map Subtype.val (eE' j).1 ∉ E_C := by
                    rcases Finset.mem_image.mp (eE' j).2 with ⟨⟨e₀, he₀⟩, _, heq⟩
                    have hmap : Sym2.map Subtype.val (liftE ⟨e₀, he₀⟩) = e₀ := by
                      induction e₀ using Sym2.ind with | _ a b => rfl
                    rw [← heq, hmap]; exact (Finset.mem_sdiff.mp he₀).2
                  simp only [hnot, ↓reduceDIte]
                  congr 1
                  have hsub : ∀ (h1 : Sym2.map Subtype.val (eE' j).1 ∈ S \ E_C)
                      (h2 : liftE ⟨Sym2.map Subtype.val (eE' j).1, h1⟩ ∈ S'),
                      (⟨liftE ⟨Sym2.map Subtype.val (eE' j).1, h1⟩, h2⟩ : ↥S') = eE' j := by
                    intro h1 h2
                    apply Subtype.ext
                    rcases Finset.mem_image.mp (eE' j).2 with ⟨⟨e₀, he₀⟩, _, heq⟩
                    have hmap : Sym2.map Subtype.val (liftE ⟨e₀, he₀⟩) = e₀ := by
                      induction e₀ using Sym2.ind with | _ a b => rfl
                    calc liftE ⟨Sym2.map Subtype.val (eE' j).1, h1⟩
                        = liftE ⟨e₀, he₀⟩ :=
                          congrArg liftE (Subtype.ext (by dsimp only; rw [← heq, hmap]))
                      _ = (eE' j).1 := heq
                  rw [hsub, Equiv.symm_apply_apply]
              right_inv := fun ⟨e, he⟩ ↦ by
                by_cases hC : e ∈ E_C
                · simp only [hC, ↓reduceDIte]
                  exact Subtype.ext (Classical.choose_spec (Finset.mem_image.mp hC)).2
                · simp only [hC, ↓reduceDIte]
                  apply Subtype.ext
                  have h1 := congrArg Subtype.val (eE'.apply_symm_apply
                    ⟨liftE ⟨e, Finset.mem_sdiff.mpr ⟨he, hC⟩⟩,
                      Finset.mem_image.mpr ⟨_, Finset.mem_attach _ _, rfl⟩⟩)
                  dsimp only
                  rw [h1]
                  induction e using Sym2.ind with | _ a b => rfl }
          let finSplit : Fin k ⊕ Fin m ≃ Fin (n' + 1) := finSumFinEquiv.trans (finCongr hkm)
          let σ : Equiv.Perm (Fin (n' + 1)) := finSplit.symm.trans (rowSplit.trans eV.symm)
          let τ : Equiv.Perm (Fin (n' + 1)) := finSplit.symm.trans (colSplit.trans eE.symm)
          have hM_block :
              ((subIncidenceMatrix r eV (fun j ↦ (eE j).1)).submatrix σ τ).submatrix
                finSplit finSplit =
              Matrix.fromBlocks (cycleIncidenceMatrix k) 0 0
                (subIncidenceMatrix r' eV' (fun j ↦ (eE' j).1)) := by
            ext i j
            cases i with
            | inl i =>
              cases j with
              | inl j =>
                simp only [Matrix.submatrix_apply, subIncidenceMatrix, Matrix.of_apply,
                  Matrix.fromBlocks_apply₁₁, cycleIncidenceMatrix_apply, σ, τ, Equiv.trans_apply,
                  Equiv.symm_apply_apply, Equiv.apply_symm_apply, rowSplit, colSplit,
                  Equiv.coe_fn_mk, edgeC, Sym2.mem_iff]
                have hiff : ((eC i).1 = (eC j).1 ∨
                    (eC i).1 = (eC ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1) ↔
                    (j.1 = i.1 ∨ (j.1 + 1) % k = i.1) := by
                  constructor
                  · rintro (h1 | h2)
                    · left; exact (congrArg Fin.val (eC.injective (Subtype.ext h1))).symm
                    · right; exact (congrArg Fin.val (eC.injective (Subtype.ext h2))).symm
                  · rintro (h1 | h2)
                    · left; congr 2; exact Fin.ext h1.symm
                    · right; congr 2; exact Fin.ext h2.symm
                simp only [hiff]
              | inr j =>
                simp only [Matrix.submatrix_apply, subIncidenceMatrix, Matrix.of_apply,
                  Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, σ, τ, Equiv.trans_apply,
                  Equiv.symm_apply_apply, Equiv.apply_symm_apply, rowSplit, colSplit,
                  Equiv.coe_fn_mk]
                rw [ite_eq_right]
                intro hmem
                have hmem' := (eE' j).2
                rcases Finset.mem_image.mp hmem' with ⟨⟨e₀, he₀⟩, _, heq⟩
                have hmap : Sym2.map Subtype.val (liftE ⟨e₀, he₀⟩) = e₀ := by
                  induction e₀ using Sym2.ind with | _ a b => rfl
                rw [← heq, hmap] at hmem
                exact hno_C_other e₀ he₀ (eC i).1 hmem (eC i).2
            | inr i =>
              cases j with
              | inl j =>
                simp only [Matrix.submatrix_apply, subIncidenceMatrix, Matrix.of_apply,
                  Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, σ, τ, Equiv.trans_apply,
                  Equiv.symm_apply_apply, Equiv.apply_symm_apply, rowSplit, colSplit,
                  Equiv.coe_fn_mk, edgeC, Sym2.mem_iff]
                rw [ite_eq_right]
                rintro (h1 | h2)
                · exact (eV' i).1.2 (h1 ▸ (eC j).2)
                · exact (eV' i).1.2 (h2 ▸ (eC _).2)
              | inr j =>
                simp only [Matrix.submatrix_apply, subIncidenceMatrix, Matrix.of_apply,
                  Matrix.fromBlocks_apply₂₂, σ, τ, Equiv.trans_apply,
                  Equiv.symm_apply_apply, Equiv.apply_symm_apply, rowSplit, colSplit,
                  Equiv.coe_fn_mk]
                have hmem_iff : (eV' i).1.1 ∈ Sym2.map Subtype.val (eE' j).1 ↔
                    (eV' i).1 ∈ (eE' j).1 := by
                  induction (eE' j).1 using Sym2.ind with
                  | _ a b => simp [Sym2.mem_iff, Subtype.val_injective.eq_iff]
                simp only [hmem_iff]
          have hdet_prod : (subIncidenceMatrix r eV (fun j ↦ (eE j).1)).det ^ 2 =
              (cycleIncidenceMatrix k).det ^ 2 *
                (subIncidenceMatrix r' eV' (fun j ↦ (eE' j).1)).det ^ 2 := by
            rw [← det_submatrix_sq _ σ τ,
              ← Matrix.det_submatrix_equiv_self finSplit, hM_block, Matrix.det_fromBlocks_zero₂₁]
            ring
          -- Compare `H` with `H' = SimpleGraph.fromEdgeSet S'` on `V'`:
          let H' : SimpleGraph V' := SimpleGraph.fromEdgeSet (S' : Set (Sym2 V'))
          have hH'_eq : H' = H.induce {x : V | x ∉ C.supp} := by
            ext a b
            simp only [H', SimpleGraph.fromEdgeSet_adj, SimpleGraph.induce_adj, Finset.mem_coe, S',
              Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · rintro ⟨⟨e, he, hle⟩, _⟩
              have he_map : e = s(a.1, b.1) := by
                have h' := congrArg (Sym2.map Subtype.val) hle
                have hmap : Sym2.map Subtype.val (liftE ⟨e, he⟩) = e := by
                  induction e using Sym2.ind with | _ x y => rfl
                rw [hmap] at h'; exact h'
              have he_H : e ∈ H.edgeSet := by
                rw [← SimpleGraph.mem_edgeFinset, hH_edge]; exact (Finset.mem_sdiff.mp he).1
              rw [he_map] at he_H; exact he_H
            · intro hab
              have hne : a ≠ b := fun h ↦ hab.ne (congrArg Subtype.val h)
              have hmemS : s(a.1, b.1) ∈ S := by
                rw [← hH_edge, SimpleGraph.mem_edgeFinset]; exact hab
              have hnotEC : s(a.1, b.1) ∉ E_C := by
                intro h
                rcases (hEC_iff _ hmemS).mp h with ⟨x, hxC, hx⟩
                rcases Sym2.mem_iff.mp hx with rfl | rfl
                · exact a.2 hxC
                · exact b.2 hxC
              exact ⟨⟨s(a.1, b.1), Finset.mem_sdiff.mpr ⟨hmemS, hnotEC⟩, rfl⟩, hne⟩
          have hIH := ih m (by omega) r' S' hS'_loopless eV' eE'
          rw [hdet_prod, det_cycleIncidenceMatrix_sq hk3, hIH]
          -- Relate `IsRootedSpanningTUSubgraph` and `numUnicyclicComponents` between `H` and `H'`:
          have hC_ne_r : C ≠ H.connectedComponentMk r := fun h ↦ hr_not_C (h ▸ rfl)
          have hreach' : ∀ a b : V', H'.Reachable a b ↔ H.Reachable a.1 b.1 := by
            intro a b
            rw [hH'_eq]
            constructor
            · rintro ⟨p⟩; exact ⟨p.map (SimpleGraph.Embedding.induce {x : V | x ∉ C.supp}).toHom⟩
            · rintro ⟨p⟩
              have hall : ∀ x ∈ p.support, x ∉ C.supp := fun x hx hxC ↦ by
                have hax : H.Reachable a.1 x := (p.takeUntil x hx).reachable
                have haC : a.1 ∈ C.supp := by
                  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hxC ⊢
                  exact (SimpleGraph.ConnectedComponent.eq.mpr hax).trans hxC
                exact a.2 haC
              exact ⟨p.induce {x : V | x ∉ C.supp} hall⟩
          let compSplit : Option H'.ConnectedComponent ≃ H.ConnectedComponent :=
            { toFun := fun o ↦ match o with
                | none => C
                | some c' => SimpleGraph.ConnectedComponent.lift
                    (fun a : V' ↦ H.connectedComponentMk a.1)
                    (fun a b p _ ↦
                      SimpleGraph.ConnectedComponent.eq.mpr ((hreach' a b).mp p.reachable)) c'
              invFun := SimpleGraph.ConnectedComponent.lift
                (fun x : V ↦ if hx : x ∈ C.supp then none
                  else some (H'.connectedComponentMk ⟨x, hx⟩))
                (fun x y p _ ↦ by
                  have hxy : H.Reachable x y := p.reachable
                  have hiff : x ∈ C.supp ↔ y ∈ C.supp := by
                    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff]
                    rw [SimpleGraph.ConnectedComponent.eq.mpr hxy]
                  by_cases hx : x ∈ C.supp
                  · rw [dite_eq_left hx, dite_eq_left (hiff.mp hx)]
                  · have hy : y ∉ C.supp := fun h ↦ hx (hiff.mpr h)
                    rw [dite_eq_right hx, dite_eq_right hy]
                    exact congrArg some (SimpleGraph.ConnectedComponent.eq.mpr
                      ((hreach' ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy)))
              left_inv := fun o ↦ by
                cases o with
                | none =>
                  change (if h : v₀ ∈ C.supp then none else _) = none
                  have hv₀C : v₀ ∈ C.supp := rfl; rw [dite_eq_left hv₀C]
                | some c' =>
                  refine SimpleGraph.ConnectedComponent.ind (fun a ↦ ?_) c'
                  change (if h : a.1 ∈ C.supp then none else _) = _
                  rw [dite_eq_right a.2]
              right_inv := fun c ↦ SimpleGraph.ConnectedComponent.ind (fun x ↦ by
                dsimp only
                rw [SimpleGraph.ConnectedComponent.lift_mk]
                by_cases hx : x ∈ C.supp
                · rw [dite_eq_left hx]; exact hx.symm
                · rw [dite_eq_right hx]
                  exact SimpleGraph.ConnectedComponent.lift_mk) c }
          have hcomp_iso : ∀ c' : H'.ConnectedComponent,
              H'.induce c'.supp ≃g H.induce (compSplit (some c')).supp := by
            intro c'
            have hsupp : ∀ a : V', a ∈ c'.supp ↔ a.1 ∈ (compSplit (some c')).supp := fun a ↦
              SimpleGraph.ConnectedComponent.ind (fun b ↦ by
                simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, compSplit, Equiv.coe_fn_mk,
                  SimpleGraph.ConnectedComponent.lift_mk, SimpleGraph.ConnectedComponent.eq]
                exact hreach' a b) c'
            exact
              { toFun := fun ⟨a, ha⟩ ↦ ⟨a.1, (hsupp a).mp ha⟩
                invFun := fun ⟨x, hx⟩ ↦
                  have hxC : x ∉ C.supp := fun h ↦ by
                    have heq : compSplit (some c') = C := by
                      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx h
                      exact hx.symm.trans h
                    exact Option.some_ne_none c' (compSplit.injective heq)
                  ⟨⟨x, hxC⟩, (hsupp ⟨x, hxC⟩).mpr hx⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_rel_iff' := by
                  intro ⟨a, _⟩ ⟨b, _⟩
                  change H.Adj a.1 b.1 ↔ H'.Adj a b
                  rw [hH'_eq]; rfl }
          have hiso_unicyclic : ∀ c' : H'.ConnectedComponent,
              IsOddUnicyclic (H.induce (compSplit (some c')).supp) ↔
                IsOddUnicyclic (H'.induce c'.supp) := fun c' ↦ by
            let iso := hcomp_iso c'
            simp only [isOddUnicyclic_iff]
            have hconn : (H.induce (compSplit (some c')).supp).Connected ↔
                (H'.induce c'.supp).Connected :=
              ⟨fun h ↦ iso.symm.connected_iff.mp h, fun h ↦ iso.connected_iff.mp h⟩
            have hV : Nat.card (compSplit (some c')).supp = Nat.card c'.supp :=
              (Nat.card_congr iso.toEquiv).symm
            have hE : Nat.card (H.induce (compSplit (some c')).supp).edgeSet =
                Nat.card (H'.induce c'.supp).edgeSet :=
              (Nat.card_congr iso.mapEdgeSet).symm
            have hCyc : (∃ (u : (compSplit (some c')).supp)
                    (p : (H.induce (compSplit (some c')).supp).Walk u u),
                  p.IsCycle ∧ Odd p.length) ↔
                (∃ (u : c'.supp) (p : (H'.induce c'.supp).Walk u u),
                  p.IsCycle ∧ Odd p.length) := by
              constructor
              · rintro ⟨u, p, hp, ho⟩
                exact ⟨iso.symm u, p.map iso.symm.toHom, hp.map iso.symm.injective,
                  by simpa using ho⟩
              · rintro ⟨u, p, hp, ho⟩
                exact ⟨iso u, p.map iso.toHom, hp.map iso.injective, by simpa using ho⟩
            rw [hconn, hV, hE, hCyc]
          by_cases hodd : Odd k
          · rw [ite_eq_left hodd]
            have htu_iff :
                IsRootedSpanningTUSubgraph ⊤ r H ↔ IsRootedSpanningTUSubgraph ⊤ r' H' := by
              simp only [isRootedSpanningTUSubgraph_iff, le_top, true_and]
              have hr_eq :
                  compSplit (some (H'.connectedComponentMk r')) = H.connectedComponentMk r := rfl
              have hTr_iff : (H.induce (H.connectedComponentMk r).supp).IsTree ↔
                  (H'.induce (H'.connectedComponentMk r').supp).IsTree :=
                (hcomp_iso (H'.connectedComponentMk r')).symm.isTree_iff
              constructor
              · rintro ⟨hTr, hU⟩
                refine ⟨hTr_iff.mp hTr, fun c' hc' ↦ ?_⟩
                have hne : compSplit (some c') ≠ H.connectedComponentMk r := fun h ↦
                  hc' (Option.some_injective _ (compSplit.injective (h.trans hr_eq.symm)))
                exact (hiso_unicyclic c').mp (hU (compSplit (some c')) hne)
              · rintro ⟨hTr', hU'⟩
                refine ⟨hTr_iff.mpr hTr', fun c hc ↦ ?_⟩
                obtain ⟨o, rfl⟩ := compSplit.surjective c
                cases o with
                | none => exact hC_odd_iff.mpr hodd
                | some c' =>
                  have hne' : c' ≠ H'.connectedComponentMk r' := fun h ↦ hc (h ▸ hr_eq)
                  exact (hiso_unicyclic c').mpr (hU' c' hne')
            have hnum_eq : numUnicyclicComponents H r = numUnicyclicComponents H' r' + 1 := by
              rw [numUnicyclicComponents_eq_natCard, numUnicyclicComponents_eq_natCard]
              have hr_eq : compSplit (some (H'.connectedComponentMk r')) =
                  H.connectedComponentMk r := rfl
              let eNum : Option {c' : H'.ConnectedComponent // c' ≠ H'.connectedComponentMk r'} ≃
                  {c : H.ConnectedComponent // c ≠ H.connectedComponentMk r} :=
                { toFun := fun o ↦ match o with
                    | none => ⟨C, hC_ne_r⟩
                    | some ⟨c', hc'⟩ => ⟨compSplit (some c'), fun h ↦
                        hc' (Option.some_injective _ (compSplit.injective (h.trans hr_eq.symm)))⟩
                  invFun := fun ⟨c, hc⟩ ↦
                    match h : compSplit.symm c with
                    | none => none
                    | some c' => some ⟨c', fun h' ↦ by
                        have hc_eq : c = compSplit (some c') := by
                          rw [← h, compSplit.apply_symm_apply]
                        exact hc (hc_eq.trans (h' ▸ hr_eq))⟩
                  left_inv := fun o ↦ by
                    cases o with
                    | none =>
                      dsimp only
                      have hC0 : compSplit.symm C = none := compSplit.symm_apply_eq.mpr rfl
                      split
                      · rfl
                      · rename_i c' hc'; rw [hC0] at hc'; cases hc'
                    | some x =>
                      rcases x with ⟨c', hc'⟩
                      dsimp only
                      have hcs : compSplit.symm (compSplit (some c')) = some c' :=
                        compSplit.symm_apply_apply (some c')
                      split
                      · rename_i h0; rw [hcs] at h0; cases h0
                      · rename_i c'' h1
                        rw [hcs] at h1
                        cases Option.some.inj h1
                        rfl
                  right_inv := fun ⟨c, hc⟩ ↦ by
                    apply Subtype.ext
                    dsimp only
                    split
                    · rename_i h_eq
                      split at h_eq
                      · rename_i h0; exact (compSplit.symm_apply_eq.mp h0).symm
                      · cases h_eq
                    · rename_i x h_eq
                      split at h_eq
                      · cases h_eq
                      · rename_i c' h1
                        cases Option.some.inj h_eq
                        exact (compSplit.symm_apply_eq.mp h1).symm }
              rw [← Nat.card_congr eNum, Nat.card_eq_fintype_card, Fintype.card_option,
                ← Nat.card_eq_fintype_card]
            change (4 : ℤ) * (if IsRootedSpanningTUSubgraph ⊤ r' H'
                then (4 : ℤ) ^ numUnicyclicComponents H' r' else 0) =
              if IsRootedSpanningTUSubgraph ⊤ r H then (4 : ℤ) ^ numUnicyclicComponents H r else 0
            simp only [htu_iff, hnum_eq]
            split_ifs <;> ring
          · rw [ite_eq_right hodd, zero_mul]
            have hnot_tu : ¬ IsRootedSpanningTUSubgraph ⊤ r H := fun htu ↦
              hodd (hC_odd_iff.mp (((isRootedSpanningTUSubgraph_iff ⊤ r H).mp htu).2.2 C hC_ne_r))
            rw [ite_eq_right hnot_tu]

/-! #### 3.4 Main Theorem: Proposition 4.5 (Bapat Theorem 7.8) -/

/-- **Proposition 4.5** (Bapat, Theorem 7.8): for every finite simple graph `G`
on `V` with root vertex `r : V`, the determinant of the reduced signless Laplacian `Q̃(G)` equals
`∑ H ∈ spanningTUSubgraphs G r, 4 ^ (numUnicyclicComponents H r)`. -/
theorem det_reducedSignlessLapMatrix_eq_sum_tuSubgraphs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    (reducedSignlessLapMatrix G ℤ r).det =
      ∑ H ∈ spanningTUSubgraphs G r, (4 : ℤ) ^ (numUnicyclicComponents H r) := by
  classical
  let n : ℕ := Fintype.card {v : V // v ≠ r}
  let m : ℕ := G.edgeFinset.card
  let eV : Fin n ≃ {v : V // v ≠ r} := (Fintype.equivFin {v : V // v ≠ r}).symm
  let eE : Fin m ≃ ↥G.edgeFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)).symm
  let B : Matrix (Fin n) (Fin m) ℤ :=
    Matrix.of fun i j ↦ if (eV i).1 ∈ (eE j).1 then 1 else 0
  -- Step 1: Factor `Q̃(G) = B * Bᵀ`:
  have hBBt : B * Bᵀ = (reducedSignlessLapMatrix G ℤ r).submatrix eV eV := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      reducedSignlessLapMatrix_apply, B, Matrix.of_apply]
    by_cases hik : i = k
    · subst hik
      rw [SimpleGraph.signlessLapMatrix_apply_eq]
      have hterm : ∀ j : Fin m,
          (if (eV i).1 ∈ (eE j).1 then (1 : ℤ) else 0) *
              (if (eV i).1 ∈ (eE j).1 then 1 else 0) =
            if (eV i).1 ∈ (eE j).1 then 1 else 0 := fun j ↦ by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_boole, Nat.cast_inj]
      rw [← SimpleGraph.card_incidenceFinset_eq_degree]
      refine Finset.card_bij (fun (j : Fin m) _ ↦ (eE j).1)
        (fun j hj ↦ SimpleGraph.mem_incidenceFinset.mpr
          ⟨SimpleGraph.mem_edgeFinset.mp (eE j).2, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ eE.injective (Subtype.ext h))
        (fun e he ↦ by
          have ⟨heG, hve⟩ := SimpleGraph.mem_incidenceFinset.mp he
          exact ⟨eE.symm ⟨e, SimpleGraph.mem_edgeFinset.mpr heG⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [Equiv.apply_symm_apply] using hve⟩,
            congrArg Subtype.val (eE.apply_symm_apply _)⟩)
    · have hne_v : (eV i).1 ≠ (eV k).1 := fun h ↦ hik (eV.injective (Subtype.ext h))
      rw [SimpleGraph.signlessLapMatrix_apply_ne G ℤ hne_v]
      have hterm : ∀ j : Fin m,
          (if (eV i).1 ∈ (eE j).1 then (1 : ℤ) else 0) *
              (if (eV k).1 ∈ (eE j).1 then 1 else 0) =
            if (eE j).1 = s((eV i).1, (eV k).1) then 1 else 0 := fun j ↦ by
        by_cases h1 : (eV i).1 ∈ (eE j).1 <;> by_cases h2 : (eV k).1 ∈ (eE j).1
        · have heq : (eE j).1 = s((eV i).1, (eV k).1) :=
            sym2_eq_of_mem_of_mem_of_ne h1 h2 hne_v
          simp [heq]
        · have hne : (eE j).1 ≠ s((eV i).1, (eV k).1) := fun h ↦ h2 (h ▸ Sym2.mem_mk_right _ _)
          simp [h1, h2, hne]
        · have hne : (eE j).1 ≠ s((eV i).1, (eV k).1) := fun h ↦ h1 (h ▸ Sym2.mem_mk_left _ _)
          simp [h1, h2, hne]
        · have hne : (eE j).1 ≠ s((eV i).1, (eV k).1) := fun h ↦ h1 (h ▸ Sym2.mem_mk_left _ _)
          simp [h1, h2, hne]
      simp_rw [hterm]
      by_cases hadj : G.Adj (eV i).1 (eV k).1
      · rw [ite_eq_left hadj]
        let j₀ := eE.symm ⟨s((eV i).1, (eV k).1), SimpleGraph.mem_edgeFinset.mpr hadj⟩
        have hj₀ : (eE j₀).1 = s((eV i).1, (eV k).1) :=
          congrArg Subtype.val (eE.apply_symm_apply _)
        have hiff : ∀ j : Fin m, ((eE j).1 = s((eV i).1, (eV k).1)) ↔ j = j₀ := fun j ↦
          ⟨fun h ↦ eE.injective (Subtype.ext (h.trans hj₀.symm)), fun h ↦ h ▸ hj₀⟩
        simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · rw [ite_eq_right hadj]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ite_eq_right]
        intro h
        exact hadj (SimpleGraph.mem_edgeFinset.mp (h ▸ (eE j).2))
  -- Step 2: Apply finite Cauchy–Binet (`Matrix.det_mul_eq_sum_powersetCard_fin`):
  have hcb : (reducedSignlessLapMatrix G ℤ r).det =
      ∑ s : Set.powersetCard (Fin m) n,
        (B.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det ^ 2 := by
    rw [← Matrix.det_submatrix_equiv_self eV, ← hBBt, Matrix.det_mul_eq_sum_powersetCard_fin]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have htr : (Bᵀ.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det =
        (B.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det := by
      rw [← Matrix.det_transpose]
      rfl
    rw [htr, sq]
  -- Step 3: Evaluate each `n × n` minor via `det_subIncidenceMatrix_sq`:
  let edgeSetOf (s : Set.powersetCard (Fin m) n) : Finset (Sym2 V) :=
    s.val.image fun j ↦ (eE j).1
  let graphOf (s : Set.powersetCard (Fin m) n) : SimpleGraph V :=
    SimpleGraph.fromEdgeSet (edgeSetOf s : Set (Sym2 V))
  have hgraphOf_le : ∀ s, graphOf s ≤ G := fun s u v huv ↦ by
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    rcases Finset.mem_image.mp huv.1 with ⟨j, _, hj⟩
    have hmem : s(u, v) ∈ G.edgeFinset := hj ▸ (eE j).2
    exact SimpleGraph.mem_edgeFinset.mp hmem
  have hminor : ∀ s : Set.powersetCard (Fin m) n,
      (B.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det ^ 2 =
        if IsRootedSpanningTUSubgraph G r (graphOf s) then
          (4 : ℤ) ^ (numUnicyclicComponents (graphOf s) r)
        else 0 := by
    intro s
    have hloopless : ∀ e ∈ edgeSetOf s, ¬ e.IsDiag := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
      exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (eE j).2)
    let f : Fin n ↪o Fin m := Set.powersetCard.ofFinEmbEquiv.symm s
    have hf_range : ∀ j : Fin m, j ∈ s.val ↔ ∃ i : Fin n, f i = j := fun j ↦ by
      have h1 : s.val = Finset.univ.map f.toEmbedding := by
        have := (Set.powersetCard.ofFinEmbEquiv.apply_symm_apply s)
        exact (congrArg Subtype.val this).symm
      rw [h1, Finset.mem_map]
      simp
    let eEs : Fin n ≃ ↥(edgeSetOf s) :=
      Equiv.ofBijective
        (fun i ↦ ⟨(eE (f i)).1, Finset.mem_image.mpr ⟨f i, (hf_range (f i)).mpr ⟨i, rfl⟩, rfl⟩⟩)
        ⟨fun i₁ i₂ h ↦ f.injective (eE.injective (Subtype.ext
          (congrArg (fun x : ↥(edgeSetOf s) ↦ x.1) h))),
          fun ⟨e, he⟩ ↦ by
            rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
            obtain ⟨i, rfl⟩ := (hf_range j).mp hj
            exact ⟨i, rfl⟩⟩
    have hmat_eq : B.submatrix id f = subIncidenceMatrix r eV (fun j ↦ (eEs j).1) := by
      ext i j; rfl
    rw [hmat_eq, det_subIncidenceMatrix_sq n r (edgeSetOf s) hloopless eV eEs]
    have htu_iff : IsRootedSpanningTUSubgraph ⊤ r (SimpleGraph.fromEdgeSet (edgeSetOf s : Set _)) ↔
        IsRootedSpanningTUSubgraph G r (graphOf s) := by
      simp only [graphOf, isRootedSpanningTUSubgraph_iff, le_top, true_and, hgraphOf_le s]
    simp only [htu_iff]
    rfl
  -- Step 4: Biject `{s | TU (graphOf s)}` with `spanningTUSubgraphs G r`:
  rw [hcb]
  simp_rw [hminor]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun s _ ↦ graphOf s)
    (fun s hs ↦ mem_spanningTUSubgraphs.mpr (Finset.mem_filter.mp hs).2)
    (fun s₁ _ s₂ _ heq ↦ by
      apply Subtype.ext
      have hE1 : (graphOf s₁).edgeFinset = edgeSetOf s₁ := by
        ext e
        simp only [graphOf, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet,
          Set.mem_sdiff, Finset.mem_coe]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        rcases Finset.mem_image.mp h with ⟨j, _, rfl⟩
        exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (eE j).2)
      have hE2 : (graphOf s₂).edgeFinset = edgeSetOf s₂ := by
        ext e
        simp only [graphOf, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet,
          Set.mem_sdiff, Finset.mem_coe]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        rcases Finset.mem_image.mp h with ⟨j, _, rfl⟩
        exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (eE j).2)
      have hEeq : edgeSetOf s₁ = edgeSetOf s₂ := by
        ext e
        rw [← hE1, ← hE2, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset, heq]
      ext j
      constructor
      · intro hj
        have hmem : (eE j).1 ∈ edgeSetOf s₂ := hEeq ▸ Finset.mem_image.mpr ⟨j, hj, rfl⟩
        rcases Finset.mem_image.mp hmem with ⟨j', hj', hjj⟩
        rwa [eE.injective (Subtype.ext hjj)] at hj'
      · intro hj
        have hmem : (eE j).1 ∈ edgeSetOf s₁ := hEeq.symm ▸ Finset.mem_image.mpr ⟨j, hj, rfl⟩
        rcases Finset.mem_image.mp hmem with ⟨j', hj', hjj⟩
        rwa [eE.injective (Subtype.ext hjj)] at hj')
    (fun H hH ↦ by
      have htu := mem_spanningTUSubgraphs.mp hH
      have hcardH : H.edgeFinset.card = n := by
        have h1 := card_edgeFinset_of_isRootedSpanningTUSubgraph htu
        have h2 : Fintype.card {v : V // v ≠ r} = Fintype.card V - 1 := by
          have hc := Fintype.card_subtype_compl (fun v : V ↦ v = r)
          rw [Fintype.card_unique (α := {v : V // v = r})] at hc
          exact hc
        have h3 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
        dsimp only [n]
        omega
      let sval : Finset (Fin m) := Finset.univ.filter fun j ↦ (eE j).1 ∈ H.edgeFinset
      have hcard_s : sval.card = n := by
        rw [← hcardH]
        refine Finset.card_bij (fun (j : Fin m) _ ↦ (eE j).1)
          (fun j hj ↦ (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ eE.injective (Subtype.ext h))
          (fun e he ↦ by
            have heG : e ∈ G.edgeFinset :=
              SimpleGraph.mem_edgeFinset.mpr
                (SimpleGraph.edgeSet_mono ((isRootedSpanningTUSubgraph_iff G r H).mp htu).1
                  (SimpleGraph.mem_edgeFinset.mp he))
            exact ⟨eE.symm ⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [Equiv.apply_symm_apply] using he⟩,
              congrArg Subtype.val (eE.apply_symm_apply _)⟩)
      let s : Set.powersetCard (Fin m) n := ⟨sval, Set.powersetCard.mem_iff.mpr hcard_s⟩
      have hgs : graphOf s = H := by
        ext u v
        simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, edgeSetOf, s, sval,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨j, hj, hje⟩, _⟩
          exact SimpleGraph.mem_edgeFinset.mp (hje ▸ hj)
        · intro huv
          have huvG : s(u, v) ∈ G.edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr (((isRootedSpanningTUSubgraph_iff G r H).mp htu).1 huv)
          exact ⟨⟨eE.symm ⟨s(u, v), huvG⟩, by
            simpa [Equiv.apply_symm_apply, SimpleGraph.mem_edgeFinset] using huv,
            congrArg Subtype.val (eE.apply_symm_apply _)⟩, huv.ne⟩
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgs ▸ htu⟩, hgs⟩)
    (fun _ _ ↦ rfl)

end Papers.arxiv_1806_04289
