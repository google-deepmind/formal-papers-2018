module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Kenny, "Dugundji systems and a
   retract characterization of effective zero-dimensionality", arXiv:1801.10280 (v5),
   https://arxiv.org/abs/1801.10280. Original paper copyright (c) 2018-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1801_10280.EffParacompactness

import PaperLib.Computability.Primrec.NormalForm
import Papers.arxiv_1801_10280.CompTools
import Papers.arxiv_1801_10280.ParacompactnessCounterexampleBasis
import TauCeti.Computability.RE
import TauCeti.Topology.Instances.CantorSpace

/-!
# Counterexample to the Axiom-1 Version of Lemma 6

This module formalizes the Cantor-space halting counterexample
`not_isComputableProblem_effParac_ax1`, proving that the literal Axiom-1-only statement of
Lemma 6 (`short5crev2.tex` L1140–1164) fails in
general on `ℕ → Bool`, motivating the repaired Axiom-3 theorem `isComputableProblem_effParac`
in `EffParacompactness.lean`.

## Formalization Notes

- Lemma 6 (`short5crev2.tex` L1140–1164) states `IsRefinedInclusion`
  (Axiom 1) rather than `FormalInclAx3` (Axiom 3).
-/

public section

open scoped Topology
open Weihrauch Computability

namespace Papers.arxiv_1801_10280

open Ax1Counterexample

private def cxUSeq (m k : ℕ) : ℕ :=
  if k.unpair.1 = 0 then cxStd (zPrefix m) + 1 else cxPairP m (k.unpair.1 - 1) + 1

private def cxUm (m i : ℕ) : OpenSets (ℕ → Bool) :=
  ⟨if i = 0 then PiNat.wordCylinder (zPrefix m)
    else PiNat.wordCylinder (zPrefix m) ∪ PiNat.wordCylinder (branchPrefix m (i - 1)),
    by split_ifs <;> [exact (PiNat.isClopen_wordCylinder _).isOpen;
      exact (PiNat.isClopen_wordCylinder _).isOpen.union (PiNat.isClopen_wordCylinder _).isOpen]⟩

/-- Genuine Cantor-space halting counterexample refuting the literal Axiom-1-only version of
Lemma 6 (`short5crev2.tex`, L1140–1164; see `README.md`). -/
theorem not_isComputableProblem_effParac_ax1 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T0Space X)
      (α : BasisNumbering X) (a₀ : ℕ) (ha₀ : α a₀ = ∅)
      (sqsubset : ℕ → ℕ → Prop) (_ : IsCERel sqsubset)
      (_ : IsRefinedInclusion α α sqsubset)
      (αHat : ℕ → ClosedSets X)
      (_ : IsComputableMap Representation.natRep (closedSetRep α) (αHat : ℕ →. ClosedSets X))
      (_ : (αHat a₀).1 = ∅)
      (_ : ∀ a, α a ⊆ (αHat a).1)
      (_ : ∀ ⦃a b⦄, sqsubset a b → (αHat a).1 ⊆ α b)
      (t : ℕ → ℕ → ℕ)
      (_ : IsComputableMap Representation.natRep Representation.idBaire (t : ℕ →. (ℕ → ℕ)))
      (_ : ∀ n, ∃ x : X, x ∈ stdUnpaddedRep α (t n))
      (_ : Dense {x : X | ∃ n : ℕ, x ∈ stdUnpaddedRep α (t n)}),
      ¬ IsComputableProblem (effParacProblem α ⟨a₀, ha₀⟩) := by
  obtain ⟨A, _, hA_not, a, ha_comp, ha_inj, ha_range⟩ :=
    exists_computable_injective_not_computablePred_range
  let α : BasisNumbering (ℕ → Bool) := cxBasis ha_inj ha_range
  let a₀ : ℕ := cxCompl (cxStd [])
  have ha₀ : α a₀ = ∅ := by
    rw [cxBasis_apply, cxSet_compl, cxSet_std isBrWord_nil, PiNat.wordCylinder_nil, Set.compl_univ]
  have hCE : IsCERel (Eq : ℕ → ℕ → Prop) :=
    isCERel_iff.mpr ((Primrec.eq.comp Primrec.fst Primrec.snd).computablePred.to_re)
  have hRef : IsRefinedInclusion α α Eq :=
    isRefinedInclusion_iff.mpr ⟨isFormalInclusion_iff.mpr fun _ _ h ↦ h ▸ Set.Subset.rfl,
      formalInclAx1_iff.mpr fun b x hx ↦ ⟨b, hx, rfl⟩⟩
  let αHat : ℕ → ClosedSets (ℕ → Bool) := fun c ↦
    ⟨α c, by rw [cxBasis_apply]; exact (cxSet_isClopen ha_inj c).isClosed⟩
  have hαHat_comp : IsComputableMap Representation.natRep (closedSetRep α)
      (αHat : ℕ →. ClosedSets (ℕ → Bool)) := by
    refine isComputableMap_natRep_iff.mpr ⟨fun c _ ↦ cxCompl c + 1, ?_, fun c ↦ ?_⟩
    · exact computable₂_mk ((Computable.succ.comp (computable_cxPack6
        (computable_ite_bool (Primrec.eq.decide.to_comp.comp (computable_epField 0)
          (Computable.const 1)) (Computable.const 0) (Computable.const 1))
        (computable_epField 1) (computable_epField 2) (computable_epField 3)
        (computable_epField 4) (computable_epField 5))).comp Computable.fst) fun c _ ↦ by
          dsimp only; rw [cxCompl_def, Nat.succ_eq_add_one]; simp only [decide_eq_true_eq]
    · rw [mem_closedSetRep_iff]
      have hcompl : openSetOfName α (fun _ ↦ cxCompl c + 1) = (α c)ᶜ := by
        ext x; simp only [mem_openSetOfName_iff, Set.mem_compl_iff, Nat.add_sub_cancel]
        dsimp only [α]; rw [cxBasis_apply, cxSet_compl, cxBasis_apply]
        exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨0, by omega, hx⟩⟩
      rw [hcompl, compl_compl]
  let t : ℕ → ℕ → ℕ := fun n c ↦
    if decMemList a (binaryWordEquiv n) c = true then c else cxStd []
  have ht_comp : IsComputableMap Representation.natRep Representation.idBaire (t : ℕ →. (ℕ → ℕ)) :=
    isComputableMap_natRep_iff.mpr ⟨t, computable₂_mk (computable_ite_bool
      ((computable_decMemList ha_comp).comp (computable_binaryWordEquiv.comp Computable.fst)
        Computable.snd)
      Computable.snd (Computable.const (cxStd []))) fun _ _ ↦ rfl, fun n ↦ Part.mem_some (t n)⟩
  have hUniv : α (cxStd []) = Set.univ := by
    rw [cxBasis_apply, cxSet_std isBrWord_nil, PiNat.wordCylinder_nil]
  have hmem_t : ∀ n, finSupSeq (binaryWordEquiv n) ∈ stdUnpaddedRep α (t n) := fun n ↦
    mem_stdUnpaddedRep_iff.mpr fun c ↦ ⟨fun hxc ↦
      ⟨c, by
        rw [cxBasis_apply] at hxc
        have hd := (decMemList_iff a (binaryWordEquiv n) c).mpr hxc
        dsimp only [t]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h]⟩,
      by rintro ⟨c', rfl⟩; dsimp only [t]; split_ifs with hdec
         · rw [cxBasis_apply]; exact (decMemList_iff a (binaryWordEquiv n) c').mp hdec
         · rw [hUniv]; trivial⟩
  have ht_dense : Dense {x : ℕ → Bool | ∃ n : ℕ, x ∈ stdUnpaddedRep α (t n)} := by
    rw [dense_iff_inter_open]; intro U hU ⟨x, hxU⟩
    obtain ⟨_, ⟨x₀, N, rfl⟩, hx₀, hsub⟩ :=
      (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).exists_subset_of_mem_open hxU hU
    rw [← PiNat.mem_cylinder_iff_eq.mp hx₀] at hsub
    let n := binaryWordEquiv.symm (prefixWord x N)
    refine ⟨finSupSeq (binaryWordEquiv n), hsub (PiNat.mem_cylinder_iff.mpr fun i hi ↦ ?_),
      n, hmem_t n⟩
    simp only [n, Equiv.apply_symm_apply]; rw [finSupSeq_apply]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi),
      getElem_prefixWord]; rfl
  refine ⟨ℕ → Bool, inferInstance, inferInstance, α, a₀, ha₀, Eq, hCE, hRef, αHat, hαHat_comp,
    ha₀, fun _ ↦ Set.Subset.rfl, fun _ _ h ↦ h ▸ Set.Subset.rfl, t, ht_comp,
    fun n ↦ ⟨_, hmem_t n⟩, ht_dense, ?_⟩
  rw [isComputableProblem_iff]; intro ⟨F, hF_comp, hF_real⟩
  have huSeq_comp : Computable₂ cxUSeq := by
    have hstd : Computable fun m : ℕ ↦ cxStd (zPrefix m) + 1 :=
      (Computable.succ.comp (computable_cxPack6 (Computable.const 0) (Computable.const 0)
        (Computable.const 0) (Computable.const 0) (Computable.const 0)
        (computable_binaryWordEquiv_symm.comp computable_zPrefix))).of_eq fun _ ↦
        by simp [cxStd_def, cxPack6_def]
    have hp : Computable₂ fun m i : ℕ ↦ cxPairP m i + 1 := computable₂_mk
      (Computable.succ.comp (computable_cxPack6 (Computable.const 0) (Computable.const 1)
        Computable.fst Computable.snd (Computable.const 0) (Computable.const 0)))
      fun _ _ ↦ by simp [cxPairP_def, cxPack6_def]
    exact computable₂_mk (computable_ite_bool
      (Primrec.eq.decide.to_comp.comp (primrec_fst_unpair.to_comp.comp Computable.snd)
        (Computable.const 0)) (hstd.comp Computable.fst)
      (hp.comp Computable.fst (Primrec.pred.to_comp.comp
        (primrec_fst_unpair.to_comp.comp Computable.snd))))
      fun _ _ ↦ by dsimp only [cxUSeq]; simp [Nat.pred_eq_sub_one]
  have hUm_rep : ∀ m, cxUm m ∈ (openSetRep α).seqRep (cxUSeq m) := fun m ↦ by
    rw [Representation.mem_seqRep_iff]; intro i; rw [mem_openSetRep_iff]; ext x
    simp only [mem_openSetOfName_iff, unpairSeq_apply, cxUm, cxUSeq, Nat.unpair_pair]
    split_ifs with hi
    · subst hi; rw [Nat.add_sub_cancel, cxBasis_apply, cxSet_std (isBrWord_zPrefix m)]
      exact ⟨fun h ↦ ⟨0, by simp, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    · rw [Nat.add_sub_cancel, cxBasis_apply, cxSet_pairP a m (i - 1)]
      exact ⟨fun h ↦ ⟨0, by simp, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  have hUm_ne : ∀ m, ((effParacProblem α ⟨a₀, ha₀⟩).toMultifunction (cxUm m)).Nonempty := fun m ↦ by
    let V : ℕ → OpenSets (ℕ → Bool) := fun
      | 0 => cxUm m 0
      | i + 1 => ⟨PiNat.wordCylinder (branchPrefix m i), (PiNat.isClopen_wordCylinder _).isOpen⟩
    let Aseq : ℕ → ClosedSets (ℕ → Bool) := fun
      | 0 => ⟨PiNat.wordCylinder (zPrefix m), (PiNat.isClopen_wordCylinder _).isClosed⟩
      | i + 1 => ⟨PiNat.wordCylinder (branchPrefix m i), (PiNat.isClopen_wordCylinder _).isClosed⟩
    have hVA : ∀ i, (V i).1 ⊆ (Aseq i).1 := fun | 0 => fun _ h ↦ h | _ + 1 => fun _ h ↦ h
    have hAU : ∀ i, (Aseq i).1 ⊆ (cxUm m i).1 :=
      fun | 0 => fun _ h ↦ h | _ + 1 => fun _ h ↦ Or.inr h
    have hVeq : (⋃ i, (V i).1) = ⋃ i, (cxUm m i).1 := by
      ext x; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hAU i (hVA i hi)⟩, fun ⟨i, hi⟩ ↦ match i with
        | 0 => ⟨0, hi⟩ | k + 1 => hi.elim (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨k + 1, h⟩⟩
    have hAlf : IsLFInUnion α (fun i ↦ (Aseq i).1) := by
      rw [isLFInUnion_def]; intro x i hxi; cases i with
      | zero =>
        refine ⟨cxStd (zPrefix m), {0}, ?_, fun j ⟨_, hyj, hy⟩ ↦ ?_⟩
        · rw [cxBasis_apply, cxSet_std (isBrWord_zPrefix m)]; exact hxi
        · rw [cxBasis_apply, cxSet_std (isBrWord_zPrefix m)] at hy
          cases j with
          | zero => simp
          | succ k => exact False.elim ((Set.disjoint_left.mp brCyl_disjoint_zCyl) hyj hy)
      | succ k =>
        refine ⟨cxPairP m k, {0, k + 1}, ?_, fun j ⟨_, hyj, hy⟩ ↦ ?_⟩
        · rw [cxBasis_apply, cxSet_pairP]; exact Or.inr hxi
        · rw [cxBasis_apply, cxSet_pairP] at hy
          rcases j with _ | k'
          · simp
          · rcases hy with hz | hbr
            · exact False.elim ((Set.disjoint_left.mp brCyl_disjoint_zCyl) hyj hz)
            · by_cases hk : k' = k
              · simp [hk]
              · exact False.elim ((Set.disjoint_left.mp (brCyl_disjoint_of_ne hk)) hyj hbr)
    have hA_open : IsOpen (⋃ i, (Aseq i).1) := by
      have heq : (⋃ i, (Aseq i).1) = ⋃ i, (cxUm m i).1 := Set.Subset.antisymm
        (fun _ hx ↦ by
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx; exact Set.mem_iUnion.mpr ⟨i, hAU i hi⟩)
        (hVeq.symm.subset.trans fun _ hx ↦ by
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx; exact Set.mem_iUnion.mpr ⟨i, hVA i hi⟩)
      rw [heq]; exact isOpen_iUnion fun i ↦ (cxUm m i).2
    rw [effParacProblem_def]
    exact ⟨(V, ⟨Aseq, hAlf, hA_open⟩, id), fun i ↦ ⟨hVA i, hAU i⟩, hVeq⟩
  let G : (ℕ → ℕ) →. (ℕ → ℕ) := fun p ↦ F (cxUSeq (p 0))
  have hG_comp : IsType2Computable G :=
    (funext fun p ↦ Part.bind_some (cxUSeq (p 0)) F :
      (fun p : ℕ → ℕ ↦ (Part.some (cxUSeq (p 0))).bind F) = G) ▸
      hF_comp.comp (isType2Computable_apply_zero huSeq_comp)
  have hUm_rep' : ∀ m, cxUm m ∈ (effParacProblem α ⟨a₀, ha₀⟩).ρX (cxUSeq m) := fun m ↦
    effParacProblem_ρX α ⟨a₀, ha₀⟩ ▸ hUm_rep m
  have hG_dom : ∀ m : ℕ, (G (fun _ ↦ m)).Dom := fun m ↦ by
    obtain ⟨q, hq, _⟩ := Problem.isPartialRealizer_iff.mp hF_real (hUm_rep' m) (hUm_ne m)
    exact Part.dom_iff_mem.mpr ⟨q, hq⟩
  obtain ⟨ψ, hψ_comp, hψ_mem⟩ := hG_comp.exists_computable₂_mem_const hG_dom
  have hψ_spec : ∀ m, ∃ res ∈ (effParacProblem α ⟨a₀, ha₀⟩).ρY (ψ m),
      res ∈ (effParacProblem α ⟨a₀, ha₀⟩).toMultifunction (cxUm m) := fun m ↦ by
    obtain ⟨q, hq, y, hyq, hyU⟩ := Problem.isPartialRealizer_iff.mp hF_real (hUm_rep' m) (hUm_ne m)
    exact ⟨y, Part.mem_unique (hψ_mem m) hq ▸ hyq, hyU⟩
  let qN : ℕ → ℕ → ℕ := fun m l ↦ ψ m (16 * l + 5)
  let rN : ℕ → ℕ → ℕ := fun m l ↦ ψ m (16 * l + 13)
  let eN : ℕ → ℕ → ℕ := fun m j ↦ ψ m (4 * j + 3)
  let vN : ℕ → ℕ → ℕ → ℕ := fun m j k ↦ ψ m (2 * Nat.pair j k)
  let iB : ℕ → ℕ → ℕ := fun m l ↦ max (cxBound (qN m l)) (maxRange (rN m l + 1)
    fun j ↦ if j ∈ Finset.equivBitIndices (rN m l) then eN m j + 1 else 0)
  have hqC : Computable₂ qN := computable₂_mk (hψ_comp.comp Computable.fst
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 16)
      Computable.snd) (Computable.const 5))) fun _ _ ↦ rfl
  have hrC : Computable₂ rN := computable₂_mk (hψ_comp.comp Computable.fst
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 16)
      Computable.snd) (Computable.const 13))) fun _ _ ↦ rfl
  have heC : Computable₂ eN := computable₂_mk (hψ_comp.comp Computable.fst
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 4)
      Computable.snd) (Computable.const 3))) fun _ _ ↦ rfl
  have hvC : Computable fun mjk : ℕ × (ℕ × ℕ) ↦ vN mjk.1 mjk.2.1 mjk.2.2 :=
    (hψ_comp.comp Computable.fst (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd)))).of_eq fun _ ↦ rfl
  have hiBC : Computable₂ iB := computable₂_mk (f := iB) (Primrec.nat_max.to_comp.comp
    (computable_cxBound.comp (hqC.comp Computable.fst Computable.snd))
    (computable_maxRange (Computable.succ.comp (hrC.comp Computable.fst Computable.snd))
      (computable₂_mk (f := fun (ml : ℕ × ℕ) j ↦
          if j ∈ Finset.equivBitIndices (rN ml.1 ml.2) then eN ml.1 j + 1 else 0)
        (computable_ite_bool
          (Primrec.mem_equivBitIndices.decide.to_comp.comp (hrC.comp
            (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
            Computable.snd)
          (Computable.succ.comp (heC.comp (Computable.fst.comp Computable.fst) Computable.snd))
          (Computable.const 0)) fun _ _ ↦ by simp only [decide_eq_true_eq])))
    fun _ _ ↦ rfl
  let searchFn : ℕ → ℕ → Option Bool := fun m n ↦
    let l := n.unpair.1; let j := n.unpair.2.unpair.1; let k := n.unpair.2.unpair.2
    let I := iB m l
    if decMemList a (xWord m) (qN m l) = true ∧ eN m j = I + 1 ∧ 1 ≤ vN m j k ∧
        decMemList a (branchPrefix m I) (vN m j k - 1) = true then
      some (decide (cxTag (vN m j k - 1) = 3))
    else none
  have hsearch_comp : Computable₂ searchFn := by
    let pFst : Computable fun mn : ℕ × ℕ ↦ mn.1 := Computable.fst
    let pSnd : Computable fun mn : ℕ × ℕ ↦ mn.2 := Computable.snd
    have hl := primrec_fst_unpair.to_comp.comp pSnd
    have hj := primrec_fst_unpair.to_comp.comp (primrec_snd_unpair.to_comp.comp pSnd)
    have hk := primrec_snd_unpair.to_comp.comp (primrec_snd_unpair.to_comp.comp pSnd)
    have hI := hiBC.comp pFst hl
    have hv := hvC.comp (pFst.pair (hj.pair hk))
    have hcond := Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
      ((computable_decMemList ha_comp).comp (computable_xWord.comp pFst) (hqC.comp pFst hl))
      (Primrec.eq.decide.to_comp.comp (heC.comp pFst hj) (Computable.succ.comp hI)))
      (Primrec.nat_le.decide.to_comp.comp (Computable.const 1) hv))
      ((computable_decMemList ha_comp).comp
        (computable_branchPrefix.comp pFst hI) (Primrec.pred.to_comp.comp hv))
    have hres := Primrec.option_some.to_comp.comp (Primrec.eq.decide.to_comp.comp
      ((computable_epField 1).comp (Primrec.pred.to_comp.comp hv)) (Computable.const 3))
    exact computable₂_mk (computable_ite_bool hcond hres (Computable.const none))
      fun _ _ ↦ by dsimp only [searchFn]; rw [cxTag_def]; simp [Bool.and_eq_true, and_assoc]
  have hsearch_spec : ∀ m n b, searchFn m n = some b → (b = true ↔ m ∈ A) := by
    intro m n b hb; dsimp only [searchFn] at hb; split_ifs at hb with hcond
    obtain ⟨hxm, hej, hge, hyc⟩ := hcond
    obtain rfl : decide (cxTag (vN m n.unpair.2.unpair.1 n.unpair.2.unpair.2 - 1) = 3) = b :=
      Option.some.inj hb
    obtain ⟨res, hres_rep, hres_prop⟩ := hψ_spec m
    rw [effParacProblem_def] at hres_prop
    obtain ⟨hsub, _⟩ := hres_prop
    have hVA : ∀ i, (res.1 i).1 ⊆ (res.2.1.1 i).1 := fun i ↦ (hsub i).1
    have hAU : ∀ i, (res.2.1.1 i).1 ⊆ (cxUm m (res.2.2 i)).1 := fun i ↦ (hsub i).2
    rcases res with ⟨V, Alf, e⟩
    rw [effParacProblem_ρY, Representation.mem_prod_iff, Representation.mem_prod_iff,
      mem_lfRep2_iff, Representation.mem_idBaire_iff] at hres_rep
    rcases hres_rep with ⟨hV_rep, ⟨_, _, hAlf_fin⟩, he_rep⟩
    dsimp only at he_rep
    let l := n.unpair.1; let j := n.unpair.2.unpair.1; let k := n.unpair.2.unpair.2
    let I := iB m l; let q₀ := qN m l; let c := vN m j k - 1
    have hc_sub_V : cxSet a c ⊆ (V j).1 := fun z hz ↦ by
      rw [mem_openSetRep_iff.mp (Representation.mem_seqRep_iff.mp hV_rep j), mem_openSetOfName_iff]
      exact ⟨k, hge, by rw [cxBasis_apply]; exact hz⟩
    have hc_sub_U : cxSet a c ⊆
        PiNat.wordCylinder (zPrefix m) ∪ PiNat.wordCylinder (branchPrefix m I) := fun z hz ↦ by
      have hzu := hAU j (hVA j (hc_sub_V hz))
      have he_eq : e j = I + 1 := by
        rw [he_rep, oddSubseq_apply, oddSubseq_apply]
        simpa only [eN, show 2 * (2 * j + 1) + 1 = 4 * j + 3 by omega] using hej
      simpa [cxUm, he_eq] using hzu
    have hj_notin : j ∉ fsNat (rN m l) := fun hjmem ↦ by
      have hjmem' : j ∈ Finset.equivBitIndices (rN m l) := mem_fsNat_iff.mp hjmem
      have hjlt := mem_equivBitIndices_lt_succ hjmem'
      have hle := le_maxRange (fun j' ↦ if j' ∈ Finset.equivBitIndices (rN m l) then
        eN m j' + 1 else 0) hjlt
      have h1 : (if j ∈ Finset.equivBitIndices (rN m l) then eN m j + 1 else 0) = eN m j + 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd hjmem' h
      have he_le : eN m j + 1 ≤ I := h1 ▸ hle.trans (le_max_right (cxBound q₀) _)
      have hej' : eN m j = I + 1 := hej
      omega
    have hc_disj_q₀ : Disjoint (cxSet a c) (cxSet a q₀) := by
      rw [Set.disjoint_left]; intro z hzc hzq
      have hq_eq : evenSubseq (oddSubseq (evenSubseq (oddSubseq (ψ m)))) l = qN m l := by
        simp only [qN, evenSubseq_apply, oddSubseq_apply,
          show 2 * (2 * (2 * (2 * l) + 1)) + 1 = 16 * l + 5 by omega]
      have hr_eq : oddSubseq (oddSubseq (evenSubseq (oddSubseq (ψ m)))) l = rN m l := by
        simp only [rN, evenSubseq_apply, oddSubseq_apply,
          show 2 * (2 * (2 * (2 * l + 1) + 1)) + 1 = 16 * l + 13 by omega]
      exact hj_notin (hr_eq ▸ hAlf_fin l j ⟨z, hVA j (hc_sub_V hzc),
        by rw [hq_eq, cxBasis_apply]; exact hzq⟩)
    exact cxTag_of_mem_sub ha_range ((decMemList_iff a _ _).mp hxm) (le_max_left _ _)
      ((decMemList_iff a _ _).mp hyc) hc_sub_U hc_disj_q₀
  have hsearch_dom : ∀ m, ∃ n b, searchFn m n = some b := fun m ↦ by
    obtain ⟨res, hres_rep, hres_prop⟩ := hψ_spec m
    rw [effParacProblem_def] at hres_prop
    obtain ⟨hsub, hVeq⟩ := hres_prop
    have hVA : ∀ i, (res.1 i).1 ⊆ (res.2.1.1 i).1 := fun i ↦ (hsub i).1
    have hAU : ∀ i, (res.2.1.1 i).1 ⊆ (cxUm m (res.2.2 i)).1 := fun i ↦ (hsub i).2
    rcases res with ⟨V, Alf, e⟩
    rw [effParacProblem_ρY, Representation.mem_prod_iff, Representation.mem_prod_iff,
      mem_lfRep2_iff, Representation.mem_idBaire_iff] at hres_rep
    rcases hres_rep with ⟨hV_rep, ⟨_, hAlf_cov, _⟩, he_rep⟩
    dsimp only at he_rep
    have hxU : finSupSeq (xWord m) ∈ ⋃ i, (cxUm m i).1 :=
      Set.mem_iUnion.mpr ⟨0, by simpa [cxUm] using xPt_mem_zCyl m⟩
    have hxA : finSupSeq (xWord m) ∈ ⋃ j, (Alf.1 j).1 := by
      rw [← hVeq] at hxU; obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxU
      exact Set.mem_iUnion.mpr ⟨j, hVA j hxj⟩
    rw [hAlf_cov] at hxA; obtain ⟨l, hxl⟩ := Set.mem_iUnion.mp hxA; let I := iB m l
    have hyU : finSupSeq (branchPrefix m I) ∈ ⋃ i, (cxUm m i).1 := by
      refine Set.mem_iUnion.mpr ⟨I + 1, ?_⟩
      dsimp only [cxUm]; rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel]
      exact Or.inr (finSupSeq_branchPrefix_mem_self m I)
    rw [← hVeq] at hyU; obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hyU
    have hyUm := hAU j (hVA j hyj)
    have hej : eN m j = I + 1 := by
      have he_eq : e j = eN m j := by
        rw [he_rep, oddSubseq_apply, oddSubseq_apply]; dsimp only [eN]; congr 1; omega
      rw [← he_eq]; by_contra hne; cases h : e j with
      | zero =>
        dsimp only [cxUm] at hyUm; rw [h, ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0] at hyUm
        exact (Set.disjoint_left.mp brCyl_disjoint_zCyl) (finSupSeq_branchPrefix_mem_self m I) hyUm
      | succ i' =>
        dsimp only [cxUm] at hyUm
        rw [h, ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel] at hyUm
        rcases hyUm with hz | hbr
        · exact (Set.disjoint_left.mp brCyl_disjoint_zCyl) (finSupSeq_branchPrefix_mem_self m I) hz
        · exact (Set.disjoint_left.mp (brCyl_disjoint_of_ne (by omega : I ≠ i')))
            (finSupSeq_branchPrefix_mem_self m I) hbr
    have hy_open := mem_openSetRep_iff.mp (Representation.mem_seqRep_iff.mp hV_rep j)
    rw [hy_open, mem_openSetOfName_iff] at hyj; obtain ⟨k, hge, hyc⟩ := hyj
    refine ⟨Nat.pair l (Nat.pair j k), decide (cxTag (vN m j k - 1) = 3), ?_⟩
    dsimp only [searchFn]; rw [Nat.unpair_pair, Nat.unpair_pair]
    have hq_eq : evenSubseq (oddSubseq (evenSubseq (oddSubseq (ψ m)))) l = qN m l := by
      simp only [qN, evenSubseq_apply, oddSubseq_apply,
        show 2 * (2 * (2 * (2 * l) + 1)) + 1 = 16 * l + 5 by omega]
    have hv_eq : unpairSeq (evenSubseq (ψ m)) j k = vN m j k := by
      simp only [vN, evenSubseq_apply, unpairSeq_apply]
    rw [cxBasis_apply] at hxl hyc
    have hxm : decMemList a (xWord m) (qN m l) = true :=
      (decMemList_iff a _ _).mpr (hq_eq ▸ hxl)
    have hycm : decMemList a (branchPrefix m I) (vN m j k - 1) = true :=
      (decMemList_iff a _ _).mpr (hv_eq ▸ hyc)
    have hcond : decMemList a (xWord m) (qN m l) = true ∧ eN m j = I + 1 ∧
        1 ≤ vN m j k ∧ decMemList a (branchPrefix m I) (vN m j k - 1) = true :=
      ⟨hxm, hej, hge, hycm⟩
    dsimp only [I] at hcond
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
  classical
  have hcomp_dec : Computable fun m : ℕ ↦ decide (m ∈ A) :=
    (Partrec.rfindOpt hsearch_comp).of_eq_tot fun m ↦ by
      obtain ⟨n, b, hnb⟩ := hsearch_dom m
      have hdom : (Nat.rfindOpt (searchFn m)).Dom := Nat.rfindOpt_dom.mpr ⟨n, b, hnb⟩
      obtain ⟨n', hn'⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
      have hiff := hsearch_spec m n' _ hn'
      have heq : (Nat.rfindOpt (searchFn m)).get hdom = decide (m ∈ A) := by
        cases hb' : (Nat.rfindOpt (searchFn m)).get hdom
        · rw [hb'] at hiff; simp [show m ∉ A from fun hm ↦ Bool.false_ne_true (hiff.mpr hm)]
        · rw [hb'] at hiff; simp [hiff.mp rfl]
      exact heq ▸ Part.get_mem hdom
  exact hA_not hcomp_dec.computablePred

end Papers.arxiv_1801_10280
