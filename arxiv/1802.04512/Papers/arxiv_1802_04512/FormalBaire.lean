module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatsuji Kawai, Giovanni Sambin, "The
   principle of pointfree continuity", arXiv:1802.04512 (v4), https://arxiv.org/abs/1802.04512,
   DOI: https://doi.org/10.23638/LMCS-15(1:22)2019. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1802_04512.ImageFactorisation

/-!
# Formal Baire Space, Choice Sequences, and Monotone Bar Induction

Formalizes Sections 3.1 and 3.2 of Tatsuji Kawai and Giovanni Sambin, *The principle of pointfree
continuity* (`arXiv:1802.04512v4`, LMCS 2019). Every paper result in Sections 3.1 and 3.2 is proved
constructively without `Classical.choice`; `choiceSequenceEquivFun` and the metatheoretic check
`monotoneBarInduction_classical` use standard Lean axioms.

## Main declarations

- `baireLe`, `baireDown`, `BaireCov`, `BaireStepCov`, `formalBaire`, `ChoiceSequence`,
  `choiceSequenceEquivRel`, `choiceSequenceOfFun`, `choiceSequenceEquivFun`
- `IsBaireMonotoneRel`, `baireMonotonize`, `bairePointAt`, `IsBaireBar`, `relDom`,
  `IsBaireMonotoneSet`, `IsBaireInductiveSet`, `MonotoneBarInduction`, `baireLevelCompl`,
  `baireMonotoneCompl`, `monotoneBarInduction_equivalences`, `monotoneBarInduction_classical`

## Source correspondence

- `ContMF_lmcs_arXiv_20190219.tex` (`arXiv:1802.04512v4`):
  - Section 3.1 (`sec:Baire`, lines 1247--1352): Definition 3.1 (`baireLe`, `baireDown`,
    `BaireCov`, `formalBaire`), Lemma 3.2 (`lem:ElimZeta`, `BaireStepCov`,
    `baireCov_iff_baireStepCov_baireDown`), equation `eq:ConvOrd` (`baireLe_iff_cov_singleton`),
    Proposition 3.3 (`col:CSasIPt`, `isIdealPoint_formalBaire_iff`), Definition 3.4
    (`ChoiceSequence`), and Theorem 3.5 (`choiceSequenceEquivRel`, `choiceSequenceOfFun`,
    `choiceSequenceEquivFun`).
  - Section 3.2 (`sec:ContBN`, lines 1383--1623): Lemma 3.7 (`lem:Monotonisation`,
    `IsBaireMonotoneRel`, `baireMonotonize`,
    `isFormalMap_formalBaire_formalNat_baireMonotonize_iff`), equation `eq:Pointa`
    (`bairePointAt`), Lemma 3.8 (`lem:pFunction`, `isSingleValuedRel_tfae_of_isBaireMonotoneRel`),
    Proposition 3.9 (`prop:pFuncMBar`, `IsBaireBar`,
    `isSingleValuedRel_and_isBaireBar_iff_isFormalMap`,
    `pointfreeContinuity_formalBaire_formalNat_iff`), and Theorem 3.10 (`thm:ContBEquivBIm`,
    `MonotoneBarInduction`, `baireLevelCompl`, `baireMonotoneCompl`,
    `monotoneBarInduction_equivalences`).
-/

public section
universe u v
namespace Papers.arxiv_1802_04512
open CategoryTheory FormalTopology

/-! ### Section 3.1: Formal Baire space and choice sequences -/

private theorem eq_of_prefix_of_length_eq {α : Type*} {a b : List α} (h : a <+: b)
    (hlen : a.length = b.length) : a = b := by
  obtain ⟨t, rfl⟩ := h; rw [List.eq_nil_of_length_eq_zero (Nat.add_left_cancel
    (by rw [← List.length_append, hlen, Nat.add_zero] : a.length + t.length = a.length + 0)),
    List.append_nil]
private theorem prefix_or_prefix_of_prefix {α : Type*} :
    ∀ {a b c : List α}, a <+: c → b <+: c → a <+: b ∨ b <+: a
  | [], _, _, _, _ => .inl List.nil_prefix | _ :: _, [], _, _, _ => .inr List.nil_prefix
  | _ :: _, _ :: _, [], hac, _ => nomatch List.prefix_nil.mp hac
  | _ :: _, _ :: _, _ :: _, hac, hbc =>
    let ⟨rfl, hac'⟩ := List.cons_prefix_cons.mp hac; let ⟨rfl, hbc'⟩ := List.cons_prefix_cons.mp hbc
    (prefix_or_prefix_of_prefix hac' hbc').imp
      (fun h ↦ List.cons_prefix_cons.mpr ⟨rfl, h⟩) (fun h ↦ List.cons_prefix_cons.mpr ⟨rfl, h⟩)
private theorem eq_of_prefix_common {α : Type*} {a b c : List α} (hac : a <+: c) (hbc : b <+: c)
    (hlen : a.length = b.length) : a = b :=
  (prefix_or_prefix_of_prefix hac hbc).elim (eq_of_prefix_of_length_eq · hlen)
    fun h ↦ (eq_of_prefix_of_length_eq h hlen.symm).symm
private theorem prefix_of_prefix_append_cons_ne {α : Type*} {x y : α} (hxy : x ≠ y) :
    ∀ {b d r₀ r₁ : List α}, b <+: d ++ x :: r₀ → b <+: d ++ y :: r₁ → b <+: d
  | [], _, _, _, _, _ => List.nil_prefix
  | _ :: _, [], _, _, h₀, h₁ =>
    absurd ((List.cons_prefix_cons.mp h₀).1.symm.trans (List.cons_prefix_cons.mp h₁).1) hxy
  | _ :: _, _ :: _, _, _, h₀, h₁ => let ⟨rfl, h₀'⟩ := List.cons_prefix_cons.mp h₀
    List.cons_prefix_cons.mpr
      ⟨rfl, prefix_of_prefix_append_cons_ne hxy h₀' (List.cons_prefix_cons.mp h₁).2⟩
private theorem forall_fin_append_singleton {α : Type*} {P : ℕ → α → Prop} {a : List α} {x : α} :
    (∀ i : Fin (a ++ [x]).length, P i.1 (a ++ [x])[i]) ↔
      (∀ i : Fin a.length, P i.1 a[i]) ∧ P a.length x := by
  have hl : (a ++ [x]).length = a.length + 1 := List.length_append
  have hlast (hlt : a.length < (a ++ [x]).length) : (a ++ [x])[a.length]'hlt = x := by
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
  refine ⟨fun h ↦ ⟨fun ⟨i, hi⟩ ↦ ?_, hlast (hl ▸ Nat.lt_succ_self _) ▸
      h ⟨a.length, hl ▸ Nat.lt_succ_self _⟩⟩, fun ⟨ha, hx⟩ ⟨i, hi⟩ ↦ ?_⟩
  · have hi' : i < (a ++ [x]).length := hl ▸ Nat.lt_succ_of_lt hi
    exact List.getElem_append_left (bs := [x]) hi (h' := hi') ▸ h ⟨i, hi'⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (hl ▸ hi) with hlt | rfl
    · exact (List.getElem_append_left (bs := [x]) hlt (h' := hi)).symm ▸ ha ⟨i, hlt⟩
    · exact (hlast hi).symm ▸ hx

/-- Reverse prefix ordering `a ≤_ℬ b ↔ b <+: a` on finite sequences `List ℕ`. -/
def baireLe (a b : List ℕ) : Prop := b <+: a
theorem baireLe_def (a b : List ℕ) : baireLe a b ↔ b <+: a := by rfl
@[simp, grind =] theorem baireLe_iff {a b : List ℕ} : baireLe a b ↔ b <+: a := by rfl
theorem baireLe_refl (a : List ℕ) : baireLe a a := List.prefix_rfl
theorem baireLe_trans {a b c : List ℕ} (h₁ : baireLe a b) (h₂ : baireLe b c) : baireLe a c :=
  h₂.trans h₁
theorem baireLe_antisymm {a b : List ℕ} (hab : baireLe a b) (hba : baireLe b a) : a = b :=
  eq_of_prefix_of_length_eq hba (Nat.le_antisymm hba.length_le hab.length_le)
theorem baireLe_append_right (a b : List ℕ) : baireLe (a ++ b) a := List.prefix_append a b

/-- Downward closure `↓_ℬ U = {a | ∃ b ∈ U, b <+: a}` of `U` with respect to `baireLe`. -/
def baireDown (U : Set (List ℕ)) : Set (List ℕ) := {a | ∃ b ∈ U, b <+: a}
theorem baireDown_def (U : Set (List ℕ)) : baireDown U = {a | ∃ b ∈ U, b <+: a} := by rfl
@[simp, grind =] theorem mem_baireDown_iff {U : Set (List ℕ)} {a : List ℕ} :
    a ∈ baireDown U ↔ ∃ b ∈ U, b <+: a := by rfl
theorem subset_baireDown (U : Set (List ℕ)) : U ⊆ baireDown U := fun a ha ↦ ⟨a, ha, List.prefix_rfl⟩
theorem baireDown_idem (U : Set (List ℕ)) : baireDown (baireDown U) = baireDown U :=
  Set.Subset.antisymm (fun _ ⟨_, ⟨c, hcU, hcb⟩, hba⟩ ↦ ⟨c, hcU, hcb.trans hba⟩) (subset_baireDown _)
theorem baireDown_mono {U V : Set (List ℕ)} (h : U ⊆ V) : baireDown U ⊆ baireDown V :=
  fun _ ⟨b, hb, hba⟩ ↦ ⟨b, h hb, hba⟩
private theorem baireDown_closed {U : Set (List ℕ)} ⦃x y : List ℕ⦄ (h : x <+: y) :
    x ∈ baireDown U → y ∈ baireDown U := fun ⟨c, hc, hcx⟩ ↦ ⟨c, hc, hcx.trans h⟩
private theorem baireDown_union (U V : Set (List ℕ)) :
    baireDown (U ∪ V) = baireDown U ∪ baireDown V :=
  Set.ext fun _ ↦ ⟨fun ⟨b, hb, h⟩ ↦ hb.elim (fun hU ↦ .inl ⟨b, hU, h⟩) fun hV ↦ .inr ⟨b, hV, h⟩,
    fun h ↦ h.elim (fun ⟨b, hU, h⟩ ↦ ⟨b, .inl hU, h⟩) fun ⟨b, hV, h⟩ ↦ ⟨b, .inr hV, h⟩⟩

/-- Inductively generated cover relation `◁_ℬ` of the formal Baire space on `List ℕ`. -/
inductive BaireCov : List ℕ → Set (List ℕ) → Prop where
  /-- Reflexivity (`η`): if `a ∈ U`, then `a ◁_ℬ U`. -/
  | mem {a : List ℕ} {U : Set (List ℕ)} : a ∈ U → BaireCov a U
  /-- Monotonicity along extensions (`ζ`): if `b <+: a` and `b ◁_ℬ U`, then `a ◁_ℬ U`. -/
  | le {a b : List ℕ} {U : Set (List ℕ)} : b <+: a → BaireCov b U → BaireCov a U
  /-- Full branching (`Ϝ`): if `a ++ [n] ◁_ℬ U` for all `n : ℕ`, then `a ◁_ℬ U`. -/
  | branch {a : List ℕ} {U : Set (List ℕ)} : (∀ n : ℕ, BaireCov (a ++ [n]) U) → BaireCov a U

/-- Step cover `◀_ℬ` on `List ℕ` generated by membership (`η`) and branching (`Ϝ`) without `ζ`. -/
inductive BaireStepCov : List ℕ → Set (List ℕ) → Prop where
  /-- Reflexivity (`η`): if `a ∈ U`, then `a ◀_ℬ U`. -/
  | mem {a : List ℕ} {U : Set (List ℕ)} : a ∈ U → BaireStepCov a U
  /-- Full branching (`Ϝ`): if `a ++ [n] ◀_ℬ U` for all `n : ℕ`, then `a ◀_ℬ U`. -/
  | branch {a : List ℕ} {U : Set (List ℕ)} : (∀ n : ℕ, BaireStepCov (a ++ [n]) U) → BaireStepCov a U

private theorem baireStepCov_mono {W₁ W₂ : Set (List ℕ)} {a : List ℕ}
    (ha : BaireStepCov a W₁) (h : W₁ ⊆ W₂) : BaireStepCov a W₂ := by
  induction ha with | mem h₁ => exact .mem (h h₁) | branch _ ih => exact .branch fun n ↦ ih n h
private theorem baireStepCov_of_prefix {W : Set (List ℕ)} {b : List ℕ} (hb : BaireStepCov b W)
    (hW : ∀ ⦃x y : List ℕ⦄, x <+: y → x ∈ W → y ∈ W) :
    ∀ {a : List ℕ}, b <+: a → BaireStepCov a W := by
  induction hb with
  | mem hbW => exact fun hba ↦ .mem (hW hba hbW)
  | @branch b _ _ ih => rintro _ ⟨_ | ⟨n, r⟩, rfl⟩
                        · rw [List.append_nil]; exact .branch fun n ↦ ih n hW List.prefix_rfl
                        · exact ih n hW ⟨r, List.append_assoc b [n] r⟩
private theorem baireCov_of_baireStepCov {W U : Set (List ℕ)} {a : List ℕ}
    (ha : BaireStepCov a W) (hWU : W ⊆ baireDown U) : BaireCov a U := by
  induction ha with
  | mem haW => obtain ⟨_, hbU, hba⟩ := hWU haW; exact .le hba (.mem hbU)
  | branch _ ih => exact .branch fun n ↦ ih n hWU
private theorem baireCov_iff_baireStepCov_aux (a : List ℕ) (U : Set (List ℕ)) :
    BaireCov a U ↔ BaireStepCov a (baireDown U) := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ baireCov_of_baireStepCov ha (Set.Subset.refl _)⟩
  induction ha with
  | mem haU => exact .mem (subset_baireDown _ haU)
  | le hba _ ih => exact baireStepCov_of_prefix ih baireDown_closed hba
  | branch _ ih => exact .branch ih
private theorem baireStepCov_inter {W₁ W₂ : Set (List ℕ)} {a : List ℕ}
    (h₁ : BaireStepCov a W₁) (h₂ : BaireStepCov a W₂)
    (hW₁ : ∀ ⦃x y : List ℕ⦄, x <+: y → x ∈ W₁ → y ∈ W₁)
    (hW₂ : ∀ ⦃x y : List ℕ⦄, x <+: y → x ∈ W₂ → y ∈ W₂) : BaireStepCov a (W₁ ∩ W₂) := by
  induction h₁ with
  | @mem a _ ha₁ => clear hW₂; revert ha₁; induction h₂ with
    | mem ha₂ => exact fun ha₁ ↦ .mem ⟨ha₁, ha₂⟩
    | @branch b _ _ ih => exact fun hb₁ ↦ .branch fun n ↦ ih n (hW₁ (List.prefix_append b [n]) hb₁)
  | @branch a _ _ ih =>
    exact .branch fun n ↦ ih n (baireStepCov_of_prefix h₂ hW₂ (List.prefix_append a [n])) hW₁

theorem isBasicCover_baireCov : IsBasicCover BaireCov :=
  ⟨fun _ _ ↦ .mem, fun {_ _ _} ha hUV ↦ by
    induction ha with
    | mem haU => exact hUV _ haU | le hba _ ih => exact .le hba (ih hUV)
    | branch _ ih => exact .branch fun n ↦ ih n hUV⟩
theorem isConvergentCover_baireCov : IsConvergentCover BaireCov :=
  ⟨isBasicCover_baireCov, fun a U V haU haV ↦ (baireCov_iff_baireStepCov_aux a _).mpr <|
    baireStepCov_mono (baireStepCov_inter ((baireCov_iff_baireStepCov_aux a U).mp haU)
        ((baireCov_iff_baireStepCov_aux a V).mp haV) baireDown_closed baireDown_closed)
      fun _ ⟨⟨u, huU, hua⟩, ⟨v, hvV, hva⟩⟩ ↦ subset_baireDown (coverDown BaireCov U V)
        ⟨u, huU, v, hvV, .le hua (.mem rfl), .le hva (.mem rfl)⟩⟩

/-- Bundled convergent cover `(ℕ*, ◁_ℬ)` of the formal Baire space. -/
@[expose] def baireConvergentCover : ConvergentCover.{0} :=
  ⟨⟨List ℕ, BaireCov, isBasicCover_baireCov⟩, fun _ _ _ ↦ isConvergentCover_baireCov.convergent⟩
/-- The formal Baire space `ℬ = (ℕ*, ◁_ℬ, ⋉_ℬ)` with greatest compatible positivity. -/
@[expose] def formalBaire : PositiveTopology.{0} := baireConvergentCover.toMaxPositiveTopology
@[simp] theorem formalBaire_carrier : (formalBaire : Type) = List ℕ := by rfl
@[simp, grind =] theorem formalBaire_cov (a : List ℕ) (U : Set (List ℕ)) :
    formalBaire.cov a U ↔ BaireCov a U := by rfl
@[simp, grind =] theorem formalBaire_pos (a : List ℕ) (U : Set (List ℕ)) :
    formalBaire.pos a U ↔ maxPositivityRel BaireCov a U := by rfl
theorem hasMaxPositivity_formalBaire : HasMaxPositivity formalBaire :=
  (hasMaxPositivity_def formalBaire).mpr fun _ _ h ↦ h
theorem baireCov_iff_baireStepCov_baireDown (a : List ℕ) (U : Set (List ℕ)) :
    formalBaire.cov a U ↔ BaireStepCov a (baireDown U) := baireCov_iff_baireStepCov_aux a U

private theorem prefix_of_baireStepCov {a b : List ℕ} {W : Set (List ℕ)}
    (ha : BaireStepCov a W) (hW : ∀ c ∈ W, b <+: c) : b <+: a := by
  induction ha with
  | mem haW => exact hW _ haW
  | branch _ ih =>
    exact prefix_of_prefix_append_cons_ne (by decide : (0 : ℕ) ≠ 1) (ih 0 hW) (ih 1 hW)
theorem baireLe_iff_cov_singleton (a b : List ℕ) : baireLe a b ↔ formalBaire.cov a {b} :=
  ⟨fun h ↦ .le h (.mem rfl), fun h ↦
    prefix_of_baireStepCov ((baireCov_iff_baireStepCov_baireDown a {b}).mp h)
      fun _ ⟨_, hb', hbc⟩ ↦ Set.mem_singleton_iff.mp hb' ▸ hbc⟩
theorem subsetEquiv_baireDown (U : Set (List ℕ)) : SubsetEquiv formalBaire.cov U (baireDown U) :=
  ⟨fun _ ha ↦ .mem (subset_baireDown U ha), fun _ ⟨_, hbU, hba⟩ ↦ .le hba (.mem hbU)⟩
theorem baireCov_baireDown_iff (a : List ℕ) (U : Set (List ℕ)) :
    formalBaire.cov a (baireDown U) ↔ formalBaire.cov a U :=
  (baireCov_iff_baireStepCov_aux a (baireDown U)).trans <| by
    rw [baireDown_idem]; exact (baireCov_iff_baireStepCov_aux a U).symm

theorem isIdealPoint_formalBaire_iff (α : Set (List ℕ)) :
    IsIdealPoint formalBaire α ↔ SetOverlaps α α ∧
      (∀ a ∈ α, ∀ b ∈ α, SetOverlaps α (coverDown formalBaire.cov {a} {b})) ∧
      (∀ (a : List ℕ) (x : ℕ), a ++ [x] ∈ α → a ∈ α) ∧ ∀ a ∈ α, ∃ x : ℕ, a ++ [x] ∈ α := by
  refine (isIdealPoint_iff_isFormalPoint_of_hasMaxPositivity hasMaxPositivity_formalBaire α).trans
    ((isFormalPoint_def (𝒮 := formalBaire.toConvergentCover) α).trans ⟨?_, ?_⟩)
  · rintro ⟨⟨a₀, ha₀⟩, hfilt, hsplit⟩
    refine ⟨⟨a₀, ha₀, ha₀⟩, fun a ha b hb ↦ ?_, fun a x hax ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨c, hcα, hca, hcb⟩ := hfilt a ha b hb; exact ⟨c, hcα, a, rfl, b, rfl, hca, hcb⟩
    · obtain ⟨u, hu, huα⟩ := hsplit (a ++ [x]) hax {a} (.le (List.prefix_append a [x]) (.mem rfl))
      exact Set.mem_singleton_iff.mp hu ▸ huα
    · obtain ⟨_, ⟨x, rfl⟩, huα⟩ :=
        hsplit a ha {c | ∃ x : ℕ, c = a ++ [x]} (.branch fun x ↦ .mem ⟨x, rfl⟩)
      exact ⟨x, huα⟩
  · rintro ⟨⟨a₀, ha₀, _⟩, hfilt, hprev, hnext⟩
    have hpref : ∀ {b c : List ℕ}, b <+: c → c ∈ α → b ∈ α := by
      rintro b _ ⟨r, rfl⟩ hc; induction r generalizing b with
      | nil => simpa using hc | cons x _ ih => exact hprev b x (ih (by rwa [List.append_assoc]))
    have hstep : ∀ {d : List ℕ} {W : Set (List ℕ)}, BaireStepCov d W → d ∈ α → SetOverlaps α W := by
      intro d W hs; induction hs with
      | mem hd => exact (⟨_, ·, hd⟩)
      | @branch d _ _ ih => exact fun hd ↦ let ⟨x, hx⟩ := hnext d hd; ih x hx
    refine ⟨⟨a₀, ha₀⟩, fun a ha b hb ↦ ?_, fun a ha U haU ↦ ?_⟩
    · obtain ⟨c, hcα, a', ha', b', hb', hca, hcb⟩ := hfilt a ha b hb
      exact ⟨c, hcα, Set.mem_singleton_iff.mp ha' ▸ hca, Set.mem_singleton_iff.mp hb' ▸ hcb⟩
    · obtain ⟨c, hcα, u, huU, huc⟩ := hstep ((baireCov_iff_baireStepCov_aux a U).mp haU) ha
      exact ⟨u, huU, hpref huc hcα⟩

/-- A choice sequence is an ideal point of the formal Baire space `formalBaire`. -/
abbrev ChoiceSequence : Type := IdealPoint formalBaire

namespace ChoiceSequence
theorem mem_of_prefix {α : ChoiceSequence} {a b : List ℕ} (hba : b <+: a) (ha : a ∈ α.carrier) :
    b ∈ α.carrier := α.mem_of_cov_singleton ha ((baireLe_iff_cov_singleton a b).mp hba)
theorem nil_mem (α : ChoiceSequence) : ([] : List ℕ) ∈ α.carrier :=
  let ⟨(_ : List ℕ), ha⟩ := α.nonempty; mem_of_prefix List.nil_prefix ha
theorem exists_append_singleton_mem {α : ChoiceSequence} {a : List ℕ} (ha : a ∈ α.carrier) :
    ∃ x : ℕ, a ++ [x] ∈ α.carrier :=
  ((isIdealPoint_formalBaire_iff α.carrier).mp α.isIdealPoint).2.2.2 a ha
theorem exists_mem_length (α : ChoiceSequence) : ∀ n : ℕ, ∃ a : List ℕ, a ∈ α.carrier ∧ a.length = n
  | 0 => ⟨[], nil_mem α, rfl⟩
  | n + 1 =>
    let ⟨a, ha, hlen⟩ := exists_mem_length α n; let ⟨x, hx⟩ := exists_append_singleton_mem ha
    ⟨a ++ [x], hx, by rw [List.length_append, List.length_singleton, hlen]⟩
theorem prefix_or_prefix_of_mem {α : ChoiceSequence} {a b : List ℕ}
    (ha : a ∈ α.carrier) (hb : b ∈ α.carrier) : a <+: b ∨ b <+: a := by
  obtain ⟨(c : List ℕ), _, a', ha', b', hb', hca, hcb⟩ := α.isIdealPoint.filtering ha hb
  exact prefix_or_prefix_of_prefix
    ((baireLe_iff_cov_singleton c a).mpr (Set.mem_singleton_iff.mp ha' ▸ hca))
    ((baireLe_iff_cov_singleton c b).mpr (Set.mem_singleton_iff.mp hb' ▸ hcb))
theorem eq_of_mem_of_length_eq {α : ChoiceSequence} {a b : List ℕ}
    (ha : a ∈ α.carrier) (hb : b ∈ α.carrier) (hlen : a.length = b.length) : a = b :=
  (prefix_or_prefix_of_mem ha hb).elim (eq_of_prefix_of_length_eq · hlen)
    fun h ↦ (eq_of_prefix_of_length_eq h hlen.symm).symm
end ChoiceSequence

private def relOfChoiceSequence (α : ChoiceSequence) (n x : ℕ) : Prop :=
  ∃ a : List ℕ, a ∈ α.carrier ∧ a.length = n ∧ a ++ [x] ∈ α.carrier
private def choiceSequenceOfRel (r : ℕ → ℕ → Prop) (htot : IsTotalRel r)
    (hsv : IsSingleValuedRel r) : ChoiceSequence where
  carrier := {a : List ℕ | ∀ i : Fin a.length, r i.1 a[i]}
  isIdealPoint := by
    have hle {u v : List ℕ} (huv : u.length ≤ v.length) (hu : ∀ i : Fin u.length, r i.1 u[i])
        (hv : ∀ i : Fin v.length, r i.1 v[i]) : u <+: v :=
      have heq : u = v.take u.length := List.ext_getElem
        (by rw [List.length_take, Nat.min_eq_left huv]) fun k hk₁ _ ↦ by
          rw [List.getElem_take]; exact hsv k _ _ (hu ⟨k, hk₁⟩) (hv ⟨k, Nat.lt_of_lt_of_le hk₁ huv⟩)
      heq ▸ List.take_prefix u.length v
    refine (isIdealPoint_formalBaire_iff _).mpr
      ⟨⟨[], fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, fun a ha b hb ↦ ?_,
        fun _ _ hax ↦ (forall_fin_append_singleton.mp hax).1, fun a ha ↦
          let ⟨x, hx⟩ := htot a.length; ⟨x, forall_fin_append_singleton.mpr ⟨ha, hx⟩⟩⟩
    rcases Nat.lt_or_ge a.length b.length with hlt | hge
    · exact ⟨b, hb, a, rfl, b, rfl, .le (hle (Nat.le_of_lt hlt) ha hb) (.mem rfl), .mem rfl⟩
    · exact ⟨a, ha, a, rfl, b, rfl, .mem rfl, .le (hle hge hb ha) (.mem rfl)⟩

/-- Constructive bijection between choice sequences and total single-valued relations
`ℕ → ℕ → Prop` (functions in the Minimalist Foundation, proved without `Classical.choice`). -/
def choiceSequenceEquivRel :
    ChoiceSequence ≃ {r : ℕ → ℕ → Prop // IsTotalRel r ∧ IsSingleValuedRel r} where
  toFun α := ⟨relOfChoiceSequence α,
    fun n ↦ let ⟨a, ha, hlen⟩ := ChoiceSequence.exists_mem_length α n
      let ⟨x, hx⟩ := ChoiceSequence.exists_append_singleton_mem ha; ⟨x, a, ha, hlen, hx⟩,
    fun _ _ _ ⟨a₁, ha₁, hlen₁, hx₁⟩ ⟨a₂, ha₂, hlen₂, hx₂⟩ ↦ by
      obtain rfl := ChoiceSequence.eq_of_mem_of_length_eq ha₁ ha₂ (hlen₁.trans hlen₂.symm)
      exact List.singleton_inj.mp (List.append_cancel_left
        (ChoiceSequence.eq_of_mem_of_length_eq hx₁ hx₂
          (by rw [List.length_append, List.length_append]; rfl)))⟩
  invFun p := choiceSequenceOfRel p.1 p.2.1 p.2.2
  left_inv α := IdealPoint.ext <| Set.ext fun (a : List ℕ) ↦ by
    change (∀ i : Fin a.length, relOfChoiceSequence α i.1 a[i]) ↔ a ∈ α.carrier
    induction a using List.reverseRecOn with
    | nil => exact ⟨fun _ ↦ ChoiceSequence.nil_mem α, fun _ i ↦ Fin.elim0 i⟩
    | append_singleton b x ih =>
      refine forall_fin_append_singleton.trans ⟨fun ⟨hb', b', hb'α, hblen, hbx'⟩ ↦
        ChoiceSequence.eq_of_mem_of_length_eq hb'α (ih.mp hb') hblen ▸ hbx', fun hbx ↦ ?_⟩
      have hb : b ∈ α.carrier := ChoiceSequence.mem_of_prefix (List.prefix_append b [x]) hbx
      exact ⟨ih.mpr hb, b, hb, rfl, hbx⟩
  right_inv := fun ⟨r, htot, hsv⟩ ↦ Subtype.ext <| funext fun n ↦ funext fun x ↦ propext
    ⟨fun ⟨_, _, hlen, hax⟩ ↦ hlen ▸ (forall_fin_append_singleton.mp hax).2, fun hrnx ↦ by
      obtain ⟨a, ha, hlen⟩ := ChoiceSequence.exists_mem_length (choiceSequenceOfRel r htot hsv) n
      exact ⟨a, ha, hlen, forall_fin_append_singleton.mpr ⟨ha, hlen.symm ▸ hrnx⟩⟩⟩

private def eqFunRel (f : ℕ → ℕ) : {r : ℕ → ℕ → Prop // IsTotalRel r ∧ IsSingleValuedRel r} :=
  ⟨fun i y ↦ y = f i, fun i ↦ ⟨f i, rfl⟩, fun _ _ _ h₁ h₂ ↦ h₁.trans h₂.symm⟩
/-- Constructive choice sequence `{a : List ℕ | ∀ i : Fin a.length, a[i] = f i}` induced by `f`. -/
def choiceSequenceOfFun (f : ℕ → ℕ) : ChoiceSequence := choiceSequenceEquivRel.symm (eqFunRel f)
theorem choiceSequenceOfFun_carrier (f : ℕ → ℕ) :
    (choiceSequenceOfFun f).carrier = {a : List ℕ | ∀ i : Fin a.length, a[i] = f i.1} := by rfl
@[simp, grind =] theorem mem_choiceSequenceOfFun_iff {f : ℕ → ℕ} {a : List ℕ} :
    a ∈ (choiceSequenceOfFun f).carrier ↔ ∀ i : Fin a.length, a[i] = f i.1 := by rfl

private noncomputable def relEquivFun :
    {r : ℕ → ℕ → Prop // IsTotalRel r ∧ IsSingleValuedRel r} ≃ (ℕ → ℕ) where
  toFun p n := Classical.choose (p.2.1 n)
  invFun := eqFunRel
  left_inv := fun ⟨_, htot, hsv⟩ ↦ Subtype.ext <| funext fun n ↦ funext fun y ↦ propext
    ⟨fun hy ↦ hy ▸ Classical.choose_spec (htot n),
     fun hy ↦ hsv n y _ hy (Classical.choose_spec (htot n))⟩
  right_inv f := funext fun n ↦ Classical.choose_spec ((eqFunRel f).2.1 n)
/-- Equivalence `ChoiceSequence ≃ (ℕ → ℕ)` under standard Lean axioms. -/
noncomputable def choiceSequenceEquivFun : ChoiceSequence ≃ (ℕ → ℕ) :=
  choiceSequenceEquivRel.trans relEquivFun
@[simp] theorem choiceSequenceEquivFun_symm_apply (f : ℕ → ℕ) :
    choiceSequenceEquivFun.symm f = choiceSequenceOfFun f := by rfl

/-! ### Section 3.2: Continuity principles for the Baire space and monotone bar induction -/

private theorem isFormalMap_of_formalMapEquiv {𝒮 : PositiveTopology.{u}}
    {𝒯 : PositiveTopology.{v}} {s s' : 𝒮 → 𝒯 → Prop} (hmax : HasMaxPositivity 𝒯)
    (heq : FormalMapEquiv 𝒮 𝒯 s s') (hs : IsFormalMap 𝒮 𝒯 s) : IsFormalMap 𝒮 𝒯 s' := by
  have hsub := formalMapEquiv_subsetEquiv heq
  refine isFormalMap_of_hasMaxPositivity hmax (fun a ha ↦ 𝒮.trans (hs.fm1 a ha) (hsub Set.univ).1)
    (fun b c a ⟨a₁, ha₁, a₂, ha₂, haa₁, haa₂⟩ ↦ ?_)
    (fun b V hbV a ha ↦ 𝒮.trans (𝒮.trans ((hsub {b}).2 a ha) (hs.fm3 hbV)) (hsub V).1)
  have h₁ := 𝒮.trans haa₁ fun _ hx ↦ (hsub {b}).2 _ (Set.mem_singleton_iff.mp hx ▸ ha₁)
  have h₂ := 𝒮.trans haa₂ fun _ hx ↦ (hsub {c}).2 _ (Set.mem_singleton_iff.mp hx ▸ ha₂)
  exact 𝒮.trans (𝒮.trans (𝒮.isConvergentCover.convergent h₁ h₂) (hs.fm2 b c)) (hsub _).1
private theorem isFormalMap_iff_of_formalMapEquiv {𝒮 : PositiveTopology.{u}}
    {𝒯 : PositiveTopology.{v}} {s s' : 𝒮 → 𝒯 → Prop} (hmax : HasMaxPositivity 𝒯)
    (heq : FormalMapEquiv 𝒮 𝒯 s s') : IsFormalMap 𝒮 𝒯 s' ↔ IsFormalMap 𝒮 𝒯 s :=
  ⟨isFormalMap_of_formalMapEquiv hmax ((formalMapEquiv_def _ _ _ _).mpr
    fun a b ↦ ((formalMapEquiv_def _ _ _ _).mp heq a b).symm),
   isFormalMap_of_formalMapEquiv hmax heq⟩

/-- Monotonicity of `s : List ℕ → Y → Prop` along `baireLe` (`b <+: a → s b y → s a y`). -/
def IsBaireMonotoneRel {Y : Type*} (s : List ℕ → Y → Prop) : Prop :=
  ∀ ⦃a b : List ℕ⦄ ⦃y : Y⦄, b <+: a → s b y → s a y
theorem isBaireMonotoneRel_def {Y : Type*} (s : List ℕ → Y → Prop) :
    IsBaireMonotoneRel s ↔ ∀ ⦃a b : List ℕ⦄ ⦃y : Y⦄, b <+: a → s b y → s a y := by rfl
@[simp, grind =] theorem isBaireMonotoneRel_iff {Y : Type*} {s : List ℕ → Y → Prop} :
    IsBaireMonotoneRel s ↔ ∀ ⦃a b : List ℕ⦄ ⦃y : Y⦄, b <+: a → s b y → s a y := by rfl
theorem isBaireMonotoneRel_iff_baireDown_relPreimage {Y : Type*} (s : List ℕ → Y → Prop) :
    IsBaireMonotoneRel s ↔ ∀ y : Y, baireDown (relPreimage s {y}) = relPreimage s {y} :=
  ⟨fun hs y ↦ Set.Subset.antisymm (fun _ ⟨_, ⟨_, hy', hsb⟩, hba⟩ ↦
      ⟨y, rfl, hs hba (Set.mem_singleton_iff.mp hy' ▸ hsb)⟩) (subset_baireDown _),
   fun h a b y hba hsb ↦ by
    obtain ⟨_, hy', hsa⟩ : a ∈ relPreimage s {y} := h y ▸ ⟨b, ⟨y, rfl, hsb⟩, hba⟩
    exact Set.mem_singleton_iff.mp hy' ▸ hsa⟩

/-- Monotonisation `s ∘ ≤_ℬ` of a relation `s : List ℕ → Y → Prop` along `baireLe`. -/
def baireMonotonize {Y : Type*} (s : List ℕ → Y → Prop) (a : List ℕ) (y : Y) : Prop :=
  ∃ b : List ℕ, b <+: a ∧ s b y
theorem baireMonotonize_def {Y : Type*} (s : List ℕ → Y → Prop) (a : List ℕ) (y : Y) :
    baireMonotonize s a y ↔ ∃ b : List ℕ, b <+: a ∧ s b y := by rfl
@[simp, grind =] theorem baireMonotonize_apply {Y : Type*} {s : List ℕ → Y → Prop}
    {a : List ℕ} {y : Y} : baireMonotonize s a y ↔ ∃ b : List ℕ, b <+: a ∧ s b y := by rfl
theorem baireMonotonize_eq_relComp {Y : Type*} (s : List ℕ → Y → Prop) :
    baireMonotonize s = relComp s baireLe := by rfl
theorem isBaireMonotoneRel_baireMonotonize {Y : Type*} (s : List ℕ → Y → Prop) :
    IsBaireMonotoneRel (baireMonotonize s) := fun _ _ _ hba ⟨c, hcb, hsc⟩ ↦ ⟨c, hcb.trans hba, hsc⟩
@[simp] theorem relPreimage_baireMonotonize {Y : Type*} (s : List ℕ → Y → Prop) (W : Set Y) :
    relPreimage (baireMonotonize s) W = baireDown (relPreimage s W) :=
  Set.ext fun _ ↦ ⟨fun ⟨y, hyW, b, hba, hsb⟩ ↦ ⟨b, ⟨y, hyW, hsb⟩, hba⟩,
    fun ⟨b, ⟨y, hyW, hsb⟩, hba⟩ ↦ ⟨y, hyW, b, hba, hsb⟩⟩

private theorem idealPointCov_formalBaire_baireDown_iff (a : List ℕ) (U : Set (List ℕ)) :
    (idealPointPositiveTopology formalBaire).cov a (baireDown U) ↔
      (idealPointPositiveTopology formalBaire).cov a U :=
  (idealPointPositiveTopology_cov (𝒮 := formalBaire) a (baireDown U)).trans <|
    Iff.trans ⟨fun h α ha ↦ let ⟨_, hcα, u, huU, huc⟩ := h α ha
        ⟨u, ChoiceSequence.mem_of_prefix huc hcα, huU⟩,
      fun h α ha ↦ setOverlaps_mono (Set.Subset.refl _) (subset_baireDown U) (h α ha)⟩
      (idealPointPositiveTopology_cov (𝒮 := formalBaire) a U).symm
theorem formalMapEquiv_formalBaire_baireMonotonize (s : List ℕ → ℕ → Prop) :
    FormalMapEquiv formalBaire formalNat s (baireMonotonize s) :=
  (formalMapEquiv_def formalBaire formalNat s (baireMonotonize s)).mpr fun (a : List ℕ) (n : ℕ) ↦
    (baireCov_baireDown_iff a (relPreimage s {n})).symm.trans
      (relPreimage_baireMonotonize (Y := ℕ) s {n} ▸ Iff.rfl)
theorem isFormalMap_formalBaire_formalNat_baireMonotonize_iff (s : List ℕ → ℕ → Prop) :
    IsFormalMap formalBaire formalNat (baireMonotonize s) ↔ IsFormalMap formalBaire formalNat s :=
  isFormalMap_iff_of_formalMapEquiv hasMaxPositivity_formalNat
    (formalMapEquiv_formalBaire_baireMonotonize s)
theorem formalMapEquiv_idealPoint_formalBaire_baireMonotonize (s : List ℕ → ℕ → Prop) :
    FormalMapEquiv (idealPointPositiveTopology formalBaire) formalNat s (baireMonotonize s) :=
  (formalMapEquiv_def (idealPointPositiveTopology formalBaire) formalNat s (baireMonotonize s)).mpr
    fun (a : List ℕ) (n : ℕ) ↦
      (idealPointCov_formalBaire_baireDown_iff a (relPreimage s {n})).symm.trans
        (relPreimage_baireMonotonize (Y := ℕ) s {n} ▸ Iff.rfl)
theorem isFormalMap_idealPoint_formalBaire_formalNat_baireMonotonize_iff (s : List ℕ → ℕ → Prop) :
    IsFormalMap (idealPointPositiveTopology formalBaire) formalNat (baireMonotonize s) ↔
      IsFormalMap (idealPointPositiveTopology formalBaire) formalNat s :=
  isFormalMap_iff_of_formalMapEquiv hasMaxPositivity_formalNat
    (formalMapEquiv_idealPoint_formalBaire_baireMonotonize s)

/-- Underlying subset `α_a` of finite prefixes extending `a` with trailing zeros. -/
def bairePointAtCarrier (a : List ℕ) : Set (List ℕ) :=
  {b | b <+: a} ∪ {b | ∃ n : ℕ, b = a ++ List.replicate (n + 1) 0}
theorem bairePointAtCarrier_def (a : List ℕ) : bairePointAtCarrier a =
    {b | b <+: a} ∪ {b | ∃ n : ℕ, b = a ++ List.replicate (n + 1) 0} := by rfl
@[simp, grind =] theorem mem_bairePointAtCarrier_iff {a b : List ℕ} :
    b ∈ bairePointAtCarrier a ↔ b <+: a ∨ ∃ n : ℕ, b = a ++ List.replicate (n + 1) 0 := by rfl
theorem bairePointAtCarrier_eq (a : List ℕ) :
    bairePointAtCarrier a = {b | ∃ n : ℕ, b <+: a ++ List.replicate n 0} := by
  ext b; refine ⟨fun h ↦ h.elim (fun hba ↦ ⟨0, by simpa using hba⟩)
    (fun ⟨n, hb⟩ ↦ ⟨n + 1, hb ▸ List.prefix_rfl⟩), fun ⟨n, hb⟩ ↦ ?_⟩
  induction n with
  | zero => exact .inl (by simpa using hb)
  | succ n ih =>
    obtain ⟨t, ht⟩ := hb; induction t using List.reverseRecOn with
    | nil => rw [List.append_nil] at ht; exact .inr ⟨n, ht⟩
    | append_singleton t' z _ =>
      have hrev : ((b ++ t') ++ [z]).reverse = ((a ++ List.replicate n 0) ++ [0]).reverse :=
        congrArg List.reverse (by rw [List.append_assoc, ht, List.replicate_succ',
          ← List.append_assoc])
      exact ih ⟨t', List.reverse_inj.mp (List.cons.inj (by simpa using hrev)).2⟩
theorem isIdealPoint_bairePointAtCarrier (a : List ℕ) :
    IsIdealPoint formalBaire (bairePointAtCarrier a) := by
  rw [bairePointAtCarrier_eq, isIdealPoint_formalBaire_iff]
  have hp {b : List ℕ} {k : ℕ} (m : ℕ) (h : b <+: a ++ List.replicate k 0) :
      BaireCov (a ++ List.replicate (k + m) 0) {b} :=
    .le (h.trans ⟨List.replicate m 0, by rw [List.append_assoc, ← List.replicate_add]⟩) (.mem rfl)
  refine ⟨⟨a, ⟨0, by simp⟩, ⟨0, by simp⟩⟩, fun b₁ ⟨n₁, h₁⟩ b₂ ⟨n₂, h₂⟩ ↦
      ⟨a ++ List.replicate (n₁ + n₂) 0, ⟨n₁ + n₂, List.prefix_rfl⟩, b₁, rfl, b₂, rfl,
        hp n₂ h₁, Nat.add_comm n₂ n₁ ▸ hp n₁ h₂⟩,
    fun b x ⟨n, hbx⟩ ↦ ⟨n, (List.prefix_append b [x]).trans hbx⟩, fun b ⟨n, t, ht⟩ ↦ ?_⟩
  cases t with
  | nil => exact ⟨0, n + 1, ⟨[], by
      rw [List.append_nil] at ht ⊢; rw [ht, List.append_assoc, ← List.replicate_succ']⟩⟩
  | cons x ts => exact ⟨x, n, ⟨ts, by rw [List.append_assoc]; exact ht⟩⟩

/-- Canonical choice sequence `α_a` extending `a : List ℕ` with an infinite stream of zeros. -/
def bairePointAt (a : List ℕ) : ChoiceSequence :=
  ⟨bairePointAtCarrier a, isIdealPoint_bairePointAtCarrier a⟩
@[simp] theorem bairePointAt_carrier (a : List ℕ) :
    (bairePointAt a).carrier = bairePointAtCarrier a := by rfl
theorem self_mem_bairePointAt (a : List ℕ) : a ∈ (bairePointAt a).carrier := .inl List.prefix_rfl
theorem cov_singleton_idealPoint_formalBaire_iff (a b : List ℕ) :
    (idealPointPositiveTopology formalBaire).cov a {b} ↔ baireLe a b := by
  refine ⟨fun h ↦ ?_, fun h ↦
    cov_idealPointPositiveTopology_of_cov ((baireLe_iff_cov_singleton a b).mp h)⟩
  have hp (k : ℕ) : ∃ n, b <+: (a ++ [k]) ++ List.replicate n 0 := by
    obtain ⟨u, hu, hu'⟩ := (idealPointPositiveTopology_cov (𝒮 := formalBaire) a {b}).mp h
      (bairePointAt (a ++ [k])) (.inl (List.prefix_append a [k]))
    have hb : b ∈ bairePointAtCarrier (a ++ [k]) := Set.mem_singleton_iff.mp hu' ▸ hu
    rwa [bairePointAtCarrier_eq] at hb
  obtain ⟨n₀, hp₀⟩ := hp 0; obtain ⟨n₁, hp₁⟩ := hp 1; rw [List.append_assoc] at hp₀ hp₁
  exact prefix_of_prefix_append_cons_ne (by decide : (0 : ℕ) ≠ 1) hp₀ hp₁

private theorem coverDown_idealPoint_formalBaire_eq (U V : Set (List ℕ)) :
    coverDown (idealPointPositiveTopology formalBaire).cov U V = coverDown formalBaire.cov U V :=
  Set.ext fun d ↦ ⟨fun ⟨u, hu, v, hv, h₁, h₂⟩ ↦ ⟨u, hu, v, hv,
      (baireLe_iff_cov_singleton d u).mp ((cov_singleton_idealPoint_formalBaire_iff d u).mp h₁),
      (baireLe_iff_cov_singleton d v).mp ((cov_singleton_idealPoint_formalBaire_iff d v).mp h₂)⟩,
    fun ⟨u, hu, v, hv, h₁, h₂⟩ ↦ ⟨u, hu, v, hv, cov_idealPointPositiveTopology_of_cov h₁,
      cov_idealPointPositiveTopology_of_cov h₂⟩⟩
private theorem fm2_of_singleValued {s : List ℕ → ℕ → Prop} (hs : IsBaireMonotoneRel s)
    (hsv : IsSingleValuedRel s) (n m : ℕ) : SubsetCovers formalBaire.cov
      (coverDown formalBaire.cov (relPreimage s {n}) (relPreimage s {m}))
      (relPreimage s (coverDown formalNat.cov {n} {m})) :=
  fun a ⟨a₁, ⟨_, hn', hs₁⟩, a₂, ⟨_, hm', hs₂⟩, ha₁, ha₂⟩ ↦
    let hsn := hs ((baireLe_iff_cov_singleton a a₁).mpr ha₁) (Set.mem_singleton_iff.mp hn' ▸ hs₁)
    let hsm := hs ((baireLe_iff_cov_singleton a a₂).mpr ha₂) (Set.mem_singleton_iff.mp hm' ▸ hs₂)
    .mem ⟨n, ⟨n, rfl, m, rfl, rfl, hsv a n m hsn hsm⟩, hsn⟩

theorem isSingleValuedRel_iff_fm2_idealPoint_formalBaire {s : List ℕ → ℕ → Prop}
    (hs : IsBaireMonotoneRel s) :
    IsSingleValuedRel s ↔ ∀ n m : ℕ, SubsetCovers (idealPointPositiveTopology formalBaire).cov
      (coverDown (idealPointPositiveTopology formalBaire).cov
        (relPreimage s {n}) (relPreimage s {m}))
      (relPreimage s (coverDown formalNat.cov {n} {m})) :=
  ⟨fun hsv n m a ha ↦ cov_idealPointPositiveTopology_of_cov
    (fm2_of_singleValued hs hsv n m a (coverDown_idealPoint_formalBaire_eq _ _ ▸ ha)),
   fun hfm2 a n m hsn hsm ↦ by
    obtain ⟨_, _, k, hk, _⟩ := (idealPointPositiveTopology_cov (𝒮 := formalBaire) a _).mp
      (hfm2 n m a ⟨a, ⟨n, rfl, hsn⟩, a, ⟨m, rfl, hsm⟩,
        (idealPointPositiveTopology formalBaire).refl a,
        (idealPointPositiveTopology formalBaire).refl a⟩) (bairePointAt a) (self_mem_bairePointAt a)
    have hk' : k ∈ ({n} ∩ {m} : Set ℕ) := coverDown_discretePositiveTopology_singleton n m ▸ hk
    exact (Set.mem_singleton_iff.mp hk'.1).symm.trans (Set.mem_singleton_iff.mp hk'.2)⟩
theorem isSingleValuedRel_iff_fm2_formalBaire {s : List ℕ → ℕ → Prop} (hs : IsBaireMonotoneRel s) :
    IsSingleValuedRel s ↔ ∀ n m : ℕ, SubsetCovers formalBaire.cov
      (coverDown formalBaire.cov (relPreimage s {n}) (relPreimage s {m}))
      (relPreimage s (coverDown formalNat.cov {n} {m})) :=
  ⟨fm2_of_singleValued hs, fun h ↦ (isSingleValuedRel_iff_fm2_idealPoint_formalBaire hs).mpr
    fun n m a ha ↦ cov_idealPointPositiveTopology_of_cov
      (h n m a (coverDown_idealPoint_formalBaire_eq _ _ ▸ ha))⟩
theorem isSingleValuedRel_tfae_of_isBaireMonotoneRel {s : List ℕ → ℕ → Prop}
    (hs : IsBaireMonotoneRel s) :
    (IsSingleValuedRel s ↔ ∀ n m : ℕ, SubsetCovers formalBaire.cov
      (coverDown formalBaire.cov (relPreimage s {n}) (relPreimage s {m}))
      (relPreimage s (coverDown formalNat.cov {n} {m}))) ∧
      (IsSingleValuedRel s ↔ ∀ n m : ℕ, SubsetCovers (idealPointPositiveTopology formalBaire).cov
        (coverDown (idealPointPositiveTopology formalBaire).cov
          (relPreimage s {n}) (relPreimage s {m}))
        (relPreimage s (coverDown formalNat.cov {n} {m}))) :=
  ⟨isSingleValuedRel_iff_fm2_formalBaire hs, isSingleValuedRel_iff_fm2_idealPoint_formalBaire hs⟩

/-- A subset `U : Set (List ℕ)` is a bar if every choice sequence meets `U`. -/
def IsBaireBar (U : Set (List ℕ)) : Prop := ∀ α : ChoiceSequence, SetOverlaps α.carrier U
theorem isBaireBar_def (U : Set (List ℕ)) :
    IsBaireBar U ↔ ∀ α : ChoiceSequence, SetOverlaps α.carrier U := by rfl
@[simp, grind =] theorem isBaireBar_iff {U : Set (List ℕ)} :
    IsBaireBar U ↔ ∀ α : ChoiceSequence, SetOverlaps α.carrier U := by rfl
theorem isBaireBar_iff_idealPointCov_nil (U : Set (List ℕ)) :
    IsBaireBar U ↔ (idealPointPositiveTopology formalBaire).cov [] U :=
  Iff.trans ⟨fun h α _ ↦ h α, fun h α ↦ h α (ChoiceSequence.nil_mem α)⟩
    (idealPointPositiveTopology_cov (𝒮 := formalBaire) ([] : List ℕ) U).symm
theorem isBaireBar_iff_subsetCovers_univ (U : Set (List ℕ)) :
    IsBaireBar U ↔ SubsetCovers (idealPointPositiveTopology formalBaire).cov Set.univ U :=
  ⟨fun h (a : List ℕ) _ ↦ (idealPointPositiveTopology_cov (𝒮 := formalBaire) a U).mpr fun α _ ↦
      h α, fun h ↦ (isBaireBar_iff_idealPointCov_nil U).mpr (h ([] : List ℕ) trivial)⟩

/-- Domain `dom(s) = s⁻ Set.univ = {x | ∃ y, s x y}` of a binary relation `s`. -/
def relDom {X Y : Type*} (s : X → Y → Prop) : Set X := relPreimage s Set.univ
theorem relDom_def {X Y : Type*} (s : X → Y → Prop) : relDom s = relPreimage s Set.univ := by rfl
@[simp, grind =] theorem mem_relDom_iff {X Y : Type*} {s : X → Y → Prop} {x : X} :
    x ∈ relDom s ↔ ∃ y : Y, s x y := ⟨fun ⟨y, _, h⟩ ↦ ⟨y, h⟩, fun ⟨y, h⟩ ↦ ⟨y, trivial, h⟩⟩

theorem isSingleValuedRel_and_isBaireBar_iff_isFormalMap {s : List ℕ → ℕ → Prop}
    (hs : IsBaireMonotoneRel s) :
    IsSingleValuedRel s ∧ IsBaireBar (relDom s) ↔
      IsFormalMap (idealPointPositiveTopology formalBaire) formalNat s :=
  ⟨fun ⟨hsv, hbar⟩ ↦ isFormalMap_of_hasMaxPositivity hasMaxPositivity_formalNat
      ((isBaireBar_iff_subsetCovers_univ (relDom s)).mp hbar)
      ((isSingleValuedRel_iff_fm2_idealPoint_formalBaire hs).mp hsv)
      (fun _ _ hnV _ ha ↦ (idealPointPositiveTopology formalBaire).mem
        (relPreimage_mono s (Set.singleton_subset_iff.mpr hnV) ha)),
   fun hfm ↦ ⟨(isSingleValuedRel_iff_fm2_idealPoint_formalBaire hs).mpr hfm.fm2,
      (isBaireBar_iff_subsetCovers_univ (relDom s)).mpr hfm.fm1⟩⟩
theorem pointfreeContinuity_formalBaire_formalNat_iff :
    PointfreeContinuity formalBaire formalNat ↔ ∀ s : List ℕ → ℕ → Prop,
      IsBaireMonotoneRel s → IsSingleValuedRel s → IsBaireBar (relDom s) →
        IsFormalMap formalBaire formalNat s := by
  rw [pointfreeContinuity_def]
  refine ⟨fun hcont s hs hsv hbar ↦ hcont s ((equiContOp_iff formalBaire formalNat s).2.mpr
      ((isSingleValuedRel_and_isBaireBar_iff_isFormalMap hs).mp ⟨hsv, hbar⟩)), fun h s hm ↦ ?_⟩
  obtain ⟨hsv, hbar⟩ :=
    (isSingleValuedRel_and_isBaireBar_iff_isFormalMap (isBaireMonotoneRel_baireMonotonize s)).mpr
      ((isFormalMap_idealPoint_formalBaire_formalNat_baireMonotonize_iff s).mpr
        ((equiContOp_iff formalBaire formalNat s).2.mp hm))
  exact (isFormalMap_formalBaire_formalNat_baireMonotonize_iff s).mp
    (h (baireMonotonize s) (isBaireMonotoneRel_baireMonotonize s) hsv hbar)

/-- A subset `U : Set (List ℕ)` is monotone if `b <+: a` and `b ∈ U` imply `a ∈ U`. -/
def IsBaireMonotoneSet (U : Set (List ℕ)) : Prop := ∀ ⦃a b : List ℕ⦄, b <+: a → b ∈ U → a ∈ U
theorem isBaireMonotoneSet_def (U : Set (List ℕ)) :
    IsBaireMonotoneSet U ↔ ∀ ⦃a b : List ℕ⦄, b <+: a → b ∈ U → a ∈ U := by rfl
@[simp, grind =] theorem isBaireMonotoneSet_iff {U : Set (List ℕ)} :
    IsBaireMonotoneSet U ↔ ∀ ⦃a b : List ℕ⦄, b <+: a → b ∈ U → a ∈ U := by rfl
theorem isBaireMonotoneSet_baireDown (U : Set (List ℕ)) : IsBaireMonotoneSet (baireDown U) :=
  fun _ _ h hx ↦ baireDown_closed h hx

/-- A subset `V : Set (List ℕ)` is inductive if `(∀ x : ℕ, a ++ [x] ∈ V) → a ∈ V` for all `a`. -/
def IsBaireInductiveSet (V : Set (List ℕ)) : Prop := ∀ a : List ℕ, (∀ x : ℕ, a ++ [x] ∈ V) → a ∈ V
theorem isBaireInductiveSet_def (V : Set (List ℕ)) :
    IsBaireInductiveSet V ↔ ∀ a : List ℕ, (∀ x : ℕ, a ++ [x] ∈ V) → a ∈ V := by rfl
@[simp, grind =] theorem isBaireInductiveSet_iff {V : Set (List ℕ)} :
    IsBaireInductiveSet V ↔ ∀ a : List ℕ, (∀ x : ℕ, a ++ [x] ∈ V) → a ∈ V := by rfl

/-- The principle of monotone bar induction `BI_M` on `List ℕ`. -/
def MonotoneBarInduction : Prop :=
  ∀ U V : Set (List ℕ), IsBaireMonotoneSet U → IsBaireBar U → IsBaireInductiveSet V → U ⊆ V → [] ∈ V
theorem monotoneBarInduction_def :
    MonotoneBarInduction ↔ ∀ U V : Set (List ℕ),
      IsBaireMonotoneSet U → IsBaireBar U → IsBaireInductiveSet V → U ⊆ V → [] ∈ V := by rfl

theorem baireCov_append_length (a : List ℕ) (n : ℕ) :
    formalBaire.cov a {c | ∃ b : List ℕ, b.length = n ∧ c = a ++ b} := by
  induction n generalizing a with
  | zero => exact .mem ⟨[], rfl, (List.append_nil a).symm⟩
  | succ n ih =>
    exact .branch fun x ↦ formalBaire.trans (ih (a ++ [x])) fun _ ⟨b', hlen, h⟩ ↦
      BaireCov.mem ⟨x :: b', congrArg Nat.succ hlen, by rw [h, List.append_assoc]; rfl⟩

/-- Same-length complement `C_a = {b : List ℕ | b.length = a.length ∧ a ≠ b}` of `a`. -/
def baireLevelCompl (a : List ℕ) : Set (List ℕ) := {b | b.length = a.length ∧ a ≠ b}
theorem baireLevelCompl_def (a : List ℕ) :
    baireLevelCompl a = {b | b.length = a.length ∧ a ≠ b} := by rfl
@[simp, grind =] theorem mem_baireLevelCompl_iff {a b : List ℕ} :
    b ∈ baireLevelCompl a ↔ b.length = a.length ∧ a ≠ b := by rfl

/-- Monotone clopen complement `{b : List ℕ | a.length ≤ b.length ∧ ¬(a <+: b)}` of `a`. -/
def baireMonotoneCompl (a : List ℕ) : Set (List ℕ) := {b | a.length ≤ b.length ∧ ¬(a <+: b)}
theorem baireMonotoneCompl_def (a : List ℕ) :
    baireMonotoneCompl a = {b | a.length ≤ b.length ∧ ¬(a <+: b)} := by rfl
@[simp, grind =] theorem mem_baireMonotoneCompl_iff {a b : List ℕ} :
    b ∈ baireMonotoneCompl a ↔ a.length ≤ b.length ∧ ¬(a <+: b) := by rfl
theorem baireMonotoneCompl_eq_baireDown_levelCompl (a : List ℕ) :
    baireMonotoneCompl a = baireDown (baireLevelCompl a) := by
  ext b; refine ⟨fun ⟨hle, hnot⟩ ↦ ⟨b.take a.length, ⟨by rw [List.length_take, Nat.min_eq_left hle],
      fun heq ↦ hnot (heq ▸ List.take_prefix a.length b)⟩, List.take_prefix a.length b⟩,
    fun ⟨c, ⟨hlen, hne⟩, hcb⟩ ↦
      ⟨hlen ▸ hcb.length_le, fun hab ↦ hne (eq_of_prefix_common hab hcb hlen.symm)⟩⟩
theorem isBaireMonotoneSet_baireMonotoneCompl (a : List ℕ) :
    IsBaireMonotoneSet (baireMonotoneCompl a) :=
  baireMonotoneCompl_eq_baireDown_levelCompl a ▸ isBaireMonotoneSet_baireDown _

private theorem baireDown_union_levelCompl_eq (a : List ℕ) (U : Set (List ℕ)) :
    baireDown (U ∪ baireLevelCompl a) = baireDown (U ∪ baireMonotoneCompl a) := by
  rw [baireDown_union, baireDown_union, baireMonotoneCompl_eq_baireDown_levelCompl, baireDown_idem]
theorem baireCov_iff_nil_cov_union_levelCompl (a : List ℕ) (U : Set (List ℕ)) :
    formalBaire.cov a U ↔ formalBaire.cov [] (U ∪ baireLevelCompl a) := by
  refine ⟨fun haU ↦ ?_, fun hnil ↦ ?_⟩
  · refine formalBaire.trans (baireCov_append_length [] a.length) fun x ⟨_, hlen, hx⟩ ↦ ?_
    have hbx : x.length = a.length := by rw [hx, List.nil_append]; exact hlen
    cases decEq a x with
    | isFalse hne => exact .mem (.inr ⟨hbx, hne⟩)
    | isTrue heq => exact heq ▸ formalBaire.mono Set.subset_union_left haU
  · refine formalBaire.trans (formalBaire.isConvergentCover.convergent
        (.le List.nil_prefix hnil) (.mem (U := {a}) rfl)) fun d ⟨c, hc, _, ha', hdc, hda⟩ ↦ ?_
    have hcd : c <+: d := (baireLe_iff_cov_singleton d c).mpr hdc
    have had : a <+: d := (baireLe_iff_cov_singleton d a).mpr (Set.mem_singleton_iff.mp ha' ▸ hda)
    exact hc.elim (fun hcU ↦ .le hcd (.mem hcU))
      fun ⟨hlen, hne⟩ ↦ False.elim (hne (eq_of_prefix_common had hcd hlen.symm))
theorem baireCov_iff_nil_cov_union_monotoneCompl (a : List ℕ) (U : Set (List ℕ)) :
    formalBaire.cov a U ↔ formalBaire.cov [] (U ∪ baireMonotoneCompl a) :=
  (baireCov_iff_nil_cov_union_levelCompl a U).trans <| (baireCov_baireDown_iff [] _).symm.trans
    (baireDown_union_levelCompl_eq a U ▸ baireCov_baireDown_iff [] _)
theorem idealPointCov_formalBaire_iff_nil_cov_union_levelCompl (a : List ℕ) (U : Set (List ℕ)) :
    (idealPointPositiveTopology formalBaire).cov a U ↔
      (idealPointPositiveTopology formalBaire).cov [] (U ∪ baireLevelCompl a) :=
  (idealPointPositiveTopology_cov (𝒮 := formalBaire) a U).trans <|
    Iff.trans ⟨fun haU α _ ↦ by
        obtain ⟨b, hbα, hlen⟩ := ChoiceSequence.exists_mem_length α a.length
        cases decEq a b with
        | isFalse hne => exact ⟨b, hbα, .inr ⟨hlen, hne⟩⟩
        | isTrue heq =>
          exact setOverlaps_mono (Set.Subset.refl _) Set.subset_union_left (haU α (heq ▸ hbα)),
      fun hnil α haα ↦ by
        obtain ⟨b, hbα, hbUC⟩ := hnil α (ChoiceSequence.nil_mem α)
        exact hbUC.elim (⟨b, hbα, ·⟩) fun ⟨hlen, hne⟩ ↦
          absurd (ChoiceSequence.eq_of_mem_of_length_eq haα hbα hlen.symm) hne⟩
      (idealPointPositiveTopology_cov (𝒮 := formalBaire) ([] : List ℕ) _).symm
theorem idealPointCov_formalBaire_iff_nil_cov_union_monotoneCompl (a : List ℕ) (U : Set (List ℕ)) :
    (idealPointPositiveTopology formalBaire).cov a U ↔
      (idealPointPositiveTopology formalBaire).cov [] (U ∪ baireMonotoneCompl a) :=
  (idealPointCov_formalBaire_iff_nil_cov_union_levelCompl a U).trans <|
    (idealPointCov_formalBaire_baireDown_iff [] _).symm.trans
      (baireDown_union_levelCompl_eq a U ▸ idealPointCov_formalBaire_baireDown_iff [] _)

private theorem mem_of_baireStepCov_of_inductive {U V : Set (List ℕ)}
    (hind : IsBaireInductiveSet V) {a : List ℕ} (ha : BaireStepCov a U) (hUV : U ⊆ V) : a ∈ V := by
  induction ha with | mem haU => exact hUV haU | branch _ ih => exact hind _ fun n ↦ ih n hUV
theorem isSpatial_formalBaire_of_cov_nil (h : ∀ U : Set (List ℕ),
    (idealPointPositiveTopology formalBaire).cov [] U → formalBaire.cov [] U) :
    IsSpatial formalBaire :=
  (isSpatial_def formalBaire).mpr fun a U haU ↦ (baireCov_iff_nil_cov_union_levelCompl a U).mpr
    (h _ ((idealPointCov_formalBaire_iff_nil_cov_union_levelCompl a U).mp haU))
theorem MonotoneBarInduction.isSpatial_formalBaire (hmbi : MonotoneBarInduction) :
    IsSpatial formalBaire :=
  isSpatial_formalBaire_of_cov_nil fun U hU ↦ (baireCov_iff_baireStepCov_baireDown [] U).mpr <|
    hmbi (baireDown U) {a | BaireStepCov a (baireDown U)} (isBaireMonotoneSet_baireDown U)
      ((isBaireBar_iff_idealPointCov_nil (baireDown U)).mpr
        ((idealPointCov_formalBaire_baireDown_iff [] U).mpr hU))
      (fun _ ↦ .branch) (fun _ ↦ .mem)
theorem MonotoneBarInduction.pointfreeContinuity (hmbi : MonotoneBarInduction)
    {𝒯 : PositiveTopology.{v}} (hT : HasMaxPositivity 𝒯) : PointfreeContinuity formalBaire 𝒯 :=
  hmbi.isSpatial_formalBaire.pointfreeContinuity hT
theorem PointfreeContinuity.monotoneBarInduction
    (hcont : PointfreeContinuity formalBaire formalNat) : MonotoneBarInduction := by
  intro U V hmono hbar hind hUV
  let sU : List ℕ → ℕ → Prop := fun a n ↦ a ∈ U ∧ n = 0
  have hdom : relDom sU = U :=
    Set.ext fun _ ↦ ⟨fun ⟨_, _, haU, _⟩ ↦ haU, fun haU ↦ ⟨0, trivial, haU, rfl⟩⟩
  have hdownEq : baireDown U = U :=
    Set.Subset.antisymm (fun _ ⟨_, hbU, hba⟩ ↦ hmono hba hbU) (subset_baireDown U)
  have hfm := pointfreeContinuity_formalBaire_formalNat_iff.mp hcont sU
    (fun _ _ _ hba ⟨hbU, hn⟩ ↦ ⟨hmono hba hbU, hn⟩)
    (fun _ _ _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ h₁.trans h₂.symm) (hdom ▸ hbar)
  exact mem_of_baireStepCov_of_inductive hind
    (hdownEq ▸ (baireCov_iff_baireStepCov_baireDown [] U).mp (hdom ▸ hfm.fm1 [] trivial)) hUV
theorem monotoneBarInduction_iff_isSpatial_formalBaire :
    MonotoneBarInduction ↔ IsSpatial formalBaire :=
  ⟨MonotoneBarInduction.isSpatial_formalBaire,
   fun hsp ↦ (hsp.pointfreeContinuity hasMaxPositivity_formalNat).monotoneBarInduction⟩

/-- Five-way equivalence among `MonotoneBarInduction`, `PointfreeContinuity formalBaire formalNat`,
pointfree continuity from `formalBaire` into all positive topologies with greatest compatible
positivity, spatiality of `formalBaire`, and spatiality of `formalBaire` at `[]`. -/
theorem monotoneBarInduction_equivalences :
    (MonotoneBarInduction ↔ PointfreeContinuity formalBaire formalNat) ∧
      (PointfreeContinuity formalBaire formalNat ↔
        ∀ 𝒯 : PositiveTopology.{v}, HasMaxPositivity 𝒯 → PointfreeContinuity formalBaire 𝒯) ∧
      ((∀ 𝒯 : PositiveTopology.{v}, HasMaxPositivity 𝒯 → PointfreeContinuity formalBaire 𝒯) ↔
        IsSpatial formalBaire) ∧
      (IsSpatial formalBaire ↔ ∀ U : Set (List ℕ),
        (idealPointPositiveTopology formalBaire).cov [] U → formalBaire.cov [] U) :=
  ⟨⟨fun hmbi ↦ hmbi.pointfreeContinuity hasMaxPositivity_formalNat,
    PointfreeContinuity.monotoneBarInduction⟩,
   ⟨fun hcont _ hT ↦ hcont.monotoneBarInduction.pointfreeContinuity hT,
    fun h ↦ pointfreeContinuity_formalNat_of_ulift
      (h (discretePositiveTopology (ULift.{v} ℕ))
        (hasMaxPositivity_discretePositiveTopology (ULift.{v} ℕ)))⟩,
   ⟨fun h ↦ (pointfreeContinuity_formalNat_of_ulift
      (h (discretePositiveTopology (ULift.{v} ℕ))
        (hasMaxPositivity_discretePositiveTopology (ULift.{v} ℕ))))
      |>.monotoneBarInduction.isSpatial_formalBaire,
    fun hsp _ hT ↦ hsp.pointfreeContinuity hT⟩,
   ⟨fun hsp U ↦ (isSpatial_def formalBaire).mp hsp ([] : List ℕ) U,
    isSpatial_formalBaire_of_cov_nil⟩⟩

/-! ### Metatheoretic non-vacuity check under standard Lean axioms -/

/-- Classical proof of `MonotoneBarInduction` under standard Lean axioms (`Classical.choice`). -/
theorem monotoneBarInduction_classical : MonotoneBarInduction := by
  intro U V _ hbar hind hUV; refine Classical.byContradiction fun h0 ↦ ?_
  have hex (a : List ℕ) (ha : a ∉ V) : ∃ x : ℕ, a ++ [x] ∉ V :=
    Classical.byContradiction fun h ↦
      ha (hind a fun x ↦ Classical.byContradiction fun hx ↦ h ⟨x, hx⟩)
  let node : ℕ → {a : List ℕ // a ∉ V} := Nat.rec ⟨[], h0⟩ fun _ p ↦
    ⟨p.1 ++ [Classical.choose (hex p.1 p.2)], Classical.choose_spec (hex p.1 p.2)⟩
  let f (n : ℕ) : ℕ := Classical.choose (hex (node n).1 (node n).2)
  have hlen (n : ℕ) : (node n).1.length = n := by
    induction n with
    | zero => rfl | succ n ih => change ((node n).1 ++ [f n]).length = n + 1; simp [ih]
  have hmem (n : ℕ) : (node n).1 ∈ (choiceSequenceOfFun f).carrier := by
    induction n with
    | zero => exact fun i ↦ Fin.elim0 i
    | succ n ih =>
      rw [mem_choiceSequenceOfFun_iff]
      exact (forall_fin_append_singleton (P := fun i y ↦ y = f i)).mpr
        ⟨ih, congrArg f (hlen n).symm⟩
  obtain ⟨b, hbα, hbU⟩ := hbar (choiceSequenceOfFun f)
  exact (node b.length).2 (ChoiceSequence.eq_of_mem_of_length_eq hbα (hmem b.length)
    (hlen b.length).symm ▸ hUV hbU)

end Papers.arxiv_1802_04512
