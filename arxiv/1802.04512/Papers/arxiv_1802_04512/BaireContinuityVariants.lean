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

public import Papers.arxiv_1802_04512.FormalBaire

/-!
# Variety of Continuity Principles and Bar Induction on the Baire Space

Constructive formalization (free of `Classical.choice`) of Section 3.3 of Tatsuji Kawai and
Giovanni Sambin, *The principle of pointfree continuity* (`arXiv:1802.04512v4`, LMCS 2019).

## Main declarations
- `IsDecidableSubset`, `DecidablePoPCBN`, `DecidableBarInduction`,
  `decidableBarInduction_iff_monotone`, `decidableBarInduction_equivalences`
- `IsSigma01Subset`, `Sigma01PoPCBN`, `Sigma01BarInduction`, `sigma01BarInduction_equivalences`,
  `exists_decidable_bar_subset_of_isSigma01Subset`, `sigma01BarInduction_iff_decidableBarInduction`
- `IsPi01Subset`, `Pi01PoPCBN`, `Pi01BarInduction`, `pi01BarInduction_equivalences`,
  `exists_monotone_singleValued_pi01_of_mapsIdealPoints`,
  `pi01BarInduction_iff_induced_by_formalMap`,
  `pi01BarInduction_iff_isContinuousMap_induced_by_formalMap`

## Source correspondence
`ContMF_lmcs_arXiv_20190219.tex` (`arXiv:1802.04512v4`, Section 3.3 `sec:VariContBaire`,
lines 1631--1985):
- Decidable continuity & `BI_D` (Definition 3.12, Proposition 3.13 `prop:ContBDEquivBId`,
  lines 1637--1700): `IsDecidableSubset`, `IsDecidableSubset.baireDown`, `DecidablePoPCBN`,
  `DecidableBarInduction`, `decidableBarInduction_iff_monotone`,
  `decidableBarInduction_equivalences`.
- `Σ⁰₁` continuity & `Σ⁰₁-BI_M` (Definition 3.15, Proposition 3.16
  `prop:ContSigmaOnequivBISimgaOne`, Proposition 3.17 `prop:EquivSigmaD`, lines 1709--1804):
  `IsSigma01Subset`, `IsSigma01Subset.baireDown`, `Sigma01PoPCBN`, `Sigma01BarInduction`,
  `sigma01BarInduction_equivalences`, `exists_decidable_bar_subset_of_isSigma01Subset`,
  `sigma01BarInduction_iff_decidableBarInduction`, `sigma01PoPCBN_iff_decidablePoPCBN`.
- `Π⁰₁` continuity, moduli & `Π⁰₁-BI_M` (Definition 3.18 `def:ContPiOne`, Proposition 3.19
  `prop:ContMapMonotonePFuncPiDom`, Proposition 3.20 `prop:ContPiOnequivBIPiOne`, Theorem 3.21
  `thm:PiBiEquivInducedFMap`, lines 1806--1985): `IsPi01Subset`, `IsPi01Subset.union_decidable`,
  `Pi01PoPCBN`, `Pi01BarInduction`, `exists_monotone_singleValued_pi01_of_mapsIdealPoints`,
  `exists_monotone_singleValued_pi01_of_isContinuousMap`, `pi01BarInduction_equivalences`,
  `pi01BarInduction_iff_induced_by_formalMap`,
  `pi01BarInduction_iff_isContinuousMap_induced_by_formalMap`.
-/

public section
namespace Papers.arxiv_1802_04512
open FormalTopology
/-! ### Constructive coding, finite sequence helpers, bounded search, and formal maps -/
private def natPair (a b : ℕ) : ℕ := 2 ^ a * (2 * b + 1) - 1
private def natUnpairPos (m : ℕ) : ℕ × ℕ :=
  if h0 : m = 0 then (0, 0)
  else if m % 2 = 0 then
    have : m / 2 < m := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (Nat.lt_succ_self 1)
    let p := natUnpairPos (m / 2)
    (p.1 + 1, p.2)
  else (0, m / 2)
termination_by m
private def natUnpair (n : ℕ) : ℕ × ℕ := natUnpairPos (n + 1)
private theorem natPair_add_one (a b : ℕ) : natPair a b + 1 = 2 ^ a * (2 * b + 1) :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos 1)) (Nat.succ_pos _))
private theorem natUnpair_natPair (a b : ℕ) : natUnpair (natPair a b) = (a, b) := by
  unfold natUnpair; rw [natPair_add_one]
  induction a with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, natUnpairPos]
    have hmod : (2 * b + 1) % 2 = 1 := by rw [Nat.mul_add_mod]
    have hdiv : (2 * b + 1) / 2 = b := by rw [Nat.mul_add_div (Nat.succ_pos 1)]; rfl
    rw [dite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by rw [hmod]; exact Nat.one_ne_zero),
      hdiv]
  | succ a ih =>
    have hpos : 0 < 2 ^ a * (2 * b + 1) :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos 1)) (Nat.succ_pos _)
    have heq : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by
      rw [Nat.pow_succ', Nat.mul_assoc]
    rw [heq]; conv_lhs => unfold natUnpairPos
    have hne : 2 * (2 ^ a * (2 * b + 1)) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos 1) hpos)
    have hmod : 2 * (2 ^ a * (2 * b + 1)) % 2 = 0 := Nat.mul_mod_right 2 _
    have hdiv : 2 * (2 ^ a * (2 * b + 1)) / 2 = 2 ^ a * (2 * b + 1) :=
      Nat.mul_div_right _ (Nat.succ_pos 1)
    rw [dite_eq_right hne, ite_eq_left hmod, hdiv, ih]
private theorem lt_two_pow_self : ∀ a : ℕ, a < 2 ^ a
  | 0 => Nat.zero_lt_one
  | a + 1 => by
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.add_lt_add_of_lt_of_le (lt_two_pow_self a) (Nat.pow_pos (Nat.succ_pos 1))
private theorem left_le_natPair (a b : ℕ) : a ≤ natPair a b :=
  Nat.le_sub_one_of_lt <| (lt_two_pow_self a).trans_le <|
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
private theorem natUnpairPos_snd_lt : ∀ m : ℕ, 0 < m → (natUnpairPos m).2 < m
  | m, hm => by
    unfold natUnpairPos; split_ifs with h0 hev
    · exact absurd h0 (Nat.pos_iff_ne_zero.mp hm)
    · have hdiv_pos : 0 < m / 2 := Nat.pos_of_ne_zero fun hz ↦ by
        have h := Nat.div_add_mod m 2; rw [hz, hev, Nat.mul_zero, Nat.zero_add] at h
        exact h0 h.symm
      have hlt : m / 2 < m := Nat.div_lt_self hm (Nat.lt_succ_self 1)
      exact (natUnpairPos_snd_lt (m / 2) hdiv_pos).trans hlt
    · exact Nat.div_lt_self hm (Nat.lt_succ_self 1)
termination_by m => m
private def encodeListNat : List ℕ → ℕ
  | [] => 0
  | x :: xs => natPair x (encodeListNat xs) + 1
private def decodeListNat : ℕ → List ℕ
  | 0 => []
  | k + 1 => (natUnpairPos (k + 1)).1 :: decodeListNat (natUnpairPos (k + 1)).2
decreasing_by exact natUnpairPos_snd_lt _ (Nat.succ_pos _)
private theorem decodeListNat_encodeListNat : ∀ l : List ℕ, decodeListNat (encodeListNat l) = l
  | [] => by rw [encodeListNat, decodeListNat]
  | x :: xs => by
    change decodeListNat (natPair x (encodeListNat xs) + 1) = x :: xs
    rw [decodeListNat]
    have h := natUnpair_natPair x (encodeListNat xs); unfold natUnpair at h
    rw [h, decodeListNat_encodeListNat xs]
private theorem eq_of_prefix_length_eq {α : Type*} {a b : List α} (h : a <+: b)
    (hlen : a.length = b.length) : a = b := by
  obtain ⟨t, rfl⟩ := h; rw [List.eq_nil_of_length_eq_zero (Nat.add_left_cancel
    (by rw [← List.length_append, hlen, Nat.add_zero] : a.length + t.length = a.length + 0)),
    List.append_nil]
private theorem prefix_of_le_length_of_mem {α : ChoiceSequence} {a b : List ℕ}
    (ha : a ∈ α.carrier) (hb : b ∈ α.carrier) (hle : a.length ≤ b.length) : a <+: b :=
  (ChoiceSequence.prefix_or_prefix_of_mem ha hb).elim id fun hba ↦
    eq_of_prefix_length_eq hba (Nat.le_antisymm hba.length_le hle) ▸ List.prefix_rfl
private theorem append_singleton_inj {α : Type*} :
    ∀ {a b : List α} {x y : α}, a ++ [x] = b ++ [y] → a = b ∧ x = y
  | [], [], _, _, h => ⟨rfl, List.singleton_inj.mp h⟩
  | _ :: _, [], _, _, h =>
    nomatch List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ []) (List.cons.inj h).2
  | [], _ :: _, _, _, h =>
    nomatch List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ []) (List.cons.inj h).2.symm
  | _ :: _, _ :: _, _, _, h => let ⟨h₁, h₂⟩ := List.cons.inj h
    let ⟨ha, hx⟩ := append_singleton_inj h₂; ⟨congrArg₂ List.cons h₁ ha, hx⟩
private theorem prefix_append_singleton_cases {α : Type*} {b a : List α} {x : α}
    (h : b <+: a ++ [x]) : b <+: a ∨ b = a ++ [x] := by
  obtain ⟨t, ht⟩ := h; induction t using List.reverseRecOn with
  | nil => exact .inr (List.append_nil b ▸ ht)
  | append_singleton t' z _ =>
    exact .inl ⟨t', (append_singleton_inj ((List.append_assoc b t' [z]).trans ht)).1⟩
private theorem mem_baireDown_iff_exists_take {U : Set (List ℕ)} {a : List ℕ} :
    a ∈ baireDown U ↔ ∃ i ≤ a.length, a.take i ∈ U := mem_baireDown_iff.trans
  ⟨fun ⟨b, hbU, hba⟩ ↦ ⟨b.length, hba.length_le, by obtain ⟨t, rfl⟩ := hba; rwa [List.take_left]⟩,
   fun ⟨i, _, hi⟩ ↦ ⟨a.take i, hi, List.take_prefix i a⟩⟩
private theorem mem_bairePointAt_of_prefix {a b : List ℕ} (h : b <+: a) :
    b ∈ (bairePointAt a).carrier := ChoiceSequence.mem_of_prefix h (self_mem_bairePointAt a)
private theorem exists_le_or_not_exists_le {P : ℕ → Prop} (hP : ∀ i, P i ∨ ¬ P i) :
    ∀ k, (∃ i ≤ k, P i) ∨ ¬ (∃ i ≤ k, P i)
  | 0 => (hP 0).imp (⟨0, Nat.le_refl 0, ·⟩) fun h0 ⟨_, hi, hp⟩ ↦ h0 (Nat.eq_zero_of_le_zero hi ▸ hp)
  | k + 1 => match exists_le_or_not_exists_le hP k, hP (k + 1) with
    | .inl ⟨i, hi, hp⟩, _ => .inl ⟨i, Nat.le_succ_of_le hi, hp⟩
    | _, .inl hpk => .inl ⟨k + 1, Nat.le_refl _, hpk⟩
    | .inr hnot, .inr hpk => .inr fun ⟨i, hi, hp⟩ ↦ (Nat.le_succ_iff.mp hi).elim
        (fun hik ↦ hnot ⟨i, hik, hp⟩) fun hik ↦ hpk (Eq.mp (congrArg P hik) hp)
private theorem exists_max_lt_not_or_forall_lt {P : ℕ → Prop} (hP : ∀ i, P i ∨ ¬ P i) :
    ∀ k, (∃ n < k, ¬ P n ∧ ∀ m < k, n < m → P m) ∨ (∀ m < k, P m)
  | 0 => .inr fun _ hm ↦ nomatch hm
  | k + 1 => match hP k with
    | .inr hnk => .inl ⟨k, Nat.lt_succ_self k, hnk,
        fun _ hm hkm ↦ absurd hm (Nat.not_lt_of_ge (Nat.succ_le_of_lt hkm))⟩
    | .inl hpk => match exists_max_lt_not_or_forall_lt hP k with
      | .inl ⟨n, hnk, hnn, hmax⟩ => .inl ⟨n, Nat.lt_succ_of_lt hnk, hnn, fun m hm hnm ↦
          (Nat.lt_succ_iff_lt_or_eq.mp hm).elim (hmax m · hnm) fun h ↦ Eq.mpr (congrArg P h) hpk⟩
      | .inr hall => .inr fun m hm ↦
          (Nat.lt_succ_iff_lt_or_eq.mp hm).elim (hall m) fun h ↦ Eq.mpr (congrArg P h) hpk
private theorem mem_of_baireStepCov_of_inductive {U V : Set (List ℕ)}
    (hind : IsBaireInductiveSet V) {a : List ℕ} (ha : BaireStepCov a U) (hUV : U ⊆ V) : a ∈ V := by
  induction ha with | mem haU => exact hUV haU | branch _ ih =>
    exact isBaireInductiveSet_iff.mp hind _ fun n ↦ ih n hUV
private theorem isBaireInductiveSet_baireStepCov (W : Set (List ℕ)) :
    IsBaireInductiveSet {a | BaireStepCov a W} := isBaireInductiveSet_iff.mpr fun _ ↦ .branch
private theorem isBaireBar_mono {U W : Set (List ℕ)} (hUW : U ⊆ W) (hbar : IsBaireBar U) :
    IsBaireBar W :=
  isBaireBar_iff.mpr fun α ↦ setOverlaps_mono (Set.Subset.refl _) hUW (isBaireBar_iff.mp hbar α)
private theorem isBaireMonotoneSet_relDom {s : List ℕ → ℕ → Prop} (hs : IsBaireMonotoneRel s) :
    IsBaireMonotoneSet (relDom s) := isBaireMonotoneSet_iff.mpr fun _ _ hba h ↦
  let ⟨y, hy⟩ := mem_relDom_iff.mp h; mem_relDom_iff.mpr ⟨y, isBaireMonotoneRel_iff.mp hs hba hy⟩
private theorem isBaireMonotoneSet_union {U W : Set (List ℕ)} (hU : IsBaireMonotoneSet U)
    (hW : IsBaireMonotoneSet W) : IsBaireMonotoneSet (U ∪ W) := isBaireMonotoneSet_iff.mpr
  fun _ _ hba h ↦ h.imp (isBaireMonotoneSet_iff.mp hU hba) (isBaireMonotoneSet_iff.mp hW hba)
private theorem relImage_subset_of_cov {s s' : List ℕ → ℕ → Prop} (α : ChoiceSequence)
    (h : ∀ a b, formalBaire.cov a (relPreimage s {b}) → formalBaire.cov a (relPreimage s' {b})) :
    relImage s α.carrier ⊆ relImage s' α.carrier := fun b ⟨a, haα, hsab⟩ ↦
  let ⟨c, hcα, _, hb', hscb⟩ := α.isIdealPoint.splits haα (h a b (.mem ⟨b, rfl, hsab⟩))
  ⟨c, hcα, Set.mem_singleton_iff.mp hb' ▸ hscb⟩
private theorem relImage_eq_of_formalMapEquiv {s s' : List ℕ → ℕ → Prop}
    (heq : FormalMapEquiv formalBaire formalNat s s') (α : ChoiceSequence) :
    relImage s α.carrier = relImage s' α.carrier :=
  let h := (formalMapEquiv_def formalBaire formalNat s s').mp heq
  Set.Subset.antisymm (relImage_subset_of_cov α fun a b ↦ (h a b).1)
    (relImage_subset_of_cov α fun a b ↦ (h a b).2)
private theorem isFormalMap_formalBaire_formalNat_of_cov_nil_relDom {s : List ℕ → ℕ → Prop}
    (hs : IsBaireMonotoneRel s) (hsv : IsSingleValuedRel s)
    (hcov : formalBaire.cov [] (relDom s)) : IsFormalMap formalBaire formalNat s :=
  isFormalMap_of_hasMaxPositivity hasMaxPositivity_formalNat
    (fun _ _ ↦ BaireCov.le List.nil_prefix ((formalBaire_cov [] _).mp (relDom_def s ▸ hcov)))
    ((isSingleValuedRel_iff_fm2_formalBaire hs).mp hsv)
    (fun _ _ hbV _ ha ↦ BaireCov.mem (relPreimage_mono s (Set.singleton_subset_iff.mpr hbV) ha))
private theorem baireDown_eq_self_of_monotone {U : Set (List ℕ)} (hmono : IsBaireMonotoneSet U) :
    baireDown U = U := Set.Subset.antisymm
  (fun _ h ↦ let ⟨_, hbU, hba⟩ := mem_baireDown_iff.mp h; isBaireMonotoneSet_iff.mp hmono hba hbU)
  (subset_baireDown U)
private theorem nil_mem_of_monotone_bar_popc {U V : Set (List ℕ)} (hmono : IsBaireMonotoneSet U)
    (hind : IsBaireInductiveSet V) (hUV : U ⊆ V)
    (hpopc : ∀ s : List ℕ → ℕ → Prop, IsBaireMonotoneRel s → IsSingleValuedRel s →
      relDom s = U → IsFormalMap formalBaire formalNat s) : [] ∈ V := by
  let sU : List ℕ → ℕ → Prop := fun a n ↦ a ∈ U ∧ n = 0
  have hdom : relDom sU = U :=
    Set.ext fun _ ↦ mem_relDom_iff.trans ⟨fun ⟨_, haU, _⟩ ↦ haU, fun haU ↦ ⟨0, haU, rfl⟩⟩
  have hfm := hpopc sU (isBaireMonotoneRel_iff.mpr fun _ _ _ hba ⟨hbU, hn⟩ ↦
    ⟨isBaireMonotoneSet_iff.mp hmono hba hbU, hn⟩) (fun _ _ _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ h₁.trans h₂.symm)
    hdom
  have hcovU : formalBaire.cov [] U := hdom ▸ relDom_def sU ▸ hfm.fm1 ([] : List ℕ) trivial
  exact mem_of_baireStepCov_of_inductive hind
    (baireDown_eq_self_of_monotone hmono ▸ (baireCov_iff_baireStepCov_baireDown [] U).mp hcovU) hUV

/-! ### Decidable subsets, decidable pointfree continuity, and decidable bar induction -/

/-- A subset `U : Set X` is decidable (detachable) if `x ∈ U ∨ x ∉ U` for every `x : X`. -/
def IsDecidableSubset {X : Type*} (U : Set X) : Prop := ∀ x : X, x ∈ U ∨ x ∉ U
theorem isDecidableSubset_def {X : Type*} (U : Set X) :
    IsDecidableSubset U ↔ ∀ x : X, x ∈ U ∨ x ∉ U := Iff.rfl
@[simp, grind =] theorem isDecidableSubset_iff {X : Type*} {U : Set X} :
    IsDecidableSubset U ↔ ∀ x : X, x ∈ U ∨ x ∉ U := Iff.rfl
theorem isDecidableSubset_of_decidablePred {X : Type*} (U : Set X)
    (h : DecidablePred (· ∈ U) := by infer_instance) : IsDecidableSubset U :=
  fun x ↦ match h x with | isTrue hx => .inl hx | isFalse hx => .inr hx
theorem IsDecidableSubset.union {X : Type*} {U V : Set X} (hU : IsDecidableSubset U)
    (hV : IsDecidableSubset V) : IsDecidableSubset (U ∪ V) := fun x ↦ match hU x, hV x with
  | .inl hxU, _ => .inl (.inl hxU) | _, .inl hxV => .inl (.inr hxV)
  | .inr hxU, .inr hxV => .inr fun h ↦ h.elim hxU hxV
theorem IsDecidableSubset.inter {X : Type*} {U V : Set X} (hU : IsDecidableSubset U)
    (hV : IsDecidableSubset V) : IsDecidableSubset (U ∩ V) := fun x ↦ match hU x, hV x with
  | .inl hxU, .inl hxV => .inl ⟨hxU, hxV⟩
  | .inr hxU, _ => .inr fun h ↦ hxU h.1 | _, .inr hxV => .inr fun h ↦ hxV h.2
theorem isDecidableSubset_baireLevelCompl (a : List ℕ) : IsDecidableSubset (baireLevelCompl a) :=
  fun b ↦ match decEq b.length a.length, decEq a b with
    | isTrue hlen, isFalse hne => .inl (mem_baireLevelCompl_iff.mpr ⟨hlen, hne⟩)
    | isFalse hlen, _ => .inr fun h ↦ hlen (mem_baireLevelCompl_iff.mp h).1
    | _, isTrue heq => .inr fun h ↦ (mem_baireLevelCompl_iff.mp h).2 heq
/-- The downward closure `baireDown U` of a decidable subset `U` of `List ℕ` is decidable. -/
theorem IsDecidableSubset.baireDown {U : Set (List ℕ)} (hU : IsDecidableSubset U) :
    IsDecidableSubset (Papers.arxiv_1802_04512.baireDown U) :=
  fun a ↦ (exists_le_or_not_exists_le (fun i ↦ hU (a.take i)) a.length).imp
    mem_baireDown_iff_exists_take.mpr fun hnot ha ↦ hnot (mem_baireDown_iff_exists_take.mp ha)
theorem isDecidableSubset_baireMonotoneCompl (a : List ℕ) :
    IsDecidableSubset (baireMonotoneCompl a) :=
  baireMonotoneCompl_eq_baireDown_levelCompl a ▸ (isDecidableSubset_baireLevelCompl a).baireDown
private theorem isBaireInductiveSet_baireDown_union {U V : Set (List ℕ)}
    (hU : IsDecidableSubset U) (hind : IsBaireInductiveSet V) (hUV : U ⊆ V) :
    IsBaireInductiveSet (baireDown U ∪ V) :=
  isBaireInductiveSet_iff.mpr fun a hx ↦ (hU.baireDown a).elim .inl fun hna ↦
    .inr <| isBaireInductiveSet_iff.mp hind a fun x ↦ (hx x).elim
      (fun hbx' ↦ let ⟨b, hbU, hbx⟩ := mem_baireDown_iff.mp hbx'
        (prefix_append_singleton_cases hbx).elim
          (fun hba ↦ absurd (mem_baireDown_iff.mpr ⟨b, hbU, hba⟩) hna) (· ▸ hUV hbU)) id
/-- Pointfree continuity for monotone partial functions `formalBaire → formalNat` with decidable
bar domains. -/
def DecidablePoPCBN : Prop := ∀ s : List ℕ → ℕ → Prop, IsBaireMonotoneRel s →
  IsSingleValuedRel s → IsDecidableSubset (relDom s) → IsBaireBar (relDom s) →
    IsFormalMap formalBaire formalNat s
theorem decidablePoPCBN_def : DecidablePoPCBN ↔ ∀ s : List ℕ → ℕ → Prop, IsBaireMonotoneRel s →
    IsSingleValuedRel s → IsDecidableSubset (relDom s) → IsBaireBar (relDom s) →
      IsFormalMap formalBaire formalNat s := Iff.rfl
/-- Decidable bar induction (`[] ∈ V` for every decidable bar `U` and inductive `V ⊇ U`). -/
def DecidableBarInduction : Prop :=
  ∀ U V : Set (List ℕ), IsDecidableSubset U → IsBaireBar U → IsBaireInductiveSet V → U ⊆ V → [] ∈ V
theorem decidableBarInduction_def : DecidableBarInduction ↔ ∀ U V : Set (List ℕ),
    IsDecidableSubset U → IsBaireBar U → IsBaireInductiveSet V → U ⊆ V → [] ∈ V := Iff.rfl
/-- Decidable bar induction is equivalent to its restriction to monotone decidable bars. -/
theorem decidableBarInduction_iff_monotone : DecidableBarInduction ↔ ∀ U V : Set (List ℕ),
    IsBaireMonotoneSet U → IsDecidableSubset U → IsBaireBar U →
      IsBaireInductiveSet V → U ⊆ V → [] ∈ V :=
  ⟨fun h U V _ ↦ h U V, fun h U _ hU hbar hind hUV ↦
    (mem_of_baireStepCov_of_inductive (isBaireInductiveSet_baireDown_union hU hind hUV)
      (h (baireDown U) {a | BaireStepCov a (baireDown U)} (isBaireMonotoneSet_baireDown U)
        hU.baireDown (isBaireBar_mono (subset_baireDown U) hbar)
        (isBaireInductiveSet_baireStepCov _) (fun _ ↦ .mem)) Set.subset_union_left).elim
      (fun h0 ↦ let ⟨_, hbU, hb⟩ := mem_baireDown_iff.mp h0; List.prefix_nil.mp hb ▸ hUV hbU) id⟩
theorem DecidableBarInduction.cov_nil_of_idealPointCov (hbi : DecidableBarInduction)
    {U : Set (List ℕ)} (hU : IsDecidableSubset U)
    (hcov : (idealPointPositiveTopology formalBaire).cov [] U) : formalBaire.cov [] U :=
  (baireCov_iff_baireStepCov_baireDown [] U).mpr <|
    hbi U {a | BaireStepCov a (baireDown U)} hU ((isBaireBar_iff_idealPointCov_nil U).mpr hcov)
      (isBaireInductiveSet_baireStepCov _) (fun _ ha ↦ .mem (subset_baireDown U ha))
theorem DecidableBarInduction.cov_of_idealPointCov (hbi : DecidableBarInduction) (a : List ℕ)
    {U : Set (List ℕ)} (hU : IsDecidableSubset U)
    (hcov : (idealPointPositiveTopology formalBaire).cov a U) : formalBaire.cov a U :=
  (baireCov_iff_nil_cov_union_levelCompl a U).mpr <| hbi.cov_nil_of_idealPointCov
    (hU.union (isDecidableSubset_baireLevelCompl a))
    ((idealPointCov_formalBaire_iff_nil_cov_union_levelCompl a U).mp hcov)
theorem DecidableBarInduction.decidablePoPCBN (hbi : DecidableBarInduction) : DecidablePoPCBN :=
  fun _ hs hsv hdec hbar ↦ isFormalMap_formalBaire_formalNat_of_cov_nil_relDom hs hsv
    (hbi.cov_nil_of_idealPointCov hdec ((isBaireBar_iff_idealPointCov_nil _).mp hbar))
theorem DecidablePoPCBN.decidableBarInduction (hpopc : DecidablePoPCBN) : DecidableBarInduction :=
  decidableBarInduction_iff_monotone.mpr fun _ _ hmono hU hbar hind hUV ↦
    nil_mem_of_monotone_bar_popc hmono hind hUV
      fun s hs hsv hdom ↦ hpopc s hs hsv (hdom ▸ hU) (hdom ▸ hbar)
theorem decidableBarInduction_iff_decidablePoPCBN : DecidableBarInduction ↔ DecidablePoPCBN :=
  ⟨DecidableBarInduction.decidablePoPCBN, DecidablePoPCBN.decidableBarInduction⟩
/-- Four-way equivalence among `DecidableBarInduction`, `DecidablePoPCBN`, and spatiality of
`formalBaire` for decidable subsets at all nodes or at `[]`. -/
theorem decidableBarInduction_equivalences : (DecidableBarInduction ↔ DecidablePoPCBN) ∧
    (DecidablePoPCBN ↔ ∀ (a : List ℕ) (U : Set (List ℕ)), IsDecidableSubset U →
      (idealPointPositiveTopology formalBaire).cov a U → formalBaire.cov a U) ∧
    ((∀ (a : List ℕ) (U : Set (List ℕ)), IsDecidableSubset U →
      (idealPointPositiveTopology formalBaire).cov a U → formalBaire.cov a U) ↔
      ∀ U : Set (List ℕ), IsDecidableSubset U →
        (idealPointPositiveTopology formalBaire).cov [] U → formalBaire.cov [] U) :=
  ⟨decidableBarInduction_iff_decidablePoPCBN,
   ⟨fun hpopc a _ hU ↦ hpopc.decidableBarInduction.cov_of_idealPointCov a hU,
    fun hcov s hs hsv hdec hbar ↦ isFormalMap_formalBaire_formalNat_of_cov_nil_relDom hs hsv
      (hcov [] (relDom s) hdec ((isBaireBar_iff_idealPointCov_nil _).mp hbar))⟩,
   ⟨fun h U ↦ h [] U, fun h a U hU haU ↦ (baireCov_iff_nil_cov_union_levelCompl a U).mpr <|
      h _ (hU.union (isDecidableSubset_baireLevelCompl a))
        ((idealPointCov_formalBaire_iff_nil_cov_union_levelCompl a U).mp haU)⟩⟩

/-! ### Recursively enumerable (`Σ⁰₁`) continuity principles and decidable bar induction -/

/-- A subset `U : Set (List ℕ)` is `Σ⁰₁` if `a ∈ U ↔ ∃ n : ℕ, (a, n) ∈ D` for a decidable `D`. -/
def IsSigma01Subset (U : Set (List ℕ)) : Prop :=
  ∃ D : Set (List ℕ × ℕ), IsDecidableSubset D ∧ ∀ a : List ℕ, a ∈ U ↔ ∃ n : ℕ, (a, n) ∈ D
theorem isSigma01Subset_def (U : Set (List ℕ)) : IsSigma01Subset U ↔
    ∃ D : Set (List ℕ × ℕ), IsDecidableSubset D ∧ ∀ a, a ∈ U ↔ ∃ n, (a, n) ∈ D := Iff.rfl
@[simp, grind =] theorem isSigma01Subset_iff {U : Set (List ℕ)} : IsSigma01Subset U ↔
    ∃ D : Set (List ℕ × ℕ), IsDecidableSubset D ∧ ∀ a, a ∈ U ↔ ∃ n, (a, n) ∈ D := Iff.rfl
theorem IsDecidableSubset.isSigma01Subset {U : Set (List ℕ)} (hU : IsDecidableSubset U) :
    IsSigma01Subset U := ⟨{p | p.1 ∈ U}, fun p ↦ hU p.1, fun _ ↦ ⟨(⟨0, ·⟩), fun ⟨_, h⟩ ↦ h⟩⟩
theorem IsSigma01Subset.union {U W : Set (List ℕ)} (hU : IsSigma01Subset U)
    (hW : IsSigma01Subset W) : IsSigma01Subset (U ∪ W) :=
  let ⟨D₁, hD₁, hUD₁⟩ := hU; let ⟨D₂, hD₂, hWD₂⟩ := hW
  ⟨D₁ ∪ D₂, hD₁.union hD₂, fun a ↦ ⟨fun h ↦ h.elim
      (fun haU ↦ let ⟨n, hn⟩ := (hUD₁ a).mp haU; ⟨n, .inl hn⟩)
      (fun haW ↦ let ⟨n, hn⟩ := (hWD₂ a).mp haW; ⟨n, .inr hn⟩),
    fun ⟨n, hn⟩ ↦ hn.elim (fun h₁ ↦ .inl ((hUD₁ a).mpr ⟨n, h₁⟩))
      fun h₂ ↦ .inr ((hWD₂ a).mpr ⟨n, h₂⟩)⟩⟩
theorem IsSigma01Subset.union_decidable {U W : Set (List ℕ)} (hU : IsSigma01Subset U)
    (hW : IsDecidableSubset W) : IsSigma01Subset (U ∪ W) := hU.union hW.isSigma01Subset
/-- The downward closure `baireDown U` of a `Σ⁰₁` subset `U` of `List ℕ` is `Σ⁰₁`. -/
theorem IsSigma01Subset.baireDown {U : Set (List ℕ)} (hU : IsSigma01Subset U) :
    IsSigma01Subset (Papers.arxiv_1802_04512.baireDown U) :=
  let ⟨D, hD, hUD⟩ := hU
  ⟨{p | ∃ k ≤ p.1.length, (p.1.take k, p.2) ∈ D},
    fun p ↦ exists_le_or_not_exists_le (fun k ↦ hD (p.1.take k, p.2)) p.1.length,
    fun a ↦ mem_baireDown_iff_exists_take.trans
      ⟨fun ⟨k, hk, hka⟩ ↦ let ⟨n, hn⟩ := (hUD (a.take k)).mp hka; ⟨n, k, hk, hn⟩,
       fun ⟨n, k, hk, hn⟩ ↦ ⟨k, hk, (hUD (a.take k)).mpr ⟨n, hn⟩⟩⟩⟩
/-- Pointfree continuity for monotone partial functions `formalBaire → formalNat` with `Σ⁰₁` bar
domains. -/
def Sigma01PoPCBN : Prop := ∀ s : List ℕ → ℕ → Prop, IsBaireMonotoneRel s →
  IsSingleValuedRel s → IsSigma01Subset (relDom s) → IsBaireBar (relDom s) →
    IsFormalMap formalBaire formalNat s
theorem sigma01PoPCBN_def : Sigma01PoPCBN ↔ ∀ s : List ℕ → ℕ → Prop, IsBaireMonotoneRel s →
    IsSingleValuedRel s → IsSigma01Subset (relDom s) → IsBaireBar (relDom s) →
      IsFormalMap formalBaire formalNat s := Iff.rfl
/-- `Σ⁰₁` monotone bar induction (`[] ∈ V` for monotone `Σ⁰₁` bars `U` and inductive `V ⊇ U`). -/
def Sigma01BarInduction : Prop := ∀ U V : Set (List ℕ), IsBaireMonotoneSet U →
  IsSigma01Subset U → IsBaireBar U → IsBaireInductiveSet V → U ⊆ V → [] ∈ V
theorem sigma01BarInduction_def : Sigma01BarInduction ↔ ∀ U V : Set (List ℕ), IsBaireMonotoneSet U →
    IsSigma01Subset U → IsBaireBar U → IsBaireInductiveSet V → U ⊆ V → [] ∈ V := Iff.rfl
theorem Sigma01BarInduction.cov_nil_of_idealPointCov (hbi : Sigma01BarInduction)
    {U : Set (List ℕ)} (hU : IsSigma01Subset U)
    (hcov : (idealPointPositiveTopology formalBaire).cov [] U) : formalBaire.cov [] U :=
  (baireCov_iff_baireStepCov_baireDown [] U).mpr <|
    hbi (baireDown U) {a | BaireStepCov a (baireDown U)} (isBaireMonotoneSet_baireDown U)
      hU.baireDown (isBaireBar_mono (subset_baireDown U)
        ((isBaireBar_iff_idealPointCov_nil U).mpr hcov))
      (isBaireInductiveSet_baireStepCov _) (fun _ ↦ .mem)
theorem Sigma01BarInduction.cov_of_idealPointCov (hbi : Sigma01BarInduction) (a : List ℕ)
    {U : Set (List ℕ)} (hU : IsSigma01Subset U)
    (hcov : (idealPointPositiveTopology formalBaire).cov a U) : formalBaire.cov a U :=
  (baireCov_iff_nil_cov_union_levelCompl a U).mpr <| hbi.cov_nil_of_idealPointCov
    (hU.union_decidable (isDecidableSubset_baireLevelCompl a))
    ((idealPointCov_formalBaire_iff_nil_cov_union_levelCompl a U).mp hcov)
theorem Sigma01BarInduction.sigma01PoPCBN (hbi : Sigma01BarInduction) : Sigma01PoPCBN :=
  fun _ hs hsv hdom hbar ↦ isFormalMap_formalBaire_formalNat_of_cov_nil_relDom hs hsv
    (hbi.cov_nil_of_idealPointCov hdom ((isBaireBar_iff_idealPointCov_nil _).mp hbar))
theorem Sigma01PoPCBN.sigma01BarInduction (hpopc : Sigma01PoPCBN) : Sigma01BarInduction :=
  fun _ _ hmono hU hbar hind hUV ↦ nil_mem_of_monotone_bar_popc hmono hind hUV
    fun s hs hsv hdom ↦ hpopc s hs hsv (hdom ▸ hU) (hdom ▸ hbar)
theorem sigma01BarInduction_iff_sigma01PoPCBN : Sigma01BarInduction ↔ Sigma01PoPCBN :=
  ⟨Sigma01BarInduction.sigma01PoPCBN, Sigma01PoPCBN.sigma01BarInduction⟩
/-- Four-way equivalence among `Sigma01BarInduction`, `Sigma01PoPCBN`, and spatiality of
`formalBaire` for `Σ⁰₁` subsets at all nodes or at `[]`. -/
theorem sigma01BarInduction_equivalences : (Sigma01BarInduction ↔ Sigma01PoPCBN) ∧
    (Sigma01PoPCBN ↔ ∀ (a : List ℕ) (U : Set (List ℕ)), IsSigma01Subset U →
      (idealPointPositiveTopology formalBaire).cov a U → formalBaire.cov a U) ∧
    ((∀ (a : List ℕ) (U : Set (List ℕ)), IsSigma01Subset U →
      (idealPointPositiveTopology formalBaire).cov a U → formalBaire.cov a U) ↔
      ∀ U : Set (List ℕ), IsSigma01Subset U →
        (idealPointPositiveTopology formalBaire).cov [] U → formalBaire.cov [] U) :=
  ⟨sigma01BarInduction_iff_sigma01PoPCBN,
   ⟨fun hpopc a _ hU ↦ hpopc.sigma01BarInduction.cov_of_idealPointCov a hU,
    fun hcov s hs hsv hdom hbar ↦ isFormalMap_formalBaire_formalNat_of_cov_nil_relDom hs hsv
      (hcov [] (relDom s) hdom ((isBaireBar_iff_idealPointCov_nil _).mp hbar))⟩,
   ⟨fun h U ↦ h [] U, fun h a U hU haU ↦ (baireCov_iff_nil_cov_union_levelCompl a U).mpr <|
      h _ (hU.union_decidable (isDecidableSubset_baireLevelCompl a))
        ((idealPointCov_formalBaire_iff_nil_cov_union_levelCompl a U).mp haU)⟩⟩
/-- Every monotone `Σ⁰₁` bar on `List ℕ` contains a decidable bar. -/
theorem exists_decidable_bar_subset_of_isSigma01Subset {U : Set (List ℕ)}
    (hmono : IsBaireMonotoneSet U) (hU : IsSigma01Subset U) (hbar : IsBaireBar U) :
    ∃ W : Set (List ℕ), IsDecidableSubset W ∧ W ⊆ U ∧ IsBaireBar W := by
  obtain ⟨D, hD, hUD⟩ := hU
  refine ⟨{a | (a.take (natUnpair a.length).1, (natUnpair a.length).2) ∈ D},
    fun a ↦ hD (a.take (natUnpair a.length).1, (natUnpair a.length).2),
    fun a haW ↦ isBaireMonotoneSet_iff.mp hmono (List.take_prefix _ a)
      ((hUD _).mpr ⟨(natUnpair a.length).2, haW⟩), isBaireBar_iff.mpr fun α ↦ ?_⟩
  obtain ⟨(a : List ℕ), haα, haU⟩ := isBaireBar_iff.mp hbar α; obtain ⟨n, hanD⟩ := (hUD a).mp haU
  obtain ⟨(b : List ℕ), hbα, hblen⟩ := ChoiceSequence.exists_mem_length α (natPair a.length n)
  obtain ⟨t, rfl⟩ := prefix_of_le_length_of_mem haα hbα (hblen ▸ left_le_natPair a.length n)
  refine ⟨a ++ t, hbα, ?_⟩
  change ((a ++ t).take (natUnpair (a ++ t).length).1, (natUnpair (a ++ t).length).2) ∈ D
  rwa [hblen, natUnpair_natPair, List.take_left]
/-- `Σ⁰₁` monotone bar induction and decidable bar induction are constructively equivalent. -/
theorem sigma01BarInduction_iff_decidableBarInduction :
    Sigma01BarInduction ↔ DecidableBarInduction :=
  ⟨fun hsbi ↦ decidableBarInduction_iff_monotone.mpr
      fun U V hmono hU ↦ hsbi U V hmono hU.isSigma01Subset,
   fun hdbi _ V hmono hU hbar hind hUV ↦
     let ⟨W, hWdec, hWU, hWbar⟩ := exists_decidable_bar_subset_of_isSigma01Subset hmono hU hbar
     hdbi W V hWdec hWbar hind (fun _ h ↦ hUV (hWU h))⟩
theorem sigma01PoPCBN_iff_decidablePoPCBN : Sigma01PoPCBN ↔ DecidablePoPCBN :=
  sigma01BarInduction_iff_sigma01PoPCBN.symm.trans <|
    sigma01BarInduction_iff_decidableBarInduction.trans decidableBarInduction_iff_decidablePoPCBN

/-! ### `Π⁰₁` subsets, canonical moduli, `Π⁰₁` bar induction, and induced formal maps -/

/-- A subset `U : Set (List ℕ)` is `Π⁰₁` if `a ∈ U ↔ ∀ n : ℕ, (a, n) ∈ D` for a decidable `D`. -/
def IsPi01Subset (U : Set (List ℕ)) : Prop :=
  ∃ D : Set (List ℕ × ℕ), IsDecidableSubset D ∧ ∀ a : List ℕ, a ∈ U ↔ ∀ n : ℕ, (a, n) ∈ D
theorem isPi01Subset_def (U : Set (List ℕ)) : IsPi01Subset U ↔
    ∃ D : Set (List ℕ × ℕ), IsDecidableSubset D ∧ ∀ a, a ∈ U ↔ ∀ n, (a, n) ∈ D := Iff.rfl
@[simp, grind =] theorem isPi01Subset_iff {U : Set (List ℕ)} : IsPi01Subset U ↔
    ∃ D : Set (List ℕ × ℕ), IsDecidableSubset D ∧ ∀ a, a ∈ U ↔ ∀ n, (a, n) ∈ D := Iff.rfl
theorem IsDecidableSubset.isPi01Subset {U : Set (List ℕ)} (hU : IsDecidableSubset U) :
    IsPi01Subset U := ⟨{p | p.1 ∈ U}, fun p ↦ hU p.1, fun _ ↦ ⟨fun ha _ ↦ ha, (· 0)⟩⟩
theorem IsPi01Subset.inter {U W : Set (List ℕ)} (hU : IsPi01Subset U) (hW : IsPi01Subset W) :
    IsPi01Subset (U ∩ W) :=
  let ⟨D₁, hD₁, hUD₁⟩ := hU; let ⟨D₂, hD₂, hWD₂⟩ := hW
  ⟨D₁ ∩ D₂, hD₁.inter hD₂, fun a ↦
    ⟨fun ⟨haU, haW⟩ n ↦ ⟨(hUD₁ a).mp haU n, (hWD₂ a).mp haW n⟩,
     fun h ↦ ⟨(hUD₁ a).mpr fun n ↦ (h n).1, (hWD₂ a).mpr fun n ↦ (h n).2⟩⟩⟩
/-- The union of a `Π⁰₁` subset and a decidable subset of `List ℕ` is `Π⁰₁`. -/
theorem IsPi01Subset.union_decidable {U W : Set (List ℕ)} (hU : IsPi01Subset U)
    (hW : IsDecidableSubset W) : IsPi01Subset (U ∪ W) :=
  let ⟨D, hD, hUD⟩ := hU
  ⟨{p | p ∈ D ∨ p.1 ∈ W}, fun p ↦ match hD p, hW p.1 with
      | .inl hpD, _ => .inl (.inl hpD) | _, .inl hpW => .inl (.inr hpW)
      | .inr hpD, .inr hpW => .inr fun h ↦ h.elim hpD hpW,
    fun a ↦ ⟨fun h n ↦ h.elim (fun haU ↦ .inl ((hUD a).mp haU n)) .inr, fun h ↦
      (hW a).elim .inr fun hnaW ↦
        .inl ((hUD a).mpr fun n ↦ (h n).elim id fun haW ↦ absurd haW hnaW)⟩⟩
/-- Pointfree continuity for monotone partial functions `formalBaire → formalNat` with `Π⁰₁` bar
domains. -/
def Pi01PoPCBN : Prop := ∀ s : List ℕ → ℕ → Prop, IsBaireMonotoneRel s →
  IsSingleValuedRel s → IsPi01Subset (relDom s) → IsBaireBar (relDom s) →
    IsFormalMap formalBaire formalNat s
theorem pi01PoPCBN_def : Pi01PoPCBN ↔ ∀ s : List ℕ → ℕ → Prop, IsBaireMonotoneRel s →
    IsSingleValuedRel s → IsPi01Subset (relDom s) → IsBaireBar (relDom s) →
      IsFormalMap formalBaire formalNat s := Iff.rfl
/-- `Π⁰₁` monotone bar induction (`[] ∈ V` for monotone `Π⁰₁` bars `U` and inductive `V ⊇ U`). -/
def Pi01BarInduction : Prop := ∀ U V : Set (List ℕ), IsBaireMonotoneSet U →
  IsPi01Subset U → IsBaireBar U → IsBaireInductiveSet V → U ⊆ V → [] ∈ V
theorem pi01BarInduction_def : Pi01BarInduction ↔ ∀ U V : Set (List ℕ), IsBaireMonotoneSet U →
    IsPi01Subset U → IsBaireBar U → IsBaireInductiveSet V → U ⊆ V → [] ∈ V := Iff.rfl
private def pi01ModulusRel (s : List ℕ → ℕ → Prop) (a : List ℕ) (n : ℕ) : Prop :=
  (∀ b, relImage s (bairePointAt a).carrier = relImage s (bairePointAt (a ++ b)).carrier) ∧
    n ∈ relImage s (bairePointAt a).carrier
private theorem relImage_eq_singleton_of_mem {s : List ℕ → ℕ → Prop}
    (hm : MapsIdealPoints formalBaire formalNat s) (α : ChoiceSequence) {n : ℕ}
    (hn : n ∈ relImage s α.carrier) : relImage s α.carrier = {n} := by
  obtain ⟨k, hk⟩ := (isIdealPoint_formalNat_iff _).mp ((mapsIdealPoints_def _ _ _).mp hm α)
  exact (Set.mem_singleton_iff.mp (hk ▸ hn) : n = k) ▸ hk
private theorem relImage_eq_or_ne {s : List ℕ → ℕ → Prop}
    (hm : MapsIdealPoints formalBaire formalNat s) (α β : ChoiceSequence) :
    relImage s α.carrier = relImage s β.carrier ∨ relImage s α.carrier ≠ relImage s β.carrier := by
  obtain ⟨k₁, hk₁⟩ := (isIdealPoint_formalNat_iff _).mp ((mapsIdealPoints_def _ _ _).mp hm α)
  obtain ⟨k₂, hk₂⟩ := (isIdealPoint_formalNat_iff _).mp ((mapsIdealPoints_def _ _ _).mp hm β)
  exact match decEq k₁ k₂ with
    | isTrue h => .inl (hk₁.trans (h ▸ hk₂.symm))
    | isFalse h => .inr fun heq ↦
        h (Set.mem_singleton_iff.mp ((hk₁.symm.trans heq |>.trans hk₂) ▸ Set.mem_singleton k₁))
/-- Every relation mapping ideal points of `formalBaire` to ideal points of `formalNat` agrees
on all choice sequences with a monotone single-valued relation whose domain is `Π⁰₁`. -/
theorem exists_monotone_singleValued_pi01_of_mapsIdealPoints (s : List ℕ → ℕ → Prop)
    (hm : MapsIdealPoints formalBaire formalNat s) :
    ∃ s' : List ℕ → ℕ → Prop, IsBaireMonotoneRel s' ∧ IsSingleValuedRel s' ∧
      IsPi01Subset (relDom s') ∧ MapsIdealPoints formalBaire formalNat s' ∧
      ∀ α : ChoiceSequence, relImage s α.carrier = relImage s' α.carrier := by
  refine ⟨pi01ModulusRel s, isBaireMonotoneRel_iff.mpr ?_, fun a _ _ h₁ h₂ ↦
    Set.mem_singleton_iff.mp ((relImage_eq_singleton_of_mem hm (bairePointAt a) h₂.2) ▸ h₁.2),
    ?_, ?_⟩
  · rintro _ b n ⟨c, rfl⟩ ⟨hstab, hn⟩
    exact ⟨fun d ↦ by rw [List.append_assoc, ← hstab (c ++ d), hstab c], hstab c ▸ hn⟩
  · refine ⟨{p | relImage s (bairePointAt p.1).carrier =
        relImage s (bairePointAt (p.1 ++ decodeListNat p.2)).carrier},
      fun p ↦ relImage_eq_or_ne hm (bairePointAt p.1) (bairePointAt (p.1 ++ decodeListNat p.2)),
      fun a ↦ mem_relDom_iff.trans ⟨fun ⟨_, hs'⟩ n ↦ hs'.1 (decodeListNat n), fun h ↦ ?_⟩⟩
    obtain ⟨k, hk⟩ :=
      (isIdealPoint_formalNat_iff _).mp ((mapsIdealPoints_def _ _ _).mp hm (bairePointAt a))
    exact ⟨k, fun b ↦ decodeListNat_encodeListNat b ▸ h (encodeListNat b),
      hk.symm ▸ Set.mem_singleton k⟩
  · have heq (α : ChoiceSequence) : relImage s α.carrier = relImage (pi01ModulusRel s) α.carrier :=
      Set.Subset.antisymm
        (fun m ⟨a₀, ha₀α, hsa₀⟩ ↦ ⟨a₀, ha₀α, fun b ↦
          (relImage_eq_singleton_of_mem hm (bairePointAt a₀)
            ⟨a₀, self_mem_bairePointAt a₀, hsa₀⟩).trans
            (relImage_eq_singleton_of_mem hm (bairePointAt (a₀ ++ b))
              ⟨a₀, mem_bairePointAt_of_prefix (List.prefix_append a₀ b), hsa₀⟩).symm,
          ⟨a₀, self_mem_bairePointAt a₀, hsa₀⟩⟩)
        fun n ⟨a, haα, hstab, hna⟩ ↦ by
          obtain ⟨m, b, hbα, hsbm⟩ := ((mapsIdealPoints_def _ _ _).mp hm α).nonempty
          have hmb : m ∈ relImage s (bairePointAt a).carrier :=
            (ChoiceSequence.prefix_or_prefix_of_mem haα hbα).elim
              (fun ⟨c, hbc⟩ ↦ hstab c ▸ hbc ▸ ⟨b, self_mem_bairePointAt b, hsbm⟩)
              fun hba ↦ ⟨b, mem_bairePointAt_of_prefix hba, hsbm⟩
          exact (Set.mem_singleton_iff.mp
            ((relImage_eq_singleton_of_mem hm (bairePointAt a) hmb) ▸ hna) : n = m) ▸ ⟨b, hbα, hsbm⟩
    exact ⟨(mapsIdealPoints_def _ _ _).mpr fun α ↦ heq α ▸ (mapsIdealPoints_def _ _ _).mp hm α, heq⟩
/-- Every continuous map `(g, s)` from `Ip(formalBaire)` to `Ip(formalNat)` admits a monotone
single-valued modulus `s'` with a `Π⁰₁` domain inducing the same operation `g`. -/
theorem exists_monotone_singleValued_pi01_of_isContinuousMap
    (g : ChoiceSequence → IdealPoint formalNat) (s : List ℕ → ℕ → Prop)
    (hg : IsContinuousMap formalBaire formalNat g s) :
    ∃ s' : List ℕ → ℕ → Prop, IsBaireMonotoneRel s' ∧ IsSingleValuedRel s' ∧
      IsPi01Subset (relDom s') ∧ IsContinuousMap formalBaire formalNat g s' :=
  let ⟨s', hmono, hsv, hpi, _, heq⟩ :=
    exists_monotone_singleValued_pi01_of_mapsIdealPoints s hg.mapsIdealPoints
  ⟨s', hmono, hsv, hpi, isContinuousMap_iff_carrier_eq.mpr
    fun α ↦ (isContinuousMap_iff_carrier_eq.mp hg α).trans (heq α)⟩
theorem Pi01BarInduction.cov_nil_of_idealPointCov (hbi : Pi01BarInduction) {U : Set (List ℕ)}
    (hmono : IsBaireMonotoneSet U) (hU : IsPi01Subset U)
    (hcov : (idealPointPositiveTopology formalBaire).cov [] U) : formalBaire.cov [] U :=
  (baireCov_iff_baireStepCov_baireDown [] U).mpr <| hbi U {a | BaireStepCov a (baireDown U)} hmono
    hU ((isBaireBar_iff_idealPointCov_nil U).mpr hcov) (isBaireInductiveSet_baireStepCov _)
    fun _ ha ↦ .mem (subset_baireDown U ha)
theorem Pi01BarInduction.cov_of_idealPointCov (hbi : Pi01BarInduction) (a : List ℕ)
    {U : Set (List ℕ)} (hmono : IsBaireMonotoneSet U) (hU : IsPi01Subset U)
    (hcov : (idealPointPositiveTopology formalBaire).cov a U) : formalBaire.cov a U :=
  (baireCov_iff_nil_cov_union_monotoneCompl a U).mpr <| hbi.cov_nil_of_idealPointCov
    (isBaireMonotoneSet_union hmono (isBaireMonotoneSet_baireMonotoneCompl a))
    (hU.union_decidable (isDecidableSubset_baireMonotoneCompl a))
    ((idealPointCov_formalBaire_iff_nil_cov_union_monotoneCompl a U).mp hcov)
theorem Pi01BarInduction.pi01PoPCBN (hbi : Pi01BarInduction) : Pi01PoPCBN :=
  fun _ hs hsv hdom hbar ↦ isFormalMap_formalBaire_formalNat_of_cov_nil_relDom hs hsv
    (hbi.cov_nil_of_idealPointCov (isBaireMonotoneSet_relDom hs) hdom
      ((isBaireBar_iff_idealPointCov_nil _).mp hbar))
theorem Pi01PoPCBN.pi01BarInduction (hpopc : Pi01PoPCBN) : Pi01BarInduction :=
  fun _ _ hmono hU hbar hind hUV ↦ nil_mem_of_monotone_bar_popc hmono hind hUV
    fun s hs hsv hdom ↦ hpopc s hs hsv (hdom ▸ hU) (hdom ▸ hbar)
theorem pi01BarInduction_iff_pi01PoPCBN : Pi01BarInduction ↔ Pi01PoPCBN :=
  ⟨Pi01BarInduction.pi01PoPCBN, Pi01PoPCBN.pi01BarInduction⟩
/-- Four-way equivalence among `Pi01BarInduction`, `Pi01PoPCBN`, and spatiality of `formalBaire`
for monotone `Π⁰₁` subsets at all nodes or at `[]`. -/
theorem pi01BarInduction_equivalences : (Pi01BarInduction ↔ Pi01PoPCBN) ∧
    (Pi01PoPCBN ↔ ∀ (a : List ℕ) (U : Set (List ℕ)), IsBaireMonotoneSet U → IsPi01Subset U →
      (idealPointPositiveTopology formalBaire).cov a U → formalBaire.cov a U) ∧
    ((∀ (a : List ℕ) (U : Set (List ℕ)), IsBaireMonotoneSet U → IsPi01Subset U →
      (idealPointPositiveTopology formalBaire).cov a U → formalBaire.cov a U) ↔
      ∀ U : Set (List ℕ), IsBaireMonotoneSet U → IsPi01Subset U →
        (idealPointPositiveTopology formalBaire).cov [] U → formalBaire.cov [] U) :=
  ⟨pi01BarInduction_iff_pi01PoPCBN,
   ⟨fun hpopc a _ hmono hU ↦ hpopc.pi01BarInduction.cov_of_idealPointCov a hmono hU,
    fun hcov s hs hsv hdom hbar ↦ isFormalMap_formalBaire_formalNat_of_cov_nil_relDom hs hsv
      (hcov [] (relDom s) (isBaireMonotoneSet_relDom hs) hdom
        ((isBaireBar_iff_idealPointCov_nil _).mp hbar))⟩,
   ⟨fun h U ↦ h [] U, fun h a U hmono hU haU ↦
      (baireCov_iff_nil_cov_union_monotoneCompl a U).mpr <|
        h _ (isBaireMonotoneSet_union hmono (isBaireMonotoneSet_baireMonotoneCompl a))
          (hU.union_decidable (isDecidableSubset_baireMonotoneCompl a))
          ((idealPointCov_formalBaire_iff_nil_cov_union_monotoneCompl a U).mp haU)⟩⟩
theorem MonotoneBarInduction.pi01BarInduction (hmbi : MonotoneBarInduction) : Pi01BarInduction :=
  fun U V hmono _ ↦ monotoneBarInduction_def.mp hmbi U V hmono
theorem Pi01BarInduction.decidableBarInduction (hpbi : Pi01BarInduction) : DecidableBarInduction :=
  decidableBarInduction_iff_monotone.mpr fun U V hmono hU ↦ hpbi U V hmono hU.isPi01Subset
theorem Pi01BarInduction.sigma01BarInduction (hpbi : Pi01BarInduction) : Sigma01BarInduction :=
  sigma01BarInduction_iff_decidableBarInduction.mpr hpbi.decidableBarInduction
private theorem isDecidableSubset_barLastRel {D : Set (List ℕ × ℕ)} (hD : IsDecidableSubset D) :
    IsDecidableSubset {a : List ℕ | ∀ (c : List ℕ) (x : ℕ), a = c ++ [x] → (c, x) ∈ D} := by
  intro a; induction a using List.reverseRecOn with
  | nil => exact .inl fun c x h ↦
      nomatch List.append_ne_nil_of_right_ne_nil c (List.cons_ne_nil x []) h.symm
  | append_singleton c₀ x₀ _ =>
    exact (hD (c₀, x₀)).imp (fun hcx _ _ h ↦ let ⟨hc, hx⟩ := append_singleton_inj h; hc ▸ hx ▸ hcx)
      fun hncx ha ↦ hncx (ha c₀ x₀ rfl)
private theorem mem_barInter_iff_forall_append {U : Set (List ℕ)} {D : Set (List ℕ × ℕ)}
    (hmono : IsBaireMonotoneSet U) (hUD : ∀ a : List ℕ, a ∈ U ↔ ∀ n : ℕ, (a, n) ∈ D) (a : List ℕ) :
    let barD : Set (List ℕ) := {a | ∀ (c : List ℕ) (x : ℕ), a = c ++ [x] → (c, x) ∈ D}
    a ∈ U ∩ barD ↔ ∀ b : List ℕ, a ++ b ∈ barD := by
  intro barD; refine ⟨fun ⟨haU, haD⟩ b ↦ ?_,
    fun h ↦ ⟨(hUD a).mpr fun n ↦ h [n] a n rfl, List.append_nil a ▸ h []⟩⟩
  induction b using List.reverseRecOn with
  | nil => simpa using haD
  | append_singleton b' y _ =>
    intro c x hEq
    obtain ⟨rfl, rfl⟩ := append_singleton_inj ((List.append_assoc a b' [y]).trans hEq)
    exact (hUD (a ++ b')).mp (isBaireMonotoneSet_iff.mp hmono (List.prefix_append a b') haU) y
/-- `Π⁰₁` monotone bar induction holds if and only if every continuous map from `Ip(formalBaire)`
to `Ip(formalNat)` is induced on ideal points by some formal map `formalBaire → formalNat`. -/
theorem pi01BarInduction_iff_induced_by_formalMap : Pi01BarInduction ↔
    ∀ s : List ℕ → ℕ → Prop, MapsIdealPoints formalBaire formalNat s →
      ∃ s' : List ℕ → ℕ → Prop, IsFormalMap formalBaire formalNat s' ∧
        ∀ α : ChoiceSequence, relImage s α.carrier = relImage s' α.carrier := by
  refine ⟨fun hpbi s hm ↦ ?_, fun hind_fm U V hmono ⟨D, hD, hUD⟩ hbar hind hUV ↦ ?_⟩
  · obtain ⟨s', hs'mono, hs'sv, hs'pi, hm', heq⟩ :=
      exists_monotone_singleValued_pi01_of_mapsIdealPoints s hm
    obtain ⟨_, hbar'⟩ := (isSingleValuedRel_and_isBaireBar_iff_isFormalMap hs'mono).mpr
      ((equiContOp_iff formalBaire formalNat s').2.mp hm')
    exact ⟨s', hpbi.pi01PoPCBN s' hs'mono hs'sv hs'pi hbar', heq⟩
  · let barD : Set (List ℕ) := {a | ∀ (c : List ℕ) (x : ℕ), a = c ++ [x] → (c, x) ∈ D}
    let barU : Set (List ℕ) := U ∩ barD
    have hbarD_dec : IsDecidableSubset barD := isDecidableSubset_barLastRel hD
    have hbarU_iff (a : List ℕ) : a ∈ barU ↔ ∀ b : List ℕ, a ++ b ∈ barD :=
      mem_barInter_iff_forall_append hmono hUD a
    have hbarU_mono : IsBaireMonotoneSet barU := isBaireMonotoneSet_iff.mpr <| by
      rintro _ b ⟨c, rfl⟩ hb; exact (hbarU_iff _).mpr fun d ↦
        List.append_assoc b c d ▸ (hbarU_iff b).mp hb (c ++ d)
    have hbarU_bar : IsBaireBar barU := isBaireBar_iff.mpr fun α ↦ by
      obtain ⟨(a : List ℕ), haα, haU⟩ := isBaireBar_iff.mp hbar α
      obtain ⟨x, haxα⟩ := ChoiceSequence.exists_append_singleton_mem haα
      exact ⟨a ++ [x], haxα, isBaireMonotoneSet_iff.mp hmono (List.prefix_append a [x]) haU,
        fun _ _ hEq ↦ let ⟨hc, hx⟩ := append_singleton_inj hEq; hc ▸ hx ▸ (hUD a).mp haU x⟩
    have htake_ge {a b : List ℕ} (ha : a ∈ barU) (hab : a <+: b) {m : ℕ} (hm : a.length ≤ m) :
        b.take m ∈ barD := by
      obtain ⟨t, rfl⟩ := hab; rw [List.take_append, List.take_of_length_le hm]
      exact (hbarU_iff a).mp ha (t.take (m - a.length))
    let s : List ℕ → ℕ → Prop := fun a n ↦ a ∈ barU ∧
      ((n < a.length ∧ a.take n ∉ barD ∧ ∀ m < a.length, n < m → a.take m ∈ barD) ∨
        ((∀ m < a.length, a.take m ∈ barD) ∧ n = 1))
    have hs_mono : IsBaireMonotoneRel s :=
      isBaireMonotoneRel_iff.mpr fun b a n hab ⟨haU, hcase⟩ ↦ by
        have hlt_eq {m : ℕ} (hm : m < a.length) : b.take m = a.take m := by
          obtain ⟨t, rfl⟩ := hab; exact List.take_append_of_le_length (Nat.le_of_lt hm)
        exact ⟨isBaireMonotoneSet_iff.mp hbarU_mono hab haU, hcase.imp
          (fun ⟨hnlt, hnd, hmax⟩ ↦ ⟨Nat.lt_of_lt_of_le hnlt hab.length_le, hlt_eq hnlt ▸ hnd,
            fun m _ hnm ↦ (Nat.lt_or_ge m a.length).elim
              (fun hma ↦ hlt_eq hma ▸ hmax m hma hnm) (htake_ge haU hab)⟩)
          fun ⟨hall, hn1⟩ ↦ ⟨fun m _ ↦ (Nat.lt_or_ge m a.length).elim
            (fun hma ↦ hlt_eq hma ▸ hall m hma) (htake_ge haU hab), hn1⟩⟩
    have hs_sv : IsSingleValuedRel s := by
      rintro a n₁ n₂ ⟨_, ⟨hn₁, hnd₁, hmax₁⟩ | ⟨hall₁, rfl⟩⟩ ⟨_, ⟨hn₂, hnd₂, hmax₂⟩ | ⟨hall₂, rfl⟩⟩
      · exact (Nat.lt_trichotomy n₁ n₂).elim (fun h ↦ absurd (hmax₁ n₂ hn₂ h) hnd₂)
          fun h ↦ h.elim id fun h' ↦ absurd (hmax₂ n₁ hn₁ h') hnd₁
      · exact absurd (hall₂ n₁ hn₁) hnd₁
      · exact absurd (hall₁ n₂ hn₂) hnd₂
      · rfl
    have hs_dom : relDom s = barU := Set.Subset.antisymm
      (fun _ h ↦ let ⟨_, hs'⟩ := mem_relDom_iff.mp h; hs'.1) fun a haU ↦ mem_relDom_iff.mpr <|
        match exists_max_lt_not_or_forall_lt (fun m ↦ hbarD_dec (a.take m)) a.length with
        | .inl ⟨n, hn, hnn, hmax⟩ => ⟨n, haU, .inl ⟨hn, hnn, hmax⟩⟩
        | .inr hall => ⟨1, haU, .inr ⟨hall, rfl⟩⟩
    obtain ⟨s', hs'_fm, hs'_eq⟩ := hind_fm s ((equiContOp_iff formalBaire formalNat s).2.mpr
      ((isSingleValuedRel_and_isBaireBar_iff_isFormalMap hs_mono).mp ⟨hs_sv, hs_dom ▸ hbarU_bar⟩))
    let s'' : List ℕ → ℕ → Prop := fun a n ↦ n < a.length ∧ ∃ b : List ℕ, b <+: a ∧ s' b n
    have heq_fm : FormalMapEquiv formalBaire formalNat s'' s' :=
      (formalMapEquiv_def formalBaire formalNat s'' s').mpr fun (a : List ℕ) (n : ℕ) ↦
        ⟨fun ha ↦ formalBaire.trans ha fun (_ : List ℕ) ⟨w, hw, _, b, hbc, hs'bw⟩ ↦
            BaireCov.le hbc (.mem ⟨w, hw, hs'bw⟩),
         fun ha ↦ formalBaire.trans ha fun (b : List ℕ) ⟨w, hw, hs'bw⟩ ↦
            formalBaire.trans (baireCov_append_length b (n + 1)) fun (_ : List ℕ) ⟨t, htlen, hcb⟩ ↦
              .mem ⟨n, rfl, hcb ▸ List.length_append ▸ htlen ▸
                Nat.lt_add_left b.length (Nat.lt_succ_self n),
                b, ⟨t, hcb.symm⟩, Set.mem_singleton_iff.mp hw ▸ hs'bw⟩⟩
    have hs''_dom : relDom s'' ⊆ barU := fun a ha ↦ by
      obtain ⟨n, hnlt, b₀, hb₀a, hs'b₀⟩ := mem_relDom_iff.mp ha
      refine (hbarU_iff a).mpr fun c ↦ (hbarD_dec (a ++ c)).elim id fun hnot ↦ False.elim ?_
      let α : ChoiceSequence := bairePointAt (a ++ c)
      obtain ⟨d, hdα, hdU, hd_case⟩ : n ∈ relImage s α.carrier :=
        (hs'_eq α).trans (relImage_eq_of_formalMapEquiv heq_fm α).symm ▸
          ⟨a, mem_bairePointAt_of_prefix (List.prefix_append a c), hnlt, b₀, hb₀a, hs'b₀⟩
      have hac_d : a ++ c <+: d :=
        (ChoiceSequence.prefix_or_prefix_of_mem (self_mem_bairePointAt (a ++ c)) hdα).elim id
          fun ⟨r, hr⟩ ↦ False.elim (hnot (hr ▸ (hbarU_iff d).mp hdU r))
      have hac_lt : (a ++ c).length < d.length := Nat.lt_of_le_of_ne hac_d.length_le
        fun hlen ↦ hnot (eq_of_prefix_length_eq hac_d hlen ▸ hdU.2)
      have htake_ac : d.take (a ++ c).length = a ++ c := by
        obtain ⟨_, rfl⟩ := hac_d; exact List.take_left
      rcases hd_case with ⟨_, _, hmax⟩ | ⟨hall, _⟩
      · exact Nat.not_lt_of_ge ((Nat.le_add_right a.length c.length).trans (List.length_append ▸
          Nat.not_lt.mp fun hlt ↦ hnot (htake_ac ▸ hmax (a ++ c).length hac_lt hlt))) hnlt
      · exact hnot (htake_ac ▸ hall (a ++ c).length hac_lt)
    have hcovU : formalBaire.cov [] U := formalBaire.mono
      (fun _ h ↦ (hs''_dom (relDom_def s'' ▸ h)).1)
      (formalBaire.trans (hs'_fm.fm1 ([] : List ℕ) trivial)
        (formalMapEquiv_subsetEquiv heq_fm Set.univ).2)
    exact mem_of_baireStepCov_of_inductive hind (baireDown_eq_self_of_monotone hmono ▸
      (baireCov_iff_baireStepCov_baireDown [] U).mp hcovU) hUV
/-- Continuous-map formulation of the equivalence between `Pi01BarInduction` and formal-map
representability of continuous maps from `Ip(formalBaire)` to `Ip(formalNat)`. -/
theorem pi01BarInduction_iff_isContinuousMap_induced_by_formalMap : Pi01BarInduction ↔
    ∀ (g : ChoiceSequence → IdealPoint formalNat) (s : List ℕ → ℕ → Prop),
      IsContinuousMap formalBaire formalNat g s → ∃ (s' : List ℕ → ℕ → Prop)
        (hs' : IsFormalMap formalBaire formalNat s'), g = hs'.mapsIdealPoints.mapPoint :=
  pi01BarInduction_iff_induced_by_formalMap.trans
    ⟨fun h _ s hg ↦ let ⟨s', hs', heq⟩ := h s hg.mapsIdealPoints
      ⟨s', hs', funext fun α ↦ IdealPoint.ext <| (isContinuousMap_iff_carrier_eq.mp hg α).trans
        ((heq α).trans (hs'.mapsIdealPoints.mapPoint_carrier α).symm)⟩,
     fun h s hm ↦ let ⟨s', hs', heq⟩ := h hm.mapPoint s hm.isContinuousMap
      ⟨s', hs', fun α ↦ (hm.mapPoint_carrier α).symm.trans <|
        (congrArg IdealPoint.carrier (congrFun heq α)).trans
          (hs'.mapsIdealPoints.mapPoint_carrier α)⟩⟩
end Papers.arxiv_1802_04512
