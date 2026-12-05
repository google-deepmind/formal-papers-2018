module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jochen Burghardt,
"Simple Laws about Nonprominent Properties of Binary Relations",
arXiv:1806.05036 (v2), https://arxiv.org/abs/1806.05036v2. Original paper
copyright (c) 2018 Jochen Burghardt, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1806_05036.Defs

import Papers.arxiv_1806_05036.Coreflexive

/-!
# Six-Element Counterexamples and Five-Element Laws for Semi-Order and Semi-Connex Relations

This module formalizes the six-element counterexamples and sharp five-element universal laws of
Section 5 (Laws 259, 260, 261, 267, 269, 270, 272, 273, and 274) of Jochen Burghardt,
*Simple Laws about Nonprominent Properties of Binary Relations* (`arXiv:1806.05036v2`), on
`SetRel X X`:

- **Anti-symmetric serial relations with `IsSemiOrd1` (Laws 259, 260, 261, 267)**: Five-point
  disjunctive laws under left and/or right seriality and `Fin 6` sharpness witnesses.
- **Semi-connex relations (Laws 269 and 270)**: Five-point laws under `IsSemiOrd1` or
  `SetRel.IsIrrefl` with `IsDense`, paired with `Fin 6` sharpness witnesses.
- **Relations with `IsSemiOrd1` and `IsSemiOrd2` (Laws 272, 273, 274)**: Five-point
  seriality, quasi-transitivity, and transitivity laws, paired with `Fin 6` sharpness witnesses.

## Main declarations

- Laws 259 & 260: `exm259Fin6Rel`, `exm259Fin6Rel_def`,
  `mem_exm259Fin6Rel_iff`, `exm259Fin6Rel_props`, `exm260Fin6Rel`,
  `exm260Fin6Rel_def`, `mem_exm260Fin6Rel_iff`, `exm260Fin6Rel_props`,
  `law259_of_enatCard_le_five`, `law260_of_enatCard_le_five`.
- Law 261: `exm261Fin6Rel`, `exm261Fin6Rel_def`, `mem_exm261Fin6Rel_iff`,
  `exm261Fin6Rel_props`, `law261_of_enatCard_le_five`.
- Law 267: `exm267Fin6Rel`, `exm267Fin6Rel_def`, `mem_exm267Fin6Rel_iff`,
  `exm267Fin6Rel_props`, `law267_of_enatCard_le_five`.
- Law 269: `exm269Fin6Rel`, `exm269Fin6Rel_def`, `mem_exm269Fin6Rel_iff`,
  `exm269Fin6Rel_props`, `law269_of_enatCard_le_five`.
- Law 270: `exm270Fin6Rel`, `exm270Fin6Rel_def`, `mem_exm270Fin6Rel_iff`,
  `exm270Fin6Rel_props`, `law270_of_enatCard_le_five`.
- Laws 272 & 273: `exm272Fin6Rel`, `exm272Fin6Rel_def`,
  `mem_exm272Fin6Rel_iff`, `exm272Fin6Rel_props`, `exm273Fin6Rel`,
  `exm273Fin6Rel_def`, `mem_exm273Fin6Rel_iff`, `exm273Fin6Rel_props`,
  `law272_of_enatCard_le_five`, `law273_of_enatCard_le_five`.
- Law 274: `exm274Fin6Rel`, `exm274Fin6Rel_def`, `mem_exm274Fin6Rel_iff`,
  `exm274Fin6Rel_props`, `law274_of_enatCard_le_five`.

## Source correspondence

- Section 5 (`\label{Examples}`):
  - `\label{exm 259}`, `\label{Counter-example 259}` (`\QRef{259}`, `\QRef{260}`):
    `exm259Fin6Rel`, `exm259Fin6Rel_def`, `mem_exm259Fin6Rel_iff`,
    `exm259Fin6Rel_props`, `exm260Fin6Rel`, `exm260Fin6Rel_def`,
    `mem_exm260Fin6Rel_iff`, `exm260Fin6Rel_props`,
    `law259_of_enatCard_le_five`, `law260_of_enatCard_le_five`.
  - `\label{exm 261}`, `\label{Counter-example 261}` (`\QRef{261}`): `exm261Fin6Rel`,
    `exm261Fin6Rel_def`, `mem_exm261Fin6Rel_iff`, `exm261Fin6Rel_props`,
    `law261_of_enatCard_le_five`.
  - `\label{exm 267}`, `\label{Counter-example 267}` (`\QRef{267}`): `exm267Fin6Rel`,
    `exm267Fin6Rel_def`, `mem_exm267Fin6Rel_iff`, `exm267Fin6Rel_props`,
    `law267_of_enatCard_le_five`.
  - `\label{exm 269}`, `\label{Counter-example 269}` (`\QRef{269}`): `exm269Fin6Rel`,
    `exm269Fin6Rel_def`, `mem_exm269Fin6Rel_iff`, `exm269Fin6Rel_props`,
    `law269_of_enatCard_le_five`.
  - `\label{exm 270}`, `\label{Counter-example for Exm. exm 270}` (`\QRef{270}`):
    `exm270Fin6Rel`, `exm270Fin6Rel_def`, `mem_exm270Fin6Rel_iff`,
    `exm270Fin6Rel_props`, `law270_of_enatCard_le_five`.
  - `\label{exm 272}`, `\label{Counter-example 272}` (`\QRef{272}`, `\QRef{273}`):
    `exm272Fin6Rel`, `exm272Fin6Rel_def`, `mem_exm272Fin6Rel_iff`,
    `exm272Fin6Rel_props`, `exm273Fin6Rel`, `exm273Fin6Rel_def`,
    `mem_exm273Fin6Rel_iff`, `exm273Fin6Rel_props`,
    `law272_of_enatCard_le_five`, `law273_of_enatCard_le_five`.
  - `\label{exm 274}`, `\label{Counter-example 274}` (`\QRef{274}`): `exm274Fin6Rel`,
    `exm274Fin6Rel_def`, `mem_exm274Fin6Rel_iff`, `exm274Fin6Rel_props`,
    `law274_of_enatCard_le_five`.
-/

@[expose] public section

namespace Papers.arxiv_1806_05036

open SetRel

section StructuralHelpers

private def vec6 {X : Type*} (a b c d e f : X) (i : Fin 6) : X :=
  match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

private lemma injective_vec6 {X : Type*} {a b c d e f : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) (hbc : b ≠ c)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) : Function.Injective (vec6 a b c d e f) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›

private lemma mem_five_of_enatCard_le_five {X : Type*} (hcard : ENat.card X ≤ 5) {a b c d e : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) (x : X) :
    a = x ∨ b = x ∨ c = x ∨ d = x ∨ e = x := by
  classical
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hax, hbx, hcx, hdx, hex⟩
  exact not_enatCard_le_of_injective
    (injective_vec6 hab hac had hae hax hbc hbd hbe hbx hcd hce hcx hde hdx hex) hcard

private lemma fin6_cases (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  rcases x with ⟨i, hi⟩
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma pivot_of_not_refl {X : Type*} {R : SetRel X X} (hs1 : IsSemiOrd1 R) {v x z : X}
    (hvv : (v, v) ∉ R) (hxv : (x, v) ∈ R) (hvz : (v, z) ∈ R) : (x, z) ∈ R :=
  isSemiOrd1_iff.mp hs1 hxv hvv hvv hvz

private lemma mem_diag_of_not_trans {X : Type*} {R : SetRel X X} (hs1 : IsSemiOrd1 R) {x y z : X}
    (hxy : (x, y) ∈ R) (hyz : (y, z) ∈ R) (hxz : (x, z) ∉ R) : (y, y) ∈ R :=
  by_contra fun hyy ↦ hxz (pivot_of_not_refl hs1 hyy hxy hyz)

private lemma step_of_loop_right {X : Type*} {R : SetRel X X} (hs1 : IsSemiOrd1 R) {q u a : X}
    (hqq : (q, q) ∈ R) (huu : (u, u) ∉ R) (hau : (a, u) ∈ R) (haq : (a, q) ∉ R) : (q, u) ∈ R := by
  have huq : (u, q) ∉ R := fun huq ↦ haq (pivot_of_not_refl hs1 huu hau huq)
  exact by_contra fun hqu ↦ haq (isSemiOrd1_iff.mp hs1 hau huq hqu hqq)

private lemma comp_of_loop_of_isSemiOrd2 {X : Type*} {R : SetRel X X} (hs2 : IsSemiOrd2 R)
    {q : X} (hqq : (q, q) ∈ R) (w : X) : (w, q) ∈ R ∨ (q, w) ∈ R := by
  rcases isSemiOrd2_iff.mp hs2 (w := w) hqq hqq with h | h | h | h | h | h <;>
    first | exact .inl h | exact .inr h

private lemma exists_mem_incomp_of_not_isIncompTrans {X : Type*} {R : SetRel X X}
    (hnit : ¬ IsIncompTrans R) :
    ∃ x a z : X, (x, z) ∈ R ∧ Incomp R x a ∧ Incomp R a z := by
  classical
  rw [isIncompTrans_iff_incomp] at hnit; push Not at hnit
  obtain ⟨x, a, z, hxa, haz, hnot⟩ := hnit
  rw [incomp_iff, not_and_or, not_not, not_not] at hnot
  exact hnot.elim (fun hxz ↦ ⟨x, a, z, hxz, hxa, haz⟩)
    (fun hzx ↦ ⟨z, a, x, hzx, haz.symm, hxa.symm⟩)

private lemma exists_irrefl_incomp_of_not_isIncompTrans {X : Type*} {R : SetRel X X}
    (hs1 : IsSemiOrd1 R) (hs2 : IsSemiOrd2 R) (hnit : ¬ IsIncompTrans R) :
    ∃ x a z : X, (x, z) ∈ R ∧ (z, x) ∉ R ∧ Incomp R x a ∧ Incomp R a z ∧
      (x, x) ∉ R ∧ (a, a) ∉ R ∧ (z, z) ∉ R ∧ x ≠ z ∧ a ≠ x ∧ a ≠ z := by
  obtain ⟨x, a, z, hxz, hxa, haz⟩ := exists_mem_incomp_of_not_isIncompTrans hnit
  have hxx_not : (x, x) ∉ R := fun hxx ↦ (comp_of_loop_of_isSemiOrd2 hs2 hxx a).elim hxa.2 hxa.1
  have haa_not : (a, a) ∉ R := fun haa ↦ (comp_of_loop_of_isSemiOrd2 hs2 haa x).elim hxa.1 hxa.2
  have hzz_not : (z, z) ∉ R := fun hzz ↦ (comp_of_loop_of_isSemiOrd2 hs2 hzz a).elim haz.1 haz.2
  exact ⟨x, a, z, hxz, fun hzx ↦ hxx_not (pivot_of_not_refl hs1 hzz_not hxz hzx), hxa, haz,
    hxx_not, haa_not, hzz_not, fun h ↦ hxx_not (h ▸ hxz), fun h ↦ haz.1 (h ▸ hxz),
    fun h ↦ hxa.1 (h ▸ hxz)⟩

private lemma isIncompTrans_of_partition5 {X : Type*} {R : SetRel X X} {p q r d e : X}
    (hX : ∀ t : X, p = t ∨ q = t ∨ r = t ∨ d = t ∨ e = t) (hpe_ne : p ≠ e) (hre_ne : r ≠ e)
    (hpp_not : (p, p) ∉ R) (hrr_not : (r, r) ∉ R) (hnpr : (p, r) ∉ R) (hrp : (r, p) ∉ R)
    (hpq : (p, q) ∈ R) (hqq : (q, q) ∈ R) (hqr : (q, r) ∈ R) (hdp : (d, p) ∈ R) (hdq : (d, q) ∈ R)
    (hdr : (d, r) ∈ R) (hdd : (d, d) ∈ R) (hde : (d, e) ∈ R) (hep : (e, p) ∈ R ∨ (p, e) ∈ R)
    (heq : (e, q) ∈ R ∨ (q, e) ∈ R) (her : (e, r) ∈ R ∨ (r, e) ∈ R) : IsIncompTrans R := by
  have hcl : ∀ {s t : X}, Incomp R s t →
      (e = s ∧ e = t) ∨ ((p = s ∨ r = s) ∧ (p = t ∨ r = t)) := fun {s t} ⟨hst, hts⟩ ↦ by
    rcases hX s with rfl | rfl | rfl | rfl | rfl
    · rcases hX t with rfl | rfl | rfl | rfl | rfl
      exacts [.inr ⟨.inl rfl, .inl rfl⟩, absurd hpq hst, .inr ⟨.inl rfl, .inr rfl⟩,
        absurd hdp hts, hep.elim (fun h ↦ absurd h hts) (fun h ↦ absurd h hst)]
    · rcases hX t with rfl | rfl | rfl | rfl | rfl
      exacts [absurd hpq hts, absurd hqq hst, absurd hqr hst, absurd hdq hts,
        heq.elim (fun h ↦ absurd h hts) (fun h ↦ absurd h hst)]
    · rcases hX t with rfl | rfl | rfl | rfl | rfl
      exacts [.inr ⟨.inr rfl, .inl rfl⟩, absurd hqr hts, .inr ⟨.inr rfl, .inr rfl⟩,
        absurd hdr hts, her.elim (fun h ↦ absurd h hts) (fun h ↦ absurd h hst)]
    · rcases hX t with rfl | rfl | rfl | rfl | rfl
      exacts [absurd hdp hst, absurd hdq hst, absurd hdr hst, absurd hdd hst, absurd hde hst]
    · rcases hX t with rfl | rfl | rfl | rfl | rfl
      exacts [hep.elim (fun h ↦ absurd h hst) (fun h ↦ absurd h hts),
        heq.elim (fun h ↦ absurd h hst) (fun h ↦ absurd h hts),
        her.elim (fun h ↦ absurd h hst) (fun h ↦ absurd h hts), absurd hde hts, .inl ⟨rfl, rfl⟩]
  refine isIncompTrans_iff_incomp.mpr fun s t w h₁ h₂ ↦ ?_
  rcases hcl h₁ with ⟨rfl, rfl⟩ | ⟨hs, ht⟩
  · exact h₂
  · rcases hcl h₂ with ⟨rfl, rfl⟩ | ⟨-, hw⟩
    · exact ht.elim (fun h ↦ absurd h hpe_ne) (fun h ↦ absurd h hre_ne)
    · rcases hs with rfl | rfl <;> rcases hw with rfl | rfl
      exacts [⟨hpp_not, hpp_not⟩, ⟨hnpr, hrp⟩, ⟨hrp, hnpr⟩, ⟨hrr_not, hrr_not⟩]

private lemma isDense_of_two_loops_and_mid {X : Type*} {R : SetRel X X} {x a z u v m : X}
    (hX : ∀ t : X, x = t ∨ a = t ∨ z = t ∨ u = t ∨ v = t) (hxx_not : (x, x) ∉ R)
    (haa_not : (a, a) ∉ R) (hzz_not : (z, z) ∉ R) (hzx_not : (z, x) ∉ R) (hxa : Incomp R x a)
    (haz : Incomp R a z) (huu : (u, u) ∈ R) (hvv : (v, v) ∈ R) (hxm : (x, m) ∈ R)
    (hmz : (m, z) ∈ R) : IsDense R := by
  rw [isDense_iff_exists]; intro s t hst
  rcases hX s with rfl | rfl | rfl | rfl | rfl
  · rcases hX t with rfl | rfl | rfl | rfl | rfl
    exacts [absurd hst hxx_not, absurd hst hxa.1, ⟨m, hxm, hmz⟩, ⟨u, hst, huu⟩, ⟨v, hst, hvv⟩]
  · rcases hX t with rfl | rfl | rfl | rfl | rfl
    exacts [absurd hst hxa.2, absurd hst haa_not, absurd hst haz.1, ⟨u, hst, huu⟩, ⟨v, hst, hvv⟩]
  · rcases hX t with rfl | rfl | rfl | rfl | rfl
    exacts [absurd hst hzx_not, absurd hst haz.2, absurd hst hzz_not, ⟨u, hst, huu⟩, ⟨v, hst, hvv⟩]
  · exact ⟨u, huu, hst⟩
  · exact ⟨v, hvv, hst⟩

private lemma isTrans_of_source_sink_incomp5 {X : Type*} {R : SetRel X X} {x a z d f : X}
    (hX : ∀ t : X, x = t ∨ a = t ∨ z = t ∨ d = t ∨ f = t) (haa_not : (a, a) ∉ R)
    (hxz : (x, z) ∈ R) (hzx_not : (z, x) ∉ R) (hxa : Incomp R x a) (haz : Incomp R a z)
    (hdx : (d, x) ∈ R) (hda : (d, a) ∈ R) (hdz : (d, z) ∈ R) (hdd : (d, d) ∈ R)
    (hdf : (d, f) ∈ R) (hxf : (x, f) ∈ R) (haf : (a, f) ∈ R) (hzf : (z, f) ∈ R)
    (hxd_not : (x, d) ∉ R) (had_not : (a, d) ∉ R) (hzd_not : (z, d) ∉ R) (hfd_not : (f, d) ∉ R)
    (hfx_not : (f, x) ∉ R) (hfa_not : (f, a) ∉ R) (hfz_not : (f, z) ∉ R) : R.IsTrans := by
  have hf_sink : ∀ {u : X}, (f, u) ∈ R → f = u := fun {u} hfu ↦ by
    rcases hX u with rfl | rfl | rfl | rfl | rfl
    exacts [absurd hfu hfx_not, absurd hfu hfa_not, absurd hfu hfz_not, absurd hfu hfd_not, rfl]
  rw [isTrans_iff]; intro p q r hpq hqr
  rcases hX p with rfl | rfl | rfl | rfl | rfl
  · rcases hX q with rfl | rfl | rfl | rfl | rfl
    · exact hqr
    · exact absurd hpq hxa.1
    · rcases hX r with rfl | rfl | rfl | rfl | rfl
      exacts [absurd hqr hzx_not, absurd hqr haz.2, hxz, absurd hqr hzd_not, hxf]
    · exact absurd hpq hxd_not
    · exact hf_sink hqr ▸ hxf
  · rcases hX q with rfl | rfl | rfl | rfl | rfl
    exacts [absurd hpq hxa.2, absurd hpq haa_not, absurd hpq haz.1, absurd hpq had_not,
      hf_sink hqr ▸ haf]
  · rcases hX q with rfl | rfl | rfl | rfl | rfl
    exacts [absurd hpq hzx_not, absurd hpq haz.2, hqr, absurd hpq hzd_not, hf_sink hqr ▸ hzf]
  · rcases hX r with rfl | rfl | rfl | rfl | rfl
    exacts [hdx, hda, hdz, hdd, hdf]
  · exact hf_sink hpq ▸ hqr

end StructuralHelpers

section AntiSymmSemiOrd1Serial

/-- Explicit `6`-element binary relation on `Fin 6` (`a = 0..f = 5`):
`{(2, 5), (3, 1), (3, 2), (3, 5), (5, 1), (5, 5)} ∪ {(4, j) | j : Fin 6}`. -/
def exm259Fin6Rel : SetRel (Fin 6) (Fin 6) :=
  {p | (p.1 = 2 ∧ p.2 = 5) ∨ (p.1 = 3 ∧ (p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 5)) ∨ p.1 = 4 ∨
    (p.1 = 5 ∧ (p.2 = 1 ∨ p.2 = 5))}

/-- Definitional expansion of `exm259Fin6Rel`. -/
lemma exm259Fin6Rel_def : exm259Fin6Rel = {p : Fin 6 × Fin 6 |
    (p.1 = 2 ∧ p.2 = 5) ∨ (p.1 = 3 ∧ (p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 5)) ∨ p.1 = 4 ∨
      (p.1 = 5 ∧ (p.2 = 1 ∨ p.2 = 5))} := rfl

/-- Pointwise membership characterization of `exm259Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm259Fin6Rel_iff {x y : Fin 6} :
    (x, y) ∈ exm259Fin6Rel ↔ (x = 2 ∧ y = 5) ∨ (x = 3 ∧ (y = 1 ∨ y = 2 ∨ y = 5)) ∨ x = 4 ∨
      (x = 5 ∧ (y = 1 ∨ y = 5)) := Iff.rfl

/-- `exm259Fin6Rel` satisfies `IsSemiOrd1`, `IsAntisymm`, and `IsLeftSerial`, while failing
`IsTrans`, `IsIncompTrans`, and `IsDense`. -/
theorem exm259Fin6Rel_props :
    IsSemiOrd1 exm259Fin6Rel ∧ IsAntisymm exm259Fin6Rel ∧ IsLeftSerial exm259Fin6Rel ∧
      ¬ exm259Fin6Rel.IsTrans ∧ ¬ IsIncompTrans exm259Fin6Rel ∧ ¬ IsDense exm259Fin6Rel := by
  refine ⟨?_, ?_, isLeftSerial_iff.mpr fun y ↦ ⟨4, by simp⟩, ?_, ?_, ?_⟩
  · rw [isSemiOrd1_iff]; intro w x y z hwx hxy hyx hyz
    rcases mem_exm259Fin6Rel_iff.mp hyz with ⟨rfl, rfl⟩ | ⟨rfl, hz⟩ | rfl | ⟨rfl, hz⟩
    · rcases mem_exm259Fin6Rel_iff.mp hwx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | rfl | ⟨rfl, -⟩ <;> simp
    · rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by rcases fin6_cases w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hwx ⊢,
        absurd (by simp) hyx, absurd (by simp) hyx,
        by rcases fin6_cases w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hwx ⊢,
        absurd (by simp) hxy, absurd (by simp) hyx]
    · exact absurd (by simp : ((4 : Fin 6), x) ∈ exm259Fin6Rel) hyx
    · rcases mem_exm259Fin6Rel_iff.mp hwx with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | rfl | ⟨rfl, -⟩
      exacts [absurd (by simp) hyx, by rcases hz with rfl | rfl <;> simp, by simp,
        by rcases hz with rfl | rfl <;> simp]
  · rw [isAntisymm_iff_eq]; intro x y hxy hyx
    rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hxy hyx ⊢
  · rw [isTrans_iff]; intro h
    have h21 := h (x := 2) (y := 5) (z := 1) (by simp) (by simp); simp at h21
  · rw [isIncompTrans_iff]; intro h
    exact (h (x := 5) (y := 0) (z := 1) (by simp) (by simp) (by simp) (by simp)).1 (by simp)
  · rw [isDense_iff_exists]; intro h
    obtain ⟨m, h3m, hm2⟩ := h (x := 3) (z := 2) (by simp)
    rcases fin6_cases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h3m hm2

/-- Relational converse of `exm259Fin6Rel` on `Fin 6`, witnessing the right-serial dual
counterexample. -/
def exm260Fin6Rel : SetRel (Fin 6) (Fin 6) := exm259Fin6Rel.inv

/-- Definitional expansion of `exm260Fin6Rel` as `exm259Fin6Rel.inv`. -/
lemma exm260Fin6Rel_def : exm260Fin6Rel = exm259Fin6Rel.inv := rfl

/-- Pointwise membership characterization of `exm260Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm260Fin6Rel_iff {x y : Fin 6} :
    (x, y) ∈ exm260Fin6Rel ↔ (y = 2 ∧ x = 5) ∨ (y = 3 ∧ (x = 1 ∨ x = 2 ∨ x = 5)) ∨ y = 4 ∨
      (y = 5 ∧ (x = 1 ∨ x = 5)) := Iff.rfl

/-- `exm260Fin6Rel` satisfies `IsSemiOrd1`, `IsAntisymm`, and `IsSerial`, while failing
`IsTrans`, `IsIncompTrans`, and `IsDense`. -/
theorem exm260Fin6Rel_props :
    IsSemiOrd1 exm260Fin6Rel ∧ IsAntisymm exm260Fin6Rel ∧ exm260Fin6Rel.IsSerial ∧
      ¬ exm260Fin6Rel.IsTrans ∧ ¬ IsIncompTrans exm260Fin6Rel ∧ ¬ IsDense exm260Fin6Rel := by
  simpa only [exm260Fin6Rel_def, isSemiOrd1_inv, isAntisymm_inv, isSerial_inv,
    isTrans_inv, isIncompTrans_inv, isDense_inv] using exm259Fin6Rel_props

private lemma isIncompTrans_and_not_isSerial_of_cycle3 {X : Type*} {R : SetRel X X}
    (hcard : ENat.card X ≤ 5) (hs1 : IsSemiOrd1 R) (has : IsAntisymm R) (hls : IsLeftSerial R)
    {p q r u v : X} (hpq : (p, q) ∈ R) (hqr : (q, r) ∈ R) (hrp : (r, p) ∈ R)
    (hnpr : (p, r) ∉ R) (hqp_not : (q, p) ∉ R) (hrq_not : (r, q) ∉ R)
    (hpq_ne : p ≠ q) (hqr_ne : q ≠ r) (hpr_ne : p ≠ r) (hqq : (q, q) ∈ R)
    (huv : (u, v) ∈ R) (huu_not : (u, u) ∉ R) (hvv_not : (v, v) ∉ R)
    (huv_ne : u ≠ v) (hvu_not : (v, u) ∉ R) : IsIncompTrans R ∧ ¬ R.IsSerial := by
  have asym := isAntisymm_iff.mp has
  have hrr : (r, r) ∈ R := mem_diag_of_not_trans hs1 hqr hrp hqp_not
  have hpp : (p, p) ∈ R := mem_diag_of_not_trans hs1 hrp hpq hrq_not
  have hX := mem_five_of_enatCard_le_five hcard hpq_ne hpr_ne
    (fun h : p = u ↦ huu_not (h ▸ hpp)) (fun h : p = v ↦ hvv_not (h ▸ hpp)) hqr_ne
    (fun h : q = u ↦ huu_not (h ▸ hqq)) (fun h : q = v ↦ hvv_not (h ▸ hqq))
    (fun h : r = u ↦ huu_not (h ▸ hrr)) (fun h : r = v ↦ hvv_not (h ▸ hrr)) huv_ne
  obtain ⟨w, hwu⟩ := isLeftSerial_iff.mp hls u
  have hw_cycle : p = w ∨ q = w ∨ r = w := by
    rcases hX w with rfl | rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl), absurd hwu huu_not, absurd hwu hvu_not]
  obtain ⟨hpu, hqu, hru⟩ : (p, u) ∈ R ∧ (q, u) ∈ R ∧ (r, u) ∈ R := by
    rcases hw_cycle with rfl | rfl | rfl
    · have hru := step_of_loop_right hs1 hrr huu_not hwu hnpr
      exact ⟨hwu, step_of_loop_right hs1 hqq huu_not hru hrq_not, hru⟩
    · have hpu := step_of_loop_right hs1 hpp huu_not hwu hqp_not
      exact ⟨hpu, hwu, step_of_loop_right hs1 hrr huu_not hpu hnpr⟩
    · have hqu := step_of_loop_right hs1 hqq huu_not hwu hrq_not
      exact ⟨step_of_loop_right hs1 hpp huu_not hqu hqp_not, hqu, hwu⟩
  obtain ⟨hpv, hqv, hrv⟩ : (p, v) ∈ R ∧ (q, v) ∈ R ∧ (r, v) ∈ R :=
    ⟨pivot_of_not_refl hs1 huu_not hpu huv, pivot_of_not_refl hs1 huu_not hqu huv,
      pivot_of_not_refl hs1 huu_not hru huv⟩
  have hincomp_eq : ∀ {s t : X}, Incomp R s t → s = t := fun {s t} ⟨hst, hts⟩ ↦ by
    rcases hX s with rfl | rfl | rfl | rfl | rfl <;>
      rcases hX t with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd ‹_› hst | exact absurd ‹_› hts
  refine ⟨isIncompTrans_iff_incomp.mpr fun _ _ _ h₁ h₂ ↦ hincomp_eq h₁ ▸ h₂, ?_⟩
  rw [isSerial_iff]; intro hrs; obtain ⟨t, hvt⟩ := hrs v
  rcases hX t with rfl | rfl | rfl | rfl | rfl
  exacts [asym hpv (fun h ↦ hvv_not (h ▸ hpp)) hvt, asym hqv (fun h ↦ hvv_not (h ▸ hqq)) hvt,
    asym hrv (fun h ↦ hvv_not (h ▸ hrr)) hvt, hvu_not hvt, hvv_not hvt]

private lemma isIncompTrans_and_not_isSerial_of_not_isTrans_of_not_isDense
    {X : Type*} {R : SetRel X X} (hcard : ENat.card X ≤ 5)
    (hs1 : IsSemiOrd1 R) (has : IsAntisymm R) (hls : IsLeftSerial R)
    (hntr : ¬ R.IsTrans) (hnd : ¬ IsDense R) : IsIncompTrans R ∧ ¬ R.IsSerial := by
  classical
  have s1 := isSemiOrd1_iff.mp hs1
  have asym := isAntisymm_iff.mp has
  rw [isTrans_iff] at hntr; push Not at hntr; obtain ⟨p, q, r, hpq, hqr, hnpr⟩ := hntr
  have hqq : (q, q) ∈ R := mem_diag_of_not_trans hs1 hpq hqr hnpr
  have hpq_ne : p ≠ q := fun h ↦ hnpr (h ▸ hqr)
  have hqr_ne : q ≠ r := fun h ↦ hnpr (h ▸ hpq)
  have hqp_not : (q, p) ∉ R := asym hpq hpq_ne
  have hrq_not : (r, q) ∉ R := asym hqr hqr_ne
  have hpr_ne : p ≠ r := fun h ↦ hqp_not (h ▸ hqr)
  rw [isDense_iff_exists] at hnd; push Not at hnd; obtain ⟨u, v, huv, hmid⟩ := hnd
  have huu_not : (u, u) ∉ R := fun huu ↦ hmid u huu huv
  have hvv_not : (v, v) ∉ R := fun hvv ↦ hmid v huv hvv
  have huv_ne : u ≠ v := fun h ↦ huu_not (h ▸ huv)
  have hvu_not : (v, u) ∉ R := asym huv huv_ne
  by_cases hrp : (r, p) ∈ R
  · exact isIncompTrans_and_not_isSerial_of_cycle3 hcard hs1 has hls hpq hqr hrp hnpr
      hqp_not hrq_not hpq_ne hqr_ne hpr_ne hqq huv huu_not hvv_not huv_ne hvu_not
  · have hpp_not : (p, p) ∉ R := fun hpp ↦ hqp_not (s1 hqr hrp hnpr hpp)
    have hrr_not : (r, r) ∉ R := fun hrr ↦ hrq_not (s1 hrr hrp hnpr hpq)
    obtain ⟨e, hep⟩ := isLeftSerial_iff.mp hls p
    have hep_ne : e ≠ p := fun h ↦ hpp_not (h ▸ hep)
    have heq_ne : e ≠ q := fun h ↦ hqp_not (h ▸ hep)
    have her_ne : e ≠ r := fun h ↦ hrp (h ▸ hep)
    have heq_mem : (e, q) ∈ R := pivot_of_not_refl hs1 hpp_not hep hpq
    have hpe_not : (p, e) ∉ R := asym hep hep_ne
    have hqe_not : (q, e) ∉ R := asym heq_mem heq_ne
    have hre_not : (r, e) ∉ R := fun hre ↦ hqe_not (pivot_of_not_refl hs1 hrr_not hqr hre)
    have her_mem : (e, r) ∈ R := by_contra fun hner ↦ hqp_not (s1 hqr hre_not hner hep)
    by_cases hee : (e, e) ∈ R
    · have hnot_in4 : ¬ ((p = u ∨ q = u ∨ r = u ∨ e = u) ∧ (p = v ∨ q = v ∨ r = v ∨ e = v)) := by
        rintro ⟨hu4, hv4⟩
        rcases hu4 with rfl | rfl | rfl | rfl <;> rcases hv4 with rfl | rfl | rfl | rfl
        exacts [huu_not huv, hmid q huv hqq, hnpr huv, hpe_not huv, hqp_not huv, huu_not huv,
          hmid q hqq huv, hqe_not huv, hrp huv, hrq_not huv, huu_not huv, hre_not huv,
          hmid e hee huv, hmid e hee huv, hmid e hee huv, huu_not huv]
      obtain ⟨a, ha_uv, hap_ne, haq_ne, har_ne, hae_ne⟩ :
          ∃ a : X, (a = u ∨ a = v) ∧ a ≠ p ∧ a ≠ q ∧ a ≠ r ∧ a ≠ e := by
        by_cases hu4 : p = u ∨ q = u ∨ r = u ∨ e = u
        · have hv4 : ¬ (p = v ∨ q = v ∨ r = v ∨ e = v) := fun hv4 ↦ hnot_in4 ⟨hu4, hv4⟩
          push Not at hv4
          exact ⟨v, .inr rfl, hv4.1.symm, hv4.2.1.symm, hv4.2.2.1.symm, hv4.2.2.2.symm⟩
        · push Not at hu4
          exact ⟨u, .inl rfl, hu4.1.symm, hu4.2.1.symm, hu4.2.2.1.symm, hu4.2.2.2.symm⟩
      have haa_not : (a, a) ∉ R := by rcases ha_uv with rfl | rfl <;> assumption
      have hX := mem_five_of_enatCard_le_five hcard hpq_ne hpr_ne hep_ne.symm hap_ne.symm
        hqr_ne heq_ne.symm haq_ne.symm her_ne.symm har_ne.symm hae_ne.symm
      have h3 : ∀ {t : X}, (t, t) ∉ R → p = t ∨ r = t ∨ a = t := fun {t} htt ↦ by
        rcases hX t with rfl | rfl | rfl | rfl | rfl
        exacts [.inl rfl, absurd hqq htt, .inr (.inl rfl), absurd hee htt, .inr (.inr rfl)]
      have huv_cases : (a = u ∧ p = v) ∨ (r = u ∧ a = v) := by
        rcases h3 huu_not with rfl | rfl | rfl <;> rcases h3 hvv_not with rfl | rfl | rfl
        exacts [absurd huv huu_not, absurd huv hnpr,
          absurd (s1 hqr hrp hnpr huv) fun hqa ↦ hmid q hpq hqa, absurd huv hrp,
          absurd huv huu_not, .inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩,
          absurd (s1 huv hrp hnpr hpq) fun haq ↦ hmid q haq hqr, absurd huv huu_not]
      rcases huv_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have haq_mem : (a, q) ∈ R := pivot_of_not_refl hs1 hpp_not huv hpq
        have hqa_not : (q, a) ∉ R := asym haq_mem haq_ne
        have hra_not : (r, a) ∉ R := fun hra ↦ hqa_not (pivot_of_not_refl hs1 hrr_not hqr hra)
        have har_mem : (a, r) ∈ R := by_contra fun hnar ↦ hqp_not (s1 hqr hra_not hnar huv)
        obtain ⟨w, hwa⟩ := isLeftSerial_iff.mp hls a
        have hea_mem : (e, a) ∈ R := by
          rcases hX w with rfl | rfl | rfl | rfl | rfl
          exacts [absurd hwa hvu_not, absurd hwa hqa_not, absurd hwa hra_not, hwa,
            absurd hwa haa_not]
        refine ⟨isIncompTrans_of_partition5 hX hap_ne.symm har_ne.symm hpp_not hrr_not hnpr hrp
          hpq hqq hqr hep heq_mem her_mem hee hea_mem (.inl huv) (.inl haq_mem) (.inl har_mem), ?_⟩
        rw [isSerial_iff]; intro hrs; obtain ⟨t, hrt⟩ := hrs r
        rcases hX t with rfl | rfl | rfl | rfl | rfl <;> exact absurd hrt ‹_›
      · have hqa_mem : (q, a) ∈ R := pivot_of_not_refl hs1 hrr_not hqr huv
        have hea_mem : (e, a) ∈ R := pivot_of_not_refl hs1 hrr_not her_mem huv
        have haq_not : (a, q) ∉ R := asym hqa_mem haq_ne.symm
        have hap_not : (a, p) ∉ R := fun hap ↦ haq_not (pivot_of_not_refl hs1 hpp_not hap hpq)
        have hpa_mem : (p, a) ∈ R := by_contra fun hnpa ↦ hrq_not (s1 huv hap_not hnpa hpq)
        refine ⟨isIncompTrans_of_partition5 hX hap_ne.symm har_ne.symm hpp_not hrr_not hnpr hrp
          hpq hqq hqr hep heq_mem her_mem hee hea_mem (.inr hpa_mem) (.inr hqa_mem) (.inr huv), ?_⟩
        rw [isSerial_iff]; intro hrs; obtain ⟨t, hat⟩ := hrs a
        rcases hX t with rfl | rfl | rfl | rfl | rfl
        exacts [hap_not hat, haq_not hat, hvu_not hat, asym hea_mem hae_ne.symm hat, haa_not hat]
    · obtain ⟨d, hde⟩ := isLeftSerial_iff.mp hls e
      have hde_ne : d ≠ e := fun h ↦ hee (h ▸ hde)
      have hdp_ne : d ≠ p := fun h ↦ hpe_not (h ▸ hde)
      have hdq_ne : d ≠ q := fun h ↦ hqe_not (h ▸ hde)
      have hdr_ne : d ≠ r := fun h ↦ hre_not (h ▸ hde)
      have hX := mem_five_of_enatCard_le_five hcard hpq_ne hpr_ne hdp_ne.symm hep_ne.symm
        hqr_ne hdq_ne.symm heq_ne.symm hdr_ne.symm her_ne.symm hde_ne
      have hdp_mem : (d, p) ∈ R := pivot_of_not_refl hs1 hee hde hep
      have hdq_mem : (d, q) ∈ R := pivot_of_not_refl hs1 hee hde heq_mem
      have hdr_mem : (d, r) ∈ R := pivot_of_not_refl hs1 hee hde her_mem
      obtain ⟨d', hd'd⟩ := isLeftSerial_iff.mp hls d
      have hdd : (d, d) ∈ R := by
        rcases hX d' with rfl | rfl | rfl | rfl | rfl
        exacts [absurd hd'd (asym hdp_mem hdp_ne), absurd hd'd (asym hdq_mem hdq_ne),
          absurd hd'd (asym hdr_mem hdr_ne), hd'd, absurd hd'd (asym hde hde_ne)]
      refine ⟨isIncompTrans_of_partition5 hX hep_ne.symm her_ne.symm hpp_not hrr_not hnpr hrp
        hpq hqq hqr hdp_mem hdq_mem hdr_mem hdd hde (.inl hep) (.inl heq_mem) (.inl her_mem), ?_⟩
      rw [isSerial_iff]; intro hrs; obtain ⟨t, hrt⟩ := hrs r
      rcases hX t with rfl | rfl | rfl | rfl | rfl
      exacts [hrp hrt, hrq_not hrt, hrr_not hrt, asym hdr_mem hdr_ne hrt, hre_not hrt]

/-- On any carrier `X` with `ENat.card X ≤ 5`, every anti-symmetric, left-serial binary relation
satisfying the first semi-order property is transitive, incomparability-transitive, or dense. -/
theorem law259_of_enatCard_le_five {X : Type*} {R : SetRel X X}
    (hcard : ENat.card X ≤ 5) (hs1 : IsSemiOrd1 R) (has : IsAntisymm R) (hls : IsLeftSerial R) :
    R.IsTrans ∨ IsIncompTrans R ∨ IsDense R := by
  classical
  by_contra hnot; rcases not_or.mp hnot with ⟨hntr, hnot⟩; rcases not_or.mp hnot with ⟨hnit, hnd⟩
  exact hnit (isIncompTrans_and_not_isSerial_of_not_isTrans_of_not_isDense
    hcard hs1 has hls hntr hnd).1

/-- On any carrier `X` with `ENat.card X ≤ 5`, every anti-symmetric, right-serial binary relation
satisfying the first semi-order property is transitive, incomparability-transitive, or dense. -/
theorem law260_of_enatCard_le_five {X : Type*} {R : SetRel X X}
    (hcard : ENat.card X ≤ 5) (hs1 : IsSemiOrd1 R) (has : IsAntisymm R) (hrs : R.IsSerial) :
    R.IsTrans ∨ IsIncompTrans R ∨ IsDense R := by
  have hinv := law259_of_enatCard_le_five (R := R.inv) hcard
    (isSemiOrd1_inv.mpr hs1) (isAntisymm_inv.mpr has) (isLeftSerial_inv.mpr hrs)
  simpa only [isTrans_inv, isIncompTrans_inv, isDense_inv] using hinv

/-- Explicit `6`-element binary relation on `Fin 6` (`a = 0..f = 5`):
`{(2, 4), (4, 1), (4, 4)} ∪ {(3, j) | j : Fin 6} ∪ {(i, 5) | i : Fin 6}`. -/
def exm261Fin6Rel : SetRel (Fin 6) (Fin 6) :=
  {p | (p.1 = 2 ∧ p.2 = 4) ∨ p.1 = 3 ∨ (p.1 = 4 ∧ (p.2 = 1 ∨ p.2 = 4)) ∨ p.2 = 5}

/-- Definitional expansion of `exm261Fin6Rel`. -/
lemma exm261Fin6Rel_def : exm261Fin6Rel =
    {p : Fin 6 × Fin 6 | (p.1 = 2 ∧ p.2 = 4) ∨ p.1 = 3 ∨
      (p.1 = 4 ∧ (p.2 = 1 ∨ p.2 = 4)) ∨ p.2 = 5} := rfl

/-- Pointwise membership characterization of `exm261Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm261Fin6Rel_iff {x y : Fin 6} :
    (x, y) ∈ exm261Fin6Rel ↔
      (x = 2 ∧ y = 4) ∨ x = 3 ∨ (x = 4 ∧ (y = 1 ∨ y = 4)) ∨ y = 5 := Iff.rfl

/-- `exm261Fin6Rel` satisfies `IsSemiOrd1`, `IsAntisymm`, `IsLeftSerial`, and `IsSerial`,
while failing `IsTrans` and `IsIncompTrans`. -/
theorem exm261Fin6Rel_props :
    IsSemiOrd1 exm261Fin6Rel ∧ IsAntisymm exm261Fin6Rel ∧
      IsLeftSerial exm261Fin6Rel ∧ exm261Fin6Rel.IsSerial ∧
      ¬ exm261Fin6Rel.IsTrans ∧ ¬ IsIncompTrans exm261Fin6Rel := by
  refine ⟨?_, ?_, isLeftSerial_iff.mpr fun y ↦ ⟨3, by simp⟩,
    isSerial_iff.mpr fun x ↦ ⟨5, by simp⟩, ?_, ?_⟩
  · rw [isSemiOrd1_iff]; intro w x y z hwx hxy hyx hyz
    rcases mem_exm261Fin6Rel_iff.mp hyz with ⟨rfl, rfl⟩ | rfl | ⟨rfl, hz⟩ | rfl
    · rcases mem_exm261Fin6Rel_iff.mp hwx with ⟨rfl, rfl⟩ | rfl | ⟨rfl, rfl | rfl⟩ | rfl
      exacts [absurd (by simp) hyx, by simp, by simp, absurd (by simp) hyx, absurd (by simp) hyx]
    · exact absurd (by simp : ((3 : Fin 6), x) ∈ exm261Fin6Rel) hyx
    · rcases mem_exm261Fin6Rel_iff.mp hwx with ⟨rfl, rfl⟩ | rfl | ⟨rfl, rfl | rfl⟩ | rfl
      exacts [absurd (by simp) hyx, by simp, absurd (by simp) hyx, absurd (by simp) hyx,
        absurd (by simp) hyx]
    · simp
  · rw [isAntisymm_iff_eq]; intro x y hxy hyx
    rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hxy hyx ⊢
  · rw [isTrans_iff]; intro h
    have h21 := h (x := 2) (y := 4) (z := 1) (by simp) (by simp); simp at h21
  · rw [isIncompTrans_iff]; intro h
    exact (h (x := 2) (y := 0) (z := 4) (by simp) (by simp) (by simp) (by simp)).1 (by simp)

private lemma not_non_trans_at_pred_of_refl_incomp {X : Type*} {R : SetRel X X}
    (hcard : ENat.card X ≤ 5) (hs1 : IsSemiOrd1 R) (has : IsAntisymm R) (hls : IsLeftSerial R)
    {x a d f p r : X} (hxx : (x, x) ∈ R) (hxa : Incomp R x a) (haa_not : (a, a) ∉ R)
    (hda : (d, a) ∈ R) (haf : (a, f) ∈ R) (hdx : (d, x) ∈ R) (hdf : (d, f) ∈ R)
    (had_ne : a ≠ d) (haf_ne : a ≠ f) (hax_ne : a ≠ x) (hdf_ne : d ≠ f) (hdx_ne : d ≠ x)
    (hfx_ne : f ≠ x) (hpd : (p, d) ∈ R) (hdr : (d, r) ∈ R) (hnpr : (p, r) ∉ R) : False := by
  have s1 := isSemiOrd1_iff.mp hs1
  have asym := isAntisymm_iff.mp has
  have hpd_ne : p ≠ d := fun h ↦ hnpr (h ▸ hdr)
  have hdr_ne : d ≠ r := fun h ↦ hnpr (h ▸ hpd)
  have hdp_not : (d, p) ∉ R := asym hpd hpd_ne
  have hX := mem_five_of_enatCard_le_five hcard had_ne haf_ne hax_ne
    (fun h : a = p ↦ hdp_not (h ▸ hda)) hdf_ne hdx_ne hpd_ne.symm hfx_ne
    (fun h : f = p ↦ hdp_not (h ▸ hdf)) (fun h : x = p ↦ hdp_not (h ▸ hdx))
  obtain ⟨u, hup⟩ := isLeftSerial_iff.mp hls p
  have hpp : (p, p) ∈ R := by
    rcases hX u with rfl | rfl | rfl | rfl | rfl
    exacts [absurd (pivot_of_not_refl hs1 haa_not hda hup) hdp_not, absurd hup hdp_not,
      mem_diag_of_not_trans hs1 hup hpd (asym hdf hdf_ne),
      absurd (s1 hda hxa.2 hxa.1 hup) hdp_not, hup]
  have hpa_mem : (p, a) ∈ R := step_of_loop_right hs1 hpp haa_not hda hdp_not
  rcases hX r with rfl | rfl | rfl | rfl | rfl
  exacts [hnpr hpa_mem, hdr_ne rfl, hnpr (pivot_of_not_refl hs1 haa_not hpa_mem haf),
    hnpr (s1 hpa_mem hxa.2 hxa.1 hxx), hnpr hpp]

/-- On any carrier `X` with `ENat.card X ≤ 5`, every anti-symmetric, left-serial, right-serial
binary relation satisfying the first semi-order property is transitive or
incomparability-transitive. -/
theorem law261_of_enatCard_le_five {X : Type*} {R : SetRel X X}
    (hcard : ENat.card X ≤ 5) (hs1 : IsSemiOrd1 R) (has : IsAntisymm R)
    (hls : IsLeftSerial R) (hrs : R.IsSerial) : R.IsTrans ∨ IsIncompTrans R := by
  classical
  by_contra hnot; rcases not_or.mp hnot with ⟨hntr, hnit⟩
  have s1 := isSemiOrd1_iff.mp hs1
  have asym := isAntisymm_iff.mp has
  obtain ⟨x, a, z, hxz, hxa, haz⟩ := exists_mem_incomp_of_not_isIncompTrans hnit
  have haa_not : (a, a) ∉ R := fun haa ↦ hxa.1 (s1 hxz haz.2 haz.1 haa)
  obtain ⟨d, hda⟩ := isLeftSerial_iff.mp hls a
  obtain ⟨f, haf⟩ := isSerial_iff.mp hrs a
  have had_ne : a ≠ d := fun h ↦ haa_not (h ▸ hda)
  have haf_ne : a ≠ f := fun h ↦ haa_not (h ▸ haf)
  have hax_ne : a ≠ x := fun h ↦ haz.1 (h ▸ hxz)
  have hdf_ne : d ≠ f := fun h ↦ asym hda had_ne.symm (h ▸ haf)
  have hdx_ne : d ≠ x := fun h ↦ hxa.1 (h ▸ hda)
  have hfx_ne : f ≠ x := fun h ↦ hxa.2 (h ▸ haf)
  have hdz : (d, z) ∈ R := s1 hda hxa.2 hxa.1 hxz
  have hxf : (x, f) ∈ R := s1 hxz haz.2 haz.1 haf
  have hdf : (d, f) ∈ R := pivot_of_not_refl hs1 haa_not hda haf
  have hzd_not : (z, d) ∉ R := asym hdz (fun h ↦ haz.2 (h ▸ hda))
  have hfx_not : (f, x) ∉ R := asym hxf hfx_ne.symm
  by_cases hxz_ne : x = z
  · subst hxz_ne
    rw [isTrans_iff] at hntr; push Not at hntr; obtain ⟨p, q, r, hpq, hqr, hnpr⟩ := hntr
    have hqq : (q, q) ∈ R := mem_diag_of_not_trans hs1 hpq hqr hnpr
    have hpq_ne : p ≠ q := fun h ↦ hnpr (h ▸ hqr)
    have hqr_ne : q ≠ r := fun h ↦ hnpr (h ▸ hpq)
    have hqp_not : (q, p) ∉ R := asym hpq hpq_ne
    have hrq_not : (r, q) ∉ R := asym hqr hqr_ne
    have hpr_ne : p ≠ r := fun h ↦ hqp_not (h ▸ hqr)
    have hqa_ne : q ≠ a := fun h ↦ haa_not (h ▸ hqq)
    have hqx_ne : q ≠ x := fun h ↦ by
      subst h
      have hpf : (p, f) ∈ R := s1 hpq hxa.1 hxa.2 haf
      have hdr : (d, r) ∈ R := s1 hda hxa.2 hxa.1 hqr
      exact not_enatCard_le_of_injective
        (injective_vec6 had_ne haf_ne hax_ne (fun h ↦ hxa.2 (h ▸ hpq)) (fun h ↦ hxa.1 (h ▸ hqr))
          hdf_ne hdx_ne (fun h ↦ hnpr (h ▸ hdr)) (fun h ↦ hzd_not (h ▸ hqr))
          hfx_ne (fun h ↦ hfx_not (h ▸ hpq)) (fun h ↦ hnpr (h ▸ hpf))
          hpq_ne.symm hqr_ne hpr_ne) hcard
    have hqd_ne : q ≠ d := fun h ↦
      not_non_trans_at_pred_of_refl_incomp hcard hs1 has hls hxz hxa haa_not
        hda haf hdz hdf had_ne haf_ne hax_ne hdf_ne hdx_ne hfx_ne (h ▸ hpq) (h ▸ hqr) hnpr
    have hqf_ne : q ≠ f := fun h ↦
      not_non_trans_at_pred_of_refl_incomp (R := R.inv) hcard
        (isSemiOrd1_inv.mpr hs1) (isAntisymm_inv.mpr has) (isLeftSerial_inv.mpr hrs)
        hxz (incomp_inv.mpr hxa) haa_not haf hda hxf hdf haf_ne had_ne hax_ne hdf_ne.symm
        hfx_ne hdx_ne (h ▸ hqr) (h ▸ hpq) hnpr
    have hX := mem_five_of_enatCard_le_five hcard had_ne haf_ne hax_ne hqa_ne.symm
      hdf_ne hdx_ne hqd_ne.symm hfx_ne hqf_ne.symm hqx_ne.symm
    by_cases hqa_mem : (q, a) ∈ R
    · have hp_eq_d : d = p := by
        rcases hX p with rfl | rfl | rfl | rfl | rfl
        exacts [absurd hpq (asym hqa_mem hqa_ne), rfl,
          absurd hpq (asym (pivot_of_not_refl hs1 haa_not hqa_mem haf) hqf_ne),
          absurd hpq (asym (s1 hqa_mem hxa.2 hxa.1 hxz) hqx_ne), absurd rfl hpq_ne]
      subst hp_eq_d
      rcases hX r with rfl | rfl | rfl | rfl | rfl
      exacts [hnpr hda, hqp_not hqr, hnpr hdf, hnpr hdz, hqr_ne rfl]
    · by_cases haq_mem : (a, q) ∈ R
      · have hr_eq_f : f = r := by
          rcases hX r with rfl | rfl | rfl | rfl | rfl
          exacts [absurd hqr hqa_mem,
            absurd hqr (asym (pivot_of_not_refl hs1 haa_not hda haq_mem) hqd_ne.symm), rfl,
            absurd hqr (asym (s1 hxz hxa.1 hxa.2 haq_mem) hqx_ne.symm), absurd rfl hqr_ne.symm]
        subst hr_eq_f
        rcases hX p with rfl | rfl | rfl | rfl | rfl
        exacts [hnpr haf, hnpr hdf, hrq_not hpq, hnpr hxf, hpq_ne rfl]
      · have hdr : (d, r) ∈ R := s1 hda haq_mem hqa_mem hqr
        have hpf : (p, f) ∈ R := s1 hpq hqa_mem haq_mem haf
        have hp_eq_x : x = p := by
          rcases hX p with rfl | rfl | rfl | rfl | rfl
          exacts [absurd hpq haq_mem, absurd hdr hnpr,
            absurd hpq (asym (s1 hqq hqa_mem haq_mem haf) hqf_ne), rfl, absurd rfl hpq_ne]
        have hr_eq_x : x = r := by
          rcases hX r with rfl | rfl | rfl | rfl | rfl
          exacts [absurd hqr hqa_mem, absurd hqr (asym (s1 hda haq_mem hqa_mem hqq) hqd_ne.symm),
            absurd hpf hnpr, rfl, absurd rfl hqr_ne.symm]
        exact hpr_ne (hp_eq_x.symm.trans hr_eq_x)
  · have hzx_not : (z, x) ∉ R := asym hxz hxz_ne
    have hX := mem_five_of_enatCard_le_five hcard hax_ne.symm hxz_ne hdx_ne.symm hfx_ne.symm
      (fun h ↦ hxa.1 (h ▸ hxz)) had_ne haf_ne (fun h ↦ haz.2 (h.symm ▸ hda))
      (fun h ↦ haz.1 (h.symm ▸ haf)) hdf_ne
    obtain ⟨w, hzw⟩ := isSerial_iff.mp hrs z
    have hzf : (z, f) ∈ R := by
      rcases hX w with rfl | rfl | rfl | rfl | rfl
      exacts [absurd hzw hzx_not, absurd hzw haz.2, s1 hzw haz.2 haz.1 haf, absurd hzw hzd_not,
        hzw]
    obtain ⟨u, hux⟩ := isLeftSerial_iff.mp hls x
    have hdx : (d, x) ∈ R := by
      rcases hX u with rfl | rfl | rfl | rfl | rfl
      exacts [s1 hda hxa.2 hxa.1 hux, absurd hux hxa.2, absurd hux hzx_not, hux,
        absurd hux hfx_not]
    have hxd_not : (x, d) ∉ R := asym hdx hdx_ne
    obtain ⟨u', hu'd⟩ := isLeftSerial_iff.mp hls d
    have hdd : (d, d) ∈ R := by
      rcases hX u' with rfl | rfl | rfl | rfl | rfl
      exacts [absurd hu'd hxd_not, absurd hu'd (asym hda had_ne.symm), absurd hu'd hzd_not, hu'd,
        absurd hu'd (asym hdf hdf_ne)]
    exact hntr (isTrans_of_source_sink_incomp5 hX haa_not hxz hzx_not hxa haz hdx hda hdz hdd hdf
      hxf haf hzf hxd_not (asym hda had_ne.symm) hzd_not (asym hdf hdf_ne) hfx_not
      (asym haf haf_ne) (asym hzf (fun h ↦ haz.1 (h.symm ▸ haf))))

/-- Explicit `6`-element binary relation on `Fin 6` (`a = 0..f = 5`):
`{(1, 4), (2, 0), (2, 1), (2, 4), (4, 0), (4, 4)} ∪ {(3, j) | j : Fin 6} ∪ {(i, 5) | i : Fin 6}`.
-/
def exm267Fin6Rel : SetRel (Fin 6) (Fin 6) :=
  {p | (p.1 = 1 ∧ p.2 = 4) ∨ (p.1 = 2 ∧ (p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 4)) ∨ p.1 = 3 ∨
    (p.1 = 4 ∧ (p.2 = 0 ∨ p.2 = 4)) ∨ p.2 = 5}

/-- Definitional expansion of `exm267Fin6Rel`. -/
lemma exm267Fin6Rel_def : exm267Fin6Rel = {p : Fin 6 × Fin 6 |
    (p.1 = 1 ∧ p.2 = 4) ∨ (p.1 = 2 ∧ (p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 4)) ∨ p.1 = 3 ∨
      (p.1 = 4 ∧ (p.2 = 0 ∨ p.2 = 4)) ∨ p.2 = 5} := rfl

/-- Pointwise membership characterization of `exm267Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm267Fin6Rel_iff {x y : Fin 6} :
    (x, y) ∈ exm267Fin6Rel ↔ (x = 1 ∧ y = 4) ∨ (x = 2 ∧ (y = 0 ∨ y = 1 ∨ y = 4)) ∨ x = 3 ∨
      (x = 4 ∧ (y = 0 ∨ y = 4)) ∨ y = 5 := Iff.rfl

/-- `exm267Fin6Rel` satisfies `IsSemiOrd1`, `IsAntisymm`, `IsLeftSerial`, and `IsSerial`,
while failing `IsTrans` and `IsDense`. -/
theorem exm267Fin6Rel_props :
    IsSemiOrd1 exm267Fin6Rel ∧ IsAntisymm exm267Fin6Rel ∧
      IsLeftSerial exm267Fin6Rel ∧ exm267Fin6Rel.IsSerial ∧
      ¬ exm267Fin6Rel.IsTrans ∧ ¬ IsDense exm267Fin6Rel := by
  refine ⟨?_, ?_, isLeftSerial_iff.mpr fun y ↦ ⟨3, by simp⟩,
    isSerial_iff.mpr fun x ↦ ⟨5, by simp⟩, ?_, ?_⟩
  · rw [isSemiOrd1_iff]; intro w x y z hwx hxy hyx hyz
    have comp4 : ∀ u : Fin 6, (u, 4) ∈ exm267Fin6Rel ∨ (4, u) ∈ exm267Fin6Rel := fun u ↦ by
      rcases fin6_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rcases mem_exm267Fin6Rel_iff.mp hyz with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | rfl | ⟨rfl, -⟩ | rfl
    · rcases mem_exm267Fin6Rel_iff.mp hwx with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | rfl | ⟨rfl, -⟩ | rfl
      exacts [absurd (by simp) hyx, by simp, by simp, by simp, absurd (by simp) hyx]
    · rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [absurd (by simp) hyx, absurd (by simp) hyx,
        by rcases fin6_cases w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hwx ⊢,
        absurd (by simp) hxy, absurd (by simp) hyx, absurd (by simp) hyx]
    · exact absurd (by simp : ((3 : Fin 6), x) ∈ exm267Fin6Rel) hyx
    · exact (comp4 x).elim (fun h ↦ absurd h hxy) (fun h ↦ absurd h hyx)
    · simp
  · rw [isAntisymm_iff_eq]; intro x y hxy hyx
    rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hxy hyx ⊢
  · rw [isTrans_iff]; intro h
    have h10 := h (x := 1) (y := 4) (z := 0) (by simp) (by simp); simp at h10
  · rw [isDense_iff_exists]; intro h
    obtain ⟨m, h2m, hm1⟩ := h (x := 2) (z := 1) (by simp)
    rcases fin6_cases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h2m hm1

/-- On any carrier `X` with `ENat.card X ≤ 5`, every anti-symmetric, left-serial, right-serial
binary relation satisfying the first semi-order property is transitive or dense. -/
theorem law267_of_enatCard_le_five {X : Type*} {R : SetRel X X}
    (hcard : ENat.card X ≤ 5) (hs1 : IsSemiOrd1 R) (has : IsAntisymm R)
    (hls : IsLeftSerial R) (hrs : R.IsSerial) : R.IsTrans ∨ IsDense R := by
  classical
  by_contra hnot; rcases not_or.mp hnot with ⟨hntr, hnd⟩
  exact (isIncompTrans_and_not_isSerial_of_not_isTrans_of_not_isDense
    hcard hs1 has hls hntr hnd).2 hrs

end AntiSymmSemiOrd1Serial

section SemiConnexThresholds

/-- Explicit `6`-element binary relation on `Fin 6` (`a = 0..f = 5`):
`{(1,0), (2,0), (2,1), (2,5), (3,0), (3,1), (3,2), (3,4), (3,5), (4,0), (4,1), (4,2), (4,4),
  (4,5), (5,0), (5,1), (5,4), (5,5)}`. -/
def exm269Fin6Rel : SetRel (Fin 6) (Fin 6) :=
  {p | (p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = 2 ∧ (p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 5)) ∨
    ((p.1 = 3 ∨ p.1 = 4) ∧ p.2 ≠ 3) ∨ (p.1 = 5 ∧ p.2 ≠ 2 ∧ p.2 ≠ 3)}

/-- Definitional expansion of `exm269Fin6Rel`. -/
lemma exm269Fin6Rel_def : exm269Fin6Rel = {p : Fin 6 × Fin 6 |
    (p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = 2 ∧ (p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 5)) ∨
      ((p.1 = 3 ∨ p.1 = 4) ∧ p.2 ≠ 3) ∨ (p.1 = 5 ∧ p.2 ≠ 2 ∧ p.2 ≠ 3)} := rfl

/-- Pointwise membership characterization of `exm269Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm269Fin6Rel_iff {x y : Fin 6} :
    (x, y) ∈ exm269Fin6Rel ↔ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ (y = 0 ∨ y = 1 ∨ y = 5)) ∨
      ((x = 3 ∨ x = 4) ∧ y ≠ 3) ∨ (x = 5 ∧ y ≠ 2 ∧ y ≠ 3) := Iff.rfl

/-- `exm269Fin6Rel` satisfies `IsSemiOrd1` and `IsSemiConnex`, while failing `IsQuasiTrans`,
`IsDense`, `IsLeftSerial`, and `IsSerial`. -/
theorem exm269Fin6Rel_props :
    IsSemiOrd1 exm269Fin6Rel ∧ IsSemiConnex exm269Fin6Rel ∧
      ¬ IsQuasiTrans exm269Fin6Rel ∧ ¬ IsDense exm269Fin6Rel ∧
      ¬ IsLeftSerial exm269Fin6Rel ∧ ¬ exm269Fin6Rel.IsSerial := by
  have hsc : IsSemiConnex exm269Fin6Rel := by
    rw [isSemiConnex_iff]; intro x y
    rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  refine ⟨?_, hsc, ?_, ?_, ?_, ?_⟩
  · rw [isSemiOrd1_iff]; intro w x y z hwx hxy hyx hyz
    have hxy_eq : x = y := ((isSemiConnex_iff.mp hsc x y).resolve_left hxy).resolve_left hyx
    subst hxy_eq
    rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
    · simp at hyz
    · rcases fin6_cases z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hyz
      rcases fin6_cases w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hwx ⊢
    · rcases fin6_cases w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hwx
      all_goals rcases fin6_cases z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hyz ⊢
    · rcases fin6_cases w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hwx
    · exact absurd (by simp : ((4 : Fin 6), 4) ∈ exm269Fin6Rel) hxy
    · exact absurd (by simp : ((5 : Fin 6), 5) ∈ exm269Fin6Rel) hxy
  · rw [isQuasiTrans_iff]; intro h
    exact (h (x := 4) (y := 2) (z := 5) (by simp) (by simp) (by simp) (by simp)).2 (by simp)
  · rw [isDense_iff_exists]; intro h; obtain ⟨m, h1m, hm0⟩ := h (x := 1) (z := 0) (by simp)
    rcases fin6_cases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h1m hm0
  · rw [isLeftSerial_iff]; intro h; obtain ⟨x, hx⟩ := h 3; simp at hx
  · rw [isSerial_iff]; intro h; obtain ⟨y, hy⟩ := h 0; simp at hy

/-- On any carrier `X` with `ENat.card X ≤ 5`, every semi-connex binary relation satisfying the
first semi-order property is quasi-transitive, dense, left serial, or right serial. -/
theorem law269_of_enatCard_le_five {X : Type*} {R : SetRel X X}
    (hcard : ENat.card X ≤ 5) (hs1 : IsSemiOrd1 R) (hsc : IsSemiConnex R) :
    IsQuasiTrans R ∨ IsDense R ∨ IsLeftSerial R ∨ R.IsSerial := by
  classical
  by_contra hnot; rcases not_or.mp hnot with ⟨hnqt, hnot⟩
  rcases not_or.mp hnot with ⟨hnd, hnot⟩; rcases not_or.mp hnot with ⟨hnls, hnrs⟩
  have sc := isSemiConnex_iff.mp hsc
  rw [isLeftSerial_iff] at hnls; push Not at hnls; obtain ⟨d, hd_in⟩ := hnls
  rw [isSerial_iff] at hnrs; push Not at hnrs; obtain ⟨a₀, ha₀_out⟩ := hnrs
  have hd_out : ∀ x : X, x ≠ d → (d, x) ∈ R := fun x hxd ↦
    (sc d x).resolve_right fun h ↦ h.elim (hd_in x) hxd.symm
  have ha₀_in : ∀ x : X, x ≠ a₀ → (x, a₀) ∈ R := fun x hxa₀ ↦
    (sc x a₀).resolve_right fun h ↦ h.elim (ha₀_out x) hxa₀
  rw [isQuasiTrans_iff] at hnqt; push Not at hnqt
  obtain ⟨u, v, w, huv, hnvu, hvw, hnwv, hwu_of_uw⟩ := hnqt
  have huw_ne : u ≠ w := fun h ↦ hnvu (h ▸ hvw)
  have hwu : (w, u) ∈ R := by
    rcases sc u w with huw | hwu | heq
    exacts [hwu_of_uw huw, hwu, absurd heq huw_ne]
  have hww : (w, w) ∈ R := mem_diag_of_not_trans hs1 hvw hwu hnvu
  have huu : (u, u) ∈ R := mem_diag_of_not_trans hs1 hwu huv hnwv
  have hud_ne : u ≠ d := fun h ↦ hd_in w (h ▸ hwu)
  have hua₀_ne : u ≠ a₀ := fun h ↦ ha₀_out v (h ▸ huv)
  have hwa₀_ne : w ≠ a₀ := fun h ↦ ha₀_out u (h ▸ hwu)
  have hX := mem_five_of_enatCard_le_five hcard (fun h : u = v ↦ hnvu (h ▸ huv)) huw_ne hud_ne
    hua₀_ne (fun h : v = w ↦ hnwv (h ▸ hvw)) (fun h ↦ hd_in u (h ▸ huv))
    (fun h ↦ ha₀_out w (h ▸ hvw)) (fun h ↦ hd_in v (h ▸ hvw)) hwa₀_ne
    (fun h ↦ ha₀_out u (h ▸ hd_out u hud_ne))
  apply hnd; rw [isDense_iff_exists]; intro s t hst
  rcases hX s with rfl | rfl | rfl | rfl | rfl
  · exact ⟨u, huu, hst⟩
  · rcases hX t with rfl | rfl | rfl | rfl | rfl
    exacts [⟨u, hst, huu⟩, ⟨v, hst, hst⟩, ⟨w, hst, hww⟩, absurd hst (hd_in v),
      ⟨w, hvw, ha₀_in w hwa₀_ne⟩]
  · exact ⟨w, hww, hst⟩
  · rcases hX t with rfl | rfl | rfl | rfl | rfl
    exacts [⟨u, hst, huu⟩, ⟨u, hd_out u hud_ne, huv⟩, ⟨w, hst, hww⟩, absurd hst (hd_in d),
      ⟨u, hd_out u hud_ne, ha₀_in u hua₀_ne⟩]
  · exact absurd hst (ha₀_out t)

/-- Explicit `6`-element irreflexive binary relation on `Fin 6` (`a = 0..f = 5`):
`{(0,1), (1,2), (2,0), (0,5), (5,0), (1,5), (5,1), (2,5), (5,2)} ∪ {(3, j) | j ≠ 3} ∪
  {(i, 4) | i ≠ 4}`. -/
def exm270Fin6Rel : SetRel (Fin 6) (Fin 6) :=
  {p | (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 0) ∨
    (p.1 = 5 ∧ p.2 < 3) ∨ (p.1 < 3 ∧ p.2 = 5) ∨ (p.1 = 3 ∧ p.2 ≠ 3) ∨ (p.1 ≠ 4 ∧ p.2 = 4)}

/-- Definitional expansion of `exm270Fin6Rel`. -/
lemma exm270Fin6Rel_def : exm270Fin6Rel = {p : Fin 6 × Fin 6 |
    (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 0) ∨
      (p.1 = 5 ∧ p.2 < 3) ∨ (p.1 < 3 ∧ p.2 = 5) ∨
      (p.1 = 3 ∧ p.2 ≠ 3) ∨ (p.1 ≠ 4 ∧ p.2 = 4)} := rfl

/-- Pointwise membership characterization of `exm270Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm270Fin6Rel_iff {x y : Fin 6} :
    (x, y) ∈ exm270Fin6Rel ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
      (x = 5 ∧ y < 3) ∨ (x < 3 ∧ y = 5) ∨ (x = 3 ∧ y ≠ 3) ∨ (x ≠ 4 ∧ y = 4) := Iff.rfl

/-- `exm270Fin6Rel` is irreflexive, semi-connex, and dense, yet fails `IsQuasiTrans`,
`IsLeftSerial`, and `IsSerial`. -/
theorem exm270Fin6Rel_props :
    exm270Fin6Rel.IsIrrefl ∧ IsSemiConnex exm270Fin6Rel ∧
      ¬ IsQuasiTrans exm270Fin6Rel ∧ IsDense exm270Fin6Rel ∧
      ¬ IsLeftSerial exm270Fin6Rel ∧ ¬ exm270Fin6Rel.IsSerial := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isIrrefl_iff]; intro x
    rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [isSemiConnex_iff]; intro x y
    rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [isQuasiTrans_iff]; intro h
    have h02 := (h (x := 0) (y := 1) (z := 2) (by simp) (by simp) (by simp) (by simp)).1
    simp at h02
  · rw [isDense_iff_exists]; intro x z hxz
    rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_cases z with rfl | rfl | rfl | rfl | rfl | rfl <;> try (simp at hxz; done)
    exacts [⟨5, by simp, by simp⟩, ⟨1, by simp, by simp⟩, ⟨1, by simp, by simp⟩,
      ⟨5, by simp, by simp⟩, ⟨2, by simp, by simp⟩, ⟨2, by simp, by simp⟩, ⟨5, by simp, by simp⟩,
      ⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨2, by simp, by simp⟩, ⟨0, by simp, by simp⟩,
      ⟨1, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨2, by simp, by simp⟩,
      ⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩, ⟨0, by simp, by simp⟩]
  · rw [isLeftSerial_iff]; intro h; obtain ⟨x, hx⟩ := h 3; simp at hx
  · rw [isSerial_iff]; intro h; obtain ⟨y, hy⟩ := h 4; simp at hy

/-- On any carrier `X` with `ENat.card X ≤ 5`, every irreflexive, semi-connex, dense binary relation
is quasi-transitive, left serial, or right serial. -/
theorem law270_of_enatCard_le_five {X : Type*} {R : SetRel X X}
    (hcard : ENat.card X ≤ 5) (hirr : R.IsIrrefl) (hsc : IsSemiConnex R) (hd : IsDense R) :
    IsQuasiTrans R ∨ IsLeftSerial R ∨ R.IsSerial := by
  classical
  by_contra hnot; rcases not_or.mp hnot with ⟨hnqt, hnot⟩; rcases not_or.mp hnot with ⟨hnls, hnrs⟩
  have irr := isIrrefl_iff.mp hirr
  have sc := isSemiConnex_iff.mp hsc
  rw [isLeftSerial_iff] at hnls; push Not at hnls; obtain ⟨d, hd_in⟩ := hnls
  rw [isSerial_iff] at hnrs; push Not at hnrs; obtain ⟨e, he_out⟩ := hnrs
  rw [isQuasiTrans_iff] at hnqt; push Not at hnqt
  obtain ⟨a, b, c, hab, hnba, hbc, hncb, hca_of_ac⟩ := hnqt
  have hac_ne : a ≠ c := fun h ↦ hnba (h ▸ hbc)
  have hca : (c, a) ∈ R := by
    rcases sc a c with hac | hca | heq
    exacts [hca_of_ac hac, hca, absurd heq hac_ne]
  obtain ⟨f, haf, hfb⟩ := isDense_iff_exists.mp hd hab
  have had_ne : a ≠ d := fun h ↦ hd_in c (h ▸ hca)
  have hde_ne : d ≠ e := fun h ↦ by
    rcases sc d a with hda | had | hda_eq
    exacts [he_out a (h ▸ hda), hd_in a had, had_ne hda_eq.symm]
  exact not_enatCard_le_of_injective
    (injective_vec6 (fun h : a = b ↦ irr a (h ▸ hab)) hac_ne had_ne
      (fun h : a = e ↦ he_out b (h ▸ hab)) (fun h : a = f ↦ irr a (h ▸ haf))
      (fun h : b = c ↦ irr b (h ▸ hbc)) (fun h ↦ hd_in a (h ▸ hab)) (fun h ↦ he_out c (h ▸ hbc))
      (fun h ↦ irr b (h.symm ▸ hfb))
      (fun h ↦ hd_in b (h ▸ hbc)) (fun h ↦ he_out a (h ▸ hca)) (fun h ↦ hncb (h ▸ hfb))
      hde_ne (fun h ↦ hd_in a (h ▸ haf)) (fun h ↦ he_out b (h.symm ▸ hfb))) hcard

end SemiConnexThresholds

section SemiOrd1SemiOrd2Thresholds

/-- Explicit `6`-element binary relation on `Fin 6` (`a = 0..f = 5`):
`{(2, 1), (3, 1), (3, 5), (5, 0), (5, 1), (5, 2), (5, 5)} ∪ {(4, j) | j : Fin 6}`. -/
def exm272Fin6Rel : SetRel (Fin 6) (Fin 6) :=
  {p | (p.1 = 2 ∧ p.2 = 1) ∨ (p.1 = 3 ∧ (p.2 = 1 ∨ p.2 = 5)) ∨ p.1 = 4 ∨
    (p.1 = 5 ∧ (p.2 < 3 ∨ p.2 = 5))}

/-- Definitional expansion of `exm272Fin6Rel`. -/
lemma exm272Fin6Rel_def : exm272Fin6Rel = {p : Fin 6 × Fin 6 |
    (p.1 = 2 ∧ p.2 = 1) ∨ (p.1 = 3 ∧ (p.2 = 1 ∨ p.2 = 5)) ∨ p.1 = 4 ∨
      (p.1 = 5 ∧ (p.2 < 3 ∨ p.2 = 5))} := rfl

/-- Pointwise membership characterization of `exm272Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm272Fin6Rel_iff {x y : Fin 6} :
    (x, y) ∈ exm272Fin6Rel ↔ (x = 2 ∧ y = 1) ∨ (x = 3 ∧ (y = 1 ∨ y = 5)) ∨ x = 4 ∨
      (x = 5 ∧ (y < 3 ∨ y = 5)) := Iff.rfl

/-- `exm272Fin6Rel` satisfies `IsSemiOrd1`, `IsSemiOrd2`, and `IsLeftSerial`, while failing
`IsSerial`, `IsIncompTrans`, `IsQuasiTrans`, and `IsDense`. -/
theorem exm272Fin6Rel_props :
    IsSemiOrd1 exm272Fin6Rel ∧ IsSemiOrd2 exm272Fin6Rel ∧ IsLeftSerial exm272Fin6Rel ∧
      ¬ exm272Fin6Rel.IsSerial ∧ ¬ IsIncompTrans exm272Fin6Rel ∧
      ¬ IsQuasiTrans exm272Fin6Rel ∧ ¬ IsDense exm272Fin6Rel := by
  have comp5 : ∀ w : Fin 6, (w, 5) ∈ exm272Fin6Rel ∨ (5, w) ∈ exm272Fin6Rel := fun w ↦ by
    rcases fin6_cases w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  refine ⟨?_, ?_, isLeftSerial_iff.mpr fun y ↦ ⟨4, by simp⟩, ?_, ?_, ?_, ?_⟩
  · rw [isSemiOrd1_iff]; intro w x y z hwx hxy hyx hyz
    rcases mem_exm272Fin6Rel_iff.mp hyz with ⟨rfl, rfl⟩ | ⟨rfl, hz⟩ | rfl | ⟨rfl, -⟩
    · rcases mem_exm272Fin6Rel_iff.mp hwx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | rfl | ⟨rfl, -⟩ <;> simp
    · rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by rcases hz with rfl | rfl <;>
          (rcases fin6_cases w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hwx ⊢),
        absurd (by simp) hyx,
        by rcases hz with rfl | rfl <;>
          (rcases fin6_cases w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hwx ⊢),
        by rcases fin6_cases w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hwx ⊢,
        absurd (by simp) hxy, absurd (by simp) hyx]
    · exact absurd (by simp : ((4 : Fin 6), x) ∈ exm272Fin6Rel) hyx
    · exact (comp5 x).elim (fun h ↦ absurd h hxy) (fun h ↦ absurd h hyx)
  · rw [isSemiOrd2_iff]; intro w x y z hxy hyz
    rcases mem_exm272Fin6Rel_iff.mp hyz with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | rfl | ⟨rfl, -⟩
    · rcases mem_exm272Fin6Rel_iff.mp hxy with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl | ⟨rfl, -⟩
      exacts [by simp at h, by simp at h, .inr (.inl (by simp)), (comp5 w).elim .inl (.inr ∘ .inl)]
    · rcases mem_exm272Fin6Rel_iff.mp hxy with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl | ⟨rfl, h⟩
      exacts [by simp at h, by simp at h, .inr (.inl (by simp)), by simp at h]
    · exact .inr (.inr (.inr (.inl (by simp))))
    · exact (comp5 w).elim (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr ∘ .inl)
  · rw [isSerial_iff]; intro h; obtain ⟨y, hy⟩ := h 1; simp at hy
  · rw [isIncompTrans_iff]; intro h
    exact (h (x := 3) (y := 0) (z := 1) (by simp) (by simp) (by simp) (by simp)).1 (by simp)
  · rw [isQuasiTrans_iff]; intro h
    have h32 := (h (x := 3) (y := 5) (z := 2) (by simp) (by simp) (by simp) (by simp)).1
    simp at h32
  · rw [isDense_iff_exists]; intro h; obtain ⟨m, h2m, hm1⟩ := h (x := 2) (z := 1) (by simp)
    rcases fin6_cases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h2m hm1

/-- Relational converse of `exm272Fin6Rel` on `Fin 6`, witnessing the right-serial dual
counterexample. -/
def exm273Fin6Rel : SetRel (Fin 6) (Fin 6) := exm272Fin6Rel.inv

/-- Definitional expansion of `exm273Fin6Rel` as `exm272Fin6Rel.inv`. -/
lemma exm273Fin6Rel_def : exm273Fin6Rel = exm272Fin6Rel.inv := rfl

/-- Pointwise membership characterization of `exm273Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm273Fin6Rel_iff {x y : Fin 6} :
    (x, y) ∈ exm273Fin6Rel ↔ (y = 2 ∧ x = 1) ∨ (y = 3 ∧ (x = 1 ∨ x = 5)) ∨ y = 4 ∨
      (y = 5 ∧ (x < 3 ∨ x = 5)) := Iff.rfl

/-- `exm273Fin6Rel` satisfies `IsSemiOrd1`, `IsSemiOrd2`, and `IsSerial`, while failing
`IsLeftSerial`, `IsIncompTrans`, `IsQuasiTrans`, and `IsDense`. -/
theorem exm273Fin6Rel_props :
    IsSemiOrd1 exm273Fin6Rel ∧ IsSemiOrd2 exm273Fin6Rel ∧ exm273Fin6Rel.IsSerial ∧
      ¬ IsLeftSerial exm273Fin6Rel ∧ ¬ IsIncompTrans exm273Fin6Rel ∧
      ¬ IsQuasiTrans exm273Fin6Rel ∧ ¬ IsDense exm273Fin6Rel := by
  simpa only [exm273Fin6Rel_def, isSemiOrd1_inv, isSemiOrd2_inv, isSerial_inv,
    isLeftSerial_inv, isIncompTrans_inv, isQuasiTrans_inv, isDense_inv] using exm272Fin6Rel_props

private lemma isQuasiTrans_of_subsingleton_refl {X : Type*} [Finite X] {R : SetRel X X}
    (hs1 : IsSemiOrd1 R) (hls : IsLeftSerial R)
    (hsub : ∀ {u v : X}, (u, u) ∈ R → (v, v) ∈ R → u = v) : IsQuasiTrans R := by
  classical
  by_contra hnqt; rw [isQuasiTrans_iff] at hnqt; push Not at hnqt
  obtain ⟨p, q, r, hpq, hnqp, hqr, hnrq, hrp_of_pr⟩ := hnqt
  have hqq : (q, q) ∈ R := by
    by_contra hqq_not
    have hrp : (r, p) ∈ R := hrp_of_pr (pivot_of_not_refl hs1 hqq_not hpq hqr)
    exact hnrq (hsub (mem_diag_of_not_trans hs1 hrp hpq hnrq)
      (mem_diag_of_not_trans hs1 hqr hrp hnqp) ▸ hpq)
  let S : Set X := {y : X | (y, q) ∈ R ∧ (q, y) ∉ R}
  have _ : Nonempty S := ⟨⟨p, hpq, hnqp⟩⟩
  let R' : SetRel S S := {uv | (uv.1.1, uv.2.1) ∈ R}
  have hirr : R'.IsIrrefl := isIrrefl_iff.mpr fun ⟨y, hy⟩ hyy ↦ hy.2 (hsub hyy hqq ▸ hyy)
  have htr : R'.IsTrans := isTrans_iff.mpr fun ⟨_, _⟩ ⟨y₂, hy₂⟩ ⟨_, _⟩ h₁₂ h₂₃ ↦
    pivot_of_not_refl hs1 (fun hy₂y₂ ↦ hy₂.2 (hsub hy₂y₂ hqq ▸ hy₂y₂)) h₁₂ h₂₃
  have hls' : IsLeftSerial R' := isLeftSerial_iff.mpr fun ⟨y, hy⟩ ↦ by
    obtain ⟨w, hwy⟩ := isLeftSerial_iff.mp hls y
    have hyy_not : (y, y) ∉ R := fun hyy ↦ hy.2 (hsub hyy hqq ▸ hyy)
    exact ⟨⟨w, pivot_of_not_refl hs1 hyy_not hwy hy.1, fun hqw ↦
      hy.2 (hsub (mem_diag_of_not_trans hs1 hqw hwy hy.2) hqq ▸ hwy)⟩, hwy⟩
  exact not_isLeftSerial_of_isAsymm_of_isTrans (isAsymm_of_isIrrefl_of_isTrans hirr htr) htr hls'

/-- On any carrier `X` with `ENat.card X ≤ 5`, every left-serial binary relation satisfying both
the first and second semi-order properties is right serial, incomparability-transitive,
quasi-transitive, or dense. -/
theorem law272_of_enatCard_le_five {X : Type*} {R : SetRel X X}
    (hcard : ENat.card X ≤ 5) (hs1 : IsSemiOrd1 R) (hs2 : IsSemiOrd2 R) (hls : IsLeftSerial R) :
    R.IsSerial ∨ IsIncompTrans R ∨ IsQuasiTrans R ∨ IsDense R := by
  classical
  by_contra hnot; rcases not_or.mp hnot with ⟨hnrs, hnot⟩
  rcases not_or.mp hnot with ⟨hnit, hnot⟩; rcases not_or.mp hnot with ⟨hnqt, hnd⟩
  have _ : Finite X := finite_of_enatCard_le_natCast hcard
  have s1 := isSemiOrd1_iff.mp hs1
  obtain ⟨x, a, z, hxz, hzx_not, hxa, haz, hxx_not, haa_not, hzz_not, hxz_ne, hax_ne, haz_ne⟩ :=
    exists_irrefl_incomp_of_not_isIncompTrans hs1 hs2 hnit
  have hex2 : ∃ u v : X, u ≠ v ∧ (u, u) ∈ R ∧ (v, v) ∈ R := by
    by_contra hno2; push Not at hno2
    exact hnqt (isQuasiTrans_of_subsingleton_refl hs1 hls fun {u v} huu hvv ↦
      by_contra fun huv ↦ hno2 u v huv huu hvv)
  obtain ⟨u, v, huv_ne, huu, hvv⟩ := hex2
  have hX := mem_five_of_enatCard_le_five hcard hax_ne.symm hxz_ne
    (fun h ↦ hxx_not (h ▸ huu)) (fun h ↦ hxx_not (h ▸ hvv))
    haz_ne (fun h ↦ haa_not (h ▸ huu)) (fun h ↦ haa_not (h ▸ hvv))
    (fun h ↦ hzz_not (h ▸ huu)) (fun h ↦ hzz_not (h ▸ hvv)) huv_ne
  have hxz_nomid : ∀ m : X, (x, m) ∈ R → (m, z) ∉ R := fun m hxm hmz ↦
    hnd (isDense_of_two_loops_and_mid hX hxx_not haa_not hzz_not hzx_not hxa haz huu hvv hxm hmz)
  rw [isSerial_iff] at hnrs; push Not at hnrs; obtain ⟨b, hb_out⟩ := hnrs
  have hloop_edges : ∀ {m : X}, (m, m) ∈ R →
      (m, x) ∈ R ∧ (m, a) ∈ R ∧ (m, z) ∈ R ∧ (x, m) ∉ R ∧ (a, m) ∉ R ∧ (z, m) ∉ R := by
    intro m hmm
    have hmz : (m, z) ∈ R := by
      rcases hX b with rfl | rfl | rfl | rfl | rfl
      exacts [absurd hxz (hb_out z),
        s1 ((comp_of_loop_of_isSemiOrd2 hs2 hmm a).resolve_left (hb_out m)) hxa.2 hxa.1 hxz,
        (comp_of_loop_of_isSemiOrd2 hs2 hmm z).resolve_left (hb_out m),
        absurd huu (hb_out u), absurd hvv (hb_out v)]
    have hxm_not : (x, m) ∉ R := fun hxm ↦ hxz_nomid m hxm hmz
    have ham_not : (a, m) ∉ R := fun ham ↦ hxm_not (s1 hxz haz.2 haz.1 ham)
    exact ⟨(comp_of_loop_of_isSemiOrd2 hs2 hmm x).resolve_left hxm_not,
      (comp_of_loop_of_isSemiOrd2 hs2 hmm a).resolve_left ham_not, hmz, hxm_not, ham_not,
      fun hzm ↦ hxm_not (pivot_of_not_refl hs1 hzz_not hxz hzm)⟩
  obtain ⟨hux, hua, huz, hxu_not, hau_not, hzu_not⟩ := hloop_edges huu
  obtain ⟨hvx, hva, hvz, hxv_not, hav_not, hzv_not⟩ := hloop_edges hvv
  apply hnqt; rw [isQuasiTrans_iff]; intro p q r hpq hnqp hqr hnrq
  rcases hX q with rfl | rfl | rfl | rfl | rfl
  · rcases hX r with rfl | rfl | rfl | rfl | rfl
    exacts [absurd hqr hxx_not, absurd hqr hxa.1,
      by rcases hX p with rfl | rfl | rfl | rfl | rfl
         exacts [absurd hpq hxx_not, absurd hpq hxa.2, absurd hpq hzx_not, ⟨huz, hzu_not⟩,
           ⟨hvz, hzv_not⟩],
      absurd hqr hxu_not, absurd hqr hxv_not]
  · rcases hX r with rfl | rfl | rfl | rfl | rfl
    exacts [absurd hqr hxa.2, absurd hqr haa_not, absurd hqr haz.1, absurd hqr hau_not,
      absurd hqr hav_not]
  · rcases hX r with rfl | rfl | rfl | rfl | rfl
    exacts [absurd hqr hzx_not, absurd hqr haz.2, absurd hqr hzz_not, absurd hqr hzu_not,
      absurd hqr hzv_not]
  · rcases hX p with rfl | rfl | rfl | rfl | rfl
    exacts [absurd hpq hxu_not, absurd hpq hau_not, absurd hpq hzu_not, absurd hpq hnqp,
      by rcases hX r with rfl | rfl | rfl | rfl | rfl
         exacts [⟨hvx, hxv_not⟩, ⟨hva, hav_not⟩, ⟨hvz, hzv_not⟩, absurd hqr hnrq, absurd hqr hnqp]]
  · rcases hX p with rfl | rfl | rfl | rfl | rfl
    exacts [absurd hpq hxv_not, absurd hpq hav_not, absurd hpq hzv_not,
      by rcases hX r with rfl | rfl | rfl | rfl | rfl
         exacts [⟨hux, hxu_not⟩, ⟨hua, hau_not⟩, ⟨huz, hzu_not⟩, absurd hqr hnqp, absurd hqr hnrq],
      absurd hpq hnqp]

/-- On any carrier `X` with `ENat.card X ≤ 5`, every right-serial binary relation satisfying both
the first and second semi-order properties is left serial, incomparability-transitive,
quasi-transitive, or dense. -/
theorem law273_of_enatCard_le_five {X : Type*} {R : SetRel X X}
    (hcard : ENat.card X ≤ 5) (hs1 : IsSemiOrd1 R) (hs2 : IsSemiOrd2 R) (hrs : R.IsSerial) :
    IsLeftSerial R ∨ IsIncompTrans R ∨ IsQuasiTrans R ∨ IsDense R := by
  have hinv := law272_of_enatCard_le_five (R := R.inv) hcard
    (isSemiOrd1_inv.mpr hs1) (isSemiOrd2_inv.mpr hs2) (isLeftSerial_inv.mpr hrs)
  simpa only [isSerial_inv, isIncompTrans_inv, isQuasiTrans_inv, isDense_inv] using hinv

/-- Explicit `6`-element binary relation on `Fin 6` (`a = 0..f = 5`):
`{(3, 1), (3, 2), (5, 2)} ∪ {(4, j) | j : Fin 6} ∪ {(i, 5) | i : Fin 6}`. -/
def exm274Fin6Rel : SetRel (Fin 6) (Fin 6) :=
  {p | (p.1 = 3 ∧ (p.2 = 1 ∨ p.2 = 2)) ∨ p.1 = 4 ∨ p.2 = 5 ∨ (p.1 = 5 ∧ p.2 = 2)}

/-- Definitional expansion of `exm274Fin6Rel`. -/
lemma exm274Fin6Rel_def : exm274Fin6Rel = {p : Fin 6 × Fin 6 |
    (p.1 = 3 ∧ (p.2 = 1 ∨ p.2 = 2)) ∨ p.1 = 4 ∨ p.2 = 5 ∨ (p.1 = 5 ∧ p.2 = 2)} := rfl

/-- Pointwise membership characterization of `exm274Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm274Fin6Rel_iff {x y : Fin 6} : (x, y) ∈ exm274Fin6Rel ↔
    (x = 3 ∧ (y = 1 ∨ y = 2)) ∨ x = 4 ∨ y = 5 ∨ (x = 5 ∧ y = 2) := Iff.rfl

/-- `exm274Fin6Rel` satisfies `IsSemiOrd1`, `IsSemiOrd2`, `IsQuasiTrans`, `IsLeftSerial`,
and `IsSerial`, while failing `IsTrans`, `IsIncompTrans`, and `IsDense`. -/
theorem exm274Fin6Rel_props :
    IsSemiOrd1 exm274Fin6Rel ∧ IsSemiOrd2 exm274Fin6Rel ∧ IsQuasiTrans exm274Fin6Rel ∧
      IsLeftSerial exm274Fin6Rel ∧ exm274Fin6Rel.IsSerial ∧
      ¬ exm274Fin6Rel.IsTrans ∧ ¬ IsIncompTrans exm274Fin6Rel ∧ ¬ IsDense exm274Fin6Rel := by
  refine ⟨?_, ?_, ?_, isLeftSerial_iff.mpr fun y ↦ ⟨4, by simp⟩,
    isSerial_iff.mpr fun x ↦ ⟨5, by simp⟩, ?_, ?_, ?_⟩
  · rw [isSemiOrd1_iff]; intro w x y z hwx hxy hyx hyz
    rcases mem_exm274Fin6Rel_iff.mp hyz with ⟨rfl, -⟩ | rfl | rfl | ⟨rfl, -⟩
    exacts [by rcases mem_exm274Fin6Rel_iff.mp hwx with ⟨rfl, rfl | rfl⟩ | rfl | rfl | ⟨rfl, rfl⟩
               exacts [absurd (by simp) hyx, absurd (by simp) hyx, by simp, absurd (by simp) hyx,
                 absurd (by simp) hyx],
      absurd (by simp) hyx, by simp, absurd (by simp) hxy]
  · rw [isSemiOrd2_iff]; intro w x y z hxy hyz
    rcases mem_exm274Fin6Rel_iff.mp hyz with ⟨rfl, -⟩ | rfl | rfl | ⟨rfl, -⟩
    exacts [by rcases mem_exm274Fin6Rel_iff.mp hxy with ⟨rfl, h⟩ | rfl | h | ⟨rfl, h⟩
               exacts [by simp at h, .inr (.inl (by simp)), by simp at h, by simp at h],
      .inr (.inr (.inr (.inl (by simp)))), .inr (.inr (.inr (.inr (.inl (by simp))))),
      .inr (.inr (.inl (by simp)))]
  · rw [isQuasiTrans_iff]; intro x y z hxy hnyx hyz hnzy
    rcases mem_exm274Fin6Rel_iff.mp hyz with ⟨rfl, hz⟩ | rfl | rfl | ⟨rfl, rfl⟩
    · rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hxy
      rcases hz with rfl | rfl <;> simp
    · rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hxy hnyx
    · refine ⟨by simp, ?_⟩
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by simp, by simp,
        by rcases fin6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hxy hnzy,
        by simp, by simp, absurd (by simp : (y, (5 : Fin 6)) ∈ exm274Fin6Rel) hnyx]
    · exact absurd (by simp : ((2 : Fin 6), 5) ∈ exm274Fin6Rel) hnzy
  · rw [isTrans_iff]; intro h
    have h22 := h (x := 2) (y := 5) (z := 2) (by simp) (by simp); simp at h22
  · rw [isIncompTrans_iff]; intro h
    exact (h (x := 3) (y := 0) (z := 1) (by simp) (by simp) (by simp) (by simp)).1 (by simp)
  · rw [isDense_iff_exists]; intro h; obtain ⟨m, h3m, hm1⟩ := h (x := 3) (z := 1) (by simp)
    rcases fin6_cases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h3m hm1

private lemma not_symm_mem_incomp_mid {X : Type*} {R : SetRel X X}
    (hcard : ENat.card X ≤ 5) (hs1 : IsSemiOrd1 R)
    (hls : IsLeftSerial R) (hrs : R.IsSerial) (hnd : ¬ IsDense R)
    {x a z m : X} (hxz : (x, z) ∈ R) (hxa : Incomp R x a) (haz : Incomp R a z)
    (hxx_not : (x, x) ∉ R) (haa_not : (a, a) ∉ R) (hzz_not : (z, z) ∉ R)
    (hzx_not : (z, x) ∉ R) (hxz_ne : x ≠ z) (hax_ne : a ≠ x) (haz_ne : a ≠ z)
    (hma : (m, a) ∈ R) (ham : (a, m) ∈ R) : False := by
  classical
  have s1 := isSemiOrd1_iff.mp hs1
  have hmm : (m, m) ∈ R := mem_diag_of_not_trans hs1 ham hma haa_not
  have hmz : (m, z) ∈ R := s1 hma hxa.2 hxa.1 hxz
  have hxm : (x, m) ∈ R := s1 hxz haz.2 haz.1 ham
  rw [isDense_iff_exists] at hnd; push Not at hnd; obtain ⟨u, v, huv, hmid⟩ := hnd
  have huu_not : (u, u) ∉ R := fun huu ↦ hmid u huu huv
  have hvv_not : (v, v) ∉ R := fun hvv ↦ hmid v huv hvv
  have hnot_in3 : ¬ ((x = u ∨ a = u ∨ z = u) ∧ (x = v ∨ a = v ∨ z = v)) := by
    rintro ⟨hu3, hv3⟩
    rcases hu3 with rfl | rfl | rfl <;> rcases hv3 with rfl | rfl | rfl
    exacts [huu_not huv, hxa.1 huv, hmid m hxm hmz, hxa.2 huv, huu_not huv, haz.1 huv,
      hzx_not huv, haz.2 huv, huu_not huv]
  obtain ⟨y, hy_uv, hyx_ne, hya_ne, hyz_ne, hym_ne⟩ :
      ∃ y : X, (y = u ∨ y = v) ∧ y ≠ x ∧ y ≠ a ∧ y ≠ z ∧ y ≠ m := by
    by_cases hu3 : x = u ∨ a = u ∨ z = u
    · have hv3 : ¬ (x = v ∨ a = v ∨ z = v) := fun hv3 ↦ hnot_in3 ⟨hu3, hv3⟩; push Not at hv3
      exact ⟨v, .inr rfl, hv3.1.symm, hv3.2.1.symm, hv3.2.2.symm, fun h ↦ hvv_not (h ▸ hmm)⟩
    · push Not at hu3
      exact ⟨u, .inl rfl, hu3.1.symm, hu3.2.1.symm, hu3.2.2.symm, fun h ↦ huu_not (h ▸ hmm)⟩
  have hyy_not : (y, y) ∉ R := by rcases hy_uv with rfl | rfl <;> assumption
  have hX := mem_five_of_enatCard_le_five hcard hax_ne.symm hxz_ne
    (fun h ↦ hxx_not (h ▸ hmm)) hyx_ne.symm haz_ne (fun h ↦ haa_not (h ▸ hmm)) hya_ne.symm
    (fun h ↦ hzz_not (h ▸ hmm)) hyz_ne.symm hym_ne.symm
  by_cases hmy : (m, y) ∈ R
  · by_cases hym : (y, m) ∈ R
    · rcases hy_uv with rfl | rfl
      exacts [hmid m hym (pivot_of_not_refl hs1 hyy_not hmy huv),
        hmid m (pivot_of_not_refl hs1 hyy_not huv hym) hmy]
    · obtain ⟨w, hyw⟩ := isSerial_iff.mp hrs y
      rcases hX w with rfl | rfl | rfl | rfl | rfl
      exacts [hym (pivot_of_not_refl hs1 hxx_not hyw hxm),
        hym (pivot_of_not_refl hs1 haa_not hyw ham),
        by obtain ⟨v', hzv'⟩ := isSerial_iff.mp hrs z
           rcases hX v' with rfl | rfl | rfl | rfl | rfl
           exacts [hzx_not hzv', haz.2 hzv', hzz_not hzv',
             hym (pivot_of_not_refl hs1 hzz_not hyw hzv'),
             hzz_not (pivot_of_not_refl hs1 hyy_not hzv' hyw)],
        hym hyw, hyy_not hyw]
  · obtain ⟨w, hwy⟩ := isLeftSerial_iff.mp hls y
    rcases hX w with rfl | rfl | rfl | rfl | rfl
    exacts [by obtain ⟨u', hu'x⟩ := isLeftSerial_iff.mp hls x
               rcases hX u' with rfl | rfl | rfl | rfl | rfl
               exacts [hxx_not hu'x, hxa.2 hu'x, hzx_not hu'x,
                 hmy (pivot_of_not_refl hs1 hxx_not hu'x hwy),
                 hxx_not (pivot_of_not_refl hs1 hyy_not hwy hu'x)],
      hmy (pivot_of_not_refl hs1 haa_not hma hwy),
      hmy (pivot_of_not_refl hs1 hzz_not hmz hwy), hmy hwy, hyy_not hwy]

/-- On any carrier `X` with `ENat.card X ≤ 5`, every quasi-transitive, left-serial, right-serial
binary relation satisfying both the first and second semi-order properties is transitive,
incomparability-transitive, or dense. -/
theorem law274_of_enatCard_le_five {X : Type*} {R : SetRel X X}
    (hcard : ENat.card X ≤ 5) (hs1 : IsSemiOrd1 R) (hs2 : IsSemiOrd2 R)
    (hqt : IsQuasiTrans R) (hls : IsLeftSerial R) (hrs : R.IsSerial) :
    R.IsTrans ∨ IsIncompTrans R ∨ IsDense R := by
  classical
  by_contra hnot; rcases not_or.mp hnot with ⟨hntr, hnot⟩; rcases not_or.mp hnot with ⟨hnit, hnd⟩
  have s1 := isSemiOrd1_iff.mp hs1
  obtain ⟨x, a, z, hxz, hzx_not, hxa, haz, hxx_not, haa_not, hzz_not, hxz_ne, hax_ne, haz_ne⟩ :=
    exists_irrefl_incomp_of_not_isIncompTrans hs1 hs2 hnit
  obtain ⟨d, hda⟩ := isLeftSerial_iff.mp hls a
  obtain ⟨f, haf⟩ := isSerial_iff.mp hrs a
  have had_not : (a, d) ∉ R := fun had ↦ not_symm_mem_incomp_mid hcard hs1 hls hrs hnd
    hxz hxa haz hxx_not haa_not hzz_not hzx_not hxz_ne hax_ne haz_ne hda had
  have hfa_not : (f, a) ∉ R := fun hfa ↦ not_symm_mem_incomp_mid hcard hs1 hls hrs hnd
    hxz hxa haz hxx_not haa_not hzz_not hzx_not hxz_ne hax_ne haz_ne hfa haf
  have hdf_ne : d ≠ f := fun h ↦ had_not (h ▸ haf)
  have hfd_not : (f, d) ∉ R := (isQuasiTrans_iff.mp hqt hda had_not haf hfa_not).2
  have hdz : (d, z) ∈ R := s1 hda hxa.2 hxa.1 hxz
  have hxf : (x, f) ∈ R := s1 hxz haz.2 haz.1 haf
  have hdf : (d, f) ∈ R := pivot_of_not_refl hs1 haa_not hda haf
  have hX := mem_five_of_enatCard_le_five hcard hax_ne.symm hxz_ne
    (fun h ↦ hxa.1 (h ▸ hda)) (fun h ↦ hxa.2 (h ▸ haf))
    haz_ne (fun h ↦ haa_not (h ▸ hda)) (fun h ↦ haa_not (h ▸ haf))
    (fun h ↦ haz.2 (h ▸ hda)) (fun h ↦ haz.1 (h ▸ haf)) hdf_ne
  have hdd : (d, d) ∈ R := by
    by_contra hdd_not; obtain ⟨u, hud⟩ := isLeftSerial_iff.mp hls d
    rcases hX u with rfl | rfl | rfl | rfl | rfl
    exacts [hxa.1 (pivot_of_not_refl hs1 hdd_not hud hda), had_not hud,
      haz.2 (pivot_of_not_refl hs1 hdd_not hud hda), hdd_not hud, hfd_not hud]
  have hff : (f, f) ∈ R := by
    by_contra hff_not; obtain ⟨v, hfv⟩ := isSerial_iff.mp hrs f
    rcases hX v with rfl | rfl | rfl | rfl | rfl
    exacts [hxa.2 (pivot_of_not_refl hs1 hff_not haf hfv), hfa_not hfv,
      haz.1 (pivot_of_not_refl hs1 hff_not haf hfv), hfd_not hfv, hff_not hfv]
  have hxz_nomid : ∀ m : X, (x, m) ∈ R → (m, z) ∉ R := fun m hxm hmz ↦
    hnd (isDense_of_two_loops_and_mid hX hxx_not haa_not hzz_not hzx_not hxa haz hdd hff hxm hmz)
  have hxd_not : (x, d) ∉ R := fun hxd ↦ hxz_nomid d hxd hdz
  have hfz_not : (f, z) ∉ R := fun hfz ↦ hxz_nomid f hxf hfz
  exact hntr (isTrans_of_source_sink_incomp5 hX haa_not hxz hzx_not hxa haz
    ((comp_of_loop_of_isSemiOrd2 hs2 hdd x).resolve_left hxd_not) hda hdz hdd hdf hxf haf
    ((comp_of_loop_of_isSemiOrd2 hs2 hff z).resolve_right hfz_not) hxd_not had_not
    (fun hzd ↦ hxd_not (pivot_of_not_refl hs1 hzz_not hxz hzd)) hfd_not
    (fun hfx ↦ hfz_not (pivot_of_not_refl hs1 hxx_not hfx hxz)) hfa_not hfz_not)

end SemiOrd1SemiOrd2Thresholds
end Papers.arxiv_1806_05036
