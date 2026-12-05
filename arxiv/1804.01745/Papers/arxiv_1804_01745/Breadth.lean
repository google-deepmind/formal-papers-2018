module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Skutin, "Proof of a Conjecture of
   Wiegold", arXiv:1804.01745v1, https://arxiv.org/abs/1804.01745. Original paper copyright (c)
   2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.TwoStepCentralizer
public import Mathlib.Data.Nat.Log

import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Group

/-!
# Element Breadth and Preliminary Lemmas for Finite $p$-Groups

For a prime $p$ and a finite $p$-group $G$, the *breadth* $b(x)$ (`breadth p x`) of an element
$x \in G$ is the exponent of $p$ in the centralizer index $[G : C_G(x)] = p^{b(x)}$, and the
*relative breadth* $b_H(g)$ (`relBreadth p H g`) with respect to a subgroup $H \le G$ is defined by
$[H : C_H(g)] = p^{b_H(g)}$.

This module develops the breadth and relative-breadth API under standard Lean axioms, proves the
preliminary commutator-order and proper-subgroup covering results of Section 2 of Skutin's paper,
and establishes the index-$p$ modular-centralizer and maximal-subgroup selection lemmas used in the
inductive proof of Wiegold's conjecture and its $p$-subgroup generalizations.

## Main declarations

* `Papers.arxiv_1804_01745.breadth`, `Papers.arxiv_1804_01745.relBreadth`: element breadth
  $b(x) = \log_p [G : C_G(x)]$ and relative breadth $b_H(g) = \log_p [H : C_H(g)]$, together with
  `pow_breadth`, `pow_relBreadth`, `breadth_eq_iff`, `relBreadth_eq_iff`, `breadth_le_iff`,
  `le_breadth_iff`, `breadth_eq_zero_iff_mem_center`, `relBreadth_eq_zero_iff`,
  `relBreadth_le_breadth`, `breadth_coe_le`, `pow_log_card_commutator`,
  `natCard_commutator_le_pow_iff`, `pow_lt_natCard_commutator_iff`,
  `natCard_commutator_subgroup`, `log_card_commutator_eq_zero_of_isMulCommutative`, and
  `log_card_commutator_eq_zero_of_isCyclic`.
* `Papers.arxiv_1804_01745.normal_of_index_eq_prime`,
  `Papers.arxiv_1804_01745.commutator_normal_of_index_eq_prime`,
  `Papers.arxiv_1804_01745.log_card_commutator_le_breadth_add_of_index_eq_prime`: for a subgroup
  $C \le G$ of index $p$ in a finite $p$-group $G$ and $g \in G \setminus C$,
  $\log_p |G'| \le b(g) + \log_p |C'|$.
* `Papers.arxiv_1804_01745.commutator_eq_bot_of_index_center_le_prime`,
  `Papers.arxiv_1804_01745.log_card_commutator_eq_zero_of_index_center_le_prime`,
  `Papers.arxiv_1804_01745.log_card_commutator_le_one_of_index_center_le_sq`: if
  $[G : Z(G)] \le p$ then $G' = \bot$ and $\log_p |G'| = 0$; if $[G : Z(G)] \le p^2$ in a finite
  $p$-group $G$, then $\log_p |G'| \le 1$.
* `Papers.arxiv_1804_01745.iUnion_proper_subgroup_ne_univ_of_card_le`,
  `Papers.arxiv_1804_01745.exists_notMem_iUnion_of_card_le`,
  `Papers.arxiv_1804_01745.closure_compl_iUnion_eq_top_of_card_lt`,
  `Papers.arxiv_1804_01745.index_eq_prime_of_prime_proper_subgroup_cover`,
  `Papers.arxiv_1804_01745.index_eq_prime_of_succ_prime_subgroup_cover`,
  `Papers.arxiv_1804_01745.closure_compl_iUnion_eq_top_of_exists_sq_le_index`,
  `Papers.arxiv_1804_01745.eq_two_and_index_eq_two_of_three_subgroup_cover`: proper-subgroup
  covering and complement-generation theorems for finite $p$-groups.
* `Papers.arxiv_1804_01745.relCommCentralizer`,
  `Papers.arxiv_1804_01745.breadth_lt_of_notMem_relCommCentralizer`,
  `Papers.arxiv_1804_01745.commutator_eq_of_relCommCentralizer_eq_top`,
  `Papers.arxiv_1804_01745.natCard_commutator_eq_of_relCommCentralizer_eq_top`,
  `Papers.arxiv_1804_01745.log_card_commutator_le_succ_of_relCommCentralizer_index_eq_prime`:
  the subgroup $Y = \{c \in C \mid \forall g \in G,\, [c, g] \in C'\} \le C$ and its breadth-drop
  and commutator bounds.
* `Papers.arxiv_1804_01745.exists_isCoatom_le_of_ne_top`,
  `Papers.arxiv_1804_01745.exists_le_and_index_eq_prime_of_ne_top`,
  `Papers.arxiv_1804_01745.exists_ne_isCoatom_of_not_isCyclic`,
  `Papers.arxiv_1804_01745.exists_index_eq_prime_inf_le_and_forall_ne`,
  `Papers.arxiv_1804_01745.exists_index_eq_prime_inf_eq`,
  `Papers.arxiv_1804_01745.exists_index_eq_prime_inf_eq_of_mem_range`: maximal-subgroup and
  index-$p$ subgroup selection lemmas.

## Source correspondence

* `main.tex` (`arXiv:1804.01745v1`):
  * Line 36 (Section 1): definition of element breadth `breadth` ($[G : C_G(x)] = p^{b(x)}$).
  * Line 66 (Section 2): definition of relative breadth `relBreadth` ($[H : C_H(g)] = p^{b_H(g)}$)
    and `relBreadth_top` ($b(g) = b_G(g)$).
  * Lines 70–87 (Lemma 2.1): `log_card_commutator_le_breadth_add_of_index_eq_prime`.
  * Lines 91–95 (Lemma 2.2): `log_card_commutator_le_one_of_index_center_le_sq`.
  * Lines 97–101 (Lemma 2.3) and general $p$-group covering counterparts used in Theorems 2.2–2.3:
    `eq_two_and_index_eq_two_of_three_subgroup_cover`,
    `iUnion_proper_subgroup_ne_univ_of_card_le`,
    `index_eq_prime_of_prime_proper_subgroup_cover`,
    `index_eq_prime_of_succ_prime_subgroup_cover`.
  * Lines 105, 125–130 (Section 2, index-$p$ subgroup $C$ and modular centralizer $Y$):
    `relCommCentralizer`, `breadth_lt_of_notMem_relCommCentralizer`,
    `commutator_eq_of_relCommCentralizer_eq_top`,
    `log_card_commutator_le_succ_of_relCommCentralizer_index_eq_prime`,
    `exists_isCoatom_le_of_ne_top`, `exists_ne_isCoatom_of_not_isCyclic`,
    `exists_index_eq_prime_inf_le_and_forall_ne`.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_1804_01745

/-! ### 1. Element Breadth and Relative Breadth -/

/-- The breadth $b(x) = \log_p [G : C_G(x)]$ of an element $x \in G$ with respect to $p$. In a
finite $p$-group ($p$ prime), this is the unique $b \in \mathbb{N}$ with
$[G : C_G(x)] = p^b$. -/
@[expose] noncomputable def breadth (p : ℕ) {G : Type*} [Group G] (x : G) : ℕ :=
  Nat.log p (Subgroup.centralizer ({x} : Set G)).index

/-- Unfolding equation for `breadth`. -/
theorem breadth_def (p : ℕ) {G : Type*} [Group G] (x : G) :
    breadth p x = Nat.log p (Subgroup.centralizer ({x} : Set G)).index :=
  rfl

/-- The relative breadth $b_H(g) = \log_p [H : C_H(g)]$ of an element $g \in G$ with respect to a
subgroup $H \le G$ and base $p$. -/
@[expose] noncomputable def relBreadth (p : ℕ) {G : Type*} [Group G] (H : Subgroup G)
    (g : G) : ℕ :=
  Nat.log p ((Subgroup.centralizer ({g} : Set G)).relIndex H)

/-- Unfolding equation for `relBreadth`. -/
theorem relBreadth_def (p : ℕ) {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    relBreadth p H g = Nat.log p ((Subgroup.centralizer ({g} : Set G)).relIndex H) :=
  rfl

/-- Relative breadth with respect to the whole group $\top$ equals ordinary element breadth. -/
@[simp]
theorem relBreadth_top (p : ℕ) {G : Type*} [Group G] (g : G) :
    relBreadth p (⊤ : Subgroup G) g = breadth p g := by
  rw [relBreadth, Subgroup.relIndex_top_right, breadth]

/-- The intrinsic breadth of $x \in H$ in the group $H$ coincides with its relative breadth
$b_H(x)$ as an element of the ambient group $G$. -/
@[simp]
theorem breadth_coe_subgroup (p : ℕ) {G : Type*} [Group G] (H : Subgroup G) (x : H) :
    breadth p x = relBreadth p H (x : G) := by
  have hsub : Subgroup.centralizer ({x} : Set H) =
      (Subgroup.centralizer ({(x : G)} : Set G)).subgroupOf H := by
    ext y
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_subgroupOf,
      Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, commute_iff_eq,
      Subtype.ext_iff, Subgroup.coe_mul, Subgroup.coe_mul]
  rw [breadth, hsub, relBreadth, Subgroup.relIndex]

/-- The identity element has breadth $0$. -/
@[simp]
theorem breadth_one (p : ℕ) {G : Type*} [Group G] : breadth p (1 : G) = 0 := by
  have htop : Subgroup.centralizer ({(1 : G)} : Set G) = ⊤ := by
    ext g
    simp [Subgroup.mem_centralizer_singleton_iff]
  rw [breadth, htop, Subgroup.index_top, Nat.log_one_right]

/-- The identity element has relative breadth $0$ with respect to every subgroup $H \le G$. -/
@[simp]
theorem relBreadth_one (p : ℕ) {G : Type*} [Group G] (H : Subgroup G) :
    relBreadth p H (1 : G) = 0 := by
  have htop : Subgroup.centralizer ({(1 : G)} : Set G) = ⊤ := by
    ext g
    simp [Subgroup.mem_centralizer_singleton_iff]
  rw [relBreadth, htop, Subgroup.relIndex_top_left, Nat.log_one_right]

/-- Group isomorphisms preserve element breadth. -/
theorem breadth_congr {p : ℕ} {G H : Type*} [Group G] [Group H] (e : G ≃* H) (x : G) :
    breadth p (e x) = breadth p x := by
  have hcomap : (Subgroup.centralizer ({e x} : Set H)).comap e.toMonoidHom =
      Subgroup.centralizer ({x} : Set G) := by
    ext g
    simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
      Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, ← map_mul, e.injective.eq_iff]
  rw [breadth, breadth, ← hcomap, Subgroup.index_comap_of_surjective _ e.surjective]

/-- The cardinality of the subgroup commutator $|[C, C]|$ in an ambient group $G$ equals the
cardinality of the intrinsic commutator subgroup $|C'|$. -/
@[simp]
theorem natCard_commutator_subgroup {G : Type*} [Group G] (C : Subgroup G) :
    Nat.card ↥⁅C, C⁆ = Nat.card (commutator C) := by
  have hmap : (commutator C).map C.subtype = ⁅C, C⁆ := by
    rw [_root_.commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, C.range_subtype]
  rw [← hmap]
  exact (Nat.card_congr
    (Subgroup.equivMapOfInjective (commutator C) C.subtype C.subtype_injective).toEquiv).symm

private lemma pow_log_eq_self_of_dvd_pow {p n m : ℕ} (hp : p.Prime) (hdvd : n ∣ p ^ m) :
    p ^ Nat.log p n = n := by
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  rw [Nat.log_pow hp.one_lt]

private lemma relIndex_le_index_of_finite {G : Type*} [Group G] [Finite G] (K H : Subgroup G) :
    K.relIndex H ≤ K.index := by
  rw [← K.relIndex_top_right]
  exact K.relIndex_le_of_le_right le_top (K.relIndex_top_right.symm ▸ Subgroup.index_ne_zero)

section FinitePGroupBreadth

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- In a finite $p$-group $G$, $p^{b(x)} = [G : C_G(x)]$. -/
theorem pow_breadth (hG : IsPGroup p G) (x : G) :
    p ^ breadth p x = (Subgroup.centralizer ({x} : Set G)).index := by
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hG
  exact pow_log_eq_self_of_dvd_pow Fact.out
    (hm ▸ (Subgroup.centralizer ({x} : Set G)).index_dvd_card)

/-- In a finite $p$-group $G$, $p^{b_H(g)} = [H : C_H(g)]$ for every subgroup $H \le G$. -/
theorem pow_relBreadth (hG : IsPGroup p G) (H : Subgroup G) (g : G) :
    p ^ relBreadth p H g = (Subgroup.centralizer ({g} : Set G)).relIndex H := by
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hG
  have hdvd : (Subgroup.centralizer ({g} : Set G)).relIndex H ∣ p ^ m :=
    (((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index_dvd_card).trans
      (hm ▸ Subgroup.card_subgroup_dvd_card H)
  exact pow_log_eq_self_of_dvd_pow Fact.out hdvd

/-- Defining equation for element breadth in a finite $p$-group: $b(x) = b$ if and only if
$[G : C_G(x)] = p^b$. -/
theorem breadth_eq_iff (hG : IsPGroup p G) (x : G) (b : ℕ) :
    breadth p x = b ↔ (Subgroup.centralizer ({x} : Set G)).index = p ^ b := by
  rw [← pow_breadth hG x, (Nat.pow_right_injective (Fact.out : p.Prime).two_le).eq_iff]

/-- Defining equation for relative breadth in a finite $p$-group: $b_H(g) = b$ if and only if
$[H : C_H(g)] = p^b$. -/
theorem relBreadth_eq_iff (hG : IsPGroup p G) (H : Subgroup G) (g : G) (b : ℕ) :
    relBreadth p H g = b ↔ (Subgroup.centralizer ({g} : Set G)).relIndex H = p ^ b := by
  rw [← pow_relBreadth hG H g, (Nat.pow_right_injective (Fact.out : p.Prime).two_le).eq_iff]

/-- Upper bound characterization of breadth in a finite $p$-group: $b(x) \le b$ if and only if
$[G : C_G(x)] \le p^b$. -/
theorem breadth_le_iff (hG : IsPGroup p G) (x : G) (b : ℕ) :
    breadth p x ≤ b ↔ (Subgroup.centralizer ({x} : Set G)).index ≤ p ^ b := by
  rw [← pow_breadth hG x, Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt]

/-- Lower bound characterization of breadth in a finite $p$-group: $b \le b(x)$ if and only if
$p^b \le [G : C_G(x)]$. -/
theorem le_breadth_iff (hG : IsPGroup p G) (x : G) (b : ℕ) :
    b ≤ breadth p x ↔ p ^ b ≤ (Subgroup.centralizer ({x} : Set G)).index := by
  rw [← pow_breadth hG x, Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt]

/-- In a finite $p$-group $G$, an element $x$ has breadth $0$ if and only if $x \in Z(G)$. -/
theorem breadth_eq_zero_iff_mem_center (hG : IsPGroup p G) (x : G) :
    breadth p x = 0 ↔ x ∈ Subgroup.center G := by
  rw [breadth_eq_iff hG x 0, pow_zero, Subgroup.index_eq_one, Subgroup.eq_top_iff',
    Subgroup.mem_center_iff]
  refine forall_congr' fun g ↦ ?_
  rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, eq_comm]

/-- In a finite $p$-group $G$, an element $x \in H$ has relative breadth $b_H(x) = 0$ if and only
if $x \in Z(H)$. -/
theorem relBreadth_eq_zero_iff (hG : IsPGroup p G) (H : Subgroup G) (x : H) :
    relBreadth p H (x : G) = 0 ↔ x ∈ Subgroup.center H := by
  rw [← breadth_coe_subgroup, breadth_eq_zero_iff_mem_center (hG.to_subgroup H) x]

/-- Relative breadth with respect to any subgroup $H \le G$ of a finite $p$-group $G$ does not
exceed ambient breadth: $b_H(g) \le b(g)$. -/
theorem relBreadth_le_breadth (hG : IsPGroup p G) (H : Subgroup G) (g : G) :
    relBreadth p H g ≤ breadth p g := by
  rw [← Nat.pow_le_pow_iff_right (a := p) (Fact.out : p.Prime).one_lt,
    pow_relBreadth hG H g, pow_breadth hG g]
  exact relIndex_le_index_of_finite _ H

/-- Intrinsic breadth of $x \in H$ in a subgroup $H \le G$ of a finite $p$-group $G$ does not
exceed the breadth of $x$ in $G$. -/
theorem breadth_coe_le (hG : IsPGroup p G) (H : Subgroup G) (x : H) :
    breadth p x ≤ breadth p (x : G) := by
  rw [breadth_coe_subgroup]
  exact relBreadth_le_breadth hG H x

/-- In a finite $p$-group $G$, $p^{\log_p |G'|} = |G'|$. -/
theorem pow_log_card_commutator (hG : IsPGroup p G) :
    p ^ Nat.log p (Nat.card (commutator G)) = Nat.card (commutator G) := by
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hG
  exact pow_log_eq_self_of_dvd_pow Fact.out (hm ▸ Subgroup.card_subgroup_dvd_card (commutator G))

/-- In a finite $p$-group $G$, $|G'| \le p^m$ if and only if $\log_p |G'| \le m$. -/
theorem natCard_commutator_le_pow_iff (hG : IsPGroup p G) (m : ℕ) :
    Nat.card (commutator G) ≤ p ^ m ↔ Nat.log p (Nat.card (commutator G)) ≤ m := by
  conv_lhs => rw [← pow_log_card_commutator hG]
  exact Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt

/-- In a finite $p$-group $G$, $p^m < |G'|$ if and only if $m < \log_p |G'|$. -/
theorem pow_lt_natCard_commutator_iff (hG : IsPGroup p G) (m : ℕ) :
    p ^ m < Nat.card (commutator G) ↔ m < Nat.log p (Nat.card (commutator G)) := by
  conv_lhs => rw [← pow_log_card_commutator hG]
  exact Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt

end FinitePGroupBreadth

/-- In any commutative group $G$, $\log_p |G'| = 0$. -/
theorem log_card_commutator_eq_zero_of_isMulCommutative (p : ℕ) {G : Type*} [Group G]
    [IsMulCommutative G] :
    Nat.log p (Nat.card (commutator G)) = 0 := by
  have hbot : commutator G = ⊥ :=
    le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id G))
  rw [hbot, Subgroup.card_bot, Nat.log_one_right]

/-- In any cyclic group $G$, $\log_p |G'| = 0$. -/
theorem log_card_commutator_eq_zero_of_isCyclic (p : ℕ) {G : Type*} [Group G] [IsCyclic G] :
    Nat.log p (Nat.card (commutator G)) = 0 := by
  have : IsMulCommutative G := ⟨⟨(IsCyclic.commGroup (α := G)).mul_comm⟩⟩
  exact log_card_commutator_eq_zero_of_isMulCommutative p

/-! ### 2. Index-$p$ Normality and Commutator Bound via Breadth -/

/-- Every subgroup $C \le G$ of prime index $[G : C] = p$ in a finite $p$-group $G$ is normal in
$G$. -/
theorem normal_of_index_eq_prime {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {C : Subgroup G} (hC : C.index = p) : C.Normal := by
  have : Group.IsNilpotent G := hG.isNilpotent
  exact (hG.normal_and_index_eq_prime_of_isCoatom
    (Subgroup.isCoatom_of_index_prime (hC ▸ Fact.out))).1

/-- For any subgroup $C \le G$ of prime index $[G : C] = p$ in a finite $p$-group $G$, the derived
subgroup $[C, C]$ is normal in $G$. -/
theorem commutator_normal_of_index_eq_prime {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) {C : Subgroup G} (hC : C.index = p) : ⁅C, C⁆.Normal := by
  have : C.Normal := normal_of_index_eq_prime hG hC
  infer_instance

private lemma exists_mem_mul_zpow_of_index_eq_prime {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {C : Subgroup G} [C.Normal] (hC : C.index = p) {z : G} (hz : z ∉ C) (g : G) :
    ∃ c ∈ C, ∃ m : ℤ, g = c * z ^ m := by
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (G ⧸ C) = p := C.index_eq_card.symm.trans hC
  have : Finite (G ⧸ C) := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  let q : G ⧸ C := QuotientGroup.mk z
  have hq_ne : q ≠ 1 := mt (QuotientGroup.eq_one_iff z).mp hz
  have hord : orderOf q = p := orderOf_eq_prime (hcard ▸ pow_card_eq_one' (x := q)) hq_ne
  have hzpow : Subgroup.zpowers q = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])
  have hmem : (QuotientGroup.mk g : G ⧸ C) ∈ Subgroup.zpowers q := hzpow.symm ▸ Subgroup.mem_top _
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hc : g * (z ^ m)⁻¹ ∈ C := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' C (g * (z ^ m)⁻¹) = 1
    rw [map_mul, map_inv, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      show (QuotientGroup.mk (z ^ m) : G ⧸ C) = q ^ m from rfl, hm, mul_inv_cancel]
  exact ⟨g * (z ^ m)⁻¹, hc, m, (inv_mul_cancel_right g (z ^ m)).symm⟩

private lemma natCard_comap_mk'_commutator {G : Type*} [Group G] (C : Subgroup G)
    [⁅C, C⁆.Normal] (I : Subgroup (G ⧸ ⁅C, C⁆)) :
    Nat.card ↥(I.comap (QuotientGroup.mk' ⁅C, C⁆)) =
      Nat.card (commutator C) * Nat.card ↥I := by
  let π : G →* G ⧸ ⁅C, C⁆ := QuotientGroup.mk' ⁅C, C⁆
  let ψ : ↥(I.comap π) →* ↥I :=
    { toFun := fun x ↦ ⟨π x.1, x.2⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun x y ↦ Subtype.ext (map_mul π x.1 y.1) }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective ⁅C, C⁆ q
    exact ⟨⟨x, hq⟩, rfl⟩
  have hker_card : Nat.card ↥ψ.ker = Nat.card ↥⁅C, C⁆ := by
    let toKer : ↥⁅C, C⁆ → ↥ψ.ker := fun z ↦
      have hπz : π z.1 = 1 := (QuotientGroup.eq_one_iff z.1).mpr z.2
      ⟨⟨z.1, by change π z.1 ∈ I; rw [hπz]; exact one_mem I⟩, Subtype.ext hπz⟩
    have hbij : Function.Bijective toKer :=
      ⟨fun z₁ z₂ h ↦ Subtype.ext (congrArg (fun u : ↥ψ.ker ↦ u.1.1) h),
        fun x ↦ ⟨⟨x.1.1, (QuotientGroup.eq_one_iff x.1.1).mp (congrArg Subtype.val x.2)⟩,
          Subtype.ext (Subtype.ext rfl)⟩⟩
    exact (Nat.card_congr (Equiv.ofBijective toKer hbij)).symm
  have hrange_card : Nat.card ↥ψ.range = Nat.card ↥I := by
    rw [MonoidHom.range_eq_top.mpr hψ_surj, Subgroup.card_top]
  have hmul := ψ.ker.card_mul_index
  rw [Subgroup.index_ker, hker_card, natCard_commutator_subgroup, hrange_card] at hmul
  exact hmul.symm

private lemma commutator_le_comap_range_of_index_eq_prime {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] {C : Subgroup G} [hCN : C.Normal] (hC : C.index = p)
    {g : G} (hg : g ∉ C) (φ : C →* G ⧸ ⁅C, C⁆)
    (hφ : ∀ c : C, φ c = QuotientGroup.mk' ⁅C, C⁆ ⁅g, (c : G)⁆) :
    commutator G ≤ φ.range.comap (QuotientGroup.mk' ⁅C, C⁆) := by
  let Q := G ⧸ ⁅C, C⁆
  let π : G →* Q := QuotientGroup.mk' ⁅C, C⁆
  let gbar : Q := π g
  let I : Subgroup Q := φ.range
  have hπ_comm : ∀ {a b : G}, a ∈ C → b ∈ C → Commute (π a) (π b) := fun ha hb ↦
    commutatorElement_eq_one_iff_commute.mp <| by
      rw [← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.commutator_mem_commutator ha hb
  have hI_mem_C : ∀ {u : Q}, u ∈ I → ∃ c ∈ C, π c = u := by
    rintro _ ⟨c, rfl⟩
    rw [hφ]
    refine ⟨⁅g, (c : G)⁆, ?_, rfl⟩
    rw [commutatorElement_def]
    exact mul_mem (hCN.conj_mem c.1 c.2 g) (inv_mem c.2)
  have hI_conj_zpow : ∀ (m : ℤ) {u : Q}, u ∈ I → gbar ^ m * u * (gbar ^ m)⁻¹ ∈ I := by
    rintro m _ ⟨c, rfl⟩
    have hid_eq : g ^ m * ⁅g, (c : G)⁆ * (g ^ m)⁻¹ = ⁅g, g ^ m * (c : G) * (g ^ m)⁻¹⁆ := by
      have hcomm_gm : g ^ m * g = g * g ^ m := (Commute.refl g).zpow_left m
      have hcomm_gminv : (g ^ m)⁻¹ * g⁻¹ = g⁻¹ * (g ^ m)⁻¹ :=
        ((Commute.refl g).zpow_left m).inv_left.inv_right
      calc
        g ^ m * ⁅g, (c : G)⁆ * (g ^ m)⁻¹
            = (g ^ m * g) * (c : G) * (g⁻¹ * (g ^ m)⁻¹) *
                (g ^ m * (c : G)⁻¹ * (g ^ m)⁻¹) := by group
        _ = (g * g ^ m) * (c : G) * ((g ^ m)⁻¹ * g⁻¹) *
              (g ^ m * (c : G)⁻¹ * (g ^ m)⁻¹) := by rw [hcomm_gm, hcomm_gminv]
        _ = ⁅g, g ^ m * (c : G) * (g ^ m)⁻¹⁆ := by group
    refine ⟨⟨g ^ m * (c : G) * (g ^ m)⁻¹, hCN.conj_mem c.1 c.2 (g ^ m)⟩, ?_⟩
    rw [hφ, hφ]
    change π ⁅g, g ^ m * (c : G) * (g ^ m)⁻¹⁆ = gbar ^ m * π ⁅g, (c : G)⁆ * (gbar ^ m)⁻¹
    rw [← hid_eq, map_mul, map_mul, map_inv, map_zpow]
  have hIN : I.Normal := by
    refine ⟨fun u hu q ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective ⁅C, C⁆ q
    obtain ⟨c₀, hc₀, m, rfl⟩ := exists_mem_mul_zpow_of_index_eq_prime hC hg x
    have hinner : gbar ^ m * u * (gbar ^ m)⁻¹ ∈ I := hI_conj_zpow m hu
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := hI_mem_C hinner
    have hcalc : π (c₀ * g ^ m) * u * (π (c₀ * g ^ m))⁻¹ =
        π c₀ * (gbar ^ m * u * (gbar ^ m)⁻¹) * (π c₀)⁻¹ := by
      simp only [gbar, map_mul, map_zpow]
      group
    rw [hcalc, ← hc₁_eq, (hπ_comm hc₀ hc₁).eq, mul_inv_cancel_right, hc₁_eq]
    exact hinner
  let ρ : Q →* Q ⧸ I := QuotientGroup.mk' I
  have hρ_comm_gbar : ∀ c ∈ C, Commute (ρ (π c)) (ρ gbar) := by
    intro c hc
    apply Commute.symm
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, ← map_commutatorElement]
    exact ⟨⟨c, hc⟩, hφ ⟨c, hc⟩⟩
  have hQI_comm : IsMulCommutative (Q ⧸ I) := by
    refine ⟨⟨fun q₁ q₂ ↦ ?_⟩⟩
    obtain ⟨y₁, rfl⟩ := QuotientGroup.mk'_surjective I q₁
    obtain ⟨y₂, rfl⟩ := QuotientGroup.mk'_surjective I q₂
    obtain ⟨x₁, rfl⟩ := QuotientGroup.mk'_surjective ⁅C, C⁆ y₁
    obtain ⟨x₂, rfl⟩ := QuotientGroup.mk'_surjective ⁅C, C⁆ y₂
    obtain ⟨c₁, hc₁, m₁, rfl⟩ := exists_mem_mul_zpow_of_index_eq_prime hC hg x₁
    obtain ⟨c₂, hc₂, m₂, rfl⟩ := exists_mem_mul_zpow_of_index_eq_prime hC hg x₂
    change ρ (π (c₁ * g ^ m₁)) * ρ (π (c₂ * g ^ m₂)) =
      ρ (π (c₂ * g ^ m₂)) * ρ (π (c₁ * g ^ m₁))
    simp only [map_mul, map_zpow]
    have hc1c2 : Commute (ρ (π c₁)) (ρ (π c₂)) := (hπ_comm hc₁ hc₂).map ρ
    have hc1g2 : Commute (ρ (π c₁)) (ρ gbar ^ m₂) := (hρ_comm_gbar c₁ hc₁).zpow_right m₂
    have hg1c2 : Commute (ρ gbar ^ m₁) (ρ (π c₂)) := (hρ_comm_gbar c₂ hc₂).symm.zpow_left m₁
    have hg1g2 : Commute (ρ gbar ^ m₁) (ρ gbar ^ m₂) :=
      ((Commute.refl (ρ gbar)).zpow_left m₁).zpow_right m₂
    exact (hc1c2.mul_right hc1g2).mul_left (hg1c2.mul_right hg1g2)
  have hcommQ_le_I : commutator Q ≤ I := by
    have hle := Group.Abelianization.commutator_le_ker ρ
    rwa [QuotientGroup.ker_mk'] at hle
  rw [← Subgroup.map_le_iff_le_comap]
  calc
    (commutator G).map π = ⁅(⊤ : Subgroup G).map π, (⊤ : Subgroup G).map π⁆ := by
      rw [_root_.commutator_def, Subgroup.map_commutator]
    _ ≤ ⁅(⊤ : Subgroup Q), (⊤ : Subgroup Q)⁆ := Subgroup.commutator_mono le_top le_top
    _ = commutator Q := _root_.commutator_def Q ▸ rfl
    _ ≤ I := hcommQ_le_I

/-- In a finite $p$-group $G$, if $C \le G$ has index $p$ and $g \in G \setminus C$, then
$\log_p |G'| \le b(g) + \log_p |C'|$. -/
theorem log_card_commutator_le_breadth_add_of_index_eq_prime
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {C : Subgroup G} (hC : C.index = p)
    {g : G} (hg : g ∉ C) :
    Nat.log p (Nat.card (commutator G)) ≤
      breadth p g + Nat.log p (Nat.card (commutator C)) := by
  have hp : p.Prime := Fact.out
  have hCN : C.Normal := normal_of_index_eq_prime hG hC
  let π : G →* G ⧸ ⁅C, C⁆ := QuotientGroup.mk' ⁅C, C⁆
  have hπ_comm : ∀ {a b : G}, a ∈ C → b ∈ C → Commute (π a) (π b) := fun ha hb ↦
    commutatorElement_eq_one_iff_commute.mp <| by
      rw [← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.commutator_mem_commutator ha hb
  have hcomm_mem_C : ∀ {c : G}, c ∈ C → ⁅g, c⁆ ∈ C := fun hc ↦ by
    rw [commutatorElement_def]
    exact mul_mem (hCN.conj_mem _ hc g) (inv_mem hc)
  let φ : C →* G ⧸ ⁅C, C⁆ :=
    { toFun := fun c ↦ π ⁅g, (c : G)⁆
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hxy : ⁅g, (x : G) * (y : G)⁆ =
            ⁅g, (x : G)⁆ * ((x : G) * ⁅g, (y : G)⁆ * (x : G)⁻¹) := by group
        rw [Subgroup.coe_mul, hxy, map_mul, map_mul, map_mul, map_inv,
          (hπ_comm x.2 (hcomm_mem_C y.2)).eq, mul_inv_cancel_right] }
  have hcommG_le : commutator G ≤ φ.range.comap π :=
    commutator_le_comap_range_of_index_eq_prime hC hg φ (fun _ ↦ rfl)
  have hcard_I : Nat.card ↥φ.range ≤ p ^ breadth p g := by
    let K : Subgroup C := (Subgroup.centralizer ({g} : Set G)).subgroupOf C
    have hK_le : K ≤ φ.ker := fun c hc ↦ by
      have hgc : g * (c : G) = (c : G) * g :=
        (Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_subgroupOf.mp hc)).symm
      change π ⁅g, (c : G)⁆ = 1
      rw [commutatorElement_eq_one_iff_mul_comm.mpr hgc, map_one]
    have hker_le : φ.ker.index ≤ K.index := by
      have hmul := K.relIndex_mul_index hK_le
      have hpos : 0 < K.relIndex φ.ker := Subgroup.index_pos
      nlinarith
    calc
      Nat.card ↥φ.range = φ.ker.index := (Subgroup.index_ker φ).symm
      _ ≤ K.index := hker_le
      _ = (Subgroup.centralizer ({g} : Set G)).relIndex C := rfl
      _ ≤ (Subgroup.centralizer ({g} : Set G)).index := relIndex_le_index_of_finite _ C
      _ = p ^ breadth p g := (pow_breadth hG g).symm
  have hpow_le :
      p ^ Nat.log p (Nat.card (commutator G)) ≤
        p ^ (breadth p g + Nat.log p (Nat.card (commutator C))) := by
    calc
      p ^ Nat.log p (Nat.card (commutator G))
          = Nat.card (commutator G) := pow_log_card_commutator hG
      _ ≤ Nat.card ↥(φ.range.comap π) := Subgroup.card_le_of_le hcommG_le
      _ = Nat.card (commutator C) * Nat.card ↥φ.range :=
            natCard_comap_mk'_commutator C φ.range
      _ = Nat.card ↥φ.range * p ^ Nat.log p (Nat.card (commutator C)) := by
            rw [mul_comm, pow_log_card_commutator (hG.to_subgroup C)]
      _ ≤ p ^ breadth p g * p ^ Nat.log p (Nat.card (commutator C)) :=
            Nat.mul_le_mul_right _ hcard_I
      _ = p ^ (breadth p g + Nat.log p (Nat.card (commutator C))) := (pow_add _ _ _).symm
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le

/-! ### 3. Central-Index Bound on the Derived Subgroup -/

private lemma prime_le_index_of_ne_top {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {H : Subgroup G} (hH : H ≠ ⊤) : p ≤ H.index := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hG
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp (hm ▸ H.index_dvd_card)
  have hk_ne : k ≠ 0 := fun h0 ↦ hH (Subgroup.index_eq_one.mp (by rw [hk, h0, pow_zero]))
  calc
    p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.pos_of_ne_zero hk_ne)
    _ = H.index := hk.symm

/-- Every proper subgroup $H \ne \top$ of a finite group $G$ is contained in a maximal proper
subgroup (`IsCoatom`). -/
theorem exists_isCoatom_le_of_ne_top {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : H ≠ ⊤) :
    ∃ M : Subgroup G, H ≤ M ∧ IsCoatom M := by
  obtain ⟨M, hM, hHM⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  exact ⟨M, hHM, hM⟩

/-- Every proper subgroup $H \ne \top$ of a finite $p$-group $G$ is contained in a normal subgroup
$M \trianglelefteq G$ of prime index $[G : M] = p$. -/
theorem exists_le_and_index_eq_prime_of_ne_top {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) {H : Subgroup G} (hH : H ≠ ⊤) :
    ∃ M : Subgroup G, H ≤ M ∧ M.Normal ∧ M.index = p := by
  have : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨M, hHM, hM⟩ := exists_isCoatom_le_of_ne_top hH
  exact ⟨M, hHM, hG.normal_and_index_eq_prime_of_isCoatom hM⟩

/-- In a finite $p$-group $G$, if $[G : Z(G)] \le p$, then $G$ is commutative and $G' = \bot$. -/
theorem commutator_eq_bot_of_index_center_le_prime {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) (hZ : (Subgroup.center G).index ≤ p) :
    commutator G = ⊥ := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hG
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp (hm ▸ (Subgroup.center G).index_dvd_card)
  have hk_le : k ≤ 1 := by
    rw [hk] at hZ
    nth_rw 2 [← pow_one p] at hZ
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hZ
  have hcyc : IsCyclic (G ⧸ Subgroup.center G) := by
    have hcard : Nat.card (G ⧸ Subgroup.center G) = p ^ k :=
      (Subgroup.center G).index_eq_card.symm.trans hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le with rfl | rfl
    · have : Subsingleton (G ⧸ Subgroup.center G) :=
        Finite.card_le_one_iff_subsingleton.mp (by rw [hcard, pow_zero])
      infer_instance
    · rw [pow_one] at hcard
      exact isCyclic_of_prime_card hcard
  have hcomm : IsMulCommutative G :=
    MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
      (QuotientGroup.mk' (Subgroup.center G)) (by rw [QuotientGroup.ker_mk'])
  exact le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id G))

/-- In a finite $p$-group $G$, if $[G : Z(G)] \le p$, then $\log_p |G'| = 0$. -/
theorem log_card_commutator_eq_zero_of_index_center_le_prime {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (hG : IsPGroup p G) (hZ : (Subgroup.center G).index ≤ p) :
    Nat.log p (Nat.card (commutator G)) = 0 := by
  rw [commutator_eq_bot_of_index_center_le_prime hG hZ, Subgroup.card_bot, Nat.log_one_right]

/-- In a finite $p$-group $G$, if $[G : Z(G)] \le p^2$, then $\log_p |G'| \le 1$. -/
theorem log_card_commutator_le_one_of_index_center_le_sq
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (hZ : (Subgroup.center G).index ≤ p ^ 2) :
    Nat.log p (Nat.card (commutator G)) ≤ 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hG
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp (hm ▸ (Subgroup.center G).index_dvd_card)
  have hk_le : k ≤ 2 := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hk ▸ hZ)
  by_cases hk1 : k ≤ 1
  · have hZ1 : (Subgroup.center G).index ≤ p := by
      rw [hk]
      calc
        p ^ k ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos hk1
        _ = p := pow_one p
    rw [log_card_commutator_eq_zero_of_index_center_le_prime hG hZ1]
    exact Nat.zero_le 1
  · have hk2 : k = 2 := by omega
    subst hk2
    let Z := Subgroup.center G
    let Q := G ⧸ Z
    let π : G →* Q := QuotientGroup.mk' Z
    have hQ : IsPGroup p Q := hG.to_quotient Z
    have hcardQ : Nat.card Q = p ^ 2 := Z.index_eq_card.symm.trans hk
    have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by
      rw [hcardQ]
      exact one_lt_pow₀ hp.one_lt (by omega))
    obtain ⟨M, -, -, hMidx⟩ := exists_le_and_index_eq_prime_of_ne_top hQ
      (bot_ne_top : (⊥ : Subgroup Q) ≠ ⊤)
    let C : Subgroup G := M.comap π
    have hCidx : C.index = p :=
      (M.index_comap_of_surjective (QuotientGroup.mk'_surjective Z)).trans hMidx
    have hZC : Z ≤ C := fun z hz ↦ by
      have hπz : π z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
      change π z ∈ M
      rw [hπz]
      exact one_mem M
    have hrelZC : Z.relIndex C = p := by
      have hmul := Z.relIndex_mul_index hZC
      rw [hCidx, hk, sq] at hmul
      exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
    have hZsub_le : Z.subgroupOf C ≤ Subgroup.center C := fun y hy ↦
      Subgroup.mem_center_iff.mpr fun x ↦
        Subtype.ext (Subgroup.mem_center_iff.mp hy x.1)
    have hcenterC_le : (Subgroup.center C).index ≤ p := by
      have hmul := (Z.subgroupOf C).relIndex_mul_index hZsub_le
      have hidx_eq : (Z.subgroupOf C).index = p := hrelZC
      rw [hidx_eq] at hmul
      exact Nat.le_of_dvd hp.pos ⟨_, by rw [mul_comm]; exact hmul.symm⟩
    have hlogC : Nat.log p (Nat.card (commutator C)) = 0 :=
      log_card_commutator_eq_zero_of_index_center_le_prime (hG.to_subgroup C) hcenterC_le
    have hC_ne_top : C ≠ ⊤ := fun htop ↦ hp.ne_one (by rw [← hCidx, htop, Subgroup.index_top])
    obtain ⟨g, hg⟩ : ∃ g : G, g ∉ C := by
      by_contra! hall
      exact hC_ne_top ((Subgroup.eq_top_iff' C).mpr hall)
    let K := Subgroup.centralizer ({g} : Set G)
    have hZK : Z ≤ K := fun z hz ↦
      Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_center_iff.mp hz g).symm
    have hZsubK_ne_top : Z.subgroupOf K ≠ ⊤ := by
      intro htop
      have hgK : g ∈ K := Subgroup.mem_centralizer_singleton_iff.mpr rfl
      have hmem_top : (⟨g, hgK⟩ : ↥K) ∈ Z.subgroupOf K := htop.symm ▸ Subgroup.mem_top _
      exact hg (hZC (Subgroup.mem_subgroupOf.mp hmem_top))
    have hp_le_rel : p ≤ Z.relIndex K :=
      prime_le_index_of_ne_top (hG.to_subgroup K) hZsubK_ne_top
    have hK_le : K.index ≤ p := by
      have hmul := Z.relIndex_mul_index hZK
      rw [hk, sq] at hmul
      nlinarith [hp.pos]
    have hbg : breadth p g ≤ 1 := by
      rw [breadth_le_iff hG g 1, pow_one]
      exact hK_le
    calc
      Nat.log p (Nat.card (commutator G))
          ≤ breadth p g + Nat.log p (Nat.card (commutator C)) :=
            log_card_commutator_le_breadth_add_of_index_eq_prime hG hCidx hg
      _ ≤ 1 + 0 := add_le_add hbg (le_of_eq hlogC)
      _ = 1 := add_zero 1

/-! ### 4. Proper-Subgroup Covering Theorems -/

/-- A finite $p$-group $G$ cannot be covered by at most $p$ proper subgroups. -/
theorem iUnion_proper_subgroup_ne_univ_of_card_le
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι ≤ p) {H : ι → Subgroup G} (hH : ∀ i, H i ≠ ⊤) :
    (⋃ i, (H i : Set G)) ≠ Set.univ := by
  have hp : p.Prime := Fact.out
  intro hcov
  rcases isEmpty_or_nonempty ι with hempty | hne_ι
  · have h1 : (1 : G) ∈ (⋃ i, (H i : Set G)) := hcov.symm ▸ Set.mem_univ 1
    obtain ⟨i, -⟩ := Set.mem_iUnion.mp h1
    exact IsEmpty.false i
  · obtain ⟨i₀⟩ := hne_ι
    have hp_mul_le : ∀ i, p * Nat.card ↥(H i) ≤ Nat.card G := fun i ↦ by
      calc
        p * Nat.card ↥(H i) = Nat.card ↥(H i) * p := mul_comm _ _
        _ ≤ Nat.card ↥(H i) * (H i).index :=
              Nat.mul_le_mul_left _ (prime_le_index_of_ne_top hG (hH i))
        _ = Nat.card G := (H i).card_mul_index
    have hp_le_G : p ≤ Nat.card G := by
      have hpos : 1 ≤ Nat.card ↥(H i₀) := Nat.card_pos
      nlinarith [hp_mul_le i₀]
    let _ := Fintype.ofFinite G
    classical
    let S : Finset G := Finset.univ.erase 1
    let Si : ι → Finset G := fun i ↦ (Finset.univ.filter (· ∈ H i)).erase 1
    have hS_sub : S ⊆ Finset.univ.biUnion Si := by
      intro g hg
      obtain ⟨hne1, -⟩ := Finset.mem_erase.mp hg
      have hmem : g ∈ (⋃ i, (H i : Set G)) := hcov.symm ▸ Set.mem_univ g
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_erase.mpr ⟨hne1, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hi⟩⟩⟩
    have hcard_S : S.card = Nat.card G - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, Nat.card_eq_fintype_card]
    have hcard_Si : ∀ i, (Si i).card = Nat.card ↥(H i) - 1 := fun i ↦ by
      have h1mem : (1 : G) ∈ Finset.univ.filter (· ∈ H i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 1, one_mem (H i)⟩
      rw [Finset.card_erase_of_mem h1mem]
      have hfcard : (Finset.univ.filter (· ∈ H i)).card = Nat.card ↥(H i) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.filter (· ∈ H i))
          (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))]
      rw [hfcard]
    have hsum_le : Nat.card G - 1 ≤ ∑ i : ι, (Nat.card ↥(H i) - 1) := by
      calc
        Nat.card G - 1 = S.card := hcard_S.symm
        _ ≤ (Finset.univ.biUnion Si).card := Finset.card_le_card hS_sub
        _ ≤ ∑ i ∈ Finset.univ, (Si i).card := Finset.card_biUnion_le
        _ = ∑ i : ι, (Nat.card ↥(H i) - 1) := Finset.sum_congr rfl fun i _ ↦ hcard_Si i
    have hmul_sum : p * (Nat.card G - 1) ≤ p * (Nat.card G - p) := by
      calc
        p * (Nat.card G - 1)
            ≤ p * ∑ i : ι, (Nat.card ↥(H i) - 1) := Nat.mul_le_mul_left p hsum_le
        _ = ∑ i : ι, (p * Nat.card ↥(H i) - p) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Nat.mul_sub_left_distrib, mul_one]
        _ ≤ ∑ _i : ι, (Nat.card G - p) :=
              Finset.sum_le_sum fun i _ ↦ Nat.sub_le_sub_right (hp_mul_le i) p
        _ = Fintype.card ι * (Nat.card G - p) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ p * (Nat.card G - p) := Nat.mul_le_mul_right _ hι
    have hcancel := Nat.le_of_mul_le_mul_left hmul_sum hp.pos
    have hp2 := hp.two_le
    omega

/-- Given at most $p$ proper subgroups of a finite $p$-group $G$, there exists an element of $G$
lying outside all of them. -/
theorem exists_notMem_iUnion_of_card_le
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι ≤ p) {H : ι → Subgroup G} (hH : ∀ i, H i ≠ ⊤) :
    ∃ g : G, ∀ i, g ∉ H i := by
  have hne := iUnion_proper_subgroup_ne_univ_of_card_le hG hι hH
  by_contra! hall
  apply hne
  ext g
  simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
  exact hall g

/-- The complement of fewer than $p$ proper subgroups of a finite $p$-group $G$ generates $G$. -/
theorem closure_compl_iUnion_eq_top_of_card_lt
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι < p) {H : ι → Subgroup G} (hH : ∀ i, H i ≠ ⊤) :
    Subgroup.closure ((⋃ i, (H i : Set G))ᶜ) = ⊤ := by
  by_contra hlt
  let F : Option ι → Subgroup G := fun o ↦ Option.casesOn o
    (Subgroup.closure ((⋃ i, (H i : Set G))ᶜ)) H
  have hF_ne : ∀ o, F o ≠ ⊤ := fun o ↦ by cases o with | none => exact hlt | some i => exact hH i
  have hcard : Fintype.card (Option ι) ≤ p := by
    rw [Fintype.card_option]
    omega
  apply iUnion_proper_subgroup_ne_univ_of_card_le hG hcard hF_ne
  ext g
  simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
  by_cases hg : g ∈ ⋃ i, (H i : Set G)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
    exact ⟨some i, hi⟩
  · exact ⟨none, Subgroup.subset_closure hg⟩

/-- If a proper subgroup $H_0 < G$ and $p$ proper subgroups $H_0', \dots, H_{p-1}' < G$ cover a
finite $p$-group $G$, then $[G : H_0] = p$. -/
theorem index_eq_prime_of_prime_proper_subgroup_cover
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {H₀ : Subgroup G} (hH₀ : H₀ ≠ ⊤)
    {H : Fin p → Subgroup G} (hH : ∀ i, H i ≠ ⊤)
    (hcov : (H₀ : Set G) ∪ (⋃ i, (H i : Set G)) = Set.univ) :
    H₀.index = p := by
  have hp : p.Prime := Fact.out
  choose M hHM hM using fun i ↦ exists_le_and_index_eq_prime_of_ne_top hG (hH i)
  have hM_ne_top : ∀ i, M i ≠ ⊤ := fun i htop ↦
    hp.ne_one (by rw [← (hM i).2, htop, Subgroup.index_top])
  have hcovM : (H₀ : Set G) ∪ (⋃ i, (M i : Set G)) = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hcov]
    exact Set.union_subset_union_right _ (Set.iUnion_mono fun i ↦ hHM i)
  obtain ⟨x, hxM⟩ := exists_notMem_iUnion_of_card_le hG
    (by rw [Fintype.card_fin] : Fintype.card (Fin p) ≤ p) hM_ne_top
  have hx₀ : x ∈ H₀ := by
    have hx_univ : x ∈ (H₀ : Set G) ∪ (⋃ i, (M i : Set G)) := hcovM.symm ▸ Set.mem_univ x
    rcases hx_univ with hx0 | hxU
    · exact hx0
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxU
      exact absurd hi (hxM i)
  have hxpow_notMem : ∀ (i : Fin p) {m : ℕ}, 1 ≤ m → m < p → x ^ m ∉ M i := by
    intro i m hm1 hmp hmem
    have hMN : (M i).Normal := (hM i).1
    have hcardQ : Nat.card (G ⧸ M i) = p := (M i).index_eq_card.symm.trans (hM i).2
    let q : G ⧸ M i := QuotientGroup.mk x
    have hqm : q ^ m = 1 := by
      change QuotientGroup.mk (x ^ m) = (1 : G ⧸ M i)
      exact (QuotientGroup.eq_one_iff _).mpr hmem
    have hqp : q ^ p = 1 := hcardQ ▸ pow_card_eq_one' (x := q)
    have hcop : Nat.Coprime p m :=
      hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
    have hord1 : orderOf q = 1 := Nat.dvd_one.mp <| by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hqp) (orderOf_dvd_of_pow_eq_one hqm)
    have hq1 : q = 1 := orderOf_eq_one_iff.mp hord1
    exact hxM i ((QuotientGroup.eq_one_iff x).mp hq1)
  let i₀ : Fin p := ⟨0, hp.pos⟩
  let i₁ : Fin p := ⟨1, hp.one_lt⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  have hinf_le : M i₀ ⊓ M i₁ ≤ H₀ := by
    intro y hy
    have hy₀ : y ∈ M i₀ := hy.1
    have hy₁ : y ∈ M i₁ := hy.2
    by_contra hyH₀
    let g : Fin (p - 1) → G := fun t ↦ y * x ^ (t.1 + 1)
    have hg_notH₀ : ∀ t, g t ∉ H₀ := fun t hmem ↦
      hyH₀ (by
        have hpow : x ^ (t.1 + 1) ∈ H₀ := pow_mem hx₀ _
        have hmul := H₀.mul_mem hmem (H₀.inv_mem hpow)
        rwa [mul_inv_cancel_right] at hmul)
    have hg_notM₀ : ∀ t, g t ∉ M i₀ := fun t hmem ↦
      hxpow_notMem i₀ (Nat.succ_pos t.1) (by omega) (by
        have hmul := (M i₀).mul_mem ((M i₀).inv_mem hy₀) hmem
        rwa [inv_mul_cancel_left] at hmul)
    have hg_notM₁ : ∀ t, g t ∉ M i₁ := fun t hmem ↦
      hxpow_notMem i₁ (Nat.succ_pos t.1) (by omega) (by
        have hmul := (M i₁).mul_mem ((M i₁).inv_mem hy₁) hmem
        rwa [inv_mul_cancel_left] at hmul)
    have hg_ex : ∀ t, ∃ j : Fin p, g t ∈ M j := fun t ↦ by
      have hmem : g t ∈ (H₀ : Set G) ∪ (⋃ j, (M j : Set G)) := hcovM.symm ▸ Set.mem_univ (g t)
      rcases hmem with h0 | hU
      · exact absurd h0 (hg_notH₀ t)
      · exact Set.mem_iUnion.mp hU
    choose f hf using hg_ex
    have hf_lt_ne : ∀ t₁ t₂ : Fin (p - 1), t₁.1 < t₂.1 → f t₁ ≠ f t₂ := by
      intro t₁ t₂ hlt heq
      have hgt2 : g t₂ ∈ M (f t₁) := heq ▸ hf t₂
      have hmul_eq : g t₁ * x ^ (t₂.1 - t₁.1) = g t₂ := by
        dsimp [g]
        rw [mul_assoc, ← pow_add, show t₁.1 + 1 + (t₂.1 - t₁.1) = t₂.1 + 1 by omega]
      have hpow_mem : x ^ (t₂.1 - t₁.1) ∈ M (f t₁) := by
        have hinv := (M (f t₁)).mul_mem ((M (f t₁)).inv_mem (hf t₁)) hgt2
        rwa [← hmul_eq, inv_mul_cancel_left] at hinv
      exact hxpow_notMem (f t₁) (by omega) (by omega) hpow_mem
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ heq
      rcases lt_trichotomy t₁.1 t₂.1 with hlt | hval | hgt
      · exact absurd heq (hf_lt_ne t₁ t₂ hlt)
      · exact Fin.ext hval
      · exact absurd heq.symm (hf_lt_ne t₂ t₁ hgt)
    classical
    let target : Finset (Fin p) := (Finset.univ.erase i₀).erase i₁
    have himg_sub : Finset.univ.image f ⊆ target := by
      intro j hj
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hj
      have hne₁ : f t ≠ i₁ := fun h ↦ hg_notM₁ t (h ▸ hf t)
      have hne₀ : f t ≠ i₀ := fun h ↦ hg_notM₀ t (h ▸ hf t)
      exact Finset.mem_erase.mpr ⟨hne₁, Finset.mem_erase.mpr ⟨hne₀, Finset.mem_univ _⟩⟩
    have hcard_img : (Finset.univ.image f).card = p - 1 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hcard_target : target.card = p - 2 := by
      have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩
      rw [Finset.card_erase_of_mem hi₁_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hle_card := Finset.card_le_card himg_sub
    rw [hcard_img, hcard_target] at hle_card
    have hp2 := hp.two_le
    omega
  have hidx_inf_le : (M i₀ ⊓ M i₁).index ≤ p * p := by
    calc
      (M i₀ ⊓ M i₁).index ≤ (M i₀).index * (M i₁).index := Subgroup.index_inf_le
      _ = p * p := by rw [(hM i₀).2, (hM i₁).2]
  have hsubH₀_ne_top : (M i₀ ⊓ M i₁).subgroupOf H₀ ≠ ⊤ := by
    intro htop
    have hmem_top : (⟨x, hx₀⟩ : ↥H₀) ∈ (M i₀ ⊓ M i₁).subgroupOf H₀ :=
      htop.symm ▸ Subgroup.mem_top _
    have hx_inf : x ∈ M i₀ ⊓ M i₁ := Subgroup.mem_subgroupOf.mp hmem_top
    exact hxM i₀ hx_inf.1
  have hp_le_rel : p ≤ (M i₀ ⊓ M i₁).relIndex H₀ :=
    prime_le_index_of_ne_top (hG.to_subgroup H₀) hsubH₀_ne_top
  have hp_le_H₀ : p ≤ H₀.index := prime_le_index_of_ne_top hG hH₀
  have hprod_le : (M i₀ ⊓ M i₁).relIndex H₀ * H₀.index ≤ p * p := by
    rw [(M i₀ ⊓ M i₁).relIndex_mul_index hinf_le]
    exact hidx_inf_le
  nlinarith [hp.pos]

/-- If $p + 1$ proper subgroups cover a finite $p$-group $G$, then every member of the cover has
index $p$ in $G$. -/
theorem index_eq_prime_of_succ_prime_subgroup_cover
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {H : Fin (p + 1) → Subgroup G} (hH : ∀ i, H i ≠ ⊤)
    (hcov : (⋃ i, (H i : Set G)) = Set.univ) (j : Fin (p + 1)) :
    (H j).index = p := by
  refine index_eq_prime_of_prime_proper_subgroup_cover hG (hH j)
    (H := fun i : Fin p ↦ H (j.succAbove i)) (fun i ↦ hH (j.succAbove i)) ?_
  ext g
  simp only [Set.mem_union, Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
  have hg : g ∈ ⋃ k, (H k : Set G) := hcov.symm ▸ Set.mem_univ g
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hg
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨i, rfl⟩
  · exact Or.inl hk
  · exact Or.inr ⟨i, hk⟩

/-- If $p$ proper subgroups cover a subset of a finite $p$-group $G$ and at least one of them has
index at least $p^2$ in $G$, then the complement of their union generates $G$. -/
theorem closure_compl_iUnion_eq_top_of_exists_sq_le_index
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {H : Fin p → Subgroup G} (hH : ∀ i, H i ≠ ⊤)
    {i₀ : Fin p} (hi₀ : p ^ 2 ≤ (H i₀).index) :
    Subgroup.closure ((⋃ i, (H i : Set G))ᶜ) = ⊤ := by
  have hp : p.Prime := Fact.out
  by_contra hlt
  let F : Fin (p + 1) → Subgroup G :=
    Fin.cons (Subgroup.closure ((⋃ i, (H i : Set G))ᶜ)) H
  have hF_ne : ∀ k, F k ≠ ⊤ := Fin.cases hlt hH
  have hcov : (⋃ k, (F k : Set G)) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
    by_cases hg : g ∈ ⋃ i, (H i : Set G)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
      exact ⟨i.succ, hi⟩
    · exact ⟨0, Subgroup.subset_closure hg⟩
  have hidx : (H i₀).index = p := by
    simpa [F] using index_eq_prime_of_succ_prime_subgroup_cover hG hF_ne hcov i₀.succ
  rw [hidx, sq] at hi₀
  have hp2 := hp.two_le
  nlinarith

/-- If a finite $p$-group $G$ is covered by three proper subgroups $H_1, H_2, H_3 < G$, then
$p = 2$ and $[G : H_i] = 2$ for $i = 1, 2, 3$. -/
theorem eq_two_and_index_eq_two_of_three_subgroup_cover
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {H₁ H₂ H₃ : Subgroup G}
    (hH₁ : H₁ ≠ ⊤) (hH₂ : H₂ ≠ ⊤) (hH₃ : H₃ ≠ ⊤)
    (hcov : (H₁ : Set G) ∪ H₂ ∪ H₃ = Set.univ) :
    p = 2 ∧ H₁.index = 2 ∧ H₂.index = 2 ∧ H₃.index = 2 := by
  have hp : p.Prime := Fact.out
  let F : Fin 3 → Subgroup G := ![H₁, H₂, H₃]
  have hF_ne : ∀ i, F i ≠ ⊤ := fun i ↦ by
    fin_cases i
    · exact hH₁
    · exact hH₂
    · exact hH₃
  have hcovF : (⋃ i, (F i : Set G)) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
    have hg : g ∈ (H₁ : Set G) ∪ H₂ ∪ H₃ := hcov.symm ▸ Set.mem_univ g
    rcases hg with (hg₁ | hg₂) | hg₃
    · exact ⟨0, hg₁⟩
    · exact ⟨1, hg₂⟩
    · exact ⟨2, hg₃⟩
  have hp2 : p = 2 := by
    by_contra hp_ne
    have hp3 : 3 ≤ p := by
      have hp_ge := hp.two_le
      omega
    exact iUnion_proper_subgroup_ne_univ_of_card_le hG
      (by rw [Fintype.card_fin]; exact hp3) hF_ne hcovF
  subst hp2
  exact ⟨rfl,
    index_eq_prime_of_succ_prime_subgroup_cover hG hF_ne hcovF 0,
    index_eq_prime_of_succ_prime_subgroup_cover hG hF_ne hcovF 1,
    index_eq_prime_of_succ_prime_subgroup_cover hG hF_ne hcovF 2⟩

/-! ### 5. Relative-Commutator Centralizer and Maximal-Subgroup Selection -/

/-- For a subgroup $C \le G$ whose derived subgroup $[C, C]$ is normal in $G$,
`relCommCentralizer C` is the subgroup $Y = \{c \in C \mid \forall g \in G,\, [c, g] \in [C, C]\}$
of $C$. -/
@[expose] def relCommCentralizer {G : Type*} [Group G] (C : Subgroup G) [⁅C, C⁆.Normal] :
    Subgroup C :=
  (Subgroup.centralizerMod ⊤ ⁅C, C⁆).subgroupOf C

/-- Unfolding equation for `relCommCentralizer`. -/
theorem relCommCentralizer_def {G : Type*} [Group G] (C : Subgroup G) [⁅C, C⁆.Normal] :
    relCommCentralizer C = (Subgroup.centralizerMod ⊤ ⁅C, C⁆).subgroupOf C :=
  rfl

/-- Membership characterization for `relCommCentralizer C`. -/
@[simp]
theorem mem_relCommCentralizer_iff {G : Type*} [Group G] {C : Subgroup G} [⁅C, C⁆.Normal]
    (c : C) :
    c ∈ relCommCentralizer C ↔ ∀ g : G, ⁅(c : G), g⁆ ∈ ⁅C, C⁆ := by
  rw [relCommCentralizer, Subgroup.mem_subgroupOf, Subgroup.mem_centralizerMod_iff]
  simp [Subgroup.mem_top]

/-- If $C \le G$ has index $p$ in a finite $p$-group $G$ and $c \in C$ does not belong to
`relCommCentralizer C`, then $b_C(c) < b(c)$. -/
theorem breadth_lt_of_notMem_relCommCentralizer
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {C : Subgroup G} [⁅C, C⁆.Normal] (hC : C.index = p)
    {c : C} (hc : c ∉ relCommCentralizer C) :
    breadth p c < breadth p (c : G) := by
  have hp : p.Prime := Fact.out
  have hCN : C.Normal := normal_of_index_eq_prime hG hC
  have hle : breadth p c ≤ breadth p (c : G) := breadth_coe_le hG C c
  refine lt_of_le_of_ne hle fun hEq ↦ hc ?_
  rw [breadth_coe_subgroup] at hEq
  let Z : Subgroup G := Subgroup.centralizer ({(c : G)} : Set G)
  have hidx_eq : Z.relIndex C = Z.index := by
    rw [← pow_relBreadth hG C (c : G), ← pow_breadth hG (c : G), hEq]
  have hnot_le : ¬ (Z ≤ C) := fun hZC ↦ by
    have hmul := Z.relIndex_mul_index hZC
    rw [hidx_eq, hC] at hmul
    have hpos : 0 < Z.index := Subgroup.index_pos
    have hp1 : p = 1 := by nlinarith
    exact hp.ne_one hp1
  obtain ⟨z, hzZ, hzC⟩ : ∃ z ∈ Z, z ∉ C := by
    by_contra! hall
    exact hnot_le hall
  have hcomm_z : Commute (c : G) z := by
    have hz_mem : z ∈ Subgroup.centralizer ({(c : G)} : Set G) := hzZ
    rw [Subgroup.mem_centralizer_singleton_iff] at hz_mem
    exact hz_mem.symm
  rw [mem_relCommCentralizer_iff]
  intro g
  obtain ⟨c', hc', m, rfl⟩ := exists_mem_mul_zpow_of_index_eq_prime hC hzC g
  have hcomm_zm : (z ^ m) * (c : G)⁻¹ = (c : G)⁻¹ * (z ^ m) :=
    (hcomm_z.inv_left.zpow_right m).symm
  have hcomm_eq : ⁅(c : G), c' * z ^ m⁆ = ⁅(c : G), c'⁆ := by
    calc
      ⁅(c : G), c' * z ^ m⁆
          = (c : G) * c' * (z ^ m * (c : G)⁻¹) * ((z ^ m)⁻¹ * c'⁻¹) := by group
      _ = (c : G) * c' * ((c : G)⁻¹ * z ^ m) * ((z ^ m)⁻¹ * c'⁻¹) := by rw [hcomm_zm]
      _ = ⁅(c : G), c'⁆ := by group
  rw [hcomm_eq]
  exact Subgroup.commutator_mem_commutator c.2 hc'

/-- If $C \le G$ has index $p$ in a finite $p$-group $G$ and `relCommCentralizer C = ⊤`, then
$G' = [C, C]$. -/
theorem commutator_eq_of_relCommCentralizer_eq_top
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {C : Subgroup G} [⁅C, C⁆.Normal] (hC : C.index = p)
    (hY : relCommCentralizer C = ⊤) :
    commutator G = ⁅C, C⁆ := by
  refine le_antisymm ?_ (Subgroup.commutator_mono le_top le_top)
  let Q := G ⧸ ⁅C, C⁆
  let π : G →* Q := QuotientGroup.mk' ⁅C, C⁆
  have hker_le_C : π.ker ≤ C := by
    rw [QuotientGroup.ker_mk']
    refine Subgroup.commutator_le.mpr fun a ha b hb ↦ ?_
    rw [commutatorElement_def]
    exact C.mul_mem (C.mul_mem (C.mul_mem ha hb) (C.inv_mem ha)) (C.inv_mem hb)
  have hCmap_le_Z : C.map π ≤ Subgroup.center Q := by
    rintro _ ⟨c, hc, rfl⟩
    refine Subgroup.mem_center_iff.mpr fun x ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective ⁅C, C⁆ x
    have hmem : (⟨c, hc⟩ : C) ∈ relCommCentralizer C := hY.symm ▸ Subgroup.mem_top _
    have hcomm : ⁅c, g⁆ ∈ ⁅C, C⁆ := (mem_relCommCentralizer_iff ⟨c, hc⟩).mp hmem g
    have hq : π ⁅c, g⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hq
    exact hq.symm
  have hCmap_idx : (C.map π).index = p := by
    have hcomap : (C.map π).comap π = C := by
      rw [Subgroup.comap_map_eq, sup_eq_left.mpr hker_le_C]
    rw [← (C.map π).index_comap_of_surjective (QuotientGroup.mk'_surjective ⁅C, C⁆), hcomap, hC]
  have hZ_idx : (Subgroup.center Q).index ≤ p := by
    have hmul := (C.map π).relIndex_mul_index hCmap_le_Z
    rw [hCmap_idx] at hmul
    exact Nat.le_of_dvd (Fact.out : p.Prime).pos ⟨_, by rw [mul_comm]; exact hmul.symm⟩
  have hcommQ_bot : commutator Q = ⊥ :=
    commutator_eq_bot_of_index_center_le_prime (hG.to_quotient ⁅C, C⁆) hZ_idx
  have hmap_le : (commutator G).map π ≤ ⊥ := by
    rw [← hcommQ_bot, _root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective ⁅C, C⁆)]
  rwa [Subgroup.map_le_iff_le_comap, MonoidHom.comap_bot, QuotientGroup.ker_mk']
    at hmap_le

/-- If $C \le G$ has index $p$ in a finite $p$-group $G$ and `relCommCentralizer C = ⊤`, then
$|G'| = |C'|$. -/
theorem natCard_commutator_eq_of_relCommCentralizer_eq_top
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {C : Subgroup G} [⁅C, C⁆.Normal] (hC : C.index = p)
    (hY : relCommCentralizer C = ⊤) :
    Nat.card (commutator G) = Nat.card (commutator C) := by
  rw [commutator_eq_of_relCommCentralizer_eq_top hG hC hY, natCard_commutator_subgroup]

/-- If $C \le G$ has index $p$ in a finite $p$-group $G$ and `[C : relCommCentralizer C] = p`,
then $\log_p |G'| \le \log_p |C'| + 1$. -/
theorem log_card_commutator_le_succ_of_relCommCentralizer_index_eq_prime
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {C : Subgroup G} [⁅C, C⁆.Normal] (hC : C.index = p)
    (hY : (relCommCentralizer C).index = p) :
    Nat.log p (Nat.card (commutator G)) ≤ Nat.log p (Nat.card (commutator C)) + 1 := by
  have hp : p.Prime := Fact.out
  let Y₀ : Subgroup G := (relCommCentralizer C).map C.subtype
  have hY₀_idx : Y₀.index = p ^ 2 := by
    rw [Subgroup.index_map_subtype, hY, hC, sq]
  have hCC_le_C : ⁅C, C⁆ ≤ C := by
    refine Subgroup.commutator_le.mpr fun a ha b hb ↦ ?_
    rw [commutatorElement_def]
    exact C.mul_mem (C.mul_mem (C.mul_mem ha hb) (C.inv_mem ha)) (C.inv_mem hb)
  have hCC_le_Y₀ : ⁅C, C⁆ ≤ Y₀ := by
    intro x hx
    refine ⟨⟨x, hCC_le_C hx⟩, (mem_relCommCentralizer_iff _).mpr fun g ↦ ?_, rfl⟩
    change ⁅x, g⁆ ∈ ⁅C, C⁆
    have hsplit : ⁅x, g⁆ = x * (g * x⁻¹ * g⁻¹) := by group
    rw [hsplit]
    exact ⁅C, C⁆.mul_mem hx (‹⁅C, C⁆.Normal›.conj_mem x⁻¹ (⁅C, C⁆.inv_mem hx) g)
  let Q := G ⧸ ⁅C, C⁆
  let π : G →* Q := QuotientGroup.mk' ⁅C, C⁆
  have hY₀map_idx : (Y₀.map π).index = p ^ 2 := by
    have hcomap : (Y₀.map π).comap π = Y₀ := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hCC_le_Y₀]
    rw [← (Y₀.map π).index_comap_of_surjective (QuotientGroup.mk'_surjective ⁅C, C⁆),
      hcomap, hY₀_idx]
  have hY₀map_le_Z : Y₀.map π ≤ Subgroup.center Q := by
    rintro _ ⟨_, ⟨c, hcY, rfl⟩, rfl⟩
    refine Subgroup.mem_center_iff.mpr fun x ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective ⁅C, C⁆ x
    have hcomm : ⁅(c : G), g⁆ ∈ ⁅C, C⁆ := (mem_relCommCentralizer_iff c).mp hcY g
    have hq : π ⁅(c : G), g⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hq
    exact hq.symm
  have hZQ_le : (Subgroup.center Q).index ≤ p ^ 2 := by
    have hmul := (Y₀.map π).relIndex_mul_index hY₀map_le_Z
    rw [hY₀map_idx] at hmul
    exact Nat.le_of_dvd (pow_pos hp.pos 2) ⟨_, by rw [mul_comm]; exact hmul.symm⟩
  have hQ : IsPGroup p Q := hG.to_quotient ⁅C, C⁆
  have hcard_commQ : Nat.card (commutator Q) ≤ p := by
    have hlog := log_card_commutator_le_one_of_index_center_le_sq hQ hZQ_le
    simpa [pow_one] using (natCard_commutator_le_pow_iff hQ 1).mpr hlog
  have hmap_comm : (commutator G).map π = commutator Q := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective ⁅C, C⁆)]
  have hcomap_comm : (commutator Q).comap π = commutator G := by
    rw [← hmap_comm, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
    exact sup_eq_left.mpr (Subgroup.commutator_mono le_top le_top)
  have hcard_commG :
      Nat.card (commutator G) = Nat.card (commutator C) * Nat.card (commutator Q) :=
    hcomap_comm ▸ natCard_comap_mk'_commutator C (commutator Q)
  refine (natCard_commutator_le_pow_iff hG _).mp ?_
  calc
    Nat.card (commutator G)
        = Nat.card (commutator C) * Nat.card (commutator Q) := hcard_commG
    _ = p ^ Nat.log p (Nat.card (commutator C)) * Nat.card (commutator Q) := by
          rw [pow_log_card_commutator (hG.to_subgroup C)]
    _ ≤ p ^ Nat.log p (Nat.card (commutator C)) * p := Nat.mul_le_mul_left _ hcard_commQ
    _ = p ^ (Nat.log p (Nat.card (commutator C)) + 1) := (pow_succ _ _).symm

private lemma succ_le_natCard_isCoatom_of_not_isCyclic
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (hncyc : ¬ IsCyclic G) :
    p + 1 ≤ Nat.card {M : Subgroup G | IsCoatom M} := by
  have hrank : 2 ≤ Group.rank G := by
    have hnot : ¬ Group.rank G ≤ 1 := mt Group.isCyclic_iff_rank_le_one.mpr hncyc
    omega
  rw [hG.natCard_isCoatom_eq_geom_sum]
  calc
    p + 1 = ∑ i ∈ Finset.range 2, p ^ i := by simp [Finset.sum_range_succ, add_comm]
    _ ≤ ∑ i ∈ Finset.range (Group.rank G), p ^ i :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hrank)

/-- Every non-cyclic finite $p$-group $G$ possesses at least two distinct maximal proper subgroups:
for any maximal subgroup $M_1$, there exists a maximal subgroup $M_2 \ne M_1$. -/
theorem exists_ne_isCoatom_of_not_isCyclic
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (hncyc : ¬ IsCyclic G)
    {M₁ : Subgroup G} (hM₁ : IsCoatom M₁) :
    ∃ M₂ : Subgroup G, IsCoatom M₂ ∧ M₂ ≠ M₁ := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hcard_ge := succ_le_natCard_isCoatom_of_not_isCyclic hG hncyc
  have h1lt : 1 < Nat.card {M : Subgroup G | IsCoatom M} := by omega
  have : Nontrivial {M : Subgroup G | IsCoatom M} := Finite.one_lt_card_iff_nontrivial.mp h1lt
  obtain ⟨⟨M₂, hM₂⟩, hne⟩ := exists_ne (⟨M₁, hM₁⟩ : {M : Subgroup G | IsCoatom M})
  exact ⟨M₂, hM₂, fun hEq ↦ hne (Subtype.ext hEq)⟩

private lemma index_inf_eq_sq_and_not_isCyclic_quotient
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {H₁ H₂ : Subgroup G} [H₁.Normal] [H₂.Normal]
    (hH₁ : H₁.index = p) (hH₂ : H₂.index = p) (hne : H₁ ≠ H₂) :
    (H₁ ⊓ H₂).index = p ^ 2 ∧ ¬ IsCyclic (G ⧸ (H₁ ⊓ H₂)) := by
  have hp : p.Prime := Fact.out
  have hH₁_coatom : IsCoatom H₁ := Subgroup.isCoatom_of_index_prime (hH₁ ▸ hp)
  let N : Subgroup G := H₁ ⊓ H₂
  have hNN : N.Normal := Subgroup.normal_inf_normal H₁ H₂
  have hN_idx : N.index = p ^ 2 := by
    have hsub_ne_top : N.subgroupOf H₁ ≠ ⊤ := by
      intro htop
      have hle : H₁ ≤ H₂ := fun x hx ↦ by
        have hmem_top : (⟨x, hx⟩ : ↥H₁) ∈ N.subgroupOf H₁ := htop.symm ▸ Subgroup.mem_top _
        exact (Subgroup.mem_subgroupOf.mp hmem_top).2
      have hH₂_ne_top : H₂ ≠ ⊤ := fun ht ↦ hp.ne_one (by rw [← hH₂, ht, Subgroup.index_top])
      exact hne ((hH₁_coatom.le_iff.mp hle).resolve_left hH₂_ne_top).symm
    have hp_le : p ≤ N.relIndex H₁ := prime_le_index_of_ne_top (hG.to_subgroup H₁) hsub_ne_top
    have hrel_le : N.relIndex H₁ ≤ p := by
      calc
        N.relIndex H₁ = H₂.relIndex H₁ := Subgroup.inf_relIndex_left H₁ H₂
        _ ≤ H₂.index := relIndex_le_index_of_finite H₂ H₁
        _ = p := hH₂
    rw [← N.relIndex_mul_index inf_le_left, le_antisymm hrel_le hp_le, hH₁, sq]
  refine ⟨hN_idx, fun hcyc ↦ ?_⟩
  let Q := G ⧸ N
  have hcardQ : Nat.card Q = p ^ 2 := N.index_eq_card.symm.trans hN_idx
  obtain ⟨q₀, hq₀⟩ := IsCyclic.exists_generator (α := Q)
  have hpowQ : q₀ ^ p = 1 := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q₀
    have hg₁ : g ^ p ∈ H₁ := by
      rw [← QuotientGroup.eq_one_iff]
      have hcard₁ : Nat.card (G ⧸ H₁) = p := H₁.index_eq_card.symm.trans hH₁
      simpa [hcard₁] using pow_card_eq_one' (x := (QuotientGroup.mk g : G ⧸ H₁))
    have hg₂ : g ^ p ∈ H₂ := by
      rw [← QuotientGroup.eq_one_iff]
      have hcard₂ : Nat.card (G ⧸ H₂) = p := H₂.index_eq_card.symm.trans hH₂
      simpa [hcard₂] using pow_card_eq_one' (x := (QuotientGroup.mk g : G ⧸ H₂))
    change QuotientGroup.mk' N g ^ p = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨hg₁, hg₂⟩
  have htop : Subgroup.zpowers q₀ = ⊤ := (Subgroup.eq_top_iff' _).mpr hq₀
  have hord_le : orderOf q₀ ≤ p :=
    Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hpowQ)
  have hcard_le : Nat.card Q ≤ p := by
    rw [← Subgroup.card_top (G := Q), ← htop, Nat.card_zpowers]
    exact hord_le
  rw [hcardQ, sq] at hcard_le
  have hp2 := hp.two_le
  nlinarith

/-- Given two distinct index-$p$ subgroups $H_1 \ne H_2$ of a finite $p$-group $G$ and a family $S$
of at most $p$ subgroups of $G$, there exists an index-$p$ subgroup $C \le G$ containing
$H_1 \cap H_2$ and distinct from every $S_i$, satisfying $C \cap H_j = H_1 \cap H_2$ whenever
$C \ne H_j$ ($j = 1, 2$) and $C \cap S_i < C$ for every index-$p$ member $S_i$. -/
theorem exists_index_eq_prime_inf_le_and_forall_ne
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {H₁ H₂ : Subgroup G}
    (hH₁ : H₁.index = p) (hH₂ : H₂.index = p) (hne : H₁ ≠ H₂)
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι ≤ p) (S : ι → Subgroup G) :
    ∃ C : Subgroup G, C.index = p ∧ H₁ ⊓ H₂ ≤ C ∧ (∀ i, C ≠ S i) ∧
      (C ≠ H₁ → C ⊓ H₁ = H₁ ⊓ H₂) ∧ (C ≠ H₂ → C ⊓ H₂ = H₁ ⊓ H₂) ∧
      (∀ i, (S i).index = p → (S i).subgroupOf C ≠ ⊤) := by
  have hp : p.Prime := Fact.out
  have hH₁N : H₁.Normal := normal_of_index_eq_prime hG hH₁
  have hH₂N : H₂.Normal := normal_of_index_eq_prime hG hH₂
  obtain ⟨hN_idx, hncycQ⟩ := index_inf_eq_sq_and_not_isCyclic_quotient hG hH₁ hH₂ hne
  let N : Subgroup G := H₁ ⊓ H₂
  have hNN : N.Normal := Subgroup.normal_inf_normal H₁ H₂
  let Q := G ⧸ N
  let π : G →* Q := QuotientGroup.mk' N
  have hQ : IsPGroup p Q := hG.to_quotient N
  have hcoatomQ_ge : p + 1 ≤ Nat.card {M : Subgroup Q | IsCoatom M} :=
    succ_le_natCard_isCoatom_of_not_isCyclic hQ hncycQ
  let liftMap : {M : Subgroup Q | IsCoatom M} → Subgroup G := fun M ↦ M.1.comap π
  have hlift_inj : Function.Injective liftMap := by
    intro M₁ M₂ hEq
    apply Subtype.ext
    have hmap := congrArg (Subgroup.map π) hEq
    rwa [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N),
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)] at hmap
  let _ := Fintype.ofFinite {M : Subgroup Q | IsCoatom M}
  let _ := Fintype.ofFinite (Subgroup G)
  classical
  let A : Finset (Subgroup G) := Finset.univ.image liftMap
  let B : Finset (Subgroup G) := Finset.univ.image S
  have hcardA : p + 1 ≤ A.card := by
    rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hcoatomQ_ge
  have hcardB : B.card ≤ p := Finset.card_image_le.trans (by rw [Finset.card_univ]; exact hι)
  have hnot_sub : ¬ (A ⊆ B) := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨C, hCA, hCB⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨⟨M, hM⟩, -, rfl⟩ := Finset.mem_image.mp hCA
  have : Group.IsNilpotent Q := hQ.isNilpotent
  have hC_idx : (M.comap π).index = p :=
    (M.index_comap_of_surjective (QuotientGroup.mk'_surjective N)).trans
      (hQ.normal_and_index_eq_prime_of_isCoatom hM).2
  have hC_coatom : IsCoatom (M.comap π) := Subgroup.isCoatom_of_index_prime (hC_idx ▸ hp)
  have hN_le_C : N ≤ M.comap π := fun x hx ↦ by
    have hπx : π x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    change π x ∈ M
    rw [hπx]
    exact one_mem M
  have hC_ne_S : ∀ i, M.comap π ≠ S i := fun i hEq ↦
    hCB (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hEq.symm⟩)
  have hN_coatom_in_C : IsCoatom (N.subgroupOf (M.comap π)) := by
    have hmul := N.relIndex_mul_index hN_le_C
    rw [hC_idx, hN_idx, sq] at hmul
    have hrel : (N.subgroupOf (M.comap π)).index = p :=
      Nat.eq_of_mul_eq_mul_right hp.pos hmul
    exact Subgroup.isCoatom_of_index_prime (hrel ▸ hp)
  have hinf_eq_of_ne :
      ∀ {K : Subgroup G}, N ≤ K → K.index = p → M.comap π ≠ K → (M.comap π) ⊓ K = N := by
    intro K hNK hK_idx hCK
    refine le_antisymm ?_ (le_inf hN_le_C hNK)
    have hsub_le : N.subgroupOf (M.comap π) ≤ ((M.comap π) ⊓ K).subgroupOf (M.comap π) :=
      Subgroup.subgroupOf_mono (M.comap π) (le_inf hN_le_C hNK)
    have hsub_ne_top : ((M.comap π) ⊓ K).subgroupOf (M.comap π) ≠ ⊤ := by
      intro htop
      have hC_le_K : M.comap π ≤ K := fun x hx ↦ by
        have hmem_top : (⟨x, hx⟩ : ↥(M.comap π)) ∈ ((M.comap π) ⊓ K).subgroupOf (M.comap π) :=
          htop.symm ▸ Subgroup.mem_top _
        have hxCK : x ∈ (M.comap π) ⊓ K := Subgroup.mem_subgroupOf.mp hmem_top
        exact hxCK.2
      have hK_ne_top : K ≠ ⊤ := fun ht ↦ hp.ne_one (by rw [← hK_idx, ht, Subgroup.index_top])
      exact hCK ((hC_coatom.le_iff.mp hC_le_K).resolve_left hK_ne_top).symm
    have hsub_eq : ((M.comap π) ⊓ K).subgroupOf (M.comap π) = N.subgroupOf (M.comap π) :=
      (hN_coatom_in_C.le_iff.mp hsub_le).resolve_left hsub_ne_top
    intro x hx
    have hx_sub : (⟨x, hx.1⟩ : ↥(M.comap π)) ∈ ((M.comap π) ⊓ K).subgroupOf (M.comap π) := hx
    exact Subgroup.mem_subgroupOf.mp (hsub_eq ▸ hx_sub)
  refine ⟨M.comap π, hC_idx, hN_le_C, hC_ne_S,
    hinf_eq_of_ne inf_le_left hH₁,
    hinf_eq_of_ne inf_le_right hH₂,
    fun i hSi htop ↦ ?_⟩
  have hC_le_Si : M.comap π ≤ S i := fun x hx ↦ by
    have hmem_top : (⟨x, hx⟩ : ↥(M.comap π)) ∈ (S i).subgroupOf (M.comap π) :=
      htop.symm ▸ Subgroup.mem_top _
    exact Subgroup.mem_subgroupOf.mp hmem_top
  have hSi_ne_top : S i ≠ ⊤ := fun ht ↦ hp.ne_one (by rw [← hSi, ht, Subgroup.index_top])
  exact hC_ne_S i ((hC_coatom.le_iff.mp hC_le_Si).resolve_left hSi_ne_top).symm

/-- Given two distinct index-$p$ subgroups $H_1 \ne H_2$ of a finite $p$-group $G$, there exists a
third index-$p$ subgroup $C \le G$ with $C \cap H_1 = C \cap H_2 = H_1 \cap H_2$ and
$H_1 \cap H_2 < C$. -/
theorem exists_index_eq_prime_inf_eq
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {H₁ H₂ : Subgroup G}
    (hH₁ : H₁.index = p) (hH₂ : H₂.index = p) (hne : H₁ ≠ H₂) :
    ∃ C : Subgroup G, C.index = p ∧ C ≠ H₁ ∧ C ≠ H₂ ∧
      C ⊓ H₁ = H₁ ⊓ H₂ ∧ C ⊓ H₂ = H₁ ⊓ H₂ ∧
      (H₁ ⊓ H₂).subgroupOf C ≠ ⊤ := by
  have hp : p.Prime := Fact.out
  obtain ⟨C, hC_idx, -, hC_ne, hinf₁, hinf₂, hproper⟩ :=
    exists_index_eq_prime_inf_le_and_forall_ne hG hH₁ hH₂ hne
      (by rw [Fintype.card_fin]; exact hp.two_le) ![H₁, H₂]
  have hC₁ : C ≠ H₁ := hC_ne 0
  have hC₂ : C ≠ H₂ := hC_ne 1
  have hsub_ne : (H₁ ⊓ H₂).subgroupOf C ≠ ⊤ := by
    have hsub_eq : (H₁ ⊓ H₂).subgroupOf C = H₁.subgroupOf C := by
      ext x
      change (x : G) ∈ H₁ ⊓ H₂ ↔ (x : G) ∈ H₁
      rw [← hinf₁ hC₁]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨x.2, h⟩⟩
    rw [hsub_eq]
    exact hproper 0 hH₁
  exact ⟨C, hC_idx, hC₁, hC₂, hinf₁ hC₁, hinf₂ hC₂, hsub_ne⟩

/-- Given a family $S$ of at most $p$ subgroups of a finite $p$-group $G$ containing two distinct
index-$p$ subgroups $S_{i_1} \ne S_{i_2}$, there exists an index-$p$ subgroup $C \le G$ distinct
from all $S_i$ such that $C \cap S_{i_1} = C \cap S_{i_2} = S_{i_1} \cap S_{i_2}$ and
$S_i \cap C < C$ for every index-$p$ member $S_i$. -/
theorem exists_index_eq_prime_inf_eq_of_mem_range
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {ι : Type*} [Fintype ι] (hι : Fintype.card ι ≤ p)
    {S : ι → Subgroup G} {i₁ i₂ : ι}
    (hS₁ : (S i₁).index = p) (hS₂ : (S i₂).index = p) (hne : S i₁ ≠ S i₂) :
    ∃ C : Subgroup G, C.index = p ∧ (∀ i, C ≠ S i) ∧
      C ⊓ S i₁ = S i₁ ⊓ S i₂ ∧ C ⊓ S i₂ = S i₁ ⊓ S i₂ ∧
      ∀ i, (S i).index = p → (S i).subgroupOf C ≠ ⊤ := by
  obtain ⟨C, hC_idx, -, hC_ne, hinf₁, hinf₂, hproper⟩ :=
    exists_index_eq_prime_inf_le_and_forall_ne hG hS₁ hS₂ hne hι S
  exact ⟨C, hC_idx, hC_ne, hinf₁ (hC_ne i₁), hinf₂ (hC_ne i₂), hproper⟩

end Papers.arxiv_1804_01745

end
