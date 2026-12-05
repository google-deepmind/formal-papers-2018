module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuanzhong Li, Zhisheng Liu, Bao Shou,
   "Inner Product in Highest-Weight Representation", arXiv:1803.02679 (v2, 2024-07-09),
   https://arxiv.org/abs/1803.02679. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.RootSystem.WeightLattice
public import Papers.arxiv_1803_02679.Minuscule
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Fundamental.Basic

import PaperLib.LinearAlgebra.RootSystem.MinusculeStem
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Lie.HighestWeight.Module
import TauCeti.Algebra.Lie.HighestWeight.Reflection
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Pi
import TauCeti.LinearAlgebra.RootSystem.DominantCone
import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.SpinWeight
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.C.Datum
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.D.SpinWeight
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E6.MinusculeWeight
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.MinusculeWeight
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.System
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Classification of Minuscule Weights and Root-System Bridge (Section 4.2)

This module connects `Papers.arxiv_1803_02679.HasMinusculeStrings` (Section 4.2 of Chuanzhong Li,
Zhisheng Liu, and Bao Shou, *Inner Product in Highest-Weight Representation*, `arXiv:1803.02679v2`)
to canonical root-pairing minusculeness `PaperLib.RootPairing.IsMinusculeWeight`, to
`TauCeti.IsMinuscule`, and to the exact classification of minuscule fundamental weights in Table 1
(`L723--738`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1803_02679.hasMinusculeStrings_iff_isMinusculeWeight`: over any
  characteristic-zero field with a splitting Cartan subalgebra, a dominant integral highest weight
  satisfies `HasMinusculeStrings` iff it is minuscule in `LieAlgebra.IsKilling.rootSystem H`
  (`PaperLib.RootPairing.IsMinusculeWeight`).
* `Papers.arxiv_1803_02679.isMinuscule_iff_isMinusculeWeight` and
  `Papers.arxiv_1803_02679.isMinuscule_iff_hasMinusculeStrings`: over an algebraically closed
  characteristic-zero field, equivalence with `TauCeti.IsMinuscule`.
* `Papers.arxiv_1803_02679.pathState_eq_of_isMinusculeWeight` and
  `Papers.arxiv_1803_02679.pathInner_eq_one_of_isMinusculeWeight`: Section 4.2 Theorem 6
  (`L750--781`) over any characteristic-zero field without assuming `IsAlgClosed K`.
* `Papers.arxiv_1803_02679.isMinusculeFundamentalNode_iff_isMinusculeWeight_simplyConnected`,
  `Papers.arxiv_1803_02679.isMinusculeFundamentalNode_iff_isMinusculeWeight`, and
  `Papers.arxiv_1803_02679.isMinusculeFundamentalNode_iff_hasMinusculeStrings`: proof that
  `IsMinusculeFundamentalNode t i` (Table 1) characterizes minuscule fundamental weights across all
  valid simple Dynkin types (`A_l`, `B_l`, `C_l`, `D_l`, `E_6`, `E_7`, `E_8`, `F_4`, `G_2`) on both
  `t.simplyConnectedRootDatum ht` and `t.fundamentalModule ht i`.
* `Papers.arxiv_1803_02679.pathState_fundamentalModule_eq_of_isMinusculeFundamentalNode` and
  `Papers.arxiv_1803_02679.pathInner_fundamentalModule_eq_one_of_isMinusculeFundamentalNode`:
  unit Shapovalov inner product in `t.fundamentalModule ht i` for every entry of Table 1.
* `Papers.arxiv_1803_02679.not_hasMinusculeStrings_B2_zero`,
  `Papers.arxiv_1803_02679.not_hasMinusculeStrings_G2_zero`, and
  `Papers.arxiv_1803_02679.not_hasMinusculeStrings_G2_one`: concrete non-minuscule refutations.

## Source correspondence

* Section 4.2, Minuscule string characterization (`L708--709`):
  `hasMinusculeStrings_of_isMinusculeWeight`, `isMinusculeWeight_of_hasMinusculeStrings`,
  `hasMinusculeStrings_iff_isMinusculeWeight`, `isMinuscule_iff_isMinusculeWeight`,
  `isMinuscule_iff_hasMinusculeStrings`.
* Section 4.2, Table 1 (`L723--738`):
  `isMinusculeFundamentalNode_iff_isMinusculeWeight_simplyConnected`,
  `isMinusculeWeight_fundamentalWeight_iff_simplyConnected`,
  `isMinusculeFundamentalNode_iff_isMinusculeWeight`,
  `isMinusculeFundamentalNode_iff_hasMinusculeStrings`.
* Section 4.2, Theorem 6 (`L750--781`) applied to Table 1 and arbitrary characteristic-zero
  fields: `pathState_eq_of_isMinusculeWeight`, `pathInner_eq_one_of_isMinusculeWeight`,
  `pathState_fundamentalModule_eq_of_isMinusculeFundamentalNode`,
  `pathInner_fundamentalModule_eq_one_of_isMinusculeFundamentalNode`.
* Non-minuscule fundamental examples (`B_2` `(1, 0)` and `G_2` `(1, 0)`, `(0, 1)`):
  `not_hasMinusculeStrings_B2_zero`, `not_hasMinusculeStrings_G2_zero`,
  `not_hasMinusculeStrings_G2_one`.
-/

public section

open LieAlgebra LieModule Module TauCeti

namespace Papers.arxiv_1803_02679

universe u v w

/-! ### 1. Equivalence of string, root-system, and Weyl-orbit minusculeness -/

section Equivalence

variable {ι : Type w} [Fintype ι]
  {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

private lemma rootPairing_isDominantIntegral_iff {b : (IsKilling.rootSystem H).Base}
    {lam : Dual K H} :
    RootPairing.Base.IsDominantIntegral b lam ↔ IsDominantIntegral b lam := by
  simp only [RootPairing.Base.isDominantIntegral_iff,
    isDominantIntegral_iff_forall_coroot']

/-- Every Weyl translate of a dominant integral highest weight `lam` is a weight of `L(lam)` over
any characteristic-zero field with a splitting Cartan subalgebra. -/
theorem genWeightSpace_weylGroup_smul_ne_bot_of_isDominantIntegral
    {b : LieAlgebra.Basis ι H} {lam : Dual K H} (hdom : IsDominantIntegral b.base lam)
    (w : (IsKilling.rootSystem H).weylGroup) :
    genWeightSpace (irreducibleQuotient b.base lam) ((w • lam : Dual K H) : H → K) ≠ ⊥ := by
  have hv := isHighestWeightVector_irreducibleQuotientGenerator b.base lam
  exact TauCeti.genWeightSpace_weylGroup_smul_ne_bot hv hdom w
    (by simpa [pathWeight_nil] using (isWeightPath_nil b lam).genWeightSpace_ne_bot)

/-- Over any characteristic-zero field with a splitting Cartan subalgebra, every dominant integral
highest weight that is minuscule in `(IsKilling.rootSystem H)` satisfies `HasMinusculeStrings`. -/
theorem hasMinusculeStrings_of_isMinusculeWeight {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (hdom : IsDominantIntegral b.base lam)
    (hmin : RootPairing.IsMinusculeWeight (IsKilling.rootSystem H) lam) :
    HasMinusculeStrings b lam := by
  rw [hasMinusculeStrings_iff]
  intro nu hnu i
  have hv := isHighestWeightVector_irreducibleQuotientGenerator b.base lam
  have hgen : LieSubmodule.lieSpan K L {irreducibleQuotientGenerator b.base lam} = ⊤ :=
    lieSpan_singleton_eq_top_of_ne_zero hv.ne_zero
  set S : Set (Dual K H) :=
    {chi : Dual K H | genWeightSpace (irreducibleQuotient b.base lam) (chi : H → K) ≠ ⊥}
  have hcone : ∀ chi ∈ S, lam - chi ∈ posRootCone (IsKilling.rootSystem H) b.base :=
    fun chi hchi ↦
      sub_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
        hv hgen hchi
  have hint : ∀ chi ∈ S, ∀ s ∈ b.base.support,
      ∃ z : ℤ, (IsKilling.rootSystem H).coroot' s chi = (z : K) := by
    intro chi hchi s hs
    obtain ⟨m, hm⟩ := exists_int_apply_coroot_of_genWeightSpace_ne_bot_of_isHighestWeightVector
      hv hdom hs hchi
    exact ⟨m, by rw [rootSystem_coroot'_apply, IsKilling.rootSystem_coroot_apply, hm]⟩
  have hrefl : ∀ chi ∈ S, ∀ s ∈ b.base.support, (IsKilling.rootSystem H).reflection s chi ∈ S :=
    fun chi hchi s hs ↦ genWeightSpace_rootSystem_reflection_ne_bot hv hdom hs hchi
  obtain ⟨w, hwS, hwdom⟩ :=
    exists_weylGroup_smul_dominant_of_forall_reflection_mem_of_sub_mem_posRootCone
      b.base hcone hint hrefl hnu
  have hwdom' : RootPairing.Base.IsDominantIntegral b.base (w • nu) :=
    (RootPairing.Base.isDominantIntegral_iff (b := b.base)).mpr hwdom
  have hlam_dom : RootPairing.Base.IsDominantIntegral b.base lam :=
    rootPairing_isDominantIntegral_iff.mpr hdom
  have hweq : w • nu = lam :=
    (RootPairing.Base.isMinusculeWeight_iff_forall_eq_of_isDominantIntegral
      b.base hlam_dom).mp hmin (w • nu) hwdom' (hcone (w • nu) hwS)
  have hnu_eq : nu = w⁻¹ • lam := by rw [← hweq, inv_smul_smul]
  have hnu_min : RootPairing.IsMinusculeWeight (IsKilling.rootSystem H) nu :=
    hnu_eq ▸ hmin.weylGroup_smul w⁻¹
  rw [RootPairing.isMinusculeWeight_iff] at hnu_min
  obtain ⟨z, hzabs, hz⟩ := hnu_min (b.baseSupportEquiv i)
  rw [rootSystem_coroot'_apply, IsKilling.rootSystem_coroot_apply, b.coroot_eq_h'] at hz
  rw [abs_le] at hzabs
  rcases (by omega : z = -1 ∨ z = 0 ∨ z = 1) with rfl | rfl | rfl
  · left; simpa using hz
  · right; left; simpa using hz
  · right; right; simpa using hz

/-- If a dominant integral highest weight satisfies `HasMinusculeStrings`, then it is minuscule in
the Killing root system `(IsKilling.rootSystem H)`. -/
theorem isMinusculeWeight_of_hasMinusculeStrings {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (hdom : IsDominantIntegral b.base lam) (hm : HasMinusculeStrings b lam) :
    RootPairing.IsMinusculeWeight (IsKilling.rootSystem H) lam := by
  rw [RootPairing.isMinusculeWeight_iff]
  intro α
  obtain ⟨s, hs, w, hw⟩ :=
    TauCeti.exists_mem_support_weylGroupToPerm_eq (P := IsKilling.rootSystem H) b.base α
  let i : ι := b.baseSupportEquiv.symm ⟨s, hs⟩
  have his : (b.baseSupportEquiv i : H.root) = s := by simp [i]
  have hwt : genWeightSpace (irreducibleQuotient b.base lam)
      ((w⁻¹ • lam : Dual K H) : H → K) ≠ ⊥ :=
    genWeightSpace_weylGroup_smul_ne_bot_of_isDominantIntegral hdom w⁻¹
  have hpair : (IsKilling.rootSystem H).coroot' α lam = (w⁻¹ • lam) (b.h' i) := by
    rw [← hw]
    conv_lhs => rw [← smul_inv_smul w lam]
    rw [RootPairing.coroot'_weylGroupToPerm_smul, rootSystem_coroot'_apply,
      IsKilling.rootSystem_coroot_apply, ← his, b.coroot_eq_h']
  rw [hpair]
  rw [hasMinusculeStrings_iff] at hm
  rcases hm (w⁻¹ • lam) hwt i with h | h | h
  · exact ⟨-1, by norm_num, by simpa using h⟩
  · exact ⟨0, by norm_num, by simpa using h⟩
  · exact ⟨1, by norm_num, by simpa using h⟩

/-- Over any characteristic-zero field with a splitting Cartan subalgebra, `HasMinusculeStrings`
for a dominant integral highest weight is equivalent to `PaperLib.RootPairing.IsMinusculeWeight`.
-/
theorem hasMinusculeStrings_iff_isMinusculeWeight {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (hdom : IsDominantIntegral b.base lam) :
    HasMinusculeStrings b lam ↔
      RootPairing.IsMinusculeWeight (IsKilling.rootSystem H) lam :=
  ⟨isMinusculeWeight_of_hasMinusculeStrings hdom, hasMinusculeStrings_of_isMinusculeWeight hdom⟩

/-- Path independence of path states for a dominant integral weight satisfying
`RootPairing.IsMinusculeWeight`, without requiring `IsAlgClosed K`. -/
theorem pathState_eq_of_isMinusculeWeight {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (hdom : IsDominantIntegral b.base lam)
    (hmin : RootPairing.IsMinusculeWeight (IsKilling.rootSystem H) lam) {p q : List ι}
    (hp : IsWeightPath b lam p) (hq : IsWeightPath b lam q)
    (hwt : pathWeight b lam p = pathWeight b lam q) :
    pathState b lam p = pathState b lam q :=
  pathState_eq_of_hasMinusculeStrings (hasMinusculeStrings_of_isMinusculeWeight hdom hmin) hp hq hwt

/-- Unit Shapovalov inner product (Section 4.2, Theorem 6) for any dominant integral weight
satisfying `RootPairing.IsMinusculeWeight`, over any characteristic-zero field. -/
theorem pathInner_eq_one_of_isMinusculeWeight {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (hdom : IsDominantIntegral b.base lam)
    (hmin : RootPairing.IsMinusculeWeight (IsKilling.rootSystem H) lam) {p q : List ι}
    (hp : IsWeightPath b lam p) (hq : IsWeightPath b lam q)
    (hwt : pathWeight b lam p = pathWeight b lam q) :
    pathInner b lam p q = 1 :=
  pathInner_eq_one_of_hasMinusculeStrings
    (hasMinusculeStrings_of_isMinusculeWeight hdom hmin) hp hq hwt

/-- Over an algebraically closed characteristic-zero field, `TauCeti.IsMinuscule` is equivalent to
being dominant integral and minuscule in the Killing root system. -/
theorem isMinuscule_iff_isMinusculeWeight [IsAlgClosed K] {b : LieAlgebra.Basis ι H}
    {lam : Dual K H} :
    IsMinuscule b.base lam ↔
      IsDominantIntegral b.base lam ∧
        RootPairing.IsMinusculeWeight (IsKilling.rootSystem H) lam := by
  constructor
  · intro h
    refine ⟨h.isDominantIntegral, ?_⟩
    rw [RootPairing.isMinusculeWeight_iff]
    intro α
    obtain ⟨z, ⟨hzlo, hzhi⟩, hz⟩ := h.exists_int_abs_le_one_apply_coroot
      (by simpa [pathWeight_nil] using (isWeightPath_nil b lam).genWeightSpace_ne_bot) α
    exact ⟨z, abs_le.mpr ⟨hzlo, hzhi⟩, by rw [rootSystem_coroot'_apply]; exact hz⟩
  · rintro ⟨hdom, hmin⟩
    rw [TauCeti.isMinuscule_iff]
    refine ⟨hdom, fun nu hnu ↦ ?_⟩
    have hv := isHighestWeightVector_irreducibleQuotientGenerator b.base lam
    have hgen : LieSubmodule.lieSpan K L {irreducibleQuotientGenerator b.base lam} = ⊤ :=
      lieSpan_singleton_eq_top_of_ne_zero hv.ne_zero
    set S : Set (Dual K H) :=
      {chi : Dual K H | genWeightSpace (irreducibleQuotient b.base lam) (chi : H → K) ≠ ⊥}
    have hcone : ∀ chi ∈ S, lam - chi ∈ posRootCone (IsKilling.rootSystem H) b.base :=
      fun chi hchi ↦
        sub_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
          hv hgen hchi
    have hint : ∀ chi ∈ S, ∀ s ∈ b.base.support,
        ∃ z : ℤ, (IsKilling.rootSystem H).coroot' s chi = (z : K) := by
      intro chi hchi s hs
      obtain ⟨m, hm⟩ := exists_int_apply_coroot_of_genWeightSpace_ne_bot_of_isHighestWeightVector
        hv hdom hs hchi
      exact ⟨m, by rw [rootSystem_coroot'_apply, IsKilling.rootSystem_coroot_apply, hm]⟩
    have hrefl : ∀ chi ∈ S, ∀ s ∈ b.base.support, (IsKilling.rootSystem H).reflection s chi ∈ S :=
      fun chi hchi s hs ↦ genWeightSpace_rootSystem_reflection_ne_bot hv hdom hs hchi
    obtain ⟨w, hwS, hwdom⟩ :=
      exists_weylGroup_smul_dominant_of_forall_reflection_mem_of_sub_mem_posRootCone
        b.base hcone hint hrefl hnu
    have hwdom' : RootPairing.Base.IsDominantIntegral b.base (w • nu) :=
      (RootPairing.Base.isDominantIntegral_iff (b := b.base)).mpr hwdom
    have hlam_dom : RootPairing.Base.IsDominantIntegral b.base lam :=
      rootPairing_isDominantIntegral_iff.mpr hdom
    have hweq : w • nu = lam :=
      (RootPairing.Base.isMinusculeWeight_iff_forall_eq_of_isDominantIntegral
        b.base hlam_dom).mp hmin (w • nu) hwdom' (hcone (w • nu) hwS)
    exact ⟨w⁻¹, by rw [← hweq, inv_smul_smul]⟩

/-- Over an algebraically closed characteristic-zero field, `TauCeti.IsMinuscule` is equivalent to
being dominant integral and satisfying `HasMinusculeStrings`. -/
theorem isMinuscule_iff_hasMinusculeStrings [IsAlgClosed K] {b : LieAlgebra.Basis ι H}
    {lam : Dual K H} :
    IsMinuscule b.base lam ↔ IsDominantIntegral b.base lam ∧ HasMinusculeStrings b lam := by
  rw [isMinuscule_iff_isMinusculeWeight]
  exact ⟨fun ⟨hd, hm⟩ ↦ ⟨hd, hasMinusculeStrings_of_isMinusculeWeight hd hm⟩,
    fun ⟨hd, hs⟩ ↦ ⟨hd, isMinusculeWeight_of_hasMinusculeStrings hd hs⟩⟩

end Equivalence

/-! ### 2. Classification of Table 1 on simple Lie algebras -/

section Classification

private lemma coroot'_simplyConnected_single (t : DynkinType) (ht : t.Valid)
    (i : Fin t.rank) (k : Fin t.numRoots) :
    (t.simplyConnectedRootDatum ht).coroot' k (Pi.single i (1 : ℤ)) =
      (t.simplyConnectedRootDatum ht).coroot k i := by
  rw [DynkinType.coroot'_simplyConnectedRootDatum_apply, single_dotProduct, one_mul]

private lemma isMinusculeWeight_single_B_iff (n : ℕ) (i : Fin n) :
    RootPairing.IsMinusculeWeight (DynkinType.typeBSimplyConnectedRootDatum n)
        (Pi.single i 1) ↔
      i.1 + 1 = n := by
  have hiff :
      RootPairing.IsMinusculeWeight (DynkinType.typeBSimplyConnectedRootDatum n)
          (Pi.single i 1) ↔
        ∀ k : Fin (2 * n ^ 2), |(DynkinType.typeBSimplyConnectedRootDatum n).coroot k i| ≤ 1 := by
    simp only [RootPairing.isMinusculeWeight_iff, LinearMap.flip_apply,
      DynkinType.toLinearMap_typeBSimplyConnectedRootDatum, single_dotProduct, one_mul, Int.cast_id]
    exact ⟨fun h k ↦ by obtain ⟨z, hz, hzk⟩ := h k; rw [hzk]; exact hz,
      fun h k ↦ ⟨_, h k, rfl⟩⟩
  rw [hiff]
  constructor
  · intro h
    by_contra hlt
    have hi_lt : (i : ℕ) + 1 < n := by omega
    let u : Fin (2 * n) := ⟨i.1, by omega⟩
    have hmem : DynkinType.TypeB.corootOfPair u u ∈
        Set.range (DynkinType.typeBSimplyConnectedRootDatum n).coroot :=
      DynkinType.mem_range_coroot_typeBSimplyConnectedRootDatum_iff.mpr
        ⟨u, u, (DynkinType.TypeB.isPair_iff u u).mpr (Or.inl rfl), rfl⟩
    obtain ⟨k, hk⟩ := hmem
    have hle := h k
    rw [hk, DynkinType.TypeB.corootOfPair_self, DynkinType.TypeB.signedCoweight_def] at hle
    have hu_lt : (u : ℕ) < n := i.isLt
    have hsgn : DynkinType.TypeB.sgn u = 1 := by simp [DynkinType.TypeB.sgn_def, hu_lt]
    have haxis : DynkinType.TypeB.axis u = i.1 := by simp [DynkinType.TypeB.axis_def, hu_lt]; rfl
    rw [hsgn, one_smul, haxis, DynkinType.TypeB.coweight_apply] at hle
    have hlast : ¬ (i : ℕ) + 1 = n := by omega
    simp only [hlast, ↓reduceIte, le_refl, mul_one] at hle
    norm_num at hle
  · intro hlast k
    obtain ⟨u, v, _, hcor⟩ :=
      DynkinType.mem_range_coroot_typeBSimplyConnectedRootDatum_iff.mp ⟨k, rfl⟩
    rw [hcor, DynkinType.TypeB.corootOfPair_apply]
    simp only [hlast, ↓reduceIte]
    split_ifs
    · rcases DynkinType.TypeB.sgn_eq_one_or_neg_one u with h1 | h1 <;> simp [h1]
    · norm_num

private lemma isMinusculeWeight_single_C_iff (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    RootPairing.IsMinusculeWeight (DynkinType.typeCSimplyConnectedRootDatum n)
        (Pi.single i 1) ↔
      i.1 = 0 := by
  have hiff :
      RootPairing.IsMinusculeWeight (DynkinType.typeCSimplyConnectedRootDatum n)
          (Pi.single i 1) ↔
        ∀ k : Fin (2 * n ^ 2), |(DynkinType.typeCSimplyConnectedRootDatum n).coroot k i| ≤ 1 := by
    simp only [RootPairing.isMinusculeWeight_iff, LinearMap.flip_apply,
      DynkinType.toLinearMap_typeCSimplyConnectedRootDatum, single_dotProduct, one_mul, Int.cast_id]
    exact ⟨fun h k ↦ by obtain ⟨z, hz, hzk⟩ := h k; rw [hzk]; exact hz,
      fun h k ↦ ⟨_, h k, rfl⟩⟩
  rw [hiff]
  constructor
  · intro h
    by_contra hi0
    have h0lt : (⟨0, by omega⟩ : Fin n) < i := Fin.mk_lt_mk.mpr (by omega)
    let k := DynkinType.typeCIndexEquiv n (i, ⟨0, by omega⟩, false)
    have hle := h k
    rw [show k = DynkinType.typeCIndexEquiv n (i, ⟨0, by omega⟩, false) from rfl,
      DynkinType.coroot_typeCIndexEquiv_of_gt h0lt false] at hle
    simp only [Pi.add_apply, DynkinType.TypeC.signedCoweight_false,
      DynkinType.TypeC.coweight_apply, Nat.zero_le, ↓reduceIte, le_refl] at hle
    norm_num at hle
  · intro hi0 k
    obtain ⟨⟨a, b, s⟩, rfl⟩ := (DynkinType.typeCIndexEquiv n).surjective k
    have hi_zero : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_zero]
    have hsigned : ∀ (x : Fin n) (t : Bool),
        DynkinType.TypeC.signedCoweight (x, t) ⟨0, by omega⟩ =
          if x.1 = 0 then (if t then -1 else 1) else 0 := fun x t ↦ by
      cases t
      · simp only [DynkinType.TypeC.signedCoweight_false, DynkinType.TypeC.coweight_apply,
          nonpos_iff_eq_zero, Bool.false_eq_true, ↓reduceIte]
      · simp only [DynkinType.TypeC.signedCoweight_true, Pi.neg_apply,
          DynkinType.TypeC.coweight_apply, nonpos_iff_eq_zero, ↓reduceIte]
        split_ifs <;> rfl
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [DynkinType.coroot_typeCIndexEquiv_of_lt hab s]
      simp only [Pi.sub_apply, hsigned]
      have hne : a ≠ b := ne_of_lt hab
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · exact absurd (Fin.ext (ha.trans hb.symm)) hne
      · cases s <;> simp [ha, hb]
      · cases s <;> simp [ha, hb]
      · simp [ha, hb]
    · rw [DynkinType.coroot_typeCIndexEquiv_diag]
      simp only [hsigned]
      cases s <;> split_ifs <;> norm_num
    · rw [DynkinType.coroot_typeCIndexEquiv_of_gt hba s]
      simp only [Pi.add_apply, hsigned]
      have hne : b ≠ a := ne_of_lt hba
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · exact absurd (Fin.ext (hb.trans ha.symm)) hne
      · cases s <;> simp [ha, hb]
      · cases s <;> simp [ha, hb]
      · simp [ha, hb]

private lemma typeDSimpleRoot_apply_zero {n : ℕ} (hn : 4 ≤ n) (k : Fin n) :
    DynkinType.typeDSimpleRoot n hn k ⟨0, by omega⟩ =
      if k = ⟨0, by omega⟩ then 1 else 0 := by
  by_cases hk : (k : ℕ) + 1 < n
  · rw [DynkinType.typeDSimpleRoot_of_add_one_lt hn hk, Pi.sub_apply, Pi.single_apply,
      Pi.single_apply]
    have hne : (⟨(k : ℕ) + 1, hk⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    simp only [hne.symm, ↓reduceIte, sub_zero]
    by_cases h0 : k = ⟨0, by omega⟩
    · simp only [h0, ↓reduceIte]
    · simp only [h0, Ne.symm h0, ↓reduceIte]
  · rw [DynkinType.typeDSimpleRoot_of_not_add_one_lt hn hk, Pi.add_apply, Pi.single_apply,
      Pi.single_apply]
    have hne1 : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]; omega
    have hne2 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]; omega
    have hkne : k ≠ ⟨0, by omega⟩ := by intro h; simp [h] at hk; omega
    simp only [hne1.symm, hne2.symm, hkne, ↓reduceIte, add_zero]

private lemma typeDSimpleRootCoordinates_highestRoot {n : ℕ} (hn : 4 ≤ n) :
    let e0 : Fin n := ⟨0, by omega⟩
    let e1 : Fin n := ⟨1, by omega⟩
    let v : Fin n → ℤ := Pi.single e0 1 + Pi.single e1 1
    let c : Fin n → ℤ := fun k ↦ if k.1 = 0 ∨ k.1 + 2 = n ∨ k.1 + 1 = n then 1 else 2
    DynkinType.typeDSimpleRootCoordinates n hn v = c := by
  intro e0 e1 v c
  refine DynkinType.typeDSimpleRootCoordinates_eq_of_sum_smul_eq hn ?_
  funext j
  rw [Finset.sum_apply]
  have hterm (k : Fin n) : (c k • DynkinType.typeDSimpleRoot n hn k) j =
      (if (k : ℕ) + 1 < n then
        (if k = j then c k else 0) - (if (k : ℕ) + 1 = j.1 then c k else 0)
      else (if j.1 + 2 = n then c k else 0) + (if j.1 + 1 = n then c k else 0)) := by
    rw [Pi.smul_apply]
    by_cases hk : (k : ℕ) + 1 < n
    · simp only [hk, ↓reduceIte, smul_eq_mul, DynkinType.typeDSimpleRoot_of_add_one_lt hn hk,
        Pi.sub_apply, Pi.single_apply, Fin.ext_iff, mul_sub, mul_ite, mul_one, mul_zero]
      split_ifs <;> omega
    · simp only [hk, ↓reduceIte, smul_eq_mul, DynkinType.typeDSimpleRoot_of_not_add_one_lt hn hk,
        Pi.add_apply, Pi.single_apply, Fin.ext_iff, mul_add, mul_ite, mul_one, mul_zero]
      split_ifs <;> omega
  simp_rw [hterm]
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast_mem : last ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hlast_mem]
  have hlast_not : ¬ (last : ℕ) + 1 < n := by simp [last]; omega
  have hc_last : c last = 1 := by simp [c, last]; omega
  have hsum_erase : ∑ x ∈ Finset.univ.erase last,
      (if (x : ℕ) + 1 < n then
        (if x = j then c x else 0) - (if (x : ℕ) + 1 = j.1 then c x else 0)
      else (if j.1 + 2 = n then c x else 0) + (if j.1 + 1 = n then c x else 0)) =
      ∑ x ∈ Finset.univ.erase last,
        ((if x = j then c x else 0) - (if (x : ℕ) + 1 = j.1 then c x else 0)) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx_ne : x ≠ last := (Finset.mem_erase.mp hx).1
    have hx_lt : (x : ℕ) + 1 < n := by
      have : x.1 ≠ n - 1 := fun h ↦ hx_ne (Fin.ext h)
      omega
    exact ite_eq_left hx_lt
  rw [ite_eq_right hlast_not, hc_last, hsum_erase, Finset.sum_sub_distrib]
  have hs1 : ∑ x ∈ Finset.univ.erase last, (if x = j then c x else 0) =
      if j = last then 0 else c j := by
    by_cases hj : j = last
    · rw [ite_eq_left hj]
      exact Finset.sum_eq_zero fun x hx ↦
        ite_eq_right (fun h ↦ (Finset.mem_erase.mp hx).1 (h.trans hj))
    · rw [ite_eq_right hj]
      refine (Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
        fun x _ hxj ↦ ite_eq_right hxj).trans (by simp)
  have hs2 : ∑ x ∈ Finset.univ.erase last, (if (x : ℕ) + 1 = j.1 then c x else 0) =
      if j.1 = 0 then 0 else c ⟨j.1 - 1, by omega⟩ := by
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0]
      exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right (by omega)
    · rw [ite_eq_right hj0]
      let p : Fin n := ⟨j.1 - 1, by omega⟩
      have hp_mem : p ∈ Finset.univ.erase last := by
        refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
        have : p.1 = last.1 := congrArg Fin.val h
        simp [p, last] at this; omega
      rw [Finset.sum_eq_single_of_mem p hp_mem]
      · simp [p]; omega
      · intro x _ hxp
        refine ite_eq_right fun h ↦ hxp (Fin.ext ?_)
        simp [p]; omega
  rw [hs1, hs2]
  have hj_lt : (j : ℕ) < n := j.isLt
  simp only [v, e0, e1, Pi.add_apply, Pi.single_apply, c, last, Fin.ext_iff]
  split_ifs <;> omega

private lemma isMinusculeWeight_single_D_iff (n : ℕ) (hn : 4 ≤ n) (i : Fin n) :
    RootPairing.IsMinusculeWeight (DynkinType.typeDSimplyConnectedRootDatum n hn)
        (Pi.single i 1) ↔
      i.1 = 0 ∨ i.1 + 2 = n ∨ i.1 + 1 = n := by
  constructor
  · intro h
    rw [RootPairing.isMinusculeWeight_iff] at h
    by_contra hnot
    have hhi : 0 < (i : ℕ) ∧ (i : ℕ) + 2 < n := by omega
    let e0 : Fin n := ⟨0, by omega⟩
    let e1 : Fin n := ⟨1, by omega⟩
    let v : Fin n → ℤ := Pi.single e0 1 + Pi.single e1 1
    have hne : e0 ≠ e1 := by simp [e0, e1, Fin.ext_iff]
    have hv_dot : v ⬝ᵥ v = 2 := by
      simp [v, dotProduct_add, hne, hne.symm]
    let k : Fin (2 * n * (n - 1)) := (DynkinType.typeDRootEquiv n hn).symm ⟨v, hv_dot⟩
    have hk_pair := h k
    rw [LinearMap.flip_apply, DynkinType.toLinearMap_typeDSimplyConnectedRootDatum,
      single_dotProduct, one_mul, DynkinType.coroot_typeDSimplyConnectedRootDatum,
      Equiv.apply_symm_apply] at hk_pair
    have hk_coord : DynkinType.typeDSimpleRootCoordinates n hn v i = 2 := by
      rw [typeDSimpleRootCoordinates_highestRoot hn]
      simp [hnot]
    obtain ⟨z, hz, hzk⟩ := hk_pair
    rw [hk_coord] at hzk
    have : z = 2 := Int.cast_injective (α := ℤ) hzk.symm
    rw [this] at hz
    norm_num at hz
  · rintro (hi0 | hi2 | hi1)
    · rw [RootPairing.isMinusculeWeight_iff]
      intro k
      have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      have hk : (DynkinType.typeDSimplyConnectedRootDatum n hn).coroot k i =
          (DynkinType.typeDRootEquiv n hn k).1 ⟨0, by omega⟩ := by
        have hsum := DynkinType.sum_smul_typeDSimpleRootCoordinates hn
          (DynkinType.even_sum_typeDRoot (DynkinType.typeDRootEquiv n hn k))
        have h0 := congrFun hsum ⟨0, by omega⟩
        rw [Finset.sum_apply] at h0
        simp only [Pi.smul_apply, smul_eq_mul, typeDSimpleRoot_apply_zero hn, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
        rw [hi_eq, DynkinType.coroot_typeDSimplyConnectedRootDatum, h0]
      have hsq : ((DynkinType.typeDRootEquiv n hn k).1 ⟨0, by omega⟩) ^ 2 ≤ 2 := by
        calc
          ((DynkinType.typeDRootEquiv n hn k).1 ⟨0, by omega⟩) ^ 2
              ≤ ∑ j : Fin n, ((DynkinType.typeDRootEquiv n hn k).1 j) ^ 2 :=
            Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ _)
          _ = (DynkinType.typeDRootEquiv n hn k).1 ⬝ᵥ (DynkinType.typeDRootEquiv n hn k).1 := by
            simp [dotProduct, pow_two]
          _ = 2 := (DynkinType.typeDRootEquiv n hn k).2
      rw [sq] at hsq
      refine ⟨(DynkinType.typeDSimplyConnectedRootDatum n hn).coroot k i, ?_, ?_⟩
      · rw [hk, abs_le]
        exact ⟨by nlinarith, by nlinarith⟩
      · rw [LinearMap.flip_apply, DynkinType.toLinearMap_typeDSimplyConnectedRootDatum,
          single_dotProduct, one_mul, Int.cast_id]
    · have hi_eq : i = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq, ← DynkinType.typeDSpinWeight_univ_erase_last_eq_single (show 2 ≤ n by omega)]
      exact DynkinType.isMinusculeWeight_typeDSpinWeight hn _
    · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq, ← DynkinType.typeDSpinWeight_univ_eq_single (show 1 ≤ n by omega)]
      exact DynkinType.isMinusculeWeight_typeDSpinWeight hn _

private lemma isMinusculeWeight_single_E6_iff (i : Fin 6) :
    RootPairing.IsMinusculeWeight DynkinType.e6SimplyConnectedRootDatum
        (Pi.single i 1) ↔
      i.1 = 0 ∨ i.1 = 5 := by
  have hrefl (a : Fin 6) (x : Fin 6 → ℤ)
      (hx : RootPairing.IsMinusculeWeight DynkinType.e6SimplyConnectedRootDatum x) :
      RootPairing.IsMinusculeWeight DynkinType.e6SimplyConnectedRootDatum
        (x - x a • CartanMatrix.E 6 a) := by
    have hr := hx.reflection (DynkinType.e6SimpleIndex a)
    simpa only [RootPairing.reflection_apply, LinearMap.flip_apply,
      DynkinType.e6SimplyConnectedRootDatum_toLinearMap,
      DynkinType.e6SimplyConnectedRootDatum_coroot, DynkinType.coroot_e6SimpleIndex,
      dotProduct_single, mul_one, DynkinType.e6SimplyConnectedRootDatum_root,
      DynkinType.root_e6SimpleIndex, smul_eq_mul, Int.cast_id] using hr
  have hrefl_list : ∀ (l : List (Fin 6)) (x : Fin 6 → ℤ),
      RootPairing.IsMinusculeWeight DynkinType.e6SimplyConnectedRootDatum x →
      RootPairing.IsMinusculeWeight DynkinType.e6SimplyConnectedRootDatum
        (l.foldl (fun v a ↦ v - v a • CartanMatrix.E 6 a) x) := by
    intro l
    induction l with
    | nil => intro x hx; exact hx
    | cons a l ih => intro x hx; exact ih _ (hrefl a x hx)
  have hbad (l : List (Fin 6)) (i₀ j : Fin 6)
      (hgt : 1 < |(l.foldl (fun v a ↦ v - v a • CartanMatrix.E 6 a) (Pi.single i₀ 1)) j|) :
      ¬ RootPairing.IsMinusculeWeight DynkinType.e6SimplyConnectedRootDatum
        (Pi.single i₀ 1) := by
    intro hmin
    have hfold := hrefl_list l (Pi.single i₀ 1) hmin
    rw [RootPairing.isMinusculeWeight_iff] at hfold
    obtain ⟨z, hz, hzk⟩ := hfold (DynkinType.e6SimpleIndex j)
    rw [LinearMap.flip_apply, DynkinType.e6SimplyConnectedRootDatum_toLinearMap,
      DynkinType.e6SimplyConnectedRootDatum_coroot, DynkinType.coroot_e6SimpleIndex,
      dotProduct_single, mul_one, Int.cast_id] at hzk
    rw [hzk] at hgt
    omega
  constructor
  · intro hmin
    by_contra hnot
    fin_cases i
    · exact hnot (Or.inl rfl)
    · exact absurd hmin <| hbad [1, 3, 2, 0, 4, 3, 1, 2, 3, 4] 1 5
        (by rw [CartanMatrix.E_six_eq]; decide)
    · exact absurd hmin <| hbad [2, 0, 3, 1, 2, 3] 2 4
        (by rw [CartanMatrix.E_six_eq]; decide)
    · exact absurd hmin <| hbad [3, 1, 2, 3] 3 4
        (by rw [CartanMatrix.E_six_eq]; decide)
    · exact absurd hmin <| hbad [4, 3, 1, 2, 3, 4] 4 5
        (by rw [CartanMatrix.E_six_eq]; decide)
    · exact hnot (Or.inr rfl)
  · rintro (hi0 | hi5)
    · have hi_eq : i = 0 := Fin.ext hi0
      rw [hi_eq, ← DynkinType.e6MinusculeWeight_zero]
      exact DynkinType.isMinusculeWeight_e6MinusculeWeight 0
    · have hi_eq : i = 5 := Fin.ext hi5
      rw [hi_eq, ← RootPairing.isMinusculeWeight_neg_iff]
      have h26 : -(Pi.single (5 : Fin 6) (1 : ℤ)) = DynkinType.e6MinusculeWeight 26 := by decide
      rw [h26]
      exact DynkinType.isMinusculeWeight_e6MinusculeWeight 26

private lemma isMinusculeWeight_single_E7_iff (i : Fin 7) :
    RootPairing.IsMinusculeWeight DynkinType.e7SimplyConnectedRootDatum
        (Pi.single i 1) ↔
      i.1 = 6 := by
  constructor
  · intro hmin
    rw [RootPairing.isMinusculeWeight_iff] at hmin
    by_contra hne6
    have hgt : ∀ j : Fin 7, j.1 ≠ 6 →
        1 < |DynkinType.e7SimplyConnectedRootDatum.coroot 62 j| := by
      intro j hj
      rw [DynkinType.e7SimplyConnectedRootDatum_coroot, DynkinType.e7Coroot_apply_62]
      fin_cases j <;> simp_all
    have hbad := hgt i hne6
    obtain ⟨z, hz, hzk⟩ := hmin (62 : Fin 126)
    rw [LinearMap.flip_apply, DynkinType.e7SimplyConnectedRootDatum_toLinearMap_apply,
      single_dotProduct, one_mul, Int.cast_id] at hzk
    rw [hzk] at hbad
    omega
  · intro hi6
    have hi_eq : i = 6 := Fin.ext hi6
    rw [hi_eq, ← DynkinType.e7MinusculeWeight_zero]
    exact DynkinType.isMinusculeWeight_e7MinusculeWeight 0

private lemma not_isMinusculeWeight_single_E8 (i : Fin 8) :
    ¬ RootPairing.IsMinusculeWeight DynkinType.e8SimplyConnectedRootDatum
      (Pi.single i 1) := by
  intro hmin
  rw [RootPairing.isMinusculeWeight_iff] at hmin
  have hgt : ∀ j : Fin 8, 1 < |DynkinType.e8SimplyConnectedRootDatum.coroot 119 j| := by
    intro j
    rw [DynkinType.e8SimplyConnectedRootDatum_coroot, DynkinType.e8Coroot_apply_last_positive]
    fin_cases j <;> decide
  have hbad := hgt i
  obtain ⟨z, hz, hzk⟩ := hmin (119 : Fin 240)
  rw [LinearMap.flip_apply, DynkinType.e8SimplyConnectedRootDatum_toLinearMap_apply,
    single_dotProduct, one_mul, Int.cast_id] at hzk
  rw [hzk] at hbad
  omega

private lemma not_isMinusculeWeight_single_F4 (i : Fin 4) :
    ¬ RootPairing.IsMinusculeWeight DynkinType.f4SimplyConnectedRootDatum
      (Pi.single i 1) := by
  intro hmin
  rw [RootPairing.isMinusculeWeight_iff] at hmin
  have hgt : ∀ j : Fin 4, 1 < |DynkinType.f4SimplyConnectedRootDatum.coroot 20 j| := by
    rw [DynkinType.f4SimplyConnectedRootDatum_coroot]
    decide
  have hbad := hgt i
  obtain ⟨z, hz, hzk⟩ := hmin (20 : Fin 48)
  rw [LinearMap.flip_apply, DynkinType.f4SimplyConnectedRootDatum_toLinearMap_apply_apply,
    single_dotProduct, one_mul, Int.cast_id] at hzk
  rw [hzk] at hbad
  omega

private lemma not_isMinusculeWeight_single_G2 (i : Fin 2) :
    ¬ RootPairing.IsMinusculeWeight DynkinType.g2SimplyConnectedRootDatum
      (Pi.single i 1) := by
  intro hmin
  rw [RootPairing.isMinusculeWeight_iff] at hmin
  have hgt : ∀ j : Fin 2, 1 < |DynkinType.g2SimplyConnectedRootDatum.coroot 3 j| := by
    rw [DynkinType.g2SimplyConnectedRootDatum_coroot, DynkinType.g2Coroot_apply]
    decide
  have hbad := hgt i
  obtain ⟨z, hz, hzk⟩ := hmin (3 : Fin 12)
  rw [LinearMap.flip_apply, DynkinType.g2SimplyConnectedRootDatum_toLinearMap,
    single_dotProduct, one_mul, Int.cast_id] at hzk
  rw [hzk] at hbad
  omega

/-- Exact equivalence between the Bourbaki-indexed minuscule table `IsMinusculeFundamentalNode`
and `PaperLib.RootPairing.IsMinusculeWeight` on `TauCeti.DynkinType.simplyConnectedRootDatum`. -/
theorem isMinusculeFundamentalNode_iff_isMinusculeWeight_simplyConnected
    (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) :
    IsMinusculeFundamentalNode t i ↔
      RootPairing.IsMinusculeWeight (t.simplyConnectedRootDatum ht) (Pi.single i 1) := by
  cases t with
  | A n =>
    revert i
    change ∀ i : Fin n, IsMinusculeFundamentalNode (.A n) i ↔
      RootPairing.IsMinusculeWeight
        ((DynkinType.A n).simplyConnectedRootDatum ht) (Pi.single i 1)
    intro i
    rw [DynkinType.simplyConnectedRootDatum_A]
    exact ⟨fun _ ↦ DynkinType.isMinusculeWeight_single_typeA n i,
      fun _ ↦ isMinusculeFundamentalNode_A n i⟩
  | B n =>
    revert i
    change ∀ i : Fin n, IsMinusculeFundamentalNode (.B n) i ↔
      RootPairing.IsMinusculeWeight
        ((DynkinType.B n).simplyConnectedRootDatum ht) (Pi.single i 1)
    intro i
    rw [isMinusculeFundamentalNode_B_iff, DynkinType.simplyConnectedRootDatum_B]
    exact (isMinusculeWeight_single_B_iff n i).symm
  | C n =>
    revert i
    change ∀ i : Fin n, IsMinusculeFundamentalNode (.C n) i ↔
      RootPairing.IsMinusculeWeight
        ((DynkinType.C n).simplyConnectedRootDatum ht) (Pi.single i 1)
    intro i
    rw [isMinusculeFundamentalNode_C_iff, DynkinType.simplyConnectedRootDatum_C]
    exact (isMinusculeWeight_single_C_iff n (DynkinType.valid_C.mp ht) i).symm
  | D n =>
    revert i
    change ∀ i : Fin n, IsMinusculeFundamentalNode (.D n) i ↔
      RootPairing.IsMinusculeWeight
        ((DynkinType.D n).simplyConnectedRootDatum ht) (Pi.single i 1)
    intro i
    rw [isMinusculeFundamentalNode_D_iff, DynkinType.simplyConnectedRootDatum_D]
    exact (isMinusculeWeight_single_D_iff n (DynkinType.valid_D.mp ht) i).symm
  | E6 =>
    revert i
    change ∀ i : Fin 6, IsMinusculeFundamentalNode .E6 i ↔
      RootPairing.IsMinusculeWeight
        (DynkinType.E6.simplyConnectedRootDatum ht) (Pi.single i 1)
    intro i
    have heq : RootPairing.IsMinusculeWeight
        (DynkinType.E6.simplyConnectedRootDatum ht) (Pi.single i 1) ↔
        RootPairing.IsMinusculeWeight DynkinType.e6SimplyConnectedRootDatum
          (Pi.single i 1) := by
      simp +instances only [DynkinType.simplyConnectedRootDatum_E6]
      rfl
    rw [isMinusculeFundamentalNode_E6_iff, heq]
    exact (isMinusculeWeight_single_E6_iff i).symm
  | E7 =>
    revert i
    change ∀ i : Fin 7, IsMinusculeFundamentalNode .E7 i ↔
      RootPairing.IsMinusculeWeight
        (DynkinType.E7.simplyConnectedRootDatum ht) (Pi.single i 1)
    intro i
    have heq : RootPairing.IsMinusculeWeight
        (DynkinType.E7.simplyConnectedRootDatum ht) (Pi.single i 1) ↔
        RootPairing.IsMinusculeWeight DynkinType.e7SimplyConnectedRootDatum
          (Pi.single i 1) := by
      simp +instances only [DynkinType.simplyConnectedRootDatum_E7]
      rfl
    rw [isMinusculeFundamentalNode_E7_iff, heq]
    exact (isMinusculeWeight_single_E7_iff i).symm
  | E8 =>
    revert i
    change ∀ i : Fin 8, IsMinusculeFundamentalNode .E8 i ↔
      RootPairing.IsMinusculeWeight
        (DynkinType.E8.simplyConnectedRootDatum ht) (Pi.single i 1)
    intro i
    have heq : RootPairing.IsMinusculeWeight
        (DynkinType.E8.simplyConnectedRootDatum ht) (Pi.single i 1) ↔
        RootPairing.IsMinusculeWeight DynkinType.e8SimplyConnectedRootDatum
          (Pi.single i 1) := by
      simp +instances only [DynkinType.simplyConnectedRootDatum_E8]
      rfl
    rw [heq]
    exact ⟨fun h ↦ absurd h (not_isMinusculeFundamentalNode_E8 i),
      fun h ↦ absurd h (not_isMinusculeWeight_single_E8 i)⟩
  | F4 =>
    revert i
    change ∀ i : Fin 4, IsMinusculeFundamentalNode .F4 i ↔
      RootPairing.IsMinusculeWeight
        (DynkinType.F4.simplyConnectedRootDatum ht) (Pi.single i 1)
    intro i
    have heq : RootPairing.IsMinusculeWeight
        (DynkinType.F4.simplyConnectedRootDatum ht) (Pi.single i 1) ↔
        RootPairing.IsMinusculeWeight DynkinType.f4SimplyConnectedRootDatum
          (Pi.single i 1) := by
      simp +instances only [DynkinType.simplyConnectedRootDatum_F4]
      rfl
    rw [heq]
    exact ⟨fun h ↦ absurd h (not_isMinusculeFundamentalNode_F4 i),
      fun h ↦ absurd h (not_isMinusculeWeight_single_F4 i)⟩
  | G2 =>
    revert i
    change ∀ i : Fin 2, IsMinusculeFundamentalNode .G2 i ↔
      RootPairing.IsMinusculeWeight
        (DynkinType.G2.simplyConnectedRootDatum ht) (Pi.single i 1)
    intro i
    have heq : RootPairing.IsMinusculeWeight
        (DynkinType.G2.simplyConnectedRootDatum ht) (Pi.single i 1) ↔
        RootPairing.IsMinusculeWeight DynkinType.g2SimplyConnectedRootDatum
          (Pi.single i 1) := by
      simp +instances only [DynkinType.simplyConnectedRootDatum_G2]
      rfl
    rw [heq]
    exact ⟨fun h ↦ absurd h (not_isMinusculeFundamentalNode_G2 i),
      fun h ↦ absurd h (not_isMinusculeWeight_single_G2 i)⟩

private lemma rationalRootSystem_coroot'_single (t : DynkinType) (ht : t.Valid)
    (i : Fin t.rank) (k : Fin t.numRoots) :
    (t.rationalRootSystem ht).coroot' k (Pi.single i (1 : ℚ)) =
      ((t.simplyConnectedRootDatum ht).coroot' k (Pi.single i (1 : ℤ)) : ℚ) := by
  rw [LinearMap.flip_apply, DynkinType.toLinearMap_rationalRootSystem,
    LinearMap.flip_apply, DynkinType.toLinearMap_simplyConnectedRootDatum,
    single_dotProduct, one_mul, single_dotProduct, one_mul,
    DynkinType.coroot_rationalRootSystem]

private lemma rationalRootSystemEquiv_weightEquiv_single (t : DynkinType) (ht : t.Valid)
    (i : Fin t.rank) :
    (t.rationalRootSystemEquiv ht).weightEquiv (Pi.single i (1 : ℚ)) =
      t.fundamentalWeight ht i := by
  refine (t.cartanBasis ht).ext fun j ↦ ?_
  have hcb : t.cartanBasis ht j = (t.lieBasis ht).h' j :=
    Subtype.ext (t.coe_cartanBasis ht j)
  have hcor : (t.lieBasis ht).h' j =
      (IsKilling.rootSystem (t.cartanSubalgebra ht)).coroot
        ((t.lieBasis ht).baseSupportEquiv j) := by
    rw [IsKilling.rootSystem_coroot_apply]
    convert ((t.lieBasis ht).coroot_eq_h' j).symm using 1
  rw [hcb, t.fundamentalWeight_apply_h' ht i j, hcor,
    ← t.rationalRootSystemEquiv_coweightEquiv_symm_single ht j,
    ← t.coroot_rationalRootSystem_simpleIndex ht j]
  change (IsKilling.rootSystem (t.cartanSubalgebra ht)).toLinearMap
    ((t.rationalRootSystemEquiv ht).weightEquiv (Pi.single i (1 : ℚ)))
    ((t.rationalRootSystemEquiv ht).coweightEquiv.symm
      ((t.rationalRootSystem ht).coroot (t.simpleIndex ht j))) = _
  rw [(t.rationalRootSystemEquiv ht).toLinearMap_weightEquiv, LinearEquiv.apply_symm_apply]
  change (t.rationalRootSystem ht).coroot' (t.simpleIndex ht j) (Pi.single i (1 : ℚ)) = _
  rw [rationalRootSystem_coroot'_single, coroot'_simplyConnected_single,
    DynkinType.coroot_simpleIndex, Pi.single_apply]
  by_cases hij : j = i
  · simp [hij]
  · simp [hij, Ne.symm hij]

/-- The `i`-th fundamental weight of `t.lieAlgebra ht` is minuscule in the Killing root system if
and only if `Pi.single i 1` is minuscule in `t.simplyConnectedRootDatum ht`. -/
theorem isMinusculeWeight_fundamentalWeight_iff_simplyConnected (t : DynkinType) (ht : t.Valid)
    (i : Fin t.rank) :
    RootPairing.IsMinusculeWeight
        (IsKilling.rootSystem (t.cartanSubalgebra ht)) (t.fundamentalWeight ht i) ↔
      RootPairing.IsMinusculeWeight
        (t.simplyConnectedRootDatum ht) (Pi.single i 1) := by
  rw [← rationalRootSystemEquiv_weightEquiv_single t ht i,
    RootPairing.Equiv.isMinusculeWeight_weightEquiv_iff]
  simp only [RootPairing.isMinusculeWeight_iff, rationalRootSystem_coroot'_single,
    coroot'_simplyConnected_single, Int.cast_id]
  constructor
  · intro h k
    obtain ⟨z, hz, hzk⟩ := h k
    exact ⟨z, hz, Int.cast_injective (α := ℚ) hzk⟩
  · intro h k
    obtain ⟨z, hz, hzk⟩ := h k
    exact ⟨z, hz, by exact_mod_cast hzk⟩

/-- Bourbaki-indexed minuscule classification (Table 1) directly on the Killing root system
of `t.lieAlgebra ht`. -/
theorem isMinusculeFundamentalNode_iff_isMinusculeWeight (t : DynkinType) (ht : t.Valid)
    (i : Fin t.rank) :
    IsMinusculeFundamentalNode t i ↔
      RootPairing.IsMinusculeWeight
        (IsKilling.rootSystem (t.cartanSubalgebra ht)) (t.fundamentalWeight ht i) :=
  (isMinusculeFundamentalNode_iff_isMinusculeWeight_simplyConnected t ht i).trans
    (isMinusculeWeight_fundamentalWeight_iff_simplyConnected t ht i).symm

/-- Exact classification of Table 1: the `i`-th fundamental representation `t.fundamentalModule
ht i` satisfies `HasMinusculeStrings` iff `IsMinusculeFundamentalNode t i`. -/
theorem isMinusculeFundamentalNode_iff_hasMinusculeStrings (t : DynkinType) (ht : t.Valid)
    (i : Fin t.rank) :
    IsMinusculeFundamentalNode t i ↔
      HasMinusculeStrings (t.lieBasis ht) (t.fundamentalWeight ht i) :=
  (isMinusculeFundamentalNode_iff_isMinusculeWeight t ht i).trans
    (hasMinusculeStrings_iff_isMinusculeWeight
      (t.isDominantIntegral_fundamentalWeight ht i)).symm

/-- End-to-end state path independence (Section 4.2, Theorem 6 combined with Table 1):
for any valid simple Dynkin type `t` and minuscule node `IsMinusculeFundamentalNode t i`, all
valid weight-diagram paths reaching the same weight in `t.fundamentalModule ht i` yield the same
vector. -/
theorem pathState_fundamentalModule_eq_of_isMinusculeFundamentalNode (t : DynkinType)
    (ht : t.Valid) {i : Fin t.rank} (hi : IsMinusculeFundamentalNode t i)
    {p q : List (Fin t.rank)}
    (hp : IsWeightPath (t.lieBasis ht) (t.fundamentalWeight ht i) p)
    (hq : IsWeightPath (t.lieBasis ht) (t.fundamentalWeight ht i) q)
    (hwt : pathWeight (t.lieBasis ht) (t.fundamentalWeight ht i) p =
      pathWeight (t.lieBasis ht) (t.fundamentalWeight ht i) q) :
    pathState (t.lieBasis ht) (t.fundamentalWeight ht i) p =
      pathState (t.lieBasis ht) (t.fundamentalWeight ht i) q :=
  pathState_eq_of_hasMinusculeStrings
    ((isMinusculeFundamentalNode_iff_hasMinusculeStrings t ht i).mp hi) hp hq hwt

/-- End-to-end unit Shapovalov inner product (Section 4.2, Theorem 6 combined with Table 1):
for any valid simple Dynkin type `t` and minuscule node `IsMinusculeFundamentalNode t i`, any two
valid weight-diagram paths reaching the same weight in `t.fundamentalModule ht i` have inner product
`1`. -/
theorem pathInner_fundamentalModule_eq_one_of_isMinusculeFundamentalNode (t : DynkinType)
    (ht : t.Valid) {i : Fin t.rank} (hi : IsMinusculeFundamentalNode t i)
    {p q : List (Fin t.rank)}
    (hp : IsWeightPath (t.lieBasis ht) (t.fundamentalWeight ht i) p)
    (hq : IsWeightPath (t.lieBasis ht) (t.fundamentalWeight ht i) q)
    (hwt : pathWeight (t.lieBasis ht) (t.fundamentalWeight ht i) p =
      pathWeight (t.lieBasis ht) (t.fundamentalWeight ht i) q) :
    pathInner (t.lieBasis ht) (t.fundamentalWeight ht i) p q = 1 :=
  pathInner_eq_one_of_hasMinusculeStrings
    ((isMinusculeFundamentalNode_iff_hasMinusculeStrings t ht i).mp hi) hp hq hwt

/-- The vector fundamental representation `ω_0 = (1, 0)` of `B_2` does not have minuscule
strings. -/
theorem not_hasMinusculeStrings_B2_zero :
    ¬ HasMinusculeStrings ((DynkinType.B 2).lieBasis (by decide))
        ((DynkinType.B 2).fundamentalWeight (by decide) ⟨0, DynkinType.rank_pos (by decide)⟩) := by
  rw [← isMinusculeFundamentalNode_iff_hasMinusculeStrings]
  intro h
  simp [isMinusculeFundamentalNode_B_iff] at h

/-- The first fundamental representation `(1, 0)` of `G_2` does not have minuscule strings. -/
theorem not_hasMinusculeStrings_G2_zero :
    ¬ HasMinusculeStrings (DynkinType.G2.lieBasis DynkinType.valid_G2)
        (DynkinType.G2.fundamentalWeight DynkinType.valid_G2
          ⟨0, DynkinType.rank_pos DynkinType.valid_G2⟩) := by
  rw [← isMinusculeFundamentalNode_iff_hasMinusculeStrings]
  exact not_isMinusculeFundamentalNode_G2 ⟨0, by decide⟩

/-- The second fundamental representation `(0, 1)` of `G_2` does not have minuscule strings. -/
theorem not_hasMinusculeStrings_G2_one :
    ¬ HasMinusculeStrings (DynkinType.G2.lieBasis DynkinType.valid_G2)
        (DynkinType.G2.fundamentalWeight DynkinType.valid_G2 ⟨1, by decide⟩) := by
  rw [← isMinusculeFundamentalNode_iff_hasMinusculeStrings]
  exact not_isMinusculeFundamentalNode_G2 ⟨1, by decide⟩

end Classification

end Papers.arxiv_1803_02679
